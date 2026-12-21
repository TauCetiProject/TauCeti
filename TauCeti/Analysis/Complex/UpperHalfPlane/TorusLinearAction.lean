/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.MarkedTorus
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.Algebra.Quotient
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# The integral linear action on a normalized complex torus

The ordered periods `(1, τ)` are both an integral basis of the lattice and a real basis of
`ℂ`. Extending the integral matrix action to the plane gives smooth diffeomorphisms of the
quotient. The action on each marked first homology class is the corresponding matrix column.
The quotient projection has identity derivative, so the orientation sign is the determinant.

## Main declarations

* `UpperHalfPlane.torusLinearLift` gives the real linear action in the ordered periods.
* `UpperHalfPlane.torusLinearDiffeomorphHom` gives the action by pointed diffeomorphisms.
* `UpperHalfPlane.singularHomologyMap_torusLinearDiffeomorphHom_torusPeriodClass` identifies
  the column action.
* `UpperHalfPlane.exists_diffeomorph_singularHomologyMap_eq` realizes every first homology
  automorphism by a pointed smooth diffeomorphism.
* `UpperHalfPlane.orientationSign_torusLinearDiffeomorphHom` identifies the local orientation
  sign with the integer determinant.

## References

The gpt-lean-low-dimensional-topology authors give analogous constructions for changing periods.
[Real-linear comparison][positive-marking] and [smooth descent][smooth-marking].

[positive-marking]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalGenusOnePositiveMarking.lean#L49
[smooth-marking]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/GenusOneSmoothPeriodMarking.lean
-/

public section

noncomputable section

open Matrix Module TauCeti TauCeti.Manifold.Orientation
open scoped Manifold ContDiff

namespace UpperHalfPlane

private abbrev torusRealPeriod (τ : ℍ) : Basis (Fin 2) ℝ ℂ :=
  τ.torusPeriod.ofZLatticeBasis ℝ τ.periodPair.lattice

/-- The real linear action of integral invertible matrices on `ℂ` in the period basis
`(1, τ)`. -/
def torusLinearLift (τ : ℍ) : GL (Fin 2) ℤ →* (ℂ ≃ₗ[ℝ] ℂ) :=
  ((GeneralLinearGroup.toLin' (torusRealPeriod τ)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ ℂ)).toMonoidHom.comp
      (GeneralLinearGroup.map (Int.castRingHom ℝ))

/-- The lift is the linear map of the entrywise real cast of the matrix in the period basis. -/
theorem torusLinearLift_toLinearMap (τ : ℍ) (A : GL (Fin 2) ℤ) :
    (τ.torusLinearLift A : ℂ →ₗ[ℝ] ℂ) =
      Matrix.toLin (τ.torusPeriod.ofZLatticeBasis ℝ _) (τ.torusPeriod.ofZLatticeBasis ℝ _)
        (A.val.map (Int.castRingHom ℝ)) := by
  rfl

/-- The lift restricts to the integral matrix action on the period lattice. -/
private theorem torusLinearLift_apply_lattice (τ : ℍ) (A : GL (Fin 2) ℤ)
    (z : τ.periodPair.lattice) :
    τ.torusLinearLift A (z : ℂ) =
      ((GeneralLinearGroup.toLin' τ.torusPeriod A).toLinearEquiv z : ℂ) := by
  change Matrix.toLin (torusRealPeriod τ) (torusRealPeriod τ) (A.val.map (Int.cast : ℤ → ℝ)) z =
    (Matrix.toLin τ.torusPeriod τ.torusPeriod A.val z : ℂ)
  have hcoords :
      ⇑((torusRealPeriod τ).repr (z : ℂ)) = fun i ↦ (τ.torusPeriod.repr z i : ℝ) :=
    funext (τ.torusPeriod.ofZLatticeBasis_repr_apply ℝ _ z)
  simp only [Matrix.toLin_apply, hcoords, Matrix.map_intCast_mulVec, Basis.ofZLatticeBasis_apply,
    Int.cast_smul_eq_zsmul, Submodule.coe_sum, Submodule.coe_smul]

private theorem map_torusLinearLift_lattice (τ : ℍ) (A : GL (Fin 2) ℤ) :
    τ.periodPair.lattice.map ((τ.torusLinearLift A).restrictScalars ℤ).toLinearMap =
      τ.periodPair.lattice := by
  let e := (GeneralLinearGroup.toLin' τ.torusPeriod A).toLinearEquiv
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun z hz ↦ ?_) ?_
  · change τ.torusLinearLift A z ∈ τ.periodPair.lattice
    rw [torusLinearLift_apply_lattice τ A ⟨z, hz⟩]
    exact (e ⟨z, hz⟩).property
  · intro z hz
    obtain ⟨w, hw⟩ := e.surjective ⟨z, hz⟩
    exact ⟨w, w.property,
      (torusLinearLift_apply_lattice τ A w).trans (congrArg Subtype.val hw)⟩

private def torusLinearDiffeomorph (τ : ℍ) (A : GL (Fin 2) ℤ) :
    τ.ComplexTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ τ.ComplexTorus :=
  τ.periodPair.lattice.orbitRelQuotientDiffeomorph τ.periodPair.lattice
    ((τ.torusLinearLift A).restrictScalars ℤ) (map_torusLinearLift_lattice τ A)
    (τ.torusLinearLift A).toContinuousLinearEquiv.contDiff
    (τ.torusLinearLift A).symm.toContinuousLinearEquiv.contDiff

private theorem torusLinearDiffeomorph_mk (τ : ℍ) (A : GL (Fin 2) ℤ) (z : ℂ) :
    torusLinearDiffeomorph τ A (_root_.Quotient.mk _ z) =
      _root_.Quotient.mk _ (τ.torusLinearLift A z) := by
  let L := τ.periodPair.lattice
  let f := τ.torusLinearLift A
  let e := f.restrictScalars ℤ
  have he := map_torusLinearLift_lattice τ A
  have hcoe := L.coe_orbitRelQuotientDiffeomorph (n := ∞) L e he
    f.toContinuousLinearEquiv.contDiff f.symm.toContinuousLinearEquiv.contDiff
  exact (congrFun hcoe (_root_.Quotient.mk _ z)).trans (L.orbitRelQuotientCongr_mk L e he z)

/-- Integral invertible matrices act on the normalized torus by real smooth diffeomorphisms
fixing zero. -/
def torusLinearDiffeomorphHom (τ : ℍ) :
    GL (Fin 2) ℤ →* Diffeomorph.fixingSubgroup (I := 𝓘(ℝ, ℂ)) (n := ∞)
      ({0} : Set τ.ComplexTorus) where
  toFun A := ⟨torusLinearDiffeomorph τ A, Diffeomorph.mem_fixingSubgroup_of_forall (by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, ← τ.periodPair.lattice.orbitRelQuotient_mk_zero, torusLinearDiffeomorph_mk,
      map_zero])⟩
  map_one' := by
    apply Subtype.ext
    refine Diffeomorph.ext fun x ↦ ?_
    obtain ⟨z, rfl⟩ := _root_.Quotient.mk_surjective x
    simp only [Subgroup.coe_one, Diffeomorph.coe_one, id_eq, torusLinearDiffeomorph_mk, map_one,
      one_apply_eq_self]
  map_mul' A B := by
    apply Subtype.ext
    refine Diffeomorph.ext fun x ↦ ?_
    obtain ⟨z, rfl⟩ := _root_.Quotient.mk_surjective x
    simp only [Subgroup.coe_mul, Diffeomorph.mul_apply, torusLinearDiffeomorph_mk, map_mul,
      mul_apply_eq_comp]

/-- The action sends the class of `z` to the class of its real linear image. -/
@[simp]
theorem torusLinearDiffeomorphHom_mk (τ : ℍ) (A : GL (Fin 2) ℤ) (z : ℂ) :
    (τ.torusLinearDiffeomorphHom A).val (_root_.Quotient.mk _ z) =
      _root_.Quotient.mk _ (τ.torusLinearLift A z) :=
  torusLinearDiffeomorph_mk τ A z

private theorem torusPeriod_displacement (τ : ℍ) (i : Fin 2) :
    τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv (τ.torusPeriodClass i) =
      τ.torusPeriod i :=
  Subtype.ext <|
    (τ.orbitRelQuotientFirstHomologyEquiv_torusPeriodClass i).trans (τ.coe_torusPeriod i).symm

/-- On the `i`-th period class, the torus diffeomorphism acts by the `i`-th column of its matrix,
with the periods in order `(1, τ)`. -/
theorem singularHomologyMap_torusLinearDiffeomorphHom_torusPeriodClass (τ : ℍ)
    (A : GL (Fin 2) ℤ) (i : Fin 2) :
    ContinuousMap.singularHomologyMap ℤ 1
        (τ.torusLinearDiffeomorphHom A).val.toHomeomorph.toContinuousMap (τ.torusPeriodClass i) =
      ∑ j, A j i • τ.torusPeriodClass j := by
  let L := τ.periodPair.lattice.toAddSubgroup
  let e := τ.periodPair.lattice.subtype.comp L.orbitRelQuotientFirstHomologyEquiv.toLinearMap
  have he : Function.Injective e :=
    Subtype.val_injective.comp L.orbitRelQuotientFirstHomologyEquiv.injective
  have hperiod (j : Fin 2) : e (τ.torusPeriodClass j) = (τ.torusPeriod j : ℂ) :=
    congrArg Subtype.val (torusPeriod_displacement τ j)
  let φ := (τ.torusLinearDiffeomorphHom A).val.toHomeomorph.toContinuousMap
  apply he
  calc
    e (ContinuousMap.singularHomologyMap ℤ 1 φ (τ.torusPeriodClass i)) =
        τ.torusLinearLift A (e (τ.torusPeriodClass i)) :=
      L.orbitRelQuotientFirstHomologyEquiv_singularHomologyMap L
        (τ.torusLinearLift A).toLinearMap.toAddMonoidHom
        (τ.torusLinearLift A).toContinuousLinearEquiv.continuous φ
        (torusLinearDiffeomorphHom_mk τ A) _
    _ = (↑(Matrix.toLin τ.torusPeriod τ.torusPeriod A.val (τ.torusPeriod i)) : ℂ) := by
      rw [hperiod]
      exact torusLinearLift_apply_lattice τ A _
    _ = e (∑ j, A j i • τ.torusPeriodClass j) := by
      rw [Matrix.toLin_self, map_sum]
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_zsmul, hperiod]

/-- Every integral first homology automorphism is induced by a real smooth diffeomorphism fixing
zero. -/
theorem exists_diffeomorph_singularHomologyMap_eq (τ : ℍ)
    (e : ((singularChains ℤ).obj (TopCat.of τ.ComplexTorus)).homology 1 ≃ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of τ.ComplexTorus)).homology 1) :
    ∃ f : Diffeomorph.fixingSubgroup (I := 𝓘(ℝ, ℂ)) (n := ∞) ({0} : Set τ.ComplexTorus),
      ContinuousMap.singularHomologyMap ℤ 1 f.val.toHomeomorph.toContinuousMap =
        e.toLinearMap := by
  let eL := τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
  let b := τ.torusPeriod.map eL.symm
  have hb (i : Fin 2) : b i = τ.torusPeriodClass i :=
    eL.symm_apply_eq.mpr (torusPeriod_displacement τ i).symm
  let u := (GeneralLinearGroup.toLin' b).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ _)
  obtain ⟨A, rfl⟩ := u.surjective e
  refine ⟨τ.torusLinearDiffeomorphHom A, b.ext fun i ↦ ?_⟩
  change ContinuousMap.singularHomologyMap ℤ 1
    (τ.torusLinearDiffeomorphHom A).val.toHomeomorph.toContinuousMap (b i) =
      Matrix.toLin b b A.val (b i)
  rw [Matrix.toLin_self, hb i, singularHomologyMap_torusLinearDiffeomorphHom_torusPeriodClass]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hb j]
  -- The module action in the basis formula agrees with integer multiples in homology.
  exact (int_smul_eq_zsmul _ _ _).symm

private theorem det_torusLinearLift (τ : ℍ) (A : GL (Fin 2) ℤ) :
    LinearMap.det (τ.torusLinearLift A : ℂ →ₗ[ℝ] ℂ) = (A.val.det : ℝ) := by
  rw [torusLinearLift_toLinearMap, LinearMap.det_toLin]
  exact ((Int.castRingHom ℝ).map_det A.val).symm

private theorem mfderiv_torusLinearDiffeomorphHom (τ : ℍ) (A : GL (Fin 2) ℤ)
    (x : τ.ComplexTorus) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (τ.torusLinearDiffeomorphHom A).val x =
      ((τ.torusLinearLift A).toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) := by
  obtain ⟨z, rfl⟩ := _root_.Quotient.mk_surjective x
  let q := _root_.Quotient.mk (AddAction.orbitRel τ.periodPair.lattice ℂ)
  let f := (τ.torusLinearDiffeomorphHom A).val
  let e := (τ.torusLinearLift A).toContinuousLinearEquiv
  have hq := τ.periodPair.lattice.hasMFDerivAt_orbitRelQuotient_mk (𝕜 := ℝ) z
  have hqe := τ.periodPair.lattice.hasMFDerivAt_orbitRelQuotient_mk (𝕜 := ℝ) (e z)
  have he := (e.hasFDerivAt (x := z)).hasMFDerivAt
  have hcomm : (f : τ.ComplexTorus → τ.ComplexTorus) ∘ q = q ∘ e :=
    funext (torusLinearDiffeomorphHom_mk τ A)
  -- Both derivatives of the projection are the identity in quotient coordinates.
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ q) z = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (q ∘ e) z := by
    rw [hcomm]
  rw [mfderiv_comp z (f.contMDiff.mdifferentiableAt (by simp)) hq.mdifferentiableAt,
    (hqe.comp z he).mfderiv, hq.mfderiv] at h
  ext v : 1
  exact congrArg (fun D : ℂ →L[ℝ] ℂ ↦ D v) h

/-- For the canonical complex orientation of the torus, the local orientation sign of the
realized matrix at every point is its integer determinant. -/
theorem orientationSign_torusLinearDiffeomorphHom (τ : ℍ) (A : GL (Fin 2) ℤ)
    (x : τ.ComplexTorus) :
    orientationSign (complexManifoldOrientation ℂ τ.ComplexTorus)
        (complexManifoldOrientation ℂ τ.ComplexTorus) (τ.torusLinearDiffeomorphHom A).val x =
      A.val.det := by
  let o := complexManifoldOrientation ℂ τ.ComplexTorus
  let e := (τ.torusLinearLift A).toContinuousLinearEquiv
  have he := (mfderiv_torusLinearDiffeomorphHom τ A x).symm
  have hd : LinearMap.det (e.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = (A.val.det : ℝ) :=
    det_torusLinearLift τ A
  rcases Int.isUnit_iff.mp (show IsUnit A.val.det from (GeneralLinearGroup.det A).isUnit) with h | h
  · rw [h, orientationSign_eq_one_iff]
    refine (isOrientationPreservingAt_iff_of_coe_eq o o _ x e he).2 ?_
    simp only [o, orientationAt_complexManifoldOrientation_eq_complexOrientation]
    change _root_.Orientation.map _ e.toLinearEquiv (complexOrientation ℂ) = complexOrientation ℂ
    rw [Orientation.map_eq_iff_det_pos _ _ o.card_eq, hd, h]
    norm_num
  · rw [h, orientationSign_eq_neg_one_iff]
    refine (isOrientationReversingAt_iff_of_coe_eq o o _ x e he).2 ?_
    simp only [o, orientationAt_complexManifoldOrientation_eq_complexOrientation]
    change _root_.Orientation.map _ e.toLinearEquiv (complexOrientation ℂ) = -complexOrientation ℂ
    rw [Orientation.map_eq_neg_iff_det_neg _ _ o.card_eq, hd, h]
    norm_num

/-- The realized torus diffeomorphism preserves the complex orientation exactly when its matrix
has determinant one. -/
theorem isOrientationPreservingAt_torusLinearDiffeomorphHom_iff (τ : ℍ) (A : GL (Fin 2) ℤ)
    (x : τ.ComplexTorus) :
    IsOrientationPreservingAt (complexManifoldOrientation ℂ τ.ComplexTorus)
        (complexManifoldOrientation ℂ τ.ComplexTorus) (τ.torusLinearDiffeomorphHom A).val x ↔
      A.val.det = 1 := by
  rw [← orientationSign_eq_one_iff, orientationSign_torusLinearDiffeomorphHom]

/-- The realized torus diffeomorphism reverses the complex orientation exactly when its matrix
has determinant minus one. -/
theorem isOrientationReversingAt_torusLinearDiffeomorphHom_iff (τ : ℍ) (A : GL (Fin 2) ℤ)
    (x : τ.ComplexTorus) :
    IsOrientationReversingAt (complexManifoldOrientation ℂ τ.ComplexTorus)
        (complexManifoldOrientation ℂ τ.ComplexTorus) (τ.torusLinearDiffeomorphHom A).val x ↔
      A.val.det = -1 := by
  rw [← orientationSign_eq_neg_one_iff, orientationSign_torusLinearDiffeomorphHom]

end UpperHalfPlane
