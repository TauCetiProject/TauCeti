/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import Mathlib.Tactic.TypeStar
import TauCeti.Geometry.Manifold.Algebra.Quotient
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# The integral linear action on a real torus

A basis of a full discrete lattice `L` in a finite-dimensional real normed space `E` is also
a real basis of `E`. Extending integral invertible matrices to the real basis gives a linear
action on `E` preserving `L`. It descends to an action on `E / L` by smooth diffeomorphisms
fixing zero.

## Main declarations

* `Module.Basis.torusLinearLift` is the real-linear action in the extended basis.
* `Module.Basis.torusLinearLift_apply_basis` and `Module.Basis.det_torusLinearLift`
  compute its columns and determinant.
* `Module.Basis.torusLinearDiffeomorphHom` is the action on the quotient.
* `Module.Basis.mfderiv_torusLinearDiffeomorphHom` computes its derivative at every point.

## References

The gpt-lean-low-dimensional-topology authors give analogous constructions for changing periods.
[Real-linear comparison][positive-marking] and [smooth descent][smooth-marking].

[positive-marking]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalGenusOnePositiveMarking.lean#L49
[smooth-marking]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/GenusOneSmoothPeriodMarking.lean
-/

public section

noncomputable section

open Matrix TauCeti
open scoped Manifold ContDiff

namespace Module.Basis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L)

/-- The action of integral invertible matrices on the real span of a lattice basis. -/
def torusLinearLift : GL ι ℤ →* (E ≃ₗ[ℝ] E) :=
  (b.ofZLatticeBasis ℝ L).toGL.symm.toMonoidHom.comp (GeneralLinearGroup.map (Int.castRingHom ℝ))

/-- The real linear map of the lift is given by the entrywise cast of the integral matrix
in the extended basis. -/
theorem torusLinearLift_toLinearMap (A : GL ι ℤ) :
    (b.torusLinearLift A : E →ₗ[ℝ] E) =
      Matrix.toLin (b.ofZLatticeBasis ℝ L) (b.ofZLatticeBasis ℝ L)
        (A.val.map (Int.castRingHom ℝ)) := by
  let c := b.ofZLatticeBasis ℝ L
  apply (LinearMap.toMatrix c c).injective
  rw [LinearMap.toMatrix_toLin, ← c.coe_toGL, torusLinearLift, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  ext i j : 1
  rw [GeneralLinearGroup.map_apply, Matrix.map_apply]

/-- The image of a basis vector under the real lift is given by the corresponding matrix
column. -/
@[simp↓]
theorem torusLinearLift_apply_basis (A : GL ι ℤ) (i : ι) :
    b.torusLinearLift A (b i : E) = ∑ j, (A j i : ℝ) • (b j : E) := by
  rw [← b.ofZLatticeBasis_apply ℝ L i, ← LinearEquiv.coe_toLinearMap,
    torusLinearLift_toLinearMap, Matrix.toLin_self]
  simp only [Matrix.map_apply, Int.coe_castRingHom, Basis.ofZLatticeBasis_apply]

/-- On lattice elements the real lift agrees with the integral matrix action. -/
theorem torusLinearLift_apply_lattice (A : GL ι ℤ) (z : L) :
    b.torusLinearLift A (z : E) = ((GeneralLinearGroup.toLin' b A).toLinearEquiv z : E) := by
  have hcoords :
      ⇑((b.ofZLatticeBasis ℝ L).repr (z : E)) = fun i ↦ (b.repr z i : ℝ) :=
    funext (b.ofZLatticeBasis_repr_apply ℝ L z)
  rw [← LinearEquiv.coe_toLinearMap, torusLinearLift_toLinearMap, Matrix.toLin_apply,
    GeneralLinearGroup.toLin'_apply, hcoords, Int.coe_castRingHom, Matrix.map_intCast_mulVec]
  simp only [Fintype.linearCombination_apply, Basis.ofZLatticeBasis_apply, Int.cast_smul_eq_zsmul,
    Submodule.coe_sum, Submodule.coe_smul]

/-- The determinant of the real lift is the cast of the determinant of the integral matrix. -/
@[simp]
theorem det_torusLinearLift (A : GL ι ℤ) :
    LinearMap.det (b.torusLinearLift A : E →ₗ[ℝ] E) = (A.val.det : ℝ) := by
  rw [torusLinearLift_toLinearMap, LinearMap.det_toLin]
  exact ((Int.castRingHom ℝ).map_det A.val).symm

/-- The real lift maps the lattice onto itself. -/
private theorem map_torusLinearLift_lattice (A : GL ι ℤ) :
    L.map ((b.torusLinearLift A).restrictScalars ℤ).toLinearMap = L := by
  let f := ((b.torusLinearLift A).restrictScalars ℤ).toLinearMap
  let e := (GeneralLinearGroup.toLin' b A).toLinearEquiv
  have h : f.comp L.subtype = L.subtype.comp e.toLinearMap := by
    ext z : 1
    simp only [f, LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.restrictScalars_apply]
    exact b.torusLinearLift_apply_lattice A z
  calc
    L.map f = LinearMap.range (f.comp L.subtype) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    _ = L := by rw [h, LinearEquiv.range_comp, Submodule.range_subtype]

private def torusLinearDiffeomorph (A : GL ι ℤ) :
    AddAction.orbitRel.Quotient L E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ AddAction.orbitRel.Quotient L E :=
  L.orbitRelQuotientDiffeomorph L
    ((b.torusLinearLift A).restrictScalars ℤ) (b.map_torusLinearLift_lattice A)
    -- Restricting scalars to `ℤ` leaves the two underlying functions unchanged.
    (b.torusLinearLift A).toContinuousLinearEquiv.contDiff
    (b.torusLinearLift A).symm.toContinuousLinearEquiv.contDiff

private theorem torusLinearDiffeomorph_mk (A : GL ι ℤ) (z : E) :
    torusLinearDiffeomorph b A (_root_.Quotient.mk _ z) =
      _root_.Quotient.mk _ (b.torusLinearLift A z) := by
  let f := b.torusLinearLift A
  let e := f.restrictScalars ℤ
  have he := b.map_torusLinearLift_lattice A
  have hcoe := L.coe_orbitRelQuotientDiffeomorph (n := ∞) L e he
    f.toContinuousLinearEquiv.contDiff f.symm.toContinuousLinearEquiv.contDiff
  exact (congrFun hcoe (_root_.Quotient.mk _ z)).trans (L.orbitRelQuotientCongr_mk L e he z)

/-- Integral invertible matrices act on the quotient by real smooth diffeomorphisms fixing
zero. -/
def torusLinearDiffeomorphHom :
    GL ι ℤ →* Diffeomorph.fixingSubgroup (I := 𝓘(ℝ, E)) (n := ∞)
      ({0} : Set (AddAction.orbitRel.Quotient L E)) where
  toFun A := ⟨torusLinearDiffeomorph b A, Diffeomorph.mem_fixingSubgroup_of_forall (by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, ← L.orbitRelQuotient_mk_zero, torusLinearDiffeomorph_mk, map_zero])⟩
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
theorem torusLinearDiffeomorphHom_mk (A : GL ι ℤ) (z : E) :
    (b.torusLinearDiffeomorphHom A).val (_root_.Quotient.mk _ z) =
      _root_.Quotient.mk _ (b.torusLinearLift A z) :=
  torusLinearDiffeomorph_mk b A z

/-- In the quotient tangent coordinates the derivative at each point is the real linear lift. -/
@[simp]
theorem mfderiv_torusLinearDiffeomorphHom (A : GL ι ℤ) (x : AddAction.orbitRel.Quotient L E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (b.torusLinearDiffeomorphHom A).val x =
      ((b.torusLinearLift A).toContinuousLinearEquiv : E →L[ℝ] E) := by
  obtain ⟨z, rfl⟩ := _root_.Quotient.mk_surjective x
  let q := _root_.Quotient.mk (AddAction.orbitRel L E)
  let f := (b.torusLinearDiffeomorphHom A).val
  let e := (b.torusLinearLift A).toContinuousLinearEquiv
  have hq := L.hasMFDerivAt_orbitRelQuotient_mk (𝕜 := ℝ) z
  have hqe := L.hasMFDerivAt_orbitRelQuotient_mk (𝕜 := ℝ) (e z)
  have he := (e.hasFDerivAt (x := z)).hasMFDerivAt
  have hcomm : (f : AddAction.orbitRel.Quotient L E → AddAction.orbitRel.Quotient L E) ∘ q =
      q ∘ e :=
    funext (b.torusLinearDiffeomorphHom_mk A)
  -- Both derivatives of the projection are the identity in quotient coordinates.
  have h := (hqe.comp z he).mfderiv
  rw [← hcomm,
    mfderiv_comp z (f.contMDiff.mdifferentiableAt (by simp)) hq.mdifferentiableAt,
    hq.mfderiv] at h
  -- The tangent spaces in these derivatives are the model space `E`.
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (q z)
  change D.comp (ContinuousLinearMap.id ℝ E) =
    (ContinuousLinearMap.id ℝ E).comp (e : E →L[ℝ] E) at h
  rwa [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at h

end Module.Basis
