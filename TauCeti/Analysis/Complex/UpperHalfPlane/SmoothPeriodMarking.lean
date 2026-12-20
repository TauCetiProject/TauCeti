/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.MarkedTorus
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Geometry.Manifold.Instances.Quotient
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Smooth period markings of complex tori

The real linear map carrying the ordered basis `(1, τ)` to `(1, σ)` descends to a smooth
diffeomorphism of the normalized tori. The determinant upstairs is `Im σ / Im τ`, so the
diffeomorphism preserves the canonical orientations. The markings compose and preserve each of
the two projected period loops pointwise.

## Main declarations

* `UpperHalfPlane.periodChange`: the real linear change of period basis.
* `UpperHalfPlane.periodMarking`: the induced diffeomorphism of normalized tori.
* `UpperHalfPlane.isOrientationPreservingAt_periodMarking`: the marking preserves the
  canonical complex orientations.
* `UpperHalfPlane.periodMarking_periodLoop`: the marking preserves the ordered period loops.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, §0.4.
* The change of basis follows [OriginalGenusOneParameterSupport]. The descent, orientation,
  cocycle and loop arguments follow [GenusOneSmoothPeriodMarking]. Both are from Lean
  Low-Dimensional Topology (Apache 2.0).

[OriginalGenusOneParameterSupport]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalGenusOneParameterSupport.lean#L25-L35
[GenusOneSmoothPeriodMarking]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/GenusOneSmoothPeriodMarking.lean#L54-L163
-/

public section

noncomputable section

open Module TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace UpperHalfPlane

private def realPeriodBasis (τ : ℍ) : Basis (Fin 2) ℝ ℂ := by
  have h : LinearIndependent ℝ ![1, (τ : ℂ)] :=
    linearIndependent_pair_iff_im_conj_mul_ne_zero.mpr (by simpa using τ.im_pos.ne')
  exact Basis.mk h (h.span_eq_top_of_card_eq_finrank (by simp)).ge

private theorem coe_realPeriodBasis (τ : ℍ) : ⇑(realPeriodBasis τ) = ![1, (τ : ℂ)] := by
  funext i
  simp [realPeriodBasis, Basis.mk_apply]

/-- The real linear equivalence taking `1` to `1` and `τ` to `σ`. -/
def periodChange (τ σ : ℍ) : ℂ ≃L[ℝ] ℂ :=
  ((realPeriodBasis τ).equiv (realPeriodBasis σ) (Equiv.refl _)).toContinuousLinearEquiv

/-- The period change carries each ordered lattice basis vector to the matching vector. -/
theorem periodChange_torusPeriod (τ σ : ℍ) (i : Fin 2) :
    τ.periodChange σ (τ.torusPeriod i : ℂ) = (σ.torusPeriod i : ℂ) := by
  rw [coe_torusPeriod, coe_torusPeriod, ← coe_realPeriodBasis, ← coe_realPeriodBasis]
  change (τ.realPeriodBasis.equiv σ.realPeriodBasis (Equiv.refl _)) (τ.realPeriodBasis i) =
    σ.realPeriodBasis i
  simp

/-- The real determinant of the period change is the ratio of the two imaginary parts. -/
theorem det_periodChange (τ σ : ℍ) :
    LinearMap.det (τ.periodChange σ).toLinearEquiv.toLinearMap = σ.im / τ.im := by
  have harea (z : ℍ) : Complex.basisOneI.det ![1, (z : ℂ)] = z.im := by
    simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, Complex.coe_basisOneI_repr]
  have hmap : (τ.periodChange σ) ∘ ![1, (τ : ℂ)] = ![1, (σ : ℂ)] := by
    funext i
    simpa only [Function.comp_apply, coe_torusPeriod] using periodChange_torusPeriod τ σ i
  apply (eq_div_iff τ.im_pos.ne').2
  rw [← harea τ, ← Complex.basisOneI.det_comp]
  change Complex.basisOneI.det ((τ.periodChange σ) ∘ ![1, (τ : ℂ)]) = σ.im
  rw [hmap, harea]

private theorem periodChange_self_apply (τ : ℍ) (z : ℂ) : τ.periodChange τ z = z := by
  simp [periodChange]

private theorem periodChange_comp_apply (τ σ ρ : ℍ) (z : ℂ) :
    σ.periodChange ρ (τ.periodChange σ z) = τ.periodChange ρ z := by
  change ((τ.realPeriodBasis.equiv σ.realPeriodBasis (Equiv.refl _)).trans
      (σ.realPeriodBasis.equiv ρ.realPeriodBasis (Equiv.refl _))) z =
    (τ.realPeriodBasis.equiv ρ.realPeriodBasis (Equiv.refl _)) z
  rw [Basis.equiv_trans, Equiv.trans_refl]

private def latticePeriodChange (τ σ : ℍ) :
    τ.periodPair.lattice ≃ₗ[ℤ] σ.periodPair.lattice :=
  (τ.torusPeriod).equiv (σ.torusPeriod) (Equiv.refl _)

private theorem periodChange_lattice (τ σ : ℍ) (l : τ.periodPair.lattice) :
    τ.periodChange σ (l : ℂ) = (latticePeriodChange τ σ l : ℂ) := by
  let f := ((τ.periodChange σ).toLinearEquiv.toLinearMap.restrictScalars ℤ).comp
    τ.periodPair.lattice.subtype
  let g := σ.periodPair.lattice.subtype.comp (latticePeriodChange τ σ).toLinearMap
  have h : f = g := τ.torusPeriod.ext fun i ↦ by
    change τ.periodChange σ (τ.torusPeriod i : ℂ) =
      (latticePeriodChange τ σ (τ.torusPeriod i) : ℂ)
    rw [periodChange_torusPeriod]
    simp [latticePeriodChange]
  exact LinearMap.congr_fun h l

private abbrev torusMk (τ : ℍ) : ℂ → τ.ComplexTorus :=
  Quotient.mk (AddAction.orbitRel τ.periodPair.lattice ℂ)

/-- The real smooth marking of the normalized torus induced by `periodChange`. -/
def periodMarking (τ σ : ℍ) : τ.ComplexTorus ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ σ.ComplexTorus := by
  let L := τ.periodChange σ
  have he (l : τ.periodPair.lattice) (z : ℂ) :
      L (l +ᵥ z) = (latticePeriodChange τ σ) l +ᵥ L z := by
    change L ((l : ℂ) + z) = (latticePeriodChange τ σ l : ℂ) + L z
    rw [map_add, periodChange_lattice]
  let e := TauCeti.AddAction.orbitRelQuotientCongr (latticePeriodChange τ σ).toAddEquiv
    L.toLinearEquiv.toEquiv he
  have hτ := (isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℂ)) (n := ∞)
    (G := τ.periodPair.lattice) (M := ℂ)).restrictScalars ℝ
  have hσ := (isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℂ)) (n := ∞)
    (G := σ.periodPair.lattice) (M := ℂ)).restrictScalars ℝ
  exact
    { toEquiv := e
      contMDiff_toFun := (hτ.contMDiff_comp_iff Quotient.mk_surjective le_rfl).1
        ((hσ.contMDiff.comp L.toDiffeomorph.contMDiff).congr fun z ↦
          TauCeti.AddAction.orbitRelQuotientCongr_mk _ _ he z)
      contMDiff_invFun := (hσ.contMDiff_comp_iff Quotient.mk_surjective le_rfl).1
        ((hτ.contMDiff.comp L.symm.toDiffeomorph.contMDiff).congr fun z ↦
          TauCeti.AddAction.orbitRelQuotientCongr_symm_mk _ _ he z) }

/-- The marking commutes with the quotient projections and the corresponding period change. -/
@[simp]
theorem periodMarking_mk (τ σ : ℍ) (z : ℂ) :
    τ.periodMarking σ (Quotient.mk (AddAction.orbitRel τ.periodPair.lattice ℂ) z) =
      Quotient.mk (AddAction.orbitRel σ.periodPair.lattice ℂ) (τ.periodChange σ z) := by
  unfold periodMarking
  exact TauCeti.AddAction.orbitRelQuotientCongr_mk _ _ _ z

/-- Changing periods from a torus to itself gives the identity. -/
@[simp]
theorem periodMarking_refl (τ : ℍ) : τ.periodMarking τ = Diffeomorph.refl _ _ _ := by
  ext x
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  rw [periodMarking_mk, periodChange_self_apply, Diffeomorph.coe_refl, id_eq]

/-- Consecutive changes of periods compose to the direct change of periods. -/
theorem periodMarking_trans (τ σ ρ : ℍ) :
    (τ.periodMarking σ).trans (σ.periodMarking ρ) = τ.periodMarking ρ := by
  ext x
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  rw [Diffeomorph.coe_trans, Function.comp_apply, periodMarking_mk, periodMarking_mk,
    periodMarking_mk, periodChange_comp_apply]

/-- The real marking preserves the orientations of the complex quotient tori. -/
theorem isOrientationPreservingAt_periodMarking (τ σ : ℍ) (x : τ.ComplexTorus) :
    (complexManifoldOrientation ℂ τ.ComplexTorus).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ σ.ComplexTorus) (τ.periodMarking σ) x := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  let L := τ.periodChange σ
  have hdet : 0 < LinearMap.det L.toLinearEquiv.toLinearMap := by
    rw [det_periodChange]
    exact div_pos σ.im_pos τ.im_pos
  have hL := Manifold.Orientation.isOrientationPreservingAt_of_det_pos
    (complexManifoldOrientation ℂ ℂ) L hdet z
  have hτσ : (τ.periodMarking σ) ∘ torusMk τ = torusMk σ ∘ L :=
    funext (periodMarking_mk τ σ)
  have hπσ : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ (torusMk σ) :=
    isLocalDiffeomorph_addQuotientMk
  have hσ := (hπσ (L z)).isOrientationPreservingAt_complexManifoldOrientation ∞
  have hcomp := hσ.comp hL
  rw [← hτσ] at hcomp
  have hπτ : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ (torusMk τ) :=
    isLocalDiffeomorph_addQuotientMk
  have hτ := (hπτ z).isOrientationPreservingAt_complexManifoldOrientation ∞
  -- Both the source projection and the composite preserve orientation. The chain rule
  -- identifies the derivative of the composite with the two successive derivatives.
  obtain ⟨A, hA, hoA⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).1 hτ
  obtain ⟨B, hB, hoB⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).1 hcomp
  let m := τ.periodMarking σ
  let D := m.mfderivToContinuousLinearEquiv (by simp) (torusMk τ z)
  have hD : (D : _ →L[ℝ] _) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) m (torusMk τ z) :=
    m.mfderivToContinuousLinearEquiv_coe (by simp)
  have hderiv : A.trans D = B := by
    apply ContinuousLinearEquiv.coe_injective
    rw [← ContinuousLinearEquiv.comp_coe, hD, hA, hB, mfderiv_comp z
      (m.contMDiff.mdifferentiable (by simp) _)
      ((hπτ.restrictScalars ℝ z).mdifferentiableAt (by simp))]
  refine (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq _ _ _ _ D hD).2 ?_
  rwa [← hoA, ← _root_.Orientation.map_trans,
    ← ContinuousLinearEquiv.trans_toLinearEquiv, hderiv]

/-- The marking preserves each of the two standard period loops based at zero, pointwise. -/
theorem periodMarking_periodLoop (τ σ : ℍ) (i : Fin 2) (t : unitInterval) :
    τ.periodMarking σ
        (τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientPeriodLoop 0 (τ.torusPeriod i) t) =
      σ.periodPair.lattice.toAddSubgroup.orbitRelQuotientPeriodLoop 0 (σ.torusPeriod i) t := by
  simp only [AddSubgroup.orbitRelQuotientPeriodLoop_apply, zero_add, Path.segment_apply,
    AffineMap.lineMap_apply_module, smul_zero]
  change τ.periodMarking σ (torusMk τ ((t : ℝ) • (τ.torusPeriod i : ℂ))) =
    torusMk σ ((t : ℝ) • (σ.torusPeriod i : ℂ))
  rw [periodMarking_mk, map_smul, periodChange_torusPeriod]

end UpperHalfPlane
