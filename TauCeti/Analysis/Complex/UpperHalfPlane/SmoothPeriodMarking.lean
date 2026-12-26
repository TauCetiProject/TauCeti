/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.MarkedTorus
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.Algebra.Quotient

/-!
# Smooth period markings of complex tori

The real linear map carrying the ordered basis `(1, τ)` to `(1, σ)` descends to a smooth
diffeomorphism of the normalized tori. The determinant upstairs is `Im σ / Im τ`, so the
diffeomorphism preserves the canonical orientations. The markings compose and preserve each of
the two projected period loops pointwise, hence also their classes in first singular homology.

## Main declarations

* `UpperHalfPlane.periodMarking`: the induced diffeomorphism of normalized tori.
* `UpperHalfPlane.isOrientationPreservingAt_periodMarking`: the marking preserves the
  canonical complex orientations.
* `UpperHalfPlane.periodMarking_periodLoop`: the marking preserves the ordered period loops.
* `UpperHalfPlane.singularHomologyMap_periodMarking_torusPeriodClass` gives the induced map on
  the ordered period classes.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, §1.2.
* The marking and its projection, composition, orientation and loop compatibility follow
  [GenusOneSmoothPeriodMarking] from Lean Low-Dimensional Topology (Apache 2.0).

[GenusOneSmoothPeriodMarking]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/GenusOneSmoothPeriodMarking.lean#L54-L163
-/

public section

noncomputable section

open TauCeti TauCeti.HurewiczOne
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace UpperHalfPlane

private abbrev torusMk (τ : ℍ) : ℂ → τ.ComplexTorus :=
  Quotient.mk (AddAction.orbitRel τ.periodPair.lattice ℂ)

/-- The real smooth marking of the normalized torus induced by `PeriodPair.periodChange`. -/
def periodMarking (τ σ : ℍ) : τ.ComplexTorus ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ σ.ComplexTorus :=
  τ.periodPair.lattice.orbitRelQuotientDiffeomorph σ.periodPair.lattice
    ((τ.periodPair.periodChange σ.periodPair).toLinearEquiv.restrictScalars ℤ)
    (τ.periodPair.map_lattice_periodChange σ.periodPair)
    (by
      change ContDiff ℝ ∞
        (fun z ↦ ((τ.periodPair.periodChange σ.periodPair).toLinearEquiv.restrictScalars ℤ) z)
      simpa only [LinearEquiv.restrictScalars_apply, ContinuousLinearEquiv.coe_toLinearEquiv] using
        (τ.periodPair.periodChange σ.periodPair).contDiff)
    (by
      change ContDiff ℝ ∞
        (fun z ↦ ((τ.periodPair.periodChange σ.periodPair).toLinearEquiv.restrictScalars ℤ).symm z)
      simpa only [LinearEquiv.restrictScalars_symm_apply,
        ContinuousLinearEquiv.coe_symm_toLinearEquiv]
        using (τ.periodPair.periodChange σ.periodPair).symm.contDiff)

/-- The marking commutes with the quotient projections and the corresponding period change. -/
@[simp]
theorem periodMarking_mk (τ σ : ℍ) (z : ℂ) :
    τ.periodMarking σ (Quotient.mk (AddAction.orbitRel τ.periodPair.lattice ℂ) z) =
      Quotient.mk (AddAction.orbitRel σ.periodPair.lattice ℂ)
        (τ.periodPair.periodChange σ.periodPair z) := by
  rw [periodMarking, Submodule.coe_orbitRelQuotientDiffeomorph]
  simpa only [LinearEquiv.restrictScalars_apply, ContinuousLinearEquiv.coe_toLinearEquiv] using
    τ.periodPair.lattice.orbitRelQuotientCongr_mk σ.periodPair.lattice
      ((τ.periodPair.periodChange σ.periodPair).toLinearEquiv.restrictScalars ℤ)
      (τ.periodPair.map_lattice_periodChange σ.periodPair) z

/-- Changing periods from a torus to itself gives the identity. -/
@[simp]
theorem periodMarking_self (τ : ℍ) : τ.periodMarking τ = Diffeomorph.refl _ _ _ := by
  ext x
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  rw [periodMarking_mk, PeriodPair.periodChange_self, ContinuousLinearEquiv.refl_apply,
    Diffeomorph.coe_refl, id_eq]

/-- Consecutive changes of periods compose to the direct change of periods. -/
@[simp]
theorem periodMarking_trans (τ σ ρ : ℍ) :
    (τ.periodMarking σ).trans (σ.periodMarking ρ) = τ.periodMarking ρ := by
  ext x
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  rw [Diffeomorph.coe_trans, Function.comp_apply, periodMarking_mk, periodMarking_mk,
    periodMarking_mk, τ.periodPair.periodChange_comp_apply σ.periodPair ρ.periodPair z]

/-- Applying successive period markings gives the direct period marking at each point. -/
@[simp]
theorem periodMarking_comp_apply (τ σ ρ : ℍ) (x : τ.ComplexTorus) :
    σ.periodMarking ρ (τ.periodMarking σ x) = τ.periodMarking ρ x := by
  rw [← Function.comp_apply (f := σ.periodMarking ρ) (g := τ.periodMarking σ),
    ← Diffeomorph.coe_trans, periodMarking_trans]

/-- The inverse marking interchanges the source and target tori. -/
@[simp]
theorem periodMarking_symm (τ σ : ℍ) : (τ.periodMarking σ).symm = σ.periodMarking τ := by
  ext x
  apply (τ.periodMarking σ).injective
  simp

/-- The real marking preserves the orientations of the complex quotient tori. -/
theorem isOrientationPreservingAt_periodMarking (τ σ : ℍ) (x : τ.ComplexTorus) :
    (complexManifoldOrientation ℂ τ.ComplexTorus).IsOrientationPreservingAt
      (complexManifoldOrientation ℂ σ.ComplexTorus) (τ.periodMarking σ) x := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  let L := τ.periodPair.periodChange σ.periodPair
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
  exact hcomp.of_comp_right hτ
    ((τ.periodMarking σ).contMDiff.mdifferentiable (by simp) _)

/-- The marking preserves each of the two standard period loops based at zero, pointwise. -/
theorem periodMarking_periodLoop (τ σ : ℍ) (i : Fin 2) (t : unitInterval) :
    τ.periodMarking σ
        (τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientPeriodLoop 0 (τ.torusPeriod i) t) =
      σ.periodPair.lattice.toAddSubgroup.orbitRelQuotientPeriodLoop 0 (σ.torusPeriod i) t := by
  rw [AddSubgroup.orbitRelQuotientPeriodLoop_zero_apply,
    AddSubgroup.orbitRelQuotientPeriodLoop_zero_apply]
  -- The submodule and its underlying additive subgroup act by the same translations.
  change τ.periodMarking σ (torusMk τ ((t : ℝ) • (τ.torusPeriod i : ℂ))) =
    torusMk σ ((t : ℝ) • (σ.torusPeriod i : ℂ))
  simp only [torusMk, periodMarking_mk, map_smul, periodChange_torusPeriod]

/-- The marking sends each ordered period class to the corresponding class in the target
torus. -/
theorem singularHomologyMap_periodMarking_torusPeriodClass (τ σ : ℍ) (i : Fin 2) :
    ContinuousMap.singularHomologyMap ℤ 1 (τ.periodMarking σ).toHomeomorph.toContinuousMap
      (τ.torusPeriodClass i) = σ.torusPeriodClass i := by
  rw [torusPeriodClass_eq_loopClass τ i 0, torusPeriodClass_eq_loopClass σ i 0,
    ContinuousMap.singularHomologyMap_loopClass]
  refine congrArg (H₁AddEquivHomology ℤ _) (loopClass_eq_of_apply_eq _ _ fun t ↦ ?_)
  rw [Path.map_coe, Function.comp_apply, Homeomorph.coe_toContinuousMap,
    Diffeomorph.coe_toHomeomorph]
  exact periodMarking_periodLoop τ σ i t

end UpperHalfPlane
