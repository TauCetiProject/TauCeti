/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.WeightOne.ComplexTorus
import TauCeti.Analysis.Complex.AppellHumbert.ComplexLattice
import TauCeti.Analysis.Complex.AppellHumbert.Pullback
import TauCeti.Geometry.Hodge.SelfDuality
import TauCeti.Geometry.Hodge.WeightOne.RiemannForm.Homological

/-!
# One-dimensional complex tori are polarizable

A complex torus `E / Λ` of dimension at most one has a Riemann form. In dimension zero it is zero.
In dimension one it is the Riemann form `E(v, w) = Im(v * conj w) / A` of the lattice in `E ≃ ℂ`, of
covolume `A` (`ZLattice.sigmaSignData`): it is integral on the lattice, and
`E(i v, v) = |v|² / A > 0` for `v ≠ 0`. Hence the weight-one Hodge structure on the first cohomology
of `E / Λ` is polarizable. In higher dimension a general complex torus has no Riemann form.

## Main results

* `TauCeti.ComplexTorus.exists_isRiemannForm_of_finrank_le_one`: a complex torus of dimension at
  most one has a Riemann form.
* `TauCeti.ComplexTorus.isPolarizable_cohomological_of_finrank_le_one`: its first cohomology is
  polarizable.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §§1.1, 4.1, for complex tori, their
  lattices and Riemann forms.
-/

public section

open Module

namespace TauCeti.ComplexTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- **A complex torus of dimension at most one has a Riemann form.** -/
theorem exists_isRiemannForm_of_finrank_le_one (hE : finrank ℂ E ≤ 1) :
    ∃ B : LinearMap.BilinForm ℤ Λ, (almostComplexStructure Λ).IsRiemannForm B := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hE with hE | hE
  · have := finrank_zero_iff.1 hE
    exact ⟨0, (isRiemannForm_iff Λ 0).2 ⟨LinearMap.BilinForm.isAlt_zero,
      fun v w ↦ by rw [Subsingleton.elim (Complex.I • v) v, Subsingleton.elim (Complex.I • w) w],
      fun v hv ↦ (hv (Subsingleton.elim v 0)).elim⟩⟩
  -- The Appell–Humbert datum of the corresponding lattice in `ℂ`, pulled back to `E`, is positive.
  obtain ⟨D, hD⟩ : ∃ D : AppellHumbertData Λ, D.IsPositive := by
    let L : E ≃L[ℂ] ℂ :=
      (LinearEquiv.ofFinrankEq E ℂ (by rw [hE, finrank_self])).toContinuousLinearEquiv
    let e : ℂ ≃L[ℝ] E := (L.symm.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
    let Λ' : Submodule ℤ ℂ := _root_.ZLattice.comap ℝ Λ e.toLinearMap
    have hL : Set.MapsTo (L : E →L[ℂ] ℂ) Λ Λ' := fun x hx ↦ by
      simpa [Λ', e, _root_.ZLattice.comap] using hx
    refine ⟨(_root_.ZLattice.sigmaSignData Λ').pullback L hL,
      (AppellHumbertData.isPositive_iff _).2 fun v hv ↦ ?_⟩
    rw [AppellHumbertData.riemannForm_pullback_apply, map_smul]
    exact (_root_.ZLattice.isPositive_sigmaSignData Λ').pos ((map_ne_zero_iff L L.injective).2 hv)
  -- Its Riemann form is integral on `Λ`, hence the real extension of an integral form.
  let B : LinearMap.BilinForm ℤ Λ :=
    (D.riemannForm.dualSubmoduleToDual Λ).comp (Submodule.inclusion D.le_dualSubmodule)
  have hB (x y : Λ) : (B x y : ℝ) = D.riemannForm x y := by
    simpa [B] using
      D.riemannForm.dualSubmodulePairing_spec (Submodule.inclusion D.le_dualSubmodule x) y
  have hreal : realForm Λ B = D.riemannForm :=
    LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := Λ)) fun x hx ↦
      LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := Λ)) fun y hy ↦
        (realForm_coe Λ B ⟨x, hx⟩ ⟨y, hy⟩).trans (hB ⟨x, hx⟩ ⟨y, hy⟩)
  refine ⟨B, (isRiemannForm_iff Λ B).2 ⟨fun x ↦ ?_, fun v w ↦ ?_, fun v hv ↦ ?_⟩⟩
  · exact_mod_cast (hB x x).trans (D.riemannForm_self x)
  · have h := D.form.riemannForm_I_smul_comm D.re_form_comm v (Complex.I • w)
    rw [← D.riemannForm_eq_form_riemannForm] at h
    rw [hreal, h, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, LinearMap.neg_apply,
      ← D.riemannForm_swap]
  · rw [hreal]
    exact hD.pos hv

/-- **The first cohomology of a complex torus of dimension at most one is polarizable.** -/
theorem isPolarizable_cohomological_of_finrank_le_one (hE : finrank ℂ E ≤ 1) {Λℂ : Type*}
    [AddCommGroup Λℂ] [Module ℂ Λℂ] {ιℂ : Λ →ₗ[ℤ] Λℂ} (hℂ : IsBaseChange ℂ ιℂ) :
    haveI := ZLattice.module_free ℝ Λ
    haveI := ZLattice.module_finite ℝ Λ
    Hodge.IsPolarizable (Hodge.isBaseChange_dualLatticeMap hℂ)
      (AlmostComplexStructure.RiemannForm.cohomological (almostComplexStructure Λ) hℂ) := by
  have := ZLattice.module_free ℝ Λ
  have := ZLattice.module_finite ℝ Λ
  obtain ⟨B, hB⟩ := exists_isRiemannForm_of_finrank_le_one Λ hE
  rw [AlmostComplexStructure.RiemannForm.cohomological_def]
  -- The weight of the dual, `-(-1)`, is `1` by evaluation.
  exact Hodge.Polarization.isPolarizable ⟨_, hB.isPolarization_homological hℂ⟩ |>.dual

end TauCeti.ComplexTorus
