/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.DifferenceQuotient
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant
import TauCeti.MeasureTheory.Group.FundamentalDomain.Translation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak derivatives of periodic functions

Let `Λ` be a countable group of translations of a finite-dimensional real normed space, with a
fundamental domain `F`. If a `Λ`-periodic function and its weak derivative in a direction `v` are
integrable over `F`, then the integral of the derivative over `F` is zero: there is no boundary
term, although `F` may be unbounded and have an arbitrary boundary. Applied to a product this is the
integration by parts formula

`∫_F (∂_v u) w = -∫_F u (∂_v w)`

for periodic functions that are square integrable over `F` together with their weak derivatives.

## Main results

* `TauCeti.HasWeakLineDerivOn.deriv_comp_add_right_ae_eq`: the weak derivative of a periodic
  function is periodic.
* `MeasureTheory.IsAddFundamentalDomain.setIntegral_weakLineDeriv_eq_zero`: the integral over a
  fundamental domain of the weak derivative of a periodic function is zero.
* `MeasureTheory.IsAddFundamentalDomain.setIntegral_mul_eq_neg_of_hasWeakLineDerivOn`: integration
  by parts for periodic functions, for a discrete group of periods.

## Proof

By the fundamental theorem of calculus along lines, `f (x + v) - f x = ∫ r in 0..1, d (x + r • v)`
for almost every `x`. Translation by `r • v` moves `F` to another fundamental domain, so it does not
change integrals over `F` of periodic functions. Integrating the identity over `F` therefore gives
`0` on the left and, by Fubini's theorem, `∫_F d` on the right.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : AddSubgroup E} {F : Set E} {v : E}

/-- The weak derivative of a function with period `a` has period `a`. -/
theorem TauCeti.HasWeakLineDerivOn.deriv_comp_add_right_ae_eq {f d : E → V}
    (h : TauCeti.HasWeakLineDerivOn μ ⊤ f d v) {a : E} (hf : (fun x ↦ f (x + a)) =ᵐ[μ] f) :
    (fun x ↦ d (x + a)) =ᵐ[μ] d := by
  simpa using ((h.comp_add_right (mapsTo_univ _ _)).congr_ae (ae_restrict_of_ae hf)).ae_eq h

namespace MeasureTheory.IsAddFundamentalDomain

/-- **The weak derivative of a periodic function has integral zero over a fundamental domain**, if
the function and its derivative are integrable over it. -/
theorem setIntegral_weakLineDeriv_eq_zero [Countable Λ] (hF : IsAddFundamentalDomain Λ F μ)
    {f d : E → V} (hfd : TauCeti.HasWeakLineDerivOn μ ⊤ f d v)
    (hf : ∀ a ∈ Λ, (fun x ↦ f (x + a)) =ᵐ[μ] f) (hfF : IntegrableOn f F μ)
    (hdF : IntegrableOn d F μ) : ∫ x in F, d x ∂μ = 0 := by
  have := hfd.completeSpace
  have hdm : AEStronglyMeasurable d μ := by
    simpa using hfd.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hd := Λ.forall_vadd_ae_eq_iff.2 fun a ha ↦ hfd.deriv_comp_add_right_ae_eq (hf a ha)
  have hf := Λ.forall_vadd_ae_eq_iff.2 hf
  -- Almost every segment integral of `d` is an increment of `f`.
  have hinc : ∫ x in F, (∫ r in (0 : ℝ)..1, d (x + r • v)) ∂μ = 0 := by
    calc ∫ x in F, (∫ r in (0 : ℝ)..1, d (x + r • v)) ∂μ = ∫ x in F, (f (x + v) - f x) ∂μ :=
          integral_congr_ae <| ae_restrict_of_ae <|
            hfd.ae_comp_add_sub_eq_intervalIntegral.mono fun _ h ↦ h.symm
      _ = 0 := by
          rw [integral_sub ((hF.integrableOn_comp_add_right_iff hf v).2 hfF) hfF,
            hF.setIntegral_comp_add_right hf, sub_self]
  -- The map `(r, x) ↦ x + r • v` pulls null sets back to null sets.
  have hqmp : QuasiMeasurePreserving (fun p : ℝ × E ↦ p.2 + p.1 • v)
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod μ) μ :=
    Measure.quasiMeasurePreserving_snd.comp
      ((MeasurePreserving.id (volume.restrict (uIoc (0 : ℝ) 1))).skew_product
        (g := fun r x ↦ x + r • v) (by fun_prop)
        (.of_forall fun r ↦ map_add_right_eq_self μ (r • v))).quasiMeasurePreserving
  have hm : AEStronglyMeasurable (Function.uncurry fun (r : ℝ) x ↦ d (x + r • v))
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod (μ.restrict F)) :=
    (hdm.comp_quasiMeasurePreserving hqmp).mono_ac
      (Measure.AbsolutelyContinuous.rfl.prod Measure.restrict_le_self.absolutelyContinuous)
  have hnorm (r : ℝ) : ∫ x in F, ‖d (x + r • v)‖ ∂μ = ∫ x in F, ‖d x‖ ∂μ :=
    hF.setIntegral_comp_add_right (f := fun x ↦ ‖d x‖) (fun a ↦ (hd a).fun_comp (‖·‖)) _
  have hint : Integrable (Function.uncurry fun (r : ℝ) x ↦ d (x + r • v))
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod (μ.restrict F)) := by
    refine (integrable_prod_iff hm).2
      ⟨.of_forall fun r ↦ (hF.integrableOn_comp_add_right_iff hd (r • v)).2 hdF, ?_⟩
    simp only [Function.uncurry_apply_pair, hnorm]
    exact integrableOn_const (by simp)
  rw [← intervalIntegral_integral_swap hint] at hinc
  simpa only [hF.setIntegral_comp_add_right hd, intervalIntegral.integral_const, sub_zero,
    one_smul] using hinc

/-- **Integration by parts over a fundamental domain** `F` of a discrete group of periods, for two
periodic functions that are square integrable over `F` together with their weak derivatives in the
direction `v`. -/
theorem setIntegral_mul_eq_neg_of_hasWeakLineDerivOn [DiscreteTopology Λ]
    (hF : IsAddFundamentalDomain Λ F μ) {u u' w w' : E → ℝ}
    (hu : TauCeti.HasWeakLineDerivOn μ ⊤ u u' v) (hw : TauCeti.HasWeakLineDerivOn μ ⊤ w w' v)
    (hup : ∀ a ∈ Λ, (fun x ↦ u (x + a)) =ᵐ[μ] u) (hwp : ∀ a ∈ Λ, (fun x ↦ w (x + a)) =ᵐ[μ] w)
    (huF : MemLp u 2 (μ.restrict F)) (hu'F : MemLp u' 2 (μ.restrict F))
    (hwF : MemLp w 2 (μ.restrict F)) (hw'F : MemLp w' 2 (μ.restrict F)) :
    ∫ x in F, u' x * w x ∂μ = -∫ x in F, u x * w' x ∂μ := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  -- Square integrability over `F` of a periodic function gives it over compact sets.
  have hloc {f : E → ℝ} (hfm : LocallyIntegrableOn f ((⊤ : Opens E) : Set E) μ)
      (hp : ∀ a ∈ Λ, (fun x ↦ f (x + a)) =ᵐ[μ] f) (hfF : MemLp f 2 (μ.restrict F)) (K : Set E)
      (hK : IsCompact K) (_ : K ⊆ ((⊤ : Opens E) : Set E)) : MemLp f 2 (μ.restrict K) :=
    TauCeti.memLpLoc_iff.1 (hF.memLpLoc (by simpa using hfm.aestronglyMeasurable)
      (Λ.forall_vadd_ae_eq_iff.2 hp) two_ne_zero ENNReal.ofNat_ne_top hfF) K (subset_univ K) hK
  have h2 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ ≤ 1 := ENNReal.inv_two_add_inv_two.le
  have hprod := hu.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2) (q := 2)
    (q' := 2) ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top
    h2 h2 h2 hw (hloc hu.locallyIntegrableOn hup huF)
    (hloc hu.locallyIntegrableOn_deriv
      (fun a ha ↦ hu.deriv_comp_add_right_ae_eq (hup a ha)) hu'F)
    (hloc hw.locallyIntegrableOn hwp hwF)
    (hloc hw.locallyIntegrableOn_deriv
      (fun a ha ↦ hw.deriv_comp_add_right_ae_eq (hwp a ha)) hw'F)
  simp only [ContinuousLinearMap.mul_apply'] at hprod
  have h₁ : IntegrableOn (fun x ↦ u' x * w x) F μ := hu'F.integrable_mul hwF
  have h₂ : IntegrableOn (fun x ↦ u x * w' x) F μ := huF.integrable_mul hw'F
  have h := hF.setIntegral_weakLineDeriv_eq_zero hprod (fun a ha ↦ (hup a ha).mul (hwp a ha))
    (huF.integrable_mul hwF) (h₁.add h₂)
  rw [integral_add h₁ h₂] at h
  exact eq_neg_of_add_eq_zero_left h

end MeasureTheory.IsAddFundamentalDomain
