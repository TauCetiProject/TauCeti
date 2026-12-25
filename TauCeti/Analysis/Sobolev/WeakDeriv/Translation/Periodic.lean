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
import TauCeti.MeasureTheory.Integral.SegmentTranslation
import Mathlib.MeasureTheory.Function.Holder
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

for periodic functions that are square integrable over `F` together with their weak derivatives, and
more generally for a continuous bilinear product and conjugate exponents.

## Main results

* `TauCeti.HasWeakLineDerivOn.deriv_comp_add_right_ae_eq`: the weak derivative of a periodic
  function is periodic.
* `MeasureTheory.IsAddFundamentalDomain.setIntegral_deriv_eq_zero_of_hasWeakLineDerivOn`: the
  integral over a fundamental domain of the weak derivative of a periodic function is zero.
* `MeasureTheory.IsAddFundamentalDomain.setIntegral_bilin_eq_neg_of_hasWeakLineDerivOn`: integration
  by parts for a continuous bilinear product of periodic functions, for a discrete group of periods,
  and `MeasureTheory.IsAddFundamentalDomain.setIntegral_mul_eq_neg_of_hasWeakLineDerivOn` for the
  product of two square integrable real functions.

## Proof

By the fundamental theorem of calculus along lines, `f (x + v) - f x = ∫ r in 0..1, d (x + r • v)`
for almost every `x`. Translation by `r • v` moves `F` to another fundamental domain, so it does not
change integrals over `F` of periodic functions. Integrating the identity over `F` therefore gives
`0` on the left and, by Fubini's theorem, `∫_F d` on the right.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

variable {E V W Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Λ : AddSubgroup E} {F : Set E} {v : E}

/-- The weak derivative of a function with period `a` has period `a`. -/
theorem TauCeti.HasWeakLineDerivOn.deriv_comp_add_right_ae_eq {f d : E → V}
    (h : TauCeti.HasWeakLineDerivOn μ ⊤ f d v) {a : E} (hf : (fun x ↦ f (x + a)) =ᵐ[μ] f) :
    (fun x ↦ d (x + a)) =ᵐ[μ] d := by
  simpa using ((h.comp_add_right (mapsTo_univ _ _)).congr_ae (ae_restrict_of_ae hf)).ae_eq h

namespace MeasureTheory.IsAddFundamentalDomain

/-- **The weak derivative of a periodic function has integral zero over a fundamental domain**, if
the function and its derivative are integrable over it. -/
theorem setIntegral_deriv_eq_zero_of_hasWeakLineDerivOn [Countable Λ]
    (hF : IsAddFundamentalDomain Λ F μ) {f d : E → V} (hfd : TauCeti.HasWeakLineDerivOn μ ⊤ f d v)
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
  simp only [intervalIntegral.integral_of_le zero_le_one] at hinc
  have hm : AEStronglyMeasurable (Function.uncurry fun x (r : ℝ) ↦ d (x + r • v))
      ((μ.restrict F).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    (hdm.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving
      (TauCeti.quasiMeasurePreserving_add_smul_prod (h := v) fun _ _ ↦ mapsTo_univ _ _)
  have hnorm (r : ℝ) : ∫ x in F, ‖d (x + r • v)‖ ∂μ = ∫ x in F, ‖d x‖ ∂μ :=
    hF.setIntegral_comp_add_right (f := fun x ↦ ‖d x‖) (fun a ↦ (hd a).fun_comp (‖·‖)) _
  have hint : Integrable (Function.uncurry fun x (r : ℝ) ↦ d (x + r • v))
      ((μ.restrict F).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine (integrable_prod_iff' hm).2
      ⟨.of_forall fun r ↦ (hF.integrableOn_comp_add_right_iff hd (r • v)).2 hdF, ?_⟩
    simp only [Function.uncurry_apply_pair, hnorm]
    exact integrableOn_const (by simp)
  rw [integral_integral_swap hint] at hinc
  simpa [hF.setIntegral_comp_add_right hd] using hinc

omit [NormedSpace ℝ V] in
/-- A periodic function that is in `Lʳ` over a fundamental domain is in `Lʳ` over compact sets, in
the form used by the weak Leibniz rule on the whole space. -/
private theorem memLp_restrict_of_isCompact [DiscreteTopology Λ]
    (hF : IsAddFundamentalDomain Λ F μ) {f : E → V} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ⊤)
    (hfm : LocallyIntegrableOn f ((⊤ : Opens E) : Set E) μ)
    (hf : ∀ a ∈ Λ, (fun x ↦ f (x + a)) =ᵐ[μ] f) (hfF : MemLp f r (μ.restrict F)) (K : Set E)
    (hK : IsCompact K) (_ : K ⊆ ((⊤ : Opens E) : Set E)) : MemLp f r (μ.restrict K) :=
  TauCeti.memLpLoc_iff.1 (hF.memLpLoc (by simpa using hfm.aestronglyMeasurable)
    (Λ.forall_vadd_ae_eq_iff.2 hf) (one_pos.trans_le Fact.out).ne' hr hfF) K (subset_univ K) hK

/-- **Integration by parts over a fundamental domain** `F` of a discrete group of periods, for a
continuous bilinear map `B` and two periodic functions `u` and `w` whose weak derivatives in the
direction `v` are `u'` and `w'`. The products `B u' w` and `B u w'` are integrable over `F` by
Hölder's inequality for conjugate exponents. The product `B u w` has to be integrable too, which is
automatic when `p' = p` and `q' = q`. -/
theorem setIntegral_bilin_eq_neg_of_hasWeakLineDerivOn [DiscreteTopology Λ]
    (hF : IsAddFundamentalDomain Λ F μ) (B : V →L[ℝ] W →L[ℝ] Z) {p p' q q' : ℝ≥0∞}
    [hp'q : p'.HolderConjugate q] [hpq' : p.HolderConjugate q']
    (hp : p ≠ ⊤) (hp' : p' ≠ ⊤) (hq : q ≠ ⊤) (hq' : q' ≠ ⊤) (hpq : p⁻¹ + q⁻¹ ≤ 1)
    {u u' : E → V} {w w' : E → W}
    (hu : TauCeti.HasWeakLineDerivOn μ ⊤ u u' v) (hw : TauCeti.HasWeakLineDerivOn μ ⊤ w w' v)
    (hup : ∀ a ∈ Λ, (fun x ↦ u (x + a)) =ᵐ[μ] u) (hwp : ∀ a ∈ Λ, (fun x ↦ w (x + a)) =ᵐ[μ] w)
    (huF : MemLp u p (μ.restrict F)) (hu'F : MemLp u' p' (μ.restrict F))
    (hwF : MemLp w q (μ.restrict F)) (hw'F : MemLp w' q' (μ.restrict F))
    (huw : IntegrableOn (fun x ↦ B (u x) (w x)) F μ) :
    ∫ x in F, B (u' x) (w x) ∂μ = -∫ x in F, B (u x) (w' x) ∂μ := by
  by_cases hZ : CompleteSpace Z
  swap
  · simp [integral_of_not_completeSpace hZ]
  have : Countable Λ := countable_of_Lindelof_of_discrete
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderTriple.le p q' 1⟩
  have : Fact (1 ≤ p') := ⟨ENNReal.HolderTriple.le p' q 1⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderTriple.le q p' 1⟩
  have : Fact (1 ≤ q') := ⟨ENNReal.HolderTriple.le q' p 1⟩
  have hprod := hu.bilin_of_memLp B hp hp' hq hq' hpq
    (ENNReal.holderConjugate_iff.1 hp'q).le (ENNReal.holderConjugate_iff.1 hpq').le hw
    (hF.memLp_restrict_of_isCompact hp hu.locallyIntegrableOn hup huF)
    (hF.memLp_restrict_of_isCompact hp' hu.locallyIntegrableOn_deriv
      (fun a ha ↦ hu.deriv_comp_add_right_ae_eq (hup a ha)) hu'F)
    (hF.memLp_restrict_of_isCompact hq hw.locallyIntegrableOn hwp hwF)
    (hF.memLp_restrict_of_isCompact hq' hw.locallyIntegrableOn_deriv
      (fun a ha ↦ hw.deriv_comp_add_right_ae_eq (hwp a ha)) hw'F)
  have h₁ : IntegrableOn (fun x ↦ B (u' x) (w x)) F μ :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hu'F hwF)
  have h₂ : IntegrableOn (fun x ↦ B (u x) (w' x)) F μ :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 huF hw'F)
  have h := hF.setIntegral_deriv_eq_zero_of_hasWeakLineDerivOn hprod
    (fun a ha ↦ (hup a ha).comp₂ (fun y z ↦ B y z) (hwp a ha)) huw (h₁.add h₂)
  rw [integral_add h₁ h₂] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **Integration by parts over a fundamental domain** `F` of a discrete group of periods, for two
real periodic functions that are square integrable over `F` together with their weak derivatives in
the direction `v`. -/
theorem setIntegral_mul_eq_neg_of_hasWeakLineDerivOn [DiscreteTopology Λ]
    (hF : IsAddFundamentalDomain Λ F μ) {u u' w w' : E → ℝ}
    (hu : TauCeti.HasWeakLineDerivOn μ ⊤ u u' v) (hw : TauCeti.HasWeakLineDerivOn μ ⊤ w w' v)
    (hup : ∀ a ∈ Λ, (fun x ↦ u (x + a)) =ᵐ[μ] u) (hwp : ∀ a ∈ Λ, (fun x ↦ w (x + a)) =ᵐ[μ] w)
    (huF : MemLp u 2 (μ.restrict F)) (hu'F : MemLp u' 2 (μ.restrict F))
    (hwF : MemLp w 2 (μ.restrict F)) (hw'F : MemLp w' 2 (μ.restrict F)) :
    ∫ x in F, u' x * w x ∂μ = -∫ x in F, u x * w' x ∂μ :=
  hF.setIntegral_bilin_eq_neg_of_hasWeakLineDerivOn (.mul ℝ ℝ) ENNReal.ofNat_ne_top
    ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top
    ENNReal.inv_two_add_inv_two.le hu hw hup hwp huF hu'F hwF hw'F (huF.integrable_mul hwF)

end MeasureTheory.IsAddFundamentalDomain
