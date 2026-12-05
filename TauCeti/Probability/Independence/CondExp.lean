/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.ConditionalExpectation
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Integral.PiSystem
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# Conditioning a function of a known and an independent variable

Let `m` be a sub-σ-algebra, `X` an `m`-measurable random variable and `Y` a random variable
independent of `m`. Given the information in `m`, the value of `X` is known while `Y` keeps its
law, so the conditional expectation of `f (X, Y)` is obtained by freezing `X` and integrating `Y`
out:

`E[f (X, Y) | m] = (fun x ↦ E[f (x, Y)]) ∘ X`  almost everywhere.

This is the computation behind every Markov property of a process with independent increments:
the state at a later time is a function of the present state, which is known, and of an increment
independent of the past.

The proof checks the defining property on each event `A` of `m`: restricted to `A`, the joint law
of `X` and `Y` is the product of the restricted law of `X` and the law of `Y`, and Fubini's
theorem integrates `Y` out first.

Information independent of what is already known cannot improve a prediction: if `m ≤ m₁`, `f` is
known to `m₁` and `m₂` is independent of `m₁`, then `E[f | m ⊔ m₂] = E[f | m]`. The same holds
for relative conditional expectations (`TauCeti.IsRelativeCondExp`) of Banach-valued functions
that are only integrable on the pieces of a countable `m`-measurable cover. Both follow from a
comparison of set integrals over the π-system of intersections generating `m ⊔ m₂`, on which the
integral of a function known to `m₁` factorises.

## Main declarations

* `TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep`: on an event of `m`, the joint law
  of `X` and `Y` is a product measure.
* `TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep`: the conditional expectation
  of `f (X, Y)` given `m`.
* `TauCeti.Probability.integral_comp_prodMk_eq_integral_integral_of_indep`: its expectation,
  with `Y` integrated out first.
* `ProbabilityTheory.Indep.condExp_eq_of_le_of_stronglyMeasurable_sup`: extra information
  independent of the future does not change the conditional prediction of a past/future observable.
* `ProbabilityTheory.Indep.setIntegral_eq_of_measurableSet_sup`: if `m ≤ m₁` and `m₂` is
  independent of `m₁`, two integrable functions known to `m₁` with the same integrals over the
  events of `m` have the same integrals over the events of `m ⊔ m₂`.
* `ProbabilityTheory.Indep.condExp_sup_eq`: **adjoining independent information.** If `m ≤ m₁`,
  `f` is known to `m₁` and `m₂` is independent of `m₁`, then `μ[f | m ⊔ m₂] = μ[f | m]` a.e.
* `TauCeti.IsRelativeCondExp.sup_of_indep`: the same statement for relative conditional
  expectations of functions that are only integrable on the pieces of a countable `m`-measurable
  cover.

## References

* S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*, Springer, 2004,
  Lemma 2.3.4 (the Independence Lemma).
* D. Williams, *Probability with Martingales*, Cambridge University Press, 1991, §9.7(k)
  (dropping an independent σ-algebra from the conditioning).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Chapter 2 (conditional expectations of Banach-valued functions).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {Ω α β E : Type*} {m mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α}
  {mβ : MeasurableSpace β} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β}

/-- Restricted to an event `A` of `m`, the joint law of an `m`-measurable `X` and of a `Y`
independent of `m` is the product of the law of `X` under `μ.restrict A` and the law of `Y`. -/
theorem map_restrict_prodMk_eq_prod_of_indep (hm : m ≤ mΩ) (hX : Measurable[m] X)
    (hY : Measurable Y) (hindep : Indep (mβ.comap Y) m μ) {A : Set Ω} (hA : MeasurableSet[m] A) :
    (μ.restrict A).map (fun ω ↦ (X ω, Y ω)) = ((μ.restrict A).map X).prod (μ.map Y) := by
  have hX' : Measurable X := hX.mono hm le_rfl
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  simp only [Measure.map_apply (hX'.prodMk hY) (hs.prod ht), Measure.map_apply hX' hs,
    Measure.map_apply hY ht, Measure.restrict_apply' (hm A hA), Set.mk_preimage_prod]
  -- The event `{X ∈ s} ∩ A` lies in `m`, so it is independent of `{Y ∈ t}`.
  rw [mul_comm, ← (Indep_iff _ _ μ).1 hindep _ _ ⟨t, ht, rfl⟩ ((hX hs).inter hA)]
  congr 1
  ac_rfl

/-- **Freezing the known variable.** If `X` is `m`-measurable and `Y` is independent of `m`, the
conditional expectation of `f (X, Y)` given `m` is almost everywhere the integral of
`y ↦ f (X ω, y)` against the law of `Y`. -/
theorem condExp_comp_prodMk_ae_eq_integral_of_indep (hm : m ≤ mΩ) (hX : Measurable[m] X)
    (hY : Measurable Y) (hindep : Indep (mβ.comap Y) m μ) {f : α × β → E}
    (hf : StronglyMeasurable f) (hint : Integrable (fun ω ↦ f (X ω, Y ω)) μ) :
    μ[fun ω ↦ f (X ω, Y ω) | m] =ᵐ[μ] fun ω ↦ ∫ y, f (X ω, y) ∂(μ.map Y) := by
  have hX' : Measurable X := hX.mono hm le_rfl
  have hXY : Measurable fun ω ↦ (X ω, Y ω) := hX'.prodMk hY
  have hg : StronglyMeasurable fun x ↦ ∫ y, f (x, y) ∂(μ.map Y) := hf.integral_prod_right'
  -- On an event `A` of `m`, Fubini's theorem for the product law integrates `Y` out first.
  have key (A : Set Ω) (hA : MeasurableSet[m] A) :
      IntegrableOn (fun ω ↦ ∫ y, f (X ω, y) ∂(μ.map Y)) A μ ∧
        ∫ ω in A, ∫ y, f (X ω, y) ∂(μ.map Y) ∂μ = ∫ ω in A, f (X ω, Y ω) ∂μ := by
    have hprod := map_restrict_prodMk_eq_prod_of_indep hm hX hY hindep hA
    have hfi : Integrable f (((μ.restrict A).map X).prod (μ.map Y)) := by
      rw [← hprod, integrable_map_measure hf.aestronglyMeasurable hXY.aemeasurable]
      exact hint.integrableOn
    refine ⟨(integrable_map_measure hg.aestronglyMeasurable hX'.aemeasurable).1
      hfi.integral_prod_left, ?_⟩
    rw [← integral_map hXY.aemeasurable hf.aestronglyMeasurable, hprod, integral_prod _ hfi,
      integral_map hX'.aemeasurable hg.aestronglyMeasurable]
  exact (ae_eq_condExp_of_forall_setIntegral_eq (g := fun ω ↦ ∫ y, f (X ω, y) ∂(μ.map Y)) hm hint
    (fun A hA _ ↦ (key A hA).1) (fun A hA _ ↦ (key A hA).2)
    (hg.comp_measurable hX).aestronglyMeasurable).symm

/-- **Integrating out an independent variable.** If `X` is `m`-measurable and `Y` is independent
of `m`, the expectation of `f (X, Y)` is the expectation of `y ↦ f (X ω, y)` integrated against
the law of `Y`. -/
theorem integral_comp_prodMk_eq_integral_integral_of_indep (hm : m ≤ mΩ) (hX : Measurable[m] X)
    (hY : Measurable Y) (hindep : Indep (mβ.comap Y) m μ) {f : α × β → E}
    (hf : StronglyMeasurable f) (hint : Integrable (fun ω ↦ f (X ω, Y ω)) μ) :
    ∫ ω, f (X ω, Y ω) ∂μ = ∫ ω, ∫ y, f (X ω, y) ∂(μ.map Y) ∂μ := by
  rw [← integral_condExp hm,
    integral_congr_ae (condExp_comp_prodMk_ae_eq_integral_of_indep hm hX hY hindep hf hint)]

end TauCeti.Probability

namespace ProbabilityTheory.Indep

variable {Ω E : Type*} {m₁ m₂ m₃ mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If `m₂` is independent of `m₃`, then an integrable observable of `m₁ ⊔ m₃`, with
`m₁ ≤ m₂`, has the same conditional expectation given `m₂` as given `m₁`.
Thus the extra information in `m₂` does not help predict such an observable. -/
theorem condExp_eq_of_le_of_stronglyMeasurable_sup (h : Indep m₂ m₃ μ)
    (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ mΩ) (h₃ : m₃ ≤ mΩ) {f : Ω → E}
    (hf : StronglyMeasurable[m₁ ⊔ m₃] f) (hint : Integrable f μ) :
    μ[f | m₂] =ᵐ[μ] μ[f | m₁] := by
  -- Factor through the diagonal into m₁.prod m₃, not the ambient product σ-algebra.
  let : MeasurableSpace (Ω × Ω) := m₁.prod m₃
  have hdiag : (m₁.prod m₃).comap (fun ω => (ω, ω)) = m₁ ⊔ m₃ := by
    simpa only [MeasurableSpace.comap_id, id_eq] using
      (MeasurableSpace.comap_prodMk (mβ := m₁) (mγ := m₃) id id)
  have hf' : StronglyMeasurable[(m₁.prod m₃).comap (fun ω => (ω, ω))] f :=
    hdiag.symm ▸ hf
  obtain ⟨g, hg, rfl⟩ := hf'.exists_eq_measurable_comp
  have hY : @Measurable Ω Ω mΩ m₃ id := measurable_id.mono h₃ le_rfl
  have hX : @Measurable Ω Ω m₂ m₁ id := measurable_id.mono h₁₂ le_rfl
  have hbig := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (mα := m₁) (mβ := m₃) h₂ hX hY (by simpa using h.symm) hg
    (by simpa only [Function.comp_def, id_eq] using hint)
  have hsmall := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (mα := m₁) (mβ := m₃) (h₁₂.trans h₂) measurable_id hY
    (by simpa using indep_of_indep_of_le_left h h₁₂ |>.symm) hg
    (by simpa only [Function.comp_def, id_eq] using hint)
  exact hbig.trans hsmall.symm

end ProbabilityTheory.Indep

namespace ProbabilityTheory.Indep

variable {Ω E : Type*} {m m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Let `m ≤ m₁` and let `m₂` be independent of `m₁`. Two integrable functions that are almost
everywhere strongly `m₁`-measurable and have the same integral over every `m`-measurable set have
the same integral over every `m ⊔ m₂`-measurable set. -/
theorem setIntegral_eq_of_measurableSet_sup [IsFiniteMeasure μ] (h : Indep m₁ m₂ μ)
    (hm : m ≤ m₁) (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) {f g : Ω → E} (hf : Integrable f μ)
    (hg : Integrable g μ) (hfm : AEStronglyMeasurable[m₁] f μ)
    (hgm : AEStronglyMeasurable[m₁] g μ)
    (hfg : ∀ s, MeasurableSet[m] s → ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ) {s : Set Ω}
    (hs : MeasurableSet[m ⊔ m₂] s) : ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ := by
  -- The integral over an event of `m₂` of a function known to `m₁` factorises.
  have hfactor {F : Ω → E} (hF : Integrable F μ) (hFm : AEStronglyMeasurable[m₁] F μ) {t : Set Ω}
      (ht : MeasurableSet[m₂] t) : ∫ x in t, F x ∂μ = μ.real t • ∫ x, F x ∂μ := by
    have hF' : Integrable (hFm.mk F) μ := hF.congr (hFm.ae_eq_mk)
    rw [integral_congr_ae (ae_restrict_of_ae hFm.ae_eq_mk), integral_congr_ae hFm.ae_eq_mk,
      ← setIntegral_condExp h₂ hF' ht, integral_congr_ae (ae_restrict_of_ae
        (condExp_indep_eq h₁ h₂ hFm.stronglyMeasurable_mk h)), setIntegral_const]
  have hfg' := TauCeti.setIntegral_eq_zero_of_isPiSystem (f := fun x ↦ f x - g x)
    (sup_le (hm.trans h₁) h₂)
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet m m₂)
    (MeasurableSpace.isPiSystem_inter_measurableSet m m₂) (hf.sub hg)
    (by rw [integral_sub hf hg, ← setIntegral_univ, ← setIntegral_univ (f := g),
      hfg _ MeasurableSet.univ, sub_self]) ?_ s hs
  · rwa [integral_sub hf.integrableOn hg.integrableOn, sub_eq_zero] at hfg'
  rintro _ ⟨t, u, ht, hu, rfl⟩
  have htΩ : MeasurableSet t := h₁ t (hm t ht)
  rw [integral_sub hf.integrableOn hg.integrableOn, sub_eq_zero, Set.inter_comm,
    ← setIntegral_indicator htΩ, ← setIntegral_indicator htΩ,
    hfactor (hf.indicator htΩ) (hfm.indicator' (hm t ht)) hu,
    hfactor (hg.indicator htΩ) (hgm.indicator' (hm t ht)) hu,
    integral_indicator htΩ, integral_indicator htΩ, hfg t ht]

/-- **Adjoining independent information.** Let `m ≤ m₁`, let `f` be almost everywhere strongly
`m₁`-measurable, and let `m₂` be independent of `m₁`. Then conditioning `f` on `m ⊔ m₂` gives
almost everywhere the same result as conditioning on `m`. One may take `m₁ = σ(f₀) ⊔ m` for a
strongly measurable representative `f₀` of `f`. -/
theorem condExp_sup_eq [IsFiniteMeasure μ] (h : Indep m₁ m₂ μ) (hm : m ≤ m₁) (h₁ : m₁ ≤ mΩ)
    (h₂ : m₂ ≤ mΩ) {f : Ω → E} (hf : AEStronglyMeasurable[m₁] f μ) :
    μ[f | m ⊔ m₂] =ᵐ[μ] μ[f | m] := by
  by_cases hint : Integrable f μ
  swap
  · simp only [condExp_of_not_integrable hint, Filter.EventuallyEq.rfl]
  refine (ae_eq_condExp_of_forall_setIntegral_eq (sup_le (hm.trans h₁) h₂) hint
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono le_sup_left)).symm
  exact h.setIntegral_eq_of_measurableSet_sup hm h₁ h₂ integrable_condExp hint
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono hm) hf
    (fun t ht ↦ setIntegral_condExp (hm.trans h₁) hint ht) hs

end ProbabilityTheory.Indep

namespace TauCeti.IsRelativeCondExp

variable {Ω E : Type*} {m m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Adjoining independent information to a relative conditional expectation.** Let `f` be
σ-integrable with respect to `m`, with relative conditional expectation `g`. If `m ≤ m₁`, `f` is
almost everywhere strongly `m₁`-measurable and `m₂` is independent of `m₁`, then `g` is also a
relative conditional expectation of `f` with respect to `m ⊔ m₂`. One may take `m₁ = σ(f₀) ⊔ m`
for a strongly measurable representative `f₀` of `f`. -/
theorem sup_of_indep [IsFiniteMeasure μ] {hm : m ≤ mΩ} {f g : Ω → E}
    (h : IsRelativeCondExp hm μ f g) (hf : SigmaIntegrable m f μ) (hind : Indep m₁ m₂ μ)
    (hm₁ : m ≤ m₁) (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) (hfm : AEStronglyMeasurable[m₁] f μ) :
    IsRelativeCondExp (sup_le hm h₂) μ f g := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  refine ⟨⟨g₀, (hg₀.stronglyMeasurable.mono (le_sup_left : m ≤ m ⊔ m₂)).finStronglyMeasurable _,
    hgg₀⟩, fun s hs hfs hgs ↦ ?_⟩
  obtain ⟨A, hA, hAd, hAU, hfgA⟩ :=
    hf.exists_pairwise_disjoint_integrableOn h.sigmaIntegrable
  have hgm : AEStronglyMeasurable[m₁] g μ := h.aestronglyMeasurable.mono hm₁
  -- On each piece `A n`, the restrictions of `f` and `g` are integrable, known to `m₁`, and have
  -- the same integrals over the events of `m`; so they have the same integral over `s`.
  have hpiece (n : ℕ) : ∫ x in s ∩ A n, g x ∂μ = ∫ x in s ∩ A n, f x ∂μ := by
    have hAn : MeasurableSet (A n) := hm _ (hA n)
    rw [← setIntegral_indicator hAn, ← setIntegral_indicator hAn]
    refine hind.setIntegral_eq_of_measurableSet_sup hm₁ h₁ h₂
      ((hfgA n).2.integrable_indicator hAn) ((hfgA n).1.integrable_indicator hAn)
      (hgm.indicator' (hm₁ _ (hA n))) (hfm.indicator' (hm₁ _ (hA n))) (fun t ht ↦ ?_) hs
    rw [setIntegral_indicator hAn, setIntegral_indicator hAn]
    exact h.setIntegral_eq_of_integrableOn (ht.inter (hA n))
      ((hfgA n).1.mono_set Set.inter_subset_right)
  have hsU : s = ⋃ n, s ∩ A n := by rw [← Set.inter_iUnion, hAU, Set.inter_univ]
  have hmeas (n : ℕ) : MeasurableSet (s ∩ A n) := sup_le hm h₂ s hs |>.inter (hm _ (hA n))
  have hdisj : Pairwise (Function.onFun Disjoint fun n ↦ s ∩ A n) :=
    hAd.mono fun _ _ hij ↦ hij.mono Set.inter_subset_right Set.inter_subset_right
  rw [hsU, integral_iUnion hmeas hdisj (hsU ▸ hgs), integral_iUnion hmeas hdisj (hsU ▸ hfs)]
  exact tsum_congr hpiece

end TauCeti.IsRelativeCondExp
