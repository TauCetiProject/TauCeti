/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.ConditionalExpectation
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Prod
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.RandomIndex
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Independence.RestrictedLaw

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

Information independent of what is already known cannot improve a prediction: let `m₁` and `m₂`
be sub-σ-algebras of the ambient σ-algebra that are independent under `μ`, and let `m ≤ m₁`. If
`f` is known to `m₁`, then `E[f | m ⊔ m₂] = E[f | m]` `μ`-almost everywhere. No finiteness of `μ`
is assumed. The proof compares set integrals over the π-system of intersections generating
`m ⊔ m₂` (`ProbabilityTheory.Indep.setIntegral_eq_of_measurableSet_sup`). The analogue for
relative conditional expectations is `TauCeti.IsRelativeCondExp.sup_of_indep`, in a separate
module.

## Main declarations

* `TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep`: on an event of `m`, the joint law
  of `X` and `Y` is a product measure.
* `TauCeti.Probability.setLIntegral_comp_prodMk_of_indep`: the integral of a nonnegative function
  of `X` and `Y` over an event of `m`, with `Y` integrated out first.
* `TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep`: the conditional expectation
  of `f (X, Y)` given `m`.
* `TauCeti.Probability.integral_comp_prodMk_eq_integral_integral_of_indep`: its expectation,
  with `Y` integrated out first.
* `TauCeti.Probability.condExp_eval_ae_eq_sum_of_indep`: for `Y` with finitely many values, the
  conditional expectation of `h (Y ω) ω`, with each branch `h y` known to `m`, is the average of
  the branches against the law of `Y`.
* `TauCeti.Probability.condExp_eval_uniformOn_univ_ae_eq_inv_card_smul_sum`: given the sum of
  finitely many variables with values in a Banach space, a uniformly chosen one of them has their
  average as conditional expectation.
* `ProbabilityTheory.Indep.condExp_eq_of_le_of_stronglyMeasurable_sup`: extra information
  independent of the future does not change the conditional prediction of a past/future observable.
* `ProbabilityTheory.Indep.condExp_sup_eq`: **adjoining independent information.** For
  sub-σ-algebras `m ≤ m₁` and `m₂` of the ambient σ-algebra with `m₁` and `m₂` independent, if
  `f` is known to `m₁`, then `μ[f | m ⊔ m₂] = μ[f | m]` `μ`-almost everywhere.
* `ProbabilityTheory.Indep.condExp_ae_eq_integral`: **conditioning on independent information.** If
  `f` is known to `m₁`, independent of `m₂`, then `μ[f | m₂] = E f` `μ`-almost everywhere.
* `ProbabilityTheory.Indep.condExp_smul_sup_eq`, `ProbabilityTheory.Indep.condExp_smul_eq`,
  `ProbabilityTheory.Indep.condExp_smul_sup_sub_eq`: **conditioning a product with an
  independent bounded factor.** If `a` is known to `m₁` and `g` is bounded and known to `m₂`, then
  `μ[a • g | m ⊔ m₂] = μ[a | m] • g` and `μ[a • g | m] = μ[a | m] • E g`.
* `ProbabilityTheory.Indep.condExp_bilin_sup_eq`: a bilinear product of independent
  observables conditioned on separate sub-σ-algebras factors into the two predictions.

## References

* S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*, Springer, 2004,
  Lemma 2.3.4 (the Independence Lemma).
* D. Williams, *Probability with Martingales*, Cambridge University Press, 1991, §9.7(k)
  (dropping an independent σ-algebra from the conditioning).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω α β E : Type*} {m mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α}
  {mβ : MeasurableSpace β} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β}

/-- Restricted to an event `A` of `m`, the joint law of an `m`-measurable `X` and of a `Y`
independent of `m` is the product of the law of `X` under `μ.restrict A` and the law of `Y`. -/
theorem map_restrict_prodMk_eq_prod_of_indep (hm : m ≤ mΩ) (hX : Measurable[m] X)
    (hY : Measurable Y) (hindep : Indep (mβ.comap Y) m μ) {A : Set Ω} (hA : MeasurableSet[m] A) :
    (μ.restrict A).map (fun ω ↦ (X ω, Y ω)) = ((μ.restrict A).map X).prod (μ.map Y) := by
  simpa using map_restrict_prodMk_eq_prod_of_forall_hasLaw_restrict_inter (F := .univ) hm
    (fun B hB ↦ by simpa using hindep.hasLaw_restrict ⟨hY.aemeasurable, rfl⟩ hB) hX hA

/-- **Integrating out the independent variable.** If `X` is `m`-measurable and the a.e. measurable
`Y` is independent of `m`, then on an event `A` of `m` the integral of a nonnegative measurable
function of `X` and `Y` is the integral over `A` of its integral against the law of `Y`, with `X`
kept fixed. -/
theorem setLIntegral_comp_prodMk_of_indep (hm : m ≤ mΩ) (hX : Measurable[m] X)
    (hY : AEMeasurable Y μ) (hindep : Indep (mβ.comap Y) m μ) {A : Set Ω}
    (hA : MeasurableSet[m] A) {f : α × β → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in A, f (X ω, Y ω) ∂μ = ∫⁻ ω in A, ∫⁻ y, f (X ω, y) ∂(μ.map Y) ∂μ := by
  have hX' : Measurable X := hX.mono hm le_rfl
  -- Independence and both integrals are unchanged when `Y` is replaced by a measurable version.
  have hindep' : Indep (mβ.comap (hY.mk Y)) m μ := hindep.comap_congr_left hY.ae_eq_mk
  calc ∫⁻ ω in A, f (X ω, Y ω) ∂μ
      = ∫⁻ ω in A, f (X ω, hY.mk Y ω) ∂μ :=
        lintegral_congr_ae <| (ae_restrict_of_ae hY.ae_eq_mk).mono fun ω hω ↦ by simp only [hω]
    _ = ∫⁻ ω in A, ∫⁻ y, f (X ω, y) ∂(μ.map Y) ∂μ := by
        rw [← lintegral_map hf (hX'.prodMk hY.measurable_mk),
          map_restrict_prodMk_eq_prod_of_indep hm hX hY.measurable_mk hindep' hA,
          lintegral_prod _ hf.aemeasurable, lintegral_map hf.lintegral_prod_right' hX',
          Measure.map_congr hY.ae_eq_mk]

/-- **Freezing the known variable.** If `X` is `m`-measurable and `Y` is independent of `m`, then
for `f` a.e. strongly measurable under the joint law of `X` and `Y`, with `f (X, Y)` integrable, the
conditional expectation of `f (X, Y)` given `m` is almost everywhere the integral of
`y ↦ f (X ω, y)` against the law of `Y`. -/
theorem condExp_comp_prodMk_ae_eq_integral_of_indep (hm : m ≤ mΩ) (hX : Measurable[m] X)
    (hY : Measurable Y) (hindep : Indep (mβ.comap Y) m μ) {f : α × β → E}
    (hf : AEStronglyMeasurable f (μ.map fun ω ↦ (X ω, Y ω)))
    (hint : Integrable (fun ω ↦ f (X ω, Y ω)) μ) :
    μ[fun ω ↦ f (X ω, Y ω) | m] =ᵐ[μ] fun ω ↦ ∫ y, f (X ω, y) ∂(μ.map Y) := by
  have hX' : Measurable X := hX.mono hm le_rfl
  have hXY : Measurable fun ω ↦ (X ω, Y ω) := hX'.prodMk hY
  have hprod₀ : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (μ.map Y) := by
    simpa using map_restrict_prodMk_eq_prod_of_indep hm hX hY hindep .univ
  have hg : AEStronglyMeasurable (fun x ↦ ∫ y, f (x, y) ∂(μ.map Y)) (μ.map X) :=
    (hprod₀ ▸ hf).integral_prod_right'
  -- On an event `A` of `m`, Fubini's theorem for the product law integrates `Y` out first.
  have key (A : Set Ω) (hA : MeasurableSet[m] A) :
      IntegrableOn (fun ω ↦ ∫ y, f (X ω, y) ∂(μ.map Y)) A μ ∧
        ∫ ω in A, ∫ y, f (X ω, y) ∂(μ.map Y) ∂μ = ∫ ω in A, f (X ω, Y ω) ∂μ := by
    have hprod := map_restrict_prodMk_eq_prod_of_indep hm hX hY hindep hA
    have hfA := hf.mono_measure (Measure.map_mono (Measure.restrict_le_self (s := A)) hXY)
    have hgA := hg.mono_measure (Measure.map_mono (Measure.restrict_le_self (s := A)) hX')
    have hfi : Integrable f (((μ.restrict A).map X).prod (μ.map Y)) := by
      rw [← hprod, integrable_map_measure hfA hXY.aemeasurable]
      exact hint.integrableOn
    refine ⟨(integrable_map_measure hgA hX'.aemeasurable).1 hfi.integral_prod_left, ?_⟩
    rw [← integral_map hXY.aemeasurable hfA, hprod, integral_prod _ hfi,
      integral_map hX'.aemeasurable hgA]
  exact (ae_eq_condExp_of_forall_setIntegral_eq (g := fun ω ↦ ∫ y, f (X ω, y) ∂(μ.map Y)) hm hint
    (fun A hA _ ↦ (key A hA).1) (fun A hA _ ↦ (key A hA).2)
    ⟨_, hg.stronglyMeasurable_mk.comp_measurable hX,
      ae_of_ae_map hX'.aemeasurable hg.ae_eq_mk⟩).symm

omit [CompleteSpace E] in
/-- **Integrating out an independent variable.** If `X` is `m`-measurable and `Y` is independent
of `m`, then for `f` a.e. strongly measurable under the joint law of `X` and `Y`, with `f (X, Y)`
integrable, the expectation of `f (X, Y)` is the expectation of `y ↦ f (X ω, y)` integrated against
the law of `Y`. -/
theorem integral_comp_prodMk_eq_integral_integral_of_indep (hm : m ≤ mΩ) (hX : Measurable[m] X)
    (hY : Measurable Y) (hindep : Indep (mβ.comap Y) m μ) {f : α × β → E}
    (hf : AEStronglyMeasurable f (μ.map fun ω ↦ (X ω, Y ω)))
    (hint : Integrable (fun ω ↦ f (X ω, Y ω)) μ) :
    ∫ ω, f (X ω, Y ω) ∂μ = ∫ ω, ∫ y, f (X ω, y) ∂(μ.map Y) ∂μ := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [integral_of_not_completeSpace hE]
  rw [← integral_condExp hm,
    integral_congr_ae (condExp_comp_prodMk_ae_eq_integral_of_indep hm hX hY hindep hf hint)]

/-- **Evaluating at an independent finite index.** Let `Y` take finitely many values and be
independent of `m`, and let each `h y` be integrable and `m`-measurable. Given `m`, the function
`ω ↦ h (Y ω) ω`, which follows the branch `h y` selected by `Y`, has conditional expectation the
average `∑ y, P(Y = y) • h y` of the branches against the law of `Y`. -/
theorem condExp_eval_ae_eq_sum_of_indep [Fintype β] [MeasurableSingletonClass β] (hm : m ≤ mΩ)
    (hY : Measurable Y) (hindep : Indep (mβ.comap Y) m μ) {h : β → Ω → E}
    (hh : ∀ y, StronglyMeasurable[m] (h y)) (hint : ∀ y, Integrable (h y) μ) :
    μ[fun ω ↦ h (Y ω) ω | m] =ᵐ[μ] fun ω ↦ ∑ y, μ.real (Y ⁻¹' {y}) • h y ω := by
  have hf : StronglyMeasurable[m.prod mβ] fun p : Ω × β ↦ h p.2 p.1 :=
    stronglyMeasurable_eval_of_countable (h := fun y p ↦ h y p.1) measurable_snd
      fun y ↦ (hh y).comp_measurable measurable_fst
  have hint' : Integrable (fun ω ↦ h (Y ω) ω) μ :=
    memLp_one_iff_integrable.1
      (memLp_eval_of_finite hY.aemeasurable fun y ↦ memLp_one_iff_integrable.2 (hint y))
  filter_upwards [condExp_comp_prodMk_ae_eq_integral_of_indep (mα := m) (X := id) hm
    measurable_id hY hindep hf.aestronglyMeasurable hint'] with ω hω
  simp only [id_eq] at hω
  rw [hω, integral_fintype .of_finite]
  simp [map_measureReal_apply hY (measurableSet_singleton _)]

/-- **A uniformly chosen summand.** Choose one of finitely many integrable variables `X i`
uniformly at random and independently of them. Given the sum `∑ i, X i`, the chosen variable has
conditional expectation the average `n⁻¹ • ∑ i, X i`. The variables need not be exchangeable or
independent, and only their sum has to be measurable. -/
theorem condExp_eval_uniformOn_univ_ae_eq_inv_card_smul_sum {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace E] [BorelSpace E]
    {X : ι → Ω → E} (hX : Measurable fun ω ↦ ∑ i, X i ω) (hint : ∀ i, Integrable (X i) μ) :
    (μ.prod (uniformOn (Set.univ : Set ι)))[fun z ↦ X z.2 z.1 |
        MeasurableSpace.comap (fun z : Ω × ι ↦ ∑ i, X i z.1) inferInstance]
      =ᵐ[μ.prod (uniformOn (Set.univ : Set ι))]
        fun z ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, X i z.1 := by
  cases isEmpty_or_nonempty ι
  · exact .of_forall isEmptyElim
  -- given all the variables, only the index is averaged
  have hfst : (μ.prod (uniformOn (Set.univ : Set ι)))[fun z ↦ X z.2 z.1 |
        MeasurableSpace.comap (Prod.fst : Ω × ι → Ω) inferInstance]
      =ᵐ[μ.prod (uniformOn (Set.univ : Set ι))]
        fun z ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, X i z.1 := by
    simpa only [integral_uniformOn_univ] using
      condExp_comap_fst_prod_ae_eq_integral (integrable_eval_prod_uniformOn_univ hint)
  -- the average is already a function of the sum
  have hle : MeasurableSpace.comap (fun z : Ω × ι ↦ ∑ i, X i z.1) inferInstance ≤
      MeasurableSpace.comap (Prod.fst : Ω × ι → Ω) inferInstance :=
    (hX.comp (comap_measurable Prod.fst)).comap_le
  have hS : Integrable (fun z : Ω × ι ↦ ∑ i, X i z.1) (μ.prod (uniformOn (Set.univ : Set ι))) :=
    (integrable_finsetSum _ fun i _ ↦ hint i).comp_fst _
  exact (condExp_condExp_of_le hle measurable_fst.comap_le).symm.trans
    ((condExp_congr_ae hfst).trans (condExp_of_aestronglyMeasurable'
      (hle.trans measurable_fst.comap_le) (hS.aestronglyMeasurable.comap_self.const_smul _)
      (hS.smul _)))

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
    (mα := m₁) (mβ := m₃) h₂ hX hY (by simpa using h.symm) hg.aestronglyMeasurable
    (by simpa only [Function.comp_def, id_eq] using hint)
  have hsmall := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (mα := m₁) (mβ := m₃) (h₁₂.trans h₂) measurable_id hY
    (by simpa using indep_of_indep_of_le_left h h₁₂ |>.symm) hg.aestronglyMeasurable
    (by simpa only [Function.comp_def, id_eq] using hint)
  exact hbig.trans hsmall.symm

end ProbabilityTheory.Indep

namespace ProbabilityTheory.Indep

variable {Ω E : Type*} {m m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Adjoining independent information.** Let `m₁` and `m₂` be sub-σ-algebras of the ambient
σ-algebra that are independent under `μ`, let `m ≤ m₁`, and let `f` be almost everywhere strongly
`m₁`-measurable. Then conditioning `f` on `m ⊔ m₂` gives `μ`-almost everywhere the same result as
conditioning on `m`. One may take `m₁ = σ(f₀) ⊔ m` for a strongly measurable representative `f₀`
of `f`. The measure `μ` need not be finite: if it has infinite total mass, an integrable `f`
vanishes almost everywhere (`ProbabilityTheory.Indep.ae_eq_zero_of_measure_univ_eq_top`). -/
theorem condExp_sup_eq (h : Indep m₁ m₂ μ) (hm : m ≤ m₁) (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ)
    {f : Ω → E} (hf : AEStronglyMeasurable[m₁] f μ) :
    μ[f | m ⊔ m₂] =ᵐ[μ] μ[f | m] := by
  by_cases hint : Integrable f μ
  swap
  · simp only [condExp_of_not_integrable hint, Filter.EventuallyEq.rfl]
  by_cases hμ : μ Set.univ = ∞
  · have hf0 := h.ae_eq_zero_of_measure_univ_eq_top hμ hint hf
    exact (condExp_congr_ae hf0).trans (by simp only [condExp_zero, Filter.EventuallyEq.rfl])
      |>.trans (condExp_congr_ae hf0).symm
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.2 hμ⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (sup_le (hm.trans h₁) h₂) hint
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono le_sup_left)).symm
  exact h.setIntegral_eq_of_measurableSet_sup hm h₁ h₂ integrable_condExp hint
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono hm) hf
    (fun t ht ↦ setIntegral_condExp (hm.trans h₁) hint ht) hs

/-- **Conditioning on independent information.** If `f` is almost everywhere strongly measurable for
a σ-algebra `m₁` independent of the sub-σ-algebra `m₂`, then `E[f | m₂] = E f` almost everywhere.
This is Mathlib's `MeasureTheory.condExp_indep_eq` for an `f` that is only almost everywhere
`m₁`-measurable, a σ-algebra `m₁` that need not be contained in the ambient one, and an arbitrary
measure. If `f` is not integrable, both sides are `0` by convention. -/
theorem condExp_ae_eq_integral (h : Indep m₁ m₂ μ) (h₂ : m₂ ≤ mΩ) {f : Ω → E}
    (hf : AEStronglyMeasurable[m₁] f μ) : μ[f | m₂] =ᵐ[μ] fun _ ↦ ∫ ω, f ω ∂μ := by
  by_cases hint : Integrable f μ
  swap
  · rw [condExp_of_not_integrable hint, integral_undef hint]
    exact .rfl
  by_cases hμ : μ Set.univ = ⊤
  · have hf0 := h.ae_eq_zero_of_measure_univ_eq_top hμ hint hf
    refine (condExp_congr_ae hf0).trans ?_
    simp [integral_congr_ae hf0, Pi.zero_def]
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.2 hμ⟩
  borelize E
  -- Pass to a representative `g` measurable for the ambient σ-algebra; the σ-algebra that it
  -- generates is still independent of `m₂`.
  obtain ⟨g, hg, hfg⟩ := hint.1
  have hgm : StronglyMeasurable[MeasurableSpace.comap g inferInstance] g :=
    stronglyMeasurable_iff_measurable_separable.2
      ⟨comap_measurable g, hg.isSeparable_range⟩
  have hind : Indep (MeasurableSpace.comap g inferInstance) m₂ μ := by
    refine (Indep_iff _ _ _).2 ?_
    rintro _ t ⟨s, hs, rfl⟩ ht
    have hs' : g ⁻¹' s =ᵐ[μ] hf.mk f ⁻¹' s :=
      (hfg.symm.trans hf.ae_eq_mk).preimage s
    rw [measure_congr hs', measure_congr (hs'.inter .rfl)]
    exact (Indep_iff _ _ _).1 h _ _ (hf.stronglyMeasurable_mk.measurable hs) ht
  rw [integral_congr_ae hfg]
  exact (condExp_congr_ae hfg).trans (condExp_indep_eq hg.measurable.comap_le h₂ hgm hind)

section Smul

variable {a : Ω → ℝ} {g : Ω → E}

/-- **Conditioning on the information of an independent factor.** Let `m ≤ m₁`, let `a` be
integrable and `m₁`-measurable, and let `g` be bounded and measurable for a σ-algebra `m₂`
independent of `m₁`. Given `m ⊔ m₂`, the factor `g` is known and the best prediction of `a` is
still `E[a | m]`. -/
theorem condExp_smul_sup_eq (h : Indep m₁ m₂ μ) (hm : m ≤ m₁) (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ)
    (ha : AEStronglyMeasurable[m₁] a μ) (hai : Integrable a μ)
    (hg : AEStronglyMeasurable[m₂] g μ) (hgb : MemLp g ⊤ μ) :
    μ[a • g | m ⊔ m₂] =ᵐ[μ] μ[a | m] • g := by
  have hpull := condExp_smul_of_aestronglyMeasurable_right (m := m ⊔ m₂) hai
    (hai.smul_of_top_left hgb) (hg.mono le_sup_right)
  filter_upwards [hpull, h.condExp_sup_eq hm h₁ h₂ ha] with ω hω₁ hω₂
  rw [hω₁, Pi.smul_apply', Pi.smul_apply', hω₂]

/-- **Conditioning a product with an independent bounded factor.** Let `m ≤ m₁`, let `a` be
integrable and `m₁`-measurable, and let `g` be bounded and measurable for a σ-algebra `m₂`
independent of `m₁`. Then `E[a • g | m] = E[a | m] • E g`. -/
theorem condExp_smul_eq [IsFiniteMeasure μ] (h : Indep m₁ m₂ μ) (hm : m ≤ m₁) (h₁ : m₁ ≤ mΩ)
    (h₂ : m₂ ≤ mΩ) (ha : AEStronglyMeasurable[m₁] a μ) (hai : Integrable a μ)
    (hg : AEStronglyMeasurable[m₂] g μ) (hgb : MemLp g ⊤ μ) :
    μ[a • g | m] =ᵐ[μ] fun ω => μ[a | m] ω • ∫ x, g x ∂μ := by
  have hmΩ : m ≤ mΩ := hm.trans h₁
  -- Condition first on `m ⊔ m₂`, where `g` is known, then on `m`, which is independent of `g`.
  have htower := condExp_condExp_of_le (μ := μ) (f := a • g) le_sup_left (sup_le hmΩ h₂)
  have hsup := condExp_congr_ae (m := m) (h.condExp_smul_sup_eq hm h₁ h₂ ha hai hg hgb)
  have hpull := condExp_smul_of_aestronglyMeasurable_left (m := m) (f := μ[a | m])
    stronglyMeasurable_condExp.aestronglyMeasurable (integrable_condExp.smul_of_top_left hgb)
    (hgb.integrable le_top)
  have hindg : μ[g | m] =ᵐ[μ] fun _ => ∫ x, g x ∂μ :=
    (indep_of_indep_of_le_right h.symm hm).condExp_ae_eq_integral hmΩ hg
  filter_upwards [htower, hsup, hpull, hindg] with ω hω₁ hω₂ hω₃ hω₄
  rw [← hω₁, hω₂, hω₃, Pi.smul_apply', hω₄]

/-- **The conditional difference revealing an independent factor.** Under the hypotheses of
`ProbabilityTheory.Indep.condExp_smul_eq`, adjoining `m₂` to `m` changes the conditional
expectation of `a • g` by `E[a | m] • (g - E g)`. -/
theorem condExp_smul_sup_sub_eq [IsFiniteMeasure μ] (h : Indep m₁ m₂ μ) (hm : m ≤ m₁)
    (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) (ha : AEStronglyMeasurable[m₁] a μ) (hai : Integrable a μ)
    (hg : AEStronglyMeasurable[m₂] g μ) (hgb : MemLp g ⊤ μ) :
    μ[a • g | m ⊔ m₂] - μ[a • g | m] =ᵐ[μ] fun ω => μ[a | m] ω • (g ω - ∫ x, g x ∂μ) := by
  filter_upwards [h.condExp_smul_sup_eq hm h₁ h₂ ha hai hg hgb,
    h.condExp_smul_eq hm h₁ h₂ ha hai hg hgb] with ω hω₁ hω₂
  rw [Pi.sub_apply, hω₁, hω₂, Pi.smul_apply', smul_sub]

end Smul

end ProbabilityTheory.Indep

namespace ProbabilityTheory.Indep

variable {Ω E F G : Type*} {m n m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Conditioning a bilinear product of independent observables on separate sub-σ-algebras
factors into the bilinear product of the two conditional expectations. Both observables
are integrable when the measure is finite. For infinite total mass, only the first must be
integrable: independence forces it to vanish almost everywhere. -/
theorem condExp_bilin_sup_eq (h : Indep m₁ m₂ μ) (hm : m ≤ m₁) (hn : n ≤ m₂)
    (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) (B : E →L[ℝ] F →L[ℝ] G)
    {f : Ω → E} {g : Ω → F} (hf : AEStronglyMeasurable[m₁] f μ) (hfi : Integrable f μ)
    (hg : AEStronglyMeasurable[m₂] g μ) (hgi : IsFiniteMeasure μ → Integrable g μ) :
    μ[fun ω ↦ B (f ω) (g ω) | m ⊔ n] =ᵐ[μ]
      fun ω ↦ B (μ[f | m] ω) (μ[g | n] ω) := by
  by_cases hμ : μ Set.univ = ∞
  · have hf0 := h.ae_eq_zero_of_measure_univ_eq_top hμ hfi hf
    have hfg0 : (fun ω ↦ B (f ω) (g ω)) =ᵐ[μ] 0 :=
      hf0.mono fun ω hω ↦ by simp [hω]
    filter_upwards [condExp_congr_ae (m := m ⊔ n) hfg0,
      condExp_congr_ae (m := m) hf0] with ω hp hfω
    simp only [condExp_zero, Pi.zero_apply] at hp hfω
    rw [hp, hfω]
    simp
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hμ⟩
  have hgi := hgi inferInstance
  borelize E F
  have hindep (u : Ω → E) (hu : AEStronglyMeasurable[m₁] u μ) : IndepFun u g μ := by
    exact ((IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le h
      hu.stronglyMeasurable_mk.measurable.comap_le
      hg.stronglyMeasurable_mk.measurable.comap_le)).congr hu.ae_eq_mk.symm hg.ae_eq_mk.symm
  have hfg := (hindep f hf).integrable_bilin hfi hgi B
  have hcg := (hindep μ[f | m]
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono hm)).integrable_bilin
      integrable_condExp hgi B
  have hbig : μ[fun ω ↦ B (f ω) (g ω) | m ⊔ m₂] =ᵐ[μ]
      fun ω ↦ B (μ[f | m] ω) (g ω) := by
    filter_upwards [condExp_bilin_of_aestronglyMeasurable_right (m := m ⊔ m₂) B
      (hg.mono le_sup_right) hfg hfi, h.condExp_sup_eq hm h₁ h₂ hf] with ω hp hc
    rw [hp, hc]
  have hsmall : μ[g | m ⊔ n] =ᵐ[μ] μ[g | n] := by
    rw [sup_comm]
    exact (indep_of_indep_of_le_right h.symm hm).condExp_sup_eq hn h₂ (hm.trans h₁) hg
  have htower := condExp_condExp_of_le (μ := μ) (f := fun ω ↦ B (f ω) (g ω))
    (sup_le_sup_left hn m) (sup_le (hm.trans h₁) h₂)
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (m := m ⊔ n) B
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono le_sup_left) hcg
    hgi
  filter_upwards [htower, condExp_congr_ae (m := m ⊔ n) hbig, hpull, hsmall]
    with ω ht hb hp hs
  rw [← ht, hb, hp, hs]

end ProbabilityTheory.Indep
