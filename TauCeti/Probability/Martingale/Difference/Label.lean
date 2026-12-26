/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Probability.Process.Filtration.Interleave
public import TauCeti.Probability.Process.Filtration.Comap
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.Normed.Lp.UnitVector
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.UnitVector
import TauCeti.MeasureTheory.Integral.Bochner.UnitVector
import TauCeti.MeasureTheory.MeasurableSpace.Discrete
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Martingale.MaximalInequality.DualSharpness
import TauCeti.Probability.Process.Filtration.Comp
import TauCeti.Probability.ProductMeasure.Prod

/-!
# Fresh uniform labels turn conditional expectations into conditional differences in `ℓ¹`

Let `ℱ` be a filtration indexed by `ℕ` on a probability space and let `aⱼ` be integrable real
functions. After each level `ℱ j`, reveal a fresh label `Uⱼ`, uniform on `N` points and
independent of everything else, and replace the scalar input `aⱼ` by the `ℓ¹`-valued input
`uⱼ = aⱼ e_(Uⱼ)`, where `e_k` is the `k`-th unit vector. At the step revealing `Uⱼ` the
conditional difference of `uⱼ` is `E[aⱼ | ℱ j] (e_(Uⱼ) - N⁻¹ ∑ₖ eₖ)`, whose norm is
`(2 - 2 / N) |E[aⱼ | ℱ j]|`, while `‖uⱼ‖ = |aⱼ|`. Hence, in every `Lʳ` norm,

`‖∑ⱼ ‖Δⱼ uⱼ‖‖ᵣ = (2 - 2 / N) ‖∑ⱼ |E[aⱼ | ℱ j]|‖ᵣ` and `‖∑ⱼ ‖uⱼ‖‖ᵣ = ‖∑ⱼ |aⱼ|‖ᵣ`,

where `Δⱼ` is the conditional difference at the revealing step. For nonnegative `aⱼ` this
transfers every lower bound `K` for the dual Doob inequality `‖∑ⱼ E[aⱼ | ℱ j]‖ᵣ ≤ K ‖∑ⱼ aⱼ‖ᵣ`
to the lower bound `(2 - 2 / N) K` for the conditional difference projection on `Lʳ(ℓ¹)`. At
`r = 1` the dual Doob constant is one, and this gives the sharpness of the factor `2` there.

The dual Doob constant `r` is sharp on finite dyadic levels of `[0, 1]`
(`TauCeti.unitInterval.exists_real_binary_dual_doob_counterexample`). The labelled test built from
a scalar test on a finite partition only involves finitely many labels, so it can be pushed forward
to a finite probability space. Letting `N` grow shows that the bound `2 r` for the conditional
difference projection on `Lʳ(ℓ¹)` is sharp for every `1 ≤ r < ∞`, already on finite probability
spaces.

## Main declarations

* `MeasureTheory.Filtration.ae_sum_eNorm_condExp_interleave_lp_single_sub_eq`: the conditional
  differences of the labelled inputs, pointwise.
* `MeasureTheory.Filtration.eLpNorm_sum_eNorm_condExp_interleave_lp_single_sub_eq`: their mixed
  `Lʳ(ℓ¹)` norms.
* `MeasureTheory.Filtration.exists_eLpNorm_sum_eNorm_condExp_sub_eq`: for every scalar test on a
  probability space there are a probability measure on `Ω × (ℕ → Fin N)`, a filtration and
  `ℓ¹`-valued inputs satisfying both identities, with the conditional differences taken between
  consecutive levels.
* `MeasureTheory.Filtration.exists_fin_eLpNorm_sum_eNorm_condExp_sub_eq`: the same for a scalar
  test whose levels and inputs factor through a map to a finite space, now on some `Fin M`.
* `TauCeti.exists_mul_eLpNorm_lt_eLpNorm_condExp_sub_condExp`: no bound below `2` holds for the
  conditional difference projection on `L¹(ℓ¹)`, already for one step.
* `TauCeti.exists_mul_eLpNorm_sum_lt_eLpNorm_sum_condExp_sub_condExp`: for `1 ≤ r < ∞` no bound
  below `2 r` holds for the conditional difference projection on `Lʳ(ℓ¹)`, already on finite
  probability spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.5.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace MeasureTheory.Filtration

/-! ### Labelled inputs on an interleaved filtration -/

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {𝓛 : ℕ → MeasurableSpace Ω} {h𝓛 : ∀ i, 𝓛 i ≤ m₀} {a : ℕ → Ω → ℝ} {N : ℕ} {U : ℕ → Ω → Fin N}

/-- **Conditional differences of labelled inputs.** Let `ℬ` contain the levels `ℱ j` with
`j ∈ s`, let `ℬ, 𝓛 0, 𝓛 1, …` be independent, and for `j ∈ s` let the label `U j` be
`𝓛 j`-measurable and uniform on `Fin N`. For integrable `ℬ`-measurable scalars `a j`, the
conditional differences of the inputs `a j • e_(U j)` at the steps of the interleaved filtration
that reveal the labels satisfy, almost everywhere,

`∑_(j ∈ s) ‖Δⱼ (a j • e_(U j))‖ = (2 - 2 / N) ∑_(j ∈ s) |E[a j | ℱ j]|`. -/
theorem ae_sum_eNorm_condExp_interleave_lp_single_sub_eq {s : Finset ℕ}
    {ℬ : MeasurableSpace Ω} (hℬ : ℬ ≤ m₀) (hℱ : ∀ j ∈ s, ℱ j ≤ ℬ)
    (hind : iIndep (fun o : Option ℕ => o.elim ℬ 𝓛) μ)
    (ha : ∀ j ∈ s, AEStronglyMeasurable[ℬ] (a j) μ) (hai : ∀ j ∈ s, Integrable (a j) μ)
    (hU : ∀ j ∈ s, Measurable[𝓛 j] (U j)) (hlaw : ∀ j ∈ s, ∀ k, μ (U j ⁻¹' {k}) = (N : ℝ≥0∞)⁻¹)
    {u : ℕ → Ω → lp (fun _ : ℕ => ℝ) 1}
    (hu : ∀ j ∈ s, ∀ x, u j x = a j x • lp.single 1 (U j x : ℕ) 1) :
    ∀ᵐ ω ∂μ, ∑ j ∈ s, ‖μ[u j | ℱ.interleave 𝓛 h𝓛 (2 * j + 1)] ω -
        μ[u j | ℱ.interleave 𝓛 h𝓛 (2 * j)] ω‖ₑ =
      ENNReal.ofReal (2 - 2 / N) * ∑ j ∈ s, ‖μ[a j | ℱ j] ω‖ₑ := by
  have := hind.isProbabilityMeasure
  have hstep (j : ℕ) (hj : j ∈ s) : ∀ᵐ ω ∂μ,
      ‖μ[u j | ℱ.interleave 𝓛 h𝓛 (2 * j + 1)] ω - μ[u j | ℱ.interleave 𝓛 h𝓛 (2 * j)] ω‖ₑ =
        ENNReal.ofReal (2 - 2 / N) * ‖μ[a j | ℱ j] ω‖ₑ := by
    have hu' : u j = a j • fun x => (lp.single 1 (U j x : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1) :=
      funext (hu j hj)
    rw [hu']
    have hUj : Measurable[𝓛 j] fun x => (U j x : ℕ) := Measurable.of_discrete.comp (hU j hj)
    filter_upwards [condExp_interleave_sub_ae_eq hℬ (hℱ j hj) hind (ha j hj) (hai j hj)
      (hUj.stronglyMeasurable_lp_single (p := 1) (1 : ℝ)).aestronglyMeasurable
      ((hUj.mono (h𝓛 j) le_rfl).memLp_top_lp_single (p := 1) (1 : ℝ))] with ω hω
    simp only [Pi.sub_apply] at hω
    rw [hω, ((hU j hj).mono (h𝓛 j) le_rfl).integral_lp_single_of_measure_preimage_singleton
      (hlaw j hj),
      TauCeti.eNorm_smul_lp_single_sub_smul_sum_lp_single (U j ω).isLt]
  filter_upwards [(Filter.eventually_all_finset s).2 hstep] with ω hω
  rw [mul_sum]
  exact sum_congr rfl hω

/-- **Mixed norms of the conditional differences of labelled inputs.** Under the hypotheses of
`MeasureTheory.Filtration.ae_sum_eNorm_condExp_interleave_lp_single_sub_eq`, in every `Lʳ`
norm the conditional differences of the labelled inputs are `2 - 2 / N` times the conditional
expectations of the scalar inputs. -/
theorem eLpNorm_sum_eNorm_condExp_interleave_lp_single_sub_eq {s : Finset ℕ}
    {ℬ : MeasurableSpace Ω} (hℬ : ℬ ≤ m₀) (hℱ : ∀ j ∈ s, ℱ j ≤ ℬ)
    (hind : iIndep (fun o : Option ℕ => o.elim ℬ 𝓛) μ)
    (ha : ∀ j ∈ s, AEStronglyMeasurable[ℬ] (a j) μ) (hai : ∀ j ∈ s, Integrable (a j) μ)
    (hU : ∀ j ∈ s, Measurable[𝓛 j] (U j)) (hlaw : ∀ j ∈ s, ∀ k, μ (U j ⁻¹' {k}) = (N : ℝ≥0∞)⁻¹)
    {u : ℕ → Ω → lp (fun _ : ℕ => ℝ) 1}
    (hu : ∀ j ∈ s, ∀ x, u j x = a j x • lp.single 1 (U j x : ℕ) 1) (r : ℝ≥0∞) :
    eLpNorm (fun ω => ∑ j ∈ s, ‖μ[u j | ℱ.interleave 𝓛 h𝓛 (2 * j + 1)] ω -
        μ[u j | ℱ.interleave 𝓛 h𝓛 (2 * j)] ω‖ₑ) r μ =
      ENNReal.ofReal (2 - 2 / N) * eLpNorm (fun ω => ∑ j ∈ s, ‖μ[a j | ℱ j] ω‖ₑ) r μ := by
  rw [eLpNorm_congr_ae (ae_sum_eNorm_condExp_interleave_lp_single_sub_eq hℬ hℱ hind ha hai hU
    hlaw hu)]
  exact eLpNorm_const_mul_ennreal
    (Finset.aemeasurable_fun_sum s fun j _ => integrable_condExp.1.eNorm).aestronglyMeasurable

/-! ### Realizing the labels on a product space -/

section Realization

open TauCeti

/-- The σ-algebra generated by the label `p.2 i` of a point `p` of `Ω × (ℕ → Fin N)`. -/
private abbrev labelLevel (N i : ℕ) : MeasurableSpace (Ω × (ℕ → Fin N)) :=
  (inferInstance : MeasurableSpace (Fin N)).comap fun p => p.2 i

private theorem labelLevel_le (N i : ℕ) :
    labelLevel (Ω := Ω) N i ≤ (inferInstance : MeasurableSpace (Ω × (ℕ → Fin N))) :=
  ((measurable_pi_apply i).comp measurable_snd).comap_le

/-- The product of `μ` with independent labels, uniform on `Fin N`. -/
private noncomputable abbrev labelMeasure (μ : Measure Ω) (N : ℕ) : Measure (Ω × (ℕ → Fin N)) :=
  μ.prod (Measure.infinitePi fun _ => uniformOn Set.univ)

/-- The labelled inputs: `a j p.1 • e_(p.2 j)` at the step `2 j` and `0` at the step `2 j + 1`. -/
private noncomputable def labelInput (a : ℕ → Ω → ℝ) (n : ℕ) (p : Ω × (ℕ → Fin N)) :
    lp (fun _ : ℕ => ℝ) 1 :=
  if Even n then a (n / 2) p.1 • lp.single 1 (p.2 (n / 2) : ℕ) 1 else 0

private theorem labelInput_two_mul (j : ℕ) :
    labelInput (N := N) a (2 * j) = fun p => a j p.1 • lp.single 1 (p.2 j : ℕ) 1 := by
  funext p
  simp [labelInput]

private theorem labelInput_two_mul_add_one (j : ℕ) : labelInput (N := N) a (2 * j + 1) = 0 := by
  funext p
  simp [labelInput]

private theorem integrable_labelInput [NeZero N] (ha : ∀ j, Integrable (a j) μ) (n : ℕ) :
    Integrable (labelInput (N := N) a n) (labelMeasure μ N) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [labelInput_two_mul]
    exact (measurePreserving_fst.integrable_comp_of_integrable (ha j)).smul_of_top_left
      ((Measurable.of_discrete.comp (by fun_prop)).memLp_top_lp_single 1)
  · rw [labelInput_two_mul_add_one]
    exact integrable_zero _ _ _

/-- The two identities of `MeasureTheory.Filtration.exists_eLpNorm_sum_eNorm_condExp_sub_eq` for
the explicit labelled test on `Ω × (ℕ → Fin N)`, with `K` scalar steps. -/
private theorem eLpNorm_labelInput_eq [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) {K : ℕ}
    (hai : ∀ j < K, Integrable (a j) μ) (N : ℕ) [NeZero N] (r : ℝ≥0∞) :
    eLpNorm (fun p => ∑ n ∈ range (2 * K),
        ‖(labelMeasure μ N)[labelInput a n |
            (ℱ.comap measurable_fst).interleave (labelLevel N) (labelLevel_le N) (n + 1)] p -
          (labelMeasure μ N)[labelInput a n |
            (ℱ.comap measurable_fst).interleave (labelLevel N) (labelLevel_le N) n] p‖ₑ)
        r (labelMeasure μ N) =
      ENNReal.ofReal (2 - 2 / N) * eLpNorm (fun ω => ∑ j ∈ range K, ‖μ[a j | ℱ j] ω‖ₑ) r μ ∧
    eLpNorm (fun p => ∑ n ∈ range (2 * K), ‖labelInput a n p‖ₑ) r (labelMeasure μ N) =
      eLpNorm (fun ω => ∑ j ∈ range K, ‖a j ω‖ₑ) r μ := by
  have hfst : MeasurePreserving Prod.fst (labelMeasure μ N) μ := measurePreserving_fst
  have hlaw (j : ℕ) (k : Fin N) :
      labelMeasure μ N ((fun p => p.2 j) ⁻¹' {k}) = (N : ℝ≥0∞)⁻¹ :=
    ((Probability.measurePreserving_eval_snd_prod_infinitePi (fun _ => uniformOn Set.univ) j)
      |>.measure_preimage (measurableSet_singleton k).nullMeasurableSet).trans
      (by simpa using Finset.uniformOn_coe_finset_apply_singleton (Finset.univ : Finset (Fin N)) k)
  have ha (j : ℕ) (hj : j ∈ range K) :
      AEStronglyMeasurable[m₀.comap Prod.fst] (fun p : Ω × (ℕ → Fin N) => a j p.1)
        (labelMeasure μ N) :=
    have hj := hai j (mem_range.1 hj)
    ⟨hj.1.mk _ ∘ Prod.fst, hj.1.stronglyMeasurable_mk.comp_measurable (comap_measurable _),
      hfst.quasiMeasurePreserving.ae_eq_comp hj.1.ae_eq_mk⟩
  refine ⟨?_, ?_⟩
  · simp only [sum_range_two_mul, labelInput_two_mul, labelInput_two_mul_add_one, condExp_zero,
      Pi.zero_apply, sub_zero, eNorm_zero, sum_const_zero, add_zero]
    rw [Filtration.eLpNorm_sum_eNorm_condExp_interleave_lp_single_sub_eq
      (ℱ := ℱ.comap measurable_fst) (ℬ := m₀.comap Prod.fst) measurable_fst.comap_le
      (fun j _ => (Filtration.comap_apply _ _ j).trans_le (MeasurableSpace.comap_mono (ℱ.le j)))
      (Probability.iIndep_comap_fst_comap_eval_prod_infinitePi fun _ => uniformOn Set.univ) ha
      (fun j hj => hfst.integrable_comp_of_integrable (hai j (mem_range.1 hj)))
      (fun j _ => comap_measurable _) (fun j _ => hlaw j) (fun _ _ _ => rfl) r]
    congr 1
    simp only [Filtration.comap_apply]
    rw [← eLpNorm_comp_measurePreserving (by fun_prop) hfst]
    refine eLpNorm_congr_ae ?_
    filter_upwards [(Filter.eventually_all_finset (range K)).2 fun j hj =>
      hfst.condExp_comap (ℱ.le j) (hai j (mem_range.1 hj)).1] with p hp
    exact sum_congr rfl fun j hj => by
      rw [← Function.comp_def (a j) Prod.fst]
      exact congrArg _ (hp j hj)
  · simp only [sum_range_two_mul, labelInput_two_mul, labelInput_two_mul_add_one, Pi.zero_apply,
      eNorm_zero, sum_const_zero, add_zero]
    rw [eLpNorm_sum_eNorm_smul_of_eNorm_eq_one (fun j (p : Ω × (ℕ → Fin N)) => a j p.1)
      fun j _ => .of_forall fun p => by simp, ← eLpNorm_comp_measurePreserving
        ((Finset.aemeasurable_fun_sum _ fun j hj =>
          (hai j (mem_range.1 hj)).1.aemeasurable.eNorm).aestronglyMeasurable) hfst,
      Function.comp_def]

/-- The levels of the labelled filtration up to time `2 K` are generated by any map `ρ` to a
discrete space through which the scalar levels `ℱ j`, `j ≤ K`, and the first `K` labels factor. -/
private theorem interleave_labelLevel_le_comap (ℱ : Filtration ℕ m₀) {γ : Type*}
    [mγ : MeasurableSpace γ] [DiscreteMeasurableSpace γ] {ρ : Ω × (ℕ → Fin N) → γ} {β : Type*}
    [mβ : MeasurableSpace β] {π : Ω → β} {K : ℕ} (hℱ : ∀ j ≤ K, ℱ j ≤ mβ.comap π)
    {g : γ → β} (hg : ∀ p, π p.1 = g (ρ p)) {U : ℕ → γ → Fin N}
    (hU : ∀ i < K, ∀ p, p.2 i = U i (ρ p)) {n : ℕ} (hn : n ≤ 2 * K) :
    (ℱ.comap measurable_fst).interleave (labelLevel N) (labelLevel_le N) n ≤ mγ.comap ρ := by
  -- A σ-algebra generated by a function of `ρ` lies below the one generated by `ρ`.
  refine Filtration.interleave_le_iff.2 ⟨?_, fun i hi => ?_⟩
  · rw [Filtration.comap_apply]
    refine (MeasurableSpace.comap_mono (hℱ (n / 2) (by omega))).trans ?_
    rw [MeasurableSpace.comap_comp, (funext hg : π ∘ Prod.fst = g ∘ ρ),
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  · rw [labelLevel, (funext (hU i (by omega)) : (fun p : Ω × (ℕ → Fin N) => p.2 i) = U i ∘ ρ),
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le

/-- **Every scalar test transfers to a labelled test.** Let `ℱ` be a filtration on a probability
space and `a j` integrable real functions. Then there are a probability measure `μ'` on
`Ω × (ℕ → Fin N)`, a filtration `𝒢` and integrable `ℓ¹`-valued inputs `vₙ` such that, for every
number `K` of scalar steps and every exponent `r`,

`‖∑_(n < 2 K) ‖Δₙ vₙ‖‖ᵣ = (2 - 2 / N) ‖∑_(j < K) |E[a j | ℱ j]|‖ᵣ` and
`‖∑_(n < 2 K) ‖vₙ‖‖ᵣ = ‖∑_(j < K) |a j|‖ᵣ`,

where `Δₙ v = E[v | 𝒢 (n + 1)] - E[v | 𝒢 n]` is the conditional difference between consecutive
levels of `𝒢`. For an explicit interleaved filtration and arbitrary finite sets of steps, see
`MeasureTheory.Filtration.eLpNorm_sum_eNorm_condExp_interleave_lp_single_sub_eq`; for a test on
a finite probability space, see
`MeasureTheory.Filtration.exists_fin_eLpNorm_sum_eNorm_condExp_sub_eq`. -/
theorem exists_eLpNorm_sum_eNorm_condExp_sub_eq [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀)
    (hai : ∀ j, Integrable (a j) μ) (N : ℕ) [NeZero N] :
    ∃ (μ' : Measure (Ω × (ℕ → Fin N)))
      (𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (Ω × (ℕ → Fin N))))
      (v : ℕ → Ω × (ℕ → Fin N) → lp (fun _ : ℕ => ℝ) 1), IsProbabilityMeasure μ' ∧
      (∀ n, Integrable (v n) μ') ∧ ∀ (K : ℕ) (r : ℝ≥0∞),
        eLpNorm (fun x => ∑ n ∈ range (2 * K), ‖μ'[v n | 𝒢 (n + 1)] x - μ'[v n | 𝒢 n] x‖ₑ) r μ' =
          ENNReal.ofReal (2 - 2 / N) * eLpNorm (fun ω => ∑ j ∈ range K, ‖μ[a j | ℱ j] ω‖ₑ) r μ ∧
        eLpNorm (fun x => ∑ n ∈ range (2 * K), ‖v n x‖ₑ) r μ' =
          eLpNorm (fun ω => ∑ j ∈ range K, ‖a j ω‖ₑ) r μ :=
  ⟨labelMeasure μ N, _, labelInput a, inferInstance, integrable_labelInput hai,
    fun _ r => eLpNorm_labelInput_eq ℱ (fun j _ => hai j) N r⟩

/-- **Scalar tests on a finite partition transfer to labelled tests on a finite space.** Let `ℱ`
be a filtration on a probability space whose levels `ℱ j`, `j ≤ K`, are generated by a map `π`
to a finite discrete space `β`, and let the scalar inputs be `φ j ∘ π`. Then there are a
probability measure `ν` on some `Fin M`, a filtration `𝒢` and `ℓ¹`-valued inputs `vₙ` such that,
for every exponent `r`,

`‖∑_(n < 2 K) ‖Δₙ vₙ‖‖ᵣ = (2 - 2 / N) ‖∑_(j < K) |E[φ j ∘ π | ℱ j]|‖ᵣ` and
`‖∑_(n < 2 K) ‖vₙ‖‖ᵣ = ‖∑_(j < K) |φ j ∘ π|‖ᵣ`,

where `Δₙ v = E[v | 𝒢 (n + 1)] - E[v | 𝒢 n]` is the conditional difference between consecutive
levels of `𝒢`. This is the finite-space form of
`MeasureTheory.Filtration.exists_eLpNorm_sum_eNorm_condExp_sub_eq`. -/
theorem exists_fin_eLpNorm_sum_eNorm_condExp_sub_eq [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {β : Type*} [MeasurableSpace β] [Finite β] [DiscreteMeasurableSpace β]
    {π : Ω → β} (hπ : Measurable π) {K : ℕ} (hℱ : ∀ j ≤ K, ℱ j ≤ MeasurableSpace.comap π ‹_›)
    (φ : ℕ → β → ℝ) (N : ℕ) [NeZero N] :
    ∃ (M : ℕ) (ν : Measure (Fin M)) (𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (Fin M)))
      (v : ℕ → Fin M → lp (fun _ : ℕ => ℝ) 1), IsProbabilityMeasure ν ∧ ∀ r : ℝ≥0∞,
        eLpNorm (fun x => ∑ n ∈ range (2 * K), ‖ν[v n | 𝒢 (n + 1)] x - ν[v n | 𝒢 n] x‖ₑ) r ν =
          ENNReal.ofReal (2 - 2 / N) *
            eLpNorm (fun ω => ∑ j ∈ range K, ‖μ[φ j ∘ π | ℱ j] ω‖ₑ) r μ ∧
        eLpNorm (fun x => ∑ n ∈ range (2 * K), ‖v n x‖ₑ) r ν =
          eLpNorm (fun ω => ∑ j ∈ range K, ‖φ j (π ω)‖ₑ) r μ := by
  -- Push the labelled test forward along `ρ p = (π p.1, (p.2 i)_(i < K))`, numbered by `Fin M`.
  set X := β × (Fin K → Fin N)
  set e := Finite.equivFin X
  let ρ : Ω × (ℕ → Fin N) → Fin (Nat.card X) := fun p => e (π p.1, fun i => p.2 i)
  have hρ : Measurable ρ := Measurable.of_discrete.comp
    ((hπ.comp measurable_fst).prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (i : ℕ)).comp measurable_snd))
  -- The levels up to time `2 K` are generated by `ρ`.
  set 𝒢₀ := (ℱ.comap measurable_fst).interleave (labelLevel N) (labelLevel_le N)
  have h𝒢₀ (n : ℕ) (hn : n ≤ 2 * K) :
      𝒢₀ n ≤ (inferInstance : MeasurableSpace (Fin (Nat.card X))).comap ρ :=
    interleave_labelLevel_le_comap ℱ hℱ (g := fun x => (e.symm x).1) (fun p => by simp [ρ])
      (U := fun i x => if h : i < K then (e.symm x).2 ⟨i, h⟩ else 0)
      (fun i hi p => by simp [ρ, hi]) hn
  obtain ⟨𝒢, h𝒢⟩ := (Filtration.exists_comap_eq_of_le_comap 𝒢₀ hρ h𝒢₀)
  set ν := (labelMeasure μ N).map ρ
  have hmp : MeasurePreserving ρ (labelMeasure μ N) ν := hρ.measurePreserving _
  -- The inputs on `Fin M` read off the scalar input and the label from the point of `X`.
  let v (n : ℕ) (x : Fin (Nat.card X)) : lp (fun _ : ℕ => ℝ) 1 :=
    if h : Even n ∧ n / 2 < K then
      φ (n / 2) (e.symm x).1 • lp.single 1 ((e.symm x).2 ⟨n / 2, h.2⟩ : ℕ) 1
    else 0
  have hv (n : ℕ) (hn : n < 2 * K) : v n ∘ ρ = labelInput (fun j => φ j ∘ π) n := by
    funext p
    by_cases h : Even n <;> simp [v, ρ, labelInput, h, show n / 2 < K by omega]
  have hcond (n m : ℕ) (hn : n < 2 * K) (hm : m ≤ 2 * K) :
      (labelMeasure μ N)[labelInput (fun j => φ j ∘ π) n | 𝒢₀ m] =ᵐ[labelMeasure μ N]
        ν[v n | 𝒢 m] ∘ ρ := by
    rw [← hv n hn, ← h𝒢 m hm, Filtration.comap_apply]
    exact hmp.condExp_comap (𝒢.le m) (StronglyMeasurable.of_discrete.aestronglyMeasurable)
  refine ⟨Nat.card X, ν, 𝒢, v, inferInstance, fun r => ?_⟩
  obtain ⟨h₁, h₂⟩ := eLpNorm_labelInput_eq (a := fun j => φ j ∘ π) ℱ
    (fun j _ => (Integrable.of_finite (μ := μ.map π)).comp_measurable hπ) N r
  refine ⟨?_, ?_⟩
  · rw [← h₁, ← eLpNorm_comp_measurePreserving Measurable.of_discrete.aestronglyMeasurable hmp]
    refine eLpNorm_congr_ae ?_
    filter_upwards [(Filter.eventually_all_finset (range (2 * K))).2 fun n hn =>
      (hcond n (n + 1) (mem_range.1 hn) (by have := mem_range.1 hn; omega)),
      (Filter.eventually_all_finset (range (2 * K))).2 fun n hn =>
      (hcond n n (mem_range.1 hn) (mem_range.1 hn).le)] with p hp₁ hp₂
    exact sum_congr rfl fun n hn => by rw [hp₁ n hn, hp₂ n hn]; rfl
  · refine (eLpNorm_comp_measurePreserving Measurable.of_discrete.aestronglyMeasurable
      hmp).symm.trans (Eq.trans ?_ h₂)
    congr 1
    funext p
    exact sum_congr rfl fun n hn => by
      rw [← hv n (mem_range.1 hn)]
      rfl

end Realization

end MeasureTheory.Filtration

namespace TauCeti

/-- **The factor `2` of the conditional difference projection on `L¹(ℓ¹)` is sharp.** For every
`C < 2` there are a probability measure `μ` on some `Fin N`, a filtration and an integrable
`ℓ¹`-valued function `u` whose conditional difference between the first two levels has `L¹`
norm larger than `C ‖u‖₁`. -/
theorem exists_mul_eLpNorm_lt_eLpNorm_condExp_sub_condExp {C : ℝ≥0∞} (hC : C < 2) :
    ∃ (N : ℕ) (μ : Measure (Fin N)) (𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (Fin N)))
      (u : Fin N → lp (fun _ : ℕ => ℝ) 1), IsProbabilityMeasure μ ∧ Integrable u μ ∧
      C * eLpNorm (fun x => ‖u x‖ₑ) 1 μ <
        eLpNorm (fun x => ‖μ[u | 𝒢 1] x - μ[u | 𝒢 0] x‖ₑ) 1 μ := by
  -- Choose `N + 1` points with `C < 2 - 2 / (N + 1)`.
  have hCt : C ≠ ∞ := (hC.trans ENNReal.ofNat_lt_top).ne
  have hC' : C.toReal < 2 := by
    simpa using (ENNReal.toReal_lt_toReal hCt ENNReal.ofNat_ne_top).2 hC
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (2 - C.toReal))
  have hNC : 2 / ((N + 1 : ℕ) : ℝ) < 2 - C.toReal := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by linarith)] at hN
    push_cast
    nlinarith
  have hlt : C < ENNReal.ofReal (2 - 2 / ((N + 1 : ℕ) : ℝ)) := by
    have h0 : 0 ≤ C.toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal hCt, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  -- The label is the point itself, uniform on `Fin (N + 1)` and revealed at level `1`; the input
  -- is the unit vector `e_x` at the point `x`.
  let μ : Measure (Fin (N + 1)) := uniformOn Set.univ
  let 𝒢 := (Filtration.const ℕ ⊥ bot_le :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin (N + 1)))).interleave
    (fun _ => inferInstance) fun _ => le_rfl
  let u : Fin (N + 1) → lp (fun _ : ℕ => ℝ) 1 := fun x => lp.single 1 (x : ℕ) 1
  have hU : Measurable fun x : Fin (N + 1) => (x : ℕ) := Measurable.of_discrete
  have hu : Integrable u μ := (hU.memLp_top_lp_single (1 : ℝ)).integrable le_top
  have h𝒢₀ : 𝒢 0 = ⊥ := le_bot_iff.1 (Filtration.interleave_le_iff (n := 0).2
    ⟨(Filtration.const_apply _).le, fun i hi => absurd hi (by omega)⟩)
  have h𝒢₁ : 𝒢 1 = (inferInstance : MeasurableSpace (Fin (N + 1))) :=
    le_antisymm (𝒢.le 1) (Filtration.le_interleave_of_lt (i := 0) (n := 1) (by omega))
  have hlaw (k : Fin (N + 1)) : μ ((fun x => x) ⁻¹' {k}) = ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simpa using Finset.uniformOn_coe_finset_apply_singleton (Finset.univ : Finset (Fin (N + 1))) k
  -- At level `1` the label is known; at level `0` only its mean `N⁻¹ ∑ eᵢ` is.
  have hdiff (x : Fin (N + 1)) : ‖μ[u | 𝒢 1] x - μ[u | 𝒢 0] x‖ₑ =
      ENNReal.ofReal (2 - 2 / ((N + 1 : ℕ) : ℝ)) := by
    rw [h𝒢₁, condExp_of_stronglyMeasurable le_rfl (hU.stronglyMeasurable_lp_single 1) hu, h𝒢₀,
      condExp_bot, Measurable.integral_lp_single_of_measure_preimage_singleton (U := fun x => x)
        measurable_id hlaw, ← ofReal_norm, norm_lp_single_sub_smul_sum_lp_single x.isLt]
  refine ⟨N + 1, μ, 𝒢, u, inferInstance, hu, ?_⟩
  simp only [hdiff, u, eNorm_lp_single, eNorm_one]
  rw [eLpNorm_const _ one_ne_zero (NeZero.ne μ), eLpNorm_const _ one_ne_zero (NeZero.ne μ),
    measure_univ]
  simpa using hlt

open scoped NNReal in
/-- Below `2 r`, with `r` finite, every constant is at most `(2 - 2 / L) c` for some `L ≥ 2`
and some `0 ≤ c < r`. -/
private theorem exists_le_ofReal_two_sub_two_div_mul {r : ℝ≥0∞} (hr' : r ≠ ∞) {C : ℝ≥0}
    (hC : (C : ℝ≥0∞) < 2 * r) : ∃ (c : ℝ) (L : ℕ), 0 ≤ c ∧ c < r.toReal ∧ 2 ≤ L ∧
      (C : ℝ≥0∞) ≤ ENNReal.ofReal (2 - 2 / L) * ENNReal.ofReal c := by
  have hC2 : (C : ℝ) < 2 * r.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (by finiteness)).2 hC
  have hd : 0 < r.toReal - C / 2 := by linarith
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * ((C / 2 + r.toReal) / 2) / (r.toReal - C / 2) + 2)
  have hL2 : (2 : ℝ) < L := by
    linarith [div_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((C / 2 + r.toReal) / 2)) hd.le]
  refine ⟨(C / 2 + r.toReal) / 2, L, by positivity, by linarith, by exact_mod_cast hL2.le, ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul
    (sub_nonneg.2 (((div_le_one (by linarith)).2 hL2.le).trans one_le_two))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₀ : 2 * ((C / 2 + r.toReal) / 2) / (r.toReal - C / 2) < L - 2 := by linarith
  have hL' : 2 * ((C / 2 + r.toReal) / 2) < (r.toReal - C / 2) * L := by
    nlinarith [(div_lt_iff₀ hd).1 h₀]
  rw [sub_mul, div_mul_eq_mul_div, le_sub_comm, div_le_iff₀ (by linarith)]
  nlinarith

open _root_.TauCeti.unitInterval _root_.unitInterval in
/-- The dyadic level `2 ^ K` of `[0, 1]` is generated by the number of the atom of a point, as a
point of a finite type. -/
private theorem exists_measurable_dyadicFiltration_le_comap (K : ℕ) :
    ∃ π : I → Fin (2 * 2 ^ K), Measurable π ∧
      dyadicFiltration (2 ^ K) ≤ (inferInstance : MeasurableSpace (Fin (2 * 2 ^ K))).comap π := by
  let π : I → Fin (2 * 2 ^ K) := fun x =>
    ⟨dyadicAtom (2 ^ K) x, (dyadicAtom_mem_Ico (by positivity) x).2⟩
  refine ⟨π, measurable_to_countable' fun k => ?_, ?_⟩
  · have : π ⁻¹' {k} = dyadicAtom (2 ^ K) ⁻¹' {(k : ℕ)} := by ext x; simp [π, Fin.ext_iff]
    rw [this]
    exact measurable_dyadicAtom _ (measurableSet_singleton _)
  · have hval : dyadicAtom (2 ^ K) = Fin.val ∘ π := rfl
    rw [dyadicFiltration_eq_comap_dyadicAtom, hval, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (MeasurableSpace.le_of_discrete _)

open _root_.TauCeti.unitInterval _root_.unitInterval in
open scoped NNReal in
/-- **The factor `2 r` of the conditional difference projection on `Lʳ(ℓ¹)` is sharp.** For
`1 ≤ r < ∞` and every `C < 2 r` there are a probability measure `μ` on some `Fin N`, a filtration
`F` and finitely many `ℓ¹`-valued functions `u j`, `j < k`, such that

`C ‖∑_(j < k) ‖u j‖‖ᵣ < ‖∑_(j < k) ‖E[u j | F (j + 1)] - E[u j | F j]‖‖ᵣ`.

So no bound below `2 r` holds for the map sending a finite sequence `(u j)` in `Lʳ(ℓ¹(ℓ¹))` to its
conditional differences `(E[u j | F (j + 1)] - E[u j | F j])`, even on finite probability
spaces. -/
theorem exists_mul_eLpNorm_sum_lt_eLpNorm_sum_condExp_sub_condExp {r : ℝ≥0∞} (hr : 1 ≤ r)
    (hr' : r ≠ ∞) {C : ℝ≥0} (hC : (C : ℝ≥0∞) < 2 * r) :
    ∃ (N k : ℕ) (μ : Measure (Fin N)) (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N)))
      (u : Fin k → Fin N → lp (fun _ : ℕ => ℝ) 1), IsProbabilityMeasure μ ∧
        (C : ℝ≥0∞) * eLpNorm (fun ω => ∑ j, ‖u j ω‖ₑ) r μ <
          eLpNorm (fun ω => ∑ j : Fin k, ‖μ[u j | F ((j : ℕ) + 1)] ω - μ[u j | F j] ω‖ₑ) r μ := by
  -- Label a dual Doob counterexample with constant `c` close to `r` on a finite dyadic level of
  -- `[0, 1]` by `L` fresh uniform labels, which multiplies its conditional expectations by
  -- `2 - 2 / L`. Choose `c < r` and `L ≥ 2` with `C ≤ (2 - 2 / L) c`.
  obtain ⟨c, L, hc0, hcr, hL, hCL⟩ := exists_le_ofReal_two_sub_two_div_mul hr' hC
  obtain ⟨K, a, ha, hlt⟩ := exists_real_binary_dual_doob_counterexample r.toReal
    (by simpa using ENNReal.toReal_mono hr' hr) c.toNNReal (by rwa [Real.coe_toNNReal _ hc0])
  rw [ENNReal.ofReal_toReal hr'] at hlt
  obtain ⟨π, hπ, hG⟩ := exists_measurable_dyadicFiltration_le_comap K
  -- The scalar test samples the dyadic filtration at the times `2 ^ j`.
  set ℱ := dyadicFiltration.comp (τ := fun j : ℕ => 2 ^ j) fun _ _ h =>
    Nat.pow_le_pow_right two_pos h
  have hℱ (j : ℕ) (hj : j ≤ K) :
      ℱ j ≤ (inferInstance : MeasurableSpace (Fin (2 * 2 ^ K))).comap π :=
    (Filtration.comp_apply _ _ j).trans_le
      ((dyadicFiltration.mono (Nat.pow_le_pow_right two_pos hj)).trans hG)
  -- The real inputs are functions of the atom.
  choose φ hφ using fun j => ((ha j).mono hG).exists_eq_measurable_comp
  have : NeZero L := ⟨by omega⟩
  obtain ⟨M, ν, 𝒢, v, hν, hv⟩ :=
    Filtration.exists_fin_eLpNorm_sum_eNorm_condExp_sub_eq (μ := volume) ℱ hπ hℱ φ L
  obtain ⟨h₁, h₂⟩ := hv r
  refine ⟨M, 2 * K, ν, 𝒢, fun n => v n, hν, ?_⟩
  have e₁ : (fun x => ∑ j : Fin (2 * K), ‖v j x‖ₑ) = fun x => ∑ n ∈ range (2 * K), ‖v n x‖ₑ :=
    funext fun x => Fin.sum_univ_eq_sum_range (fun n => ‖v n x‖ₑ) _
  have e₂ : (fun x => ∑ j : Fin (2 * K), ‖ν[v j | 𝒢 ((j : ℕ) + 1)] x - ν[v j | 𝒢 j] x‖ₑ) =
      fun x => ∑ n ∈ range (2 * K), ‖ν[v n | 𝒢 (n + 1)] x - ν[v n | 𝒢 n] x‖ₑ :=
    funext fun x => Fin.sum_univ_eq_sum_range (fun n => ‖ν[v n | 𝒢 (n + 1)] x - ν[v n | 𝒢 n] x‖ₑ) _
  have e₃ : (fun ω => ∑ j ∈ range K, ‖volume[φ j ∘ π | ℱ j] ω‖ₑ) =
      fun ω => ∑ j ∈ range K, ‖volume[φ j ∘ π | dyadicFiltration (2 ^ j)] ω‖ₑ :=
    funext fun ω => sum_congr rfl fun j _ =>
      congrArg (fun m => ‖volume[φ j ∘ π | m] ω‖ₑ) (Filtration.comp_apply _ _ j)
  rw [e₁, e₂, h₁, h₂, e₃]
  simp only [(hφ _).2, Function.comp_apply] at hlt
  have h0 : ENNReal.ofReal (2 - 2 / L) ≠ 0 := by
    refine (ENNReal.ofReal_pos.2 ?_).ne'
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    exact_mod_cast (by omega : 2 < 2 * L)
  calc (C : ℝ≥0∞) * eLpNorm (fun ω => ∑ j ∈ range K, ‖φ j (π ω)‖ₑ) r volume
      ≤ ENNReal.ofReal (2 - 2 / L) * ENNReal.ofReal c *
          eLpNorm (fun ω => ∑ j ∈ range K, ‖φ j (π ω)‖ₑ) r volume := by gcongr
    _ < _ := by
      rw [mul_assoc]
      exact ENNReal.mul_lt_mul_right h0 ENNReal.ofReal_ne_top hlt

end TauCeti
