/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Probability.Process.Filtration.Interleave
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.Normed.Lp.UnitVector
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.UnitVector
import TauCeti.MeasureTheory.Integral.Bochner.UnitVector
import TauCeti.Probability.Independence.InfinitePi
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

## Main declarations

* `MeasureTheory.Filtration.ae_sum_eNorm_condExp_interleave_lp_single_sub_eq`: the conditional
  differences of the labelled inputs, pointwise.
* `MeasureTheory.Filtration.eLpNorm_sum_eNorm_condExp_interleave_lp_single_sub_eq`: their mixed
  `Lʳ(ℓ¹)` norms.
* `TauCeti.exists_eLpNorm_sum_eNorm_condExp_sub_eq`: for every scalar test on a probability space
  there are a probability measure on `Ω × (ℕ → Fin N)`, a filtration and `ℓ¹`-valued inputs
  satisfying both identities, with the conditional differences taken between consecutive levels.
  The proof uses the product with independent uniform labels.
* `TauCeti.exists_mul_eLpNorm_lt_eLpNorm_condExp_sub_condExp`: no bound below `2` holds for the
  conditional difference projection on `L¹(ℓ¹)`.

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
      (TauCeti.stronglyMeasurable_lp_single hUj).aestronglyMeasurable
      (TauCeti.memLp_top_lp_single (hUj.mono (h𝓛 j) le_rfl))] with ω hω
    simp only [Pi.sub_apply] at hω
    rw [hω, TauCeti.integral_lp_single_of_measure_preimage_singleton
      ((hU j hj).mono (h𝓛 j) le_rfl) (hlaw j hj),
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

end MeasureTheory.Filtration

namespace TauCeti

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### Realizing the labels on a product space -/

/-- Under the uniform measure on `Fin N`, each point has mass `N⁻¹`. -/
private theorem uniformOn_univ_singleton_fin {N : ℕ} (k : Fin N) :
    (uniformOn Set.univ : Measure (Fin N)) {k} = (N : ℝ≥0∞)⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]

/-- **Every scalar test transfers to a labelled test.** Let `ℱ` be a filtration on a probability
space and `a j` integrable real functions. Then there are a probability measure `μ'` on
`Ω × (ℕ → Fin N)`, a filtration `𝒢` and integrable `ℓ¹`-valued inputs `vₙ` such that, for every
number `K` of scalar steps and every exponent `r`,

`‖∑_(n < 2 K) ‖Δₙ vₙ‖‖ᵣ = (2 - 2 / N) ‖∑_(j < K) |E[a j | ℱ j]|‖ᵣ` and
`‖∑_(n < 2 K) ‖vₙ‖‖ᵣ = ‖∑_(j < K) |a j|‖ᵣ`,

where `Δₙ v = E[v | 𝒢 (n + 1)] - E[v | 𝒢 n]` is the conditional difference between consecutive
levels of `𝒢`. The statement does not record the witnesses. The proof takes for `μ'` the product
of `μ` with infinitely many independent labels uniform on `Fin N`, for `𝒢` the filtration that
reveals the `j`-th label after level `j` of `ℱ`, and for `v (2 * j)` the input `a j • e_(U j)`
and `v (2 * j + 1) = 0`. For arbitrary finite sets of steps, see
`MeasureTheory.Filtration.eLpNorm_sum_eNorm_condExp_interleave_lp_single_sub_eq`. -/
theorem exists_eLpNorm_sum_eNorm_condExp_sub_eq [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀)
    {a : ℕ → Ω → ℝ} (hai : ∀ j, Integrable (a j) μ) (N : ℕ) [NeZero N] :
    ∃ (μ' : Measure (Ω × (ℕ → Fin N)))
      (𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (Ω × (ℕ → Fin N))))
      (v : ℕ → Ω × (ℕ → Fin N) → lp (fun _ : ℕ => ℝ) 1), IsProbabilityMeasure μ' ∧
      (∀ n, Integrable (v n) μ') ∧ ∀ (K : ℕ) (r : ℝ≥0∞),
        eLpNorm (fun x => ∑ n ∈ range (2 * K), ‖μ'[v n | 𝒢 (n + 1)] x - μ'[v n | 𝒢 n] x‖ₑ) r μ' =
          ENNReal.ofReal (2 - 2 / N) * eLpNorm (fun ω => ∑ j ∈ range K, ‖μ[a j | ℱ j] ω‖ₑ) r μ ∧
        eLpNorm (fun x => ∑ n ∈ range (2 * K), ‖v n x‖ₑ) r μ' =
          eLpNorm (fun ω => ∑ j ∈ range K, ‖a j ω‖ₑ) r μ := by
  set ν₀ : Measure (Fin N) := uniformOn Set.univ
  set μ' := μ.prod (Measure.infinitePi fun _ : ℕ => ν₀)
  have hfst : MeasurePreserving Prod.fst μ' μ := measurePreserving_fst
  let ℱ' : Filtration ℕ (inferInstance : MeasurableSpace (Ω × (ℕ → Fin N))) :=
    { seq := fun j => (ℱ j).comap Prod.fst
      mono' := fun _ _ hij => MeasurableSpace.comap_mono (ℱ.mono hij)
      le' := fun j => (MeasurableSpace.comap_mono (ℱ.le j)).trans measurable_fst.comap_le }
  have hℱ' (j : ℕ) : ℱ' j = (ℱ j).comap Prod.fst := rfl
  have h𝓛 (i : ℕ) : (inferInstance : MeasurableSpace (Fin N)).comap
      (fun p : Ω × (ℕ → Fin N) => p.2 i) ≤ (inferInstance : MeasurableSpace (Ω × (ℕ → Fin N))) :=
    ((measurable_pi_apply i).comp measurable_snd).comap_le
  have hlaw (j : ℕ) (k : Fin N) : μ' ((fun p : Ω × (ℕ → Fin N) => p.2 j) ⁻¹' {k}) =
      (N : ℝ≥0∞)⁻¹ :=
    ((Probability.measurePreserving_eval_snd_prod_infinitePi (fun _ => ν₀) j).measure_preimage
      (measurableSet_singleton k).nullMeasurableSet).trans (uniformOn_univ_singleton_fin k)
  have ha (j : ℕ) : AEStronglyMeasurable[m₀.comap Prod.fst] (fun x : Ω × (ℕ → Fin N) => a j x.1)
      μ' := ⟨(hai j).1.mk _ ∘ Prod.fst,
    (hai j).1.stronglyMeasurable_mk.comp_measurable (comap_measurable _),
    hfst.quasiMeasurePreserving.ae_eq_comp (hai j).1.ae_eq_mk⟩
  -- The labelled inputs, at the even steps, with zero input at the odd steps.
  let u (j : ℕ) (x : Ω × (ℕ → Fin N)) : lp (fun _ : ℕ => ℝ) 1 :=
    a j x.1 • lp.single 1 (x.2 j : ℕ) 1
  have hint (j : ℕ) : Integrable (u j) μ' :=
    (hfst.integrable_comp_of_integrable (hai j)).smul_of_top_left
      (memLp_top_lp_single (Measurable.of_discrete.comp (by fun_prop)))
  let v (n : ℕ) : Ω × (ℕ → Fin N) → lp (fun _ : ℕ => ℝ) 1 := if Even n then u (n / 2) else 0
  have hv_even (j : ℕ) : v (2 * j) = u j := by simp [v]
  have hv_odd (j : ℕ) : v (2 * j + 1) = 0 := by simp [v]
  have hvint (n : ℕ) : Integrable (v n) μ' := by by_cases h : Even n <;> simp [v, h, hint]
  refine ⟨μ', ℱ'.interleave _ h𝓛, v, inferInstance, hvint, fun K r => ⟨?_, ?_⟩⟩
  · simp only [sum_range_two_mul, hv_even, hv_odd, condExp_zero, Pi.zero_apply, sub_zero,
      eNorm_zero, sum_const_zero, add_zero]
    rw [Filtration.eLpNorm_sum_eNorm_condExp_interleave_lp_single_sub_eq (ℬ := m₀.comap Prod.fst)
      measurable_fst.comap_le (fun j _ => (hℱ' j).trans_le (MeasurableSpace.comap_mono (ℱ.le j)))
      (Probability.iIndep_comap_fst_comap_eval_prod_infinitePi fun _ => ν₀) (fun j _ => ha j)
      (fun j _ => hfst.integrable_comp_of_integrable (hai j))
      (fun j _ => comap_measurable _) (fun j _ => hlaw j) (fun _ _ _ => rfl) r]
    congr 1
    simp only [hℱ']
    rw [← eLpNorm_comp_measurePreserving (by fun_prop) hfst]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun j => hfst.condExp_comap (ℱ.le j) (hai j).1] with x hx
    exact sum_congr rfl fun j _ => by
      rw [← Function.comp_def (a j) Prod.fst]
      exact congrArg _ (hx j)
  · simp only [sum_range_two_mul, hv_even, hv_odd, Pi.zero_apply, eNorm_zero, sum_const_zero,
      add_zero, u]
    rw [eLpNorm_sum_eNorm_smul_of_eNorm_eq_one (fun j (x : Ω × (ℕ → Fin N)) => a j x.1)
      fun j _ => .of_forall fun x => eNorm_lp_single_one (x.2 j),
      ← eLpNorm_comp_measurePreserving (by fun_prop) hfst, Function.comp_def]

/-- **The factor `2` of the conditional difference projection on `L¹(ℓ¹)` is sharp.** For every
`C < 2` there are a probability measure `μ` on some `Fin N`, a filtration and an integrable
`ℓ¹`-valued function `u` whose conditional difference between the first two levels has `L¹`
norm larger than `C ‖u‖₁`. The witness is the uniform measure on `N` points with
`2 - 2 / N > C`, the filtration that reveals the point at level `1`, and the unit vector `e_x` at
the point `x`. -/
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
  -- The label is the point itself, uniform on `Fin (N + 1)` and revealed at level `1`.
  let μ : Measure (Fin (N + 1)) := uniformOn Set.univ
  let 𝒢 := (Filtration.const ℕ ⊥ bot_le :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin (N + 1)))).interleave
    (fun _ => inferInstance) fun _ => le_rfl
  let u : Fin (N + 1) → lp (fun _ : ℕ => ℝ) 1 := fun x => lp.single 1 (x : ℕ) 1
  have hU : Measurable fun x : Fin (N + 1) => (x : ℕ) := Measurable.of_discrete
  have hu : Integrable u μ := (memLp_top_lp_single hU).integrable le_top
  have h𝒢₀ : 𝒢 0 = ⊥ := le_bot_iff.1 (Filtration.interleave_le_iff (n := 0).2
    ⟨(Filtration.const_apply _).le, fun i hi => absurd hi (by omega)⟩)
  have h𝒢₁ : 𝒢 1 = (inferInstance : MeasurableSpace (Fin (N + 1))) :=
    le_antisymm (𝒢.le 1) (Filtration.le_interleave_of_lt (i := 0) (n := 1) (by omega))
  have hlaw (k : Fin (N + 1)) : μ ((fun x => x) ⁻¹' {k}) = ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [Set.preimage_id', uniformOn_univ_singleton_fin]
  -- At level `1` the label is known; at level `0` only its mean `N⁻¹ ∑ eᵢ` is.
  have hdiff (x : Fin (N + 1)) : ‖μ[u | 𝒢 1] x - μ[u | 𝒢 0] x‖ₑ =
      ENNReal.ofReal (2 - 2 / ((N + 1 : ℕ) : ℝ)) := by
    rw [h𝒢₁, condExp_of_stronglyMeasurable le_rfl (stronglyMeasurable_lp_single hU) hu, h𝒢₀,
      condExp_bot, integral_lp_single_of_measure_preimage_singleton (U := fun x => x)
        measurable_id hlaw, ← ofReal_norm, norm_lp_single_sub_smul_sum_lp_single x.isLt]
  refine ⟨N + 1, μ, 𝒢, u, inferInstance, hu, ?_⟩
  simp only [hdiff, u, eNorm_lp_single_one]
  rw [eLpNorm_const _ one_ne_zero (NeZero.ne μ), eLpNorm_const _ one_ne_zero (NeZero.ne μ),
    measure_univ]
  simpa using hlt

end TauCeti
