/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Process.Filtration.Interleave
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving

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

* `TauCeti.norm_lp_single_sub_smul_sum_lp_single`: the `ℓ¹` distance between a unit vector and
  the uniform distribution on `N` coordinates is `2 - 2 / N`.
* `MeasureTheory.Filtration.ae_sum_eNorm_condExp_interleave_lp_single_sub_eq`: the conditional
  differences of the labelled inputs, pointwise.
* `MeasureTheory.Filtration.eLpNorm_sum_eNorm_condExp_interleave_lp_single_sub_eq`,
  `TauCeti.eLpNorm_sum_eNorm_smul_lp_single_eq`: their mixed `Lʳ(ℓ¹)` norms.
* `TauCeti.exists_eLpNorm_sum_eNorm_condExp_sub_eq`: every scalar test on a probability space
  transfers to a labelled test on its product with independent uniform labels.
* `TauCeti.exists_mul_eLpNorm_lt_eLpNorm_condExp_sub_condExp`: no bound below `2` holds for the
  conditional difference projection on `L¹(ℓ¹)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.5.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace TauCeti

/-! ### Unit vectors of `ℓ¹` -/

/-- Centring a unit vector of `ℓ¹` at the uniform distribution on the first `N` coordinates
moves it by `2 - 2 / N`. -/
theorem norm_lp_single_sub_smul_sum_lp_single {N k : ℕ} (hk : k < N) :
    ‖lp.single 1 k (1 : ℝ) - (N : ℝ)⁻¹ • ∑ i ∈ range N, lp.single 1 i (1 : ℝ)‖ =
      2 - 2 / N := by
  set w : ℕ → ℝ := fun i => (if i = k then 1 else 0) - (N : ℝ)⁻¹
  have hrepr : lp.single 1 k (1 : ℝ) - (N : ℝ)⁻¹ • ∑ i ∈ range N, lp.single 1 i (1 : ℝ) =
      ∑ i ∈ range N, lp.single 1 i (w i) := by
    simp only [w, lp.single_sub, sum_sub_distrib, smul_sum, ← lp.single_smul, smul_eq_mul,
      mul_one]
    congr 1
    rw [sum_eq_single_of_mem k (mem_range.2 hk) fun i _ hik => by simp [hik]]
    simp
  have h := lp.norm_sum_single (E := fun _ : ℕ => ℝ) (p := 1) (by simp) w (range N)
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at h
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  -- `|δᵢₖ - 1/N| = δᵢₖ + 1/N - 2 δᵢₖ / N` since `δᵢₖ ∈ {0, 1}` and `1/N ≤ 1`.
  have habs (i : ℕ) : |w i| = (if i = k then 1 else 0) + (N : ℝ)⁻¹ -
      2 * ((N : ℝ)⁻¹ * if i = k then 1 else 0) := by
    have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
    simp only [w]
    split_ifs
    · rw [abs_of_nonneg (by linarith)]
      ring
    · rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      ring
  rw [hrepr, h]
  simp_rw [habs]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_eq' (range N) k]
  simp only [mem_range.2 hk, ↓reduceIte, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

/-- The expectation of the unit vector at a uniformly distributed label is the uniform
distribution on the first `N` coordinates. -/
theorem integral_lp_single_of_measure_preimage_singleton {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ} {U : Ω → Fin N} (hU : Measurable U)
    (hlaw : ∀ k, μ (U ⁻¹' {k}) = (N : ℝ≥0∞)⁻¹) :
    ∫ ω, (lp.single 1 (U ω : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1) ∂μ =
      (N : ℝ)⁻¹ • ∑ i ∈ range N, lp.single 1 i (1 : ℝ) := by
  have hmap := integral_map (μ := μ) hU.aemeasurable
    (f := fun k : Fin N => (lp.single 1 (k : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1)) (.of_discrete)
  rw [← hmap, integral_fintype .of_finite]
  simp_rw [measureReal_def, Measure.map_apply hU (measurableSet_singleton _), hlaw,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← smul_sum, Fin.sum_univ_eq_sum_range (fun i => lp.single 1 i (1 : ℝ))]

end TauCeti

namespace MeasureTheory.Filtration

/-! ### Labelled inputs on an interleaved filtration -/

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {𝓛 : ℕ → MeasurableSpace Ω} {h𝓛 : ∀ i, 𝓛 i ≤ m₀} {a : ℕ → Ω → ℝ} {N : ℕ} {U : ℕ → Ω → Fin N}

/-- The sum of the norms of finitely many conditional expectations along `ℱ` is measurable. -/
private theorem aestronglyMeasurable_sum_eNorm_condExp (s : Finset ℕ) :
    AEStronglyMeasurable (fun ω => ∑ j ∈ s, ‖μ[a j | ℱ j] ω‖ₑ) μ :=
  (Finset.measurable_sum s fun j _ =>
    (stronglyMeasurable_condExp.mono (ℱ.le j)).measurable.eNorm).aestronglyMeasurable

/-- **Conditional differences of labelled inputs.** Let `ℬ` contain every level of `ℱ`, let
`ℬ, 𝓛 0, 𝓛 1, …` be independent, and let the label `U j` be `𝓛 j`-measurable and uniform on
`Fin N`. For integrable `ℬ`-measurable scalars `a j`, the conditional differences of the inputs
`a j • e_(U j)` at the steps of the interleaved filtration that reveal the labels satisfy,
almost everywhere,

`∑ⱼ ‖Δⱼ (a j • e_(U j))‖ = (2 - 2 / N) ∑ⱼ |E[a j | ℱ j]|`. -/
theorem ae_sum_eNorm_condExp_interleave_lp_single_sub_eq
    {ℬ : MeasurableSpace Ω} (hℬ : ℬ ≤ m₀) (hℱ : ∀ j, ℱ j ≤ ℬ)
    (hind : iIndep (fun o : Option ℕ => o.elim ℬ 𝓛) μ)
    (ha : ∀ j, AEStronglyMeasurable[ℬ] (a j) μ) (hai : ∀ j, Integrable (a j) μ)
    (hU : ∀ j, Measurable[𝓛 j] (U j)) (hlaw : ∀ j k, μ (U j ⁻¹' {k}) = (N : ℝ≥0∞)⁻¹)
    {u : ℕ → Ω → lp (fun _ : ℕ => ℝ) 1}
    (hu : ∀ j x, u j x = a j x • lp.single 1 (U j x : ℕ) 1)
    (s : Finset ℕ) :
    ∀ᵐ ω ∂μ, ∑ j ∈ s, ‖μ[u j | ℱ.interleave 𝓛 h𝓛 (2 * j + 1)] ω -
        μ[u j | ℱ.interleave 𝓛 h𝓛 (2 * j)] ω‖ₑ =
      ENNReal.ofReal (2 - 2 / N) * ∑ j ∈ s, ‖μ[a j | ℱ j] ω‖ₑ := by
  have := hind.isProbabilityMeasure
  obtain rfl : u = fun j x => a j x • lp.single 1 (U j x : ℕ) 1 := funext fun j => funext (hu j)
  have hstep (j : ℕ) : μ[fun x => a j x • (lp.single 1 (U j x : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1) |
        ℱ.interleave 𝓛 h𝓛 (2 * j + 1)] -
        μ[fun x => a j x • (lp.single 1 (U j x : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1) |
        ℱ.interleave 𝓛 h𝓛 (2 * j)] =ᵐ[μ] fun ω => μ[a j | ℱ j] ω •
          ((lp.single 1 (U j ω : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1) -
            ∫ x, (lp.single 1 (U j x : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1) ∂μ) := by
    have hg : StronglyMeasurable[𝓛 j]
        (fun x => (lp.single 1 (U j x : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1)) :=
      (StronglyMeasurable.of_discrete
        (f := fun k : Fin N => (lp.single 1 (k : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1))).comp_measurable
        (hU j)
    exact condExp_interleave_sub_ae_eq hℬ hℱ hind j (ha j) (hai j) hg.aestronglyMeasurable
      (memLp_top_of_bound (hg.mono (h𝓛 j)).aestronglyMeasurable 1
        (.of_forall fun x => by simp [lp.norm_single]))
  filter_upwards [ae_all_iff.2 hstep] with ω hω
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Pi.sub_apply, hω j, TauCeti.integral_lp_single_of_measure_preimage_singleton
    ((hU j).mono (h𝓛 j) le_rfl) (hlaw j), eNorm_smul, ← ofReal_norm (_ - _),
    TauCeti.norm_lp_single_sub_smul_sum_lp_single (U j ω).isLt, mul_comm]

/-- **Mixed norms of the conditional differences of labelled inputs.** Under the hypotheses of
`MeasureTheory.Filtration.ae_sum_eNorm_condExp_interleave_lp_single_sub_eq`, in every `Lʳ`
norm the conditional differences of the labelled inputs are `2 - 2 / N` times the conditional
expectations of the scalar inputs. -/
theorem eLpNorm_sum_eNorm_condExp_interleave_lp_single_sub_eq
    {ℬ : MeasurableSpace Ω} (hℬ : ℬ ≤ m₀) (hℱ : ∀ j, ℱ j ≤ ℬ)
    (hind : iIndep (fun o : Option ℕ => o.elim ℬ 𝓛) μ)
    (ha : ∀ j, AEStronglyMeasurable[ℬ] (a j) μ) (hai : ∀ j, Integrable (a j) μ)
    (hU : ∀ j, Measurable[𝓛 j] (U j)) (hlaw : ∀ j k, μ (U j ⁻¹' {k}) = (N : ℝ≥0∞)⁻¹)
    {u : ℕ → Ω → lp (fun _ : ℕ => ℝ) 1}
    (hu : ∀ j x, u j x = a j x • lp.single 1 (U j x : ℕ) 1)
    (s : Finset ℕ) (r : ℝ≥0∞) :
    eLpNorm (fun ω => ∑ j ∈ s, ‖μ[u j | ℱ.interleave 𝓛 h𝓛 (2 * j + 1)] ω -
        μ[u j | ℱ.interleave 𝓛 h𝓛 (2 * j)] ω‖ₑ) r μ =
      ENNReal.ofReal (2 - 2 / N) * eLpNorm (fun ω => ∑ j ∈ s, ‖μ[a j | ℱ j] ω‖ₑ) r μ := by
  rw [eLpNorm_congr_ae (ae_sum_eNorm_condExp_interleave_lp_single_sub_eq hℬ hℱ hind ha hai hU
    hlaw hu s)]
  exact eLpNorm_const_mul_ennreal (aestronglyMeasurable_sum_eNorm_condExp s)

end MeasureTheory.Filtration

namespace TauCeti

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The labelled inputs have the norms of the scalar inputs, in every `Lʳ` norm. -/
theorem eLpNorm_sum_eNorm_smul_lp_single_eq {N : ℕ} (a : ℕ → Ω → ℝ) (U : ℕ → Ω → Fin N)
    (s : Finset ℕ) (r : ℝ≥0∞) :
    eLpNorm (fun ω => ∑ j ∈ s, ‖a j ω • (lp.single 1 (U j ω : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1)‖ₑ) r μ =
      eLpNorm (fun ω => ∑ j ∈ s, ‖a j ω‖ₑ) r μ := by
  congr 1
  ext ω
  refine sum_congr rfl fun j _ => ?_
  have h1 : ‖(lp.single 1 (U j ω : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1)‖ₑ = 1 := by
    rw [← ofReal_norm, lp.norm_single zero_lt_one, norm_one, ENNReal.ofReal_one]
  rw [eNorm_smul, h1, mul_one]

/-! ### Realizing the labels on a product space -/

/-- The product of a measure with an infinite product of copies of `ν₀` gives a measurable
rectangle with a cylinder in the second factor the product of the measures of its sides. -/
private theorem prod_infinitePi_preimage_fst_inter_biInter {β : Type*}
    [MeasurableSpace β] (ν₀ : Measure β) [IsProbabilityMeasure ν₀] (A : Set Ω) {B : ℕ → Set β}
    (hB : ∀ i, MeasurableSet (B i)) (t : Finset ℕ) :
    μ.prod (Measure.infinitePi fun _ : ℕ => ν₀)
        (Prod.fst ⁻¹' A ∩ ⋂ i ∈ t, (fun p : Ω × (ℕ → β) => p.2 i) ⁻¹' B i) =
      μ A * ∏ i ∈ t, ν₀ (B i) := by
  have hset : Prod.fst ⁻¹' A ∩ ⋂ i ∈ t, (fun p : Ω × (ℕ → β) => p.2 i) ⁻¹' B i =
      A ×ˢ Set.pi (t : Set ℕ) B := by
    ext p
    simp [Set.mem_pi]
  rw [hset, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => hB i]

/-- Under the product of a measure with an infinite product of copies of `ν₀`, each coordinate
of the second factor has law `ν₀`. -/
private theorem prod_infinitePi_preimage_apply [IsProbabilityMeasure μ] {β : Type*}
    [MeasurableSpace β] (ν₀ : Measure β) [IsProbabilityMeasure ν₀] {B : Set β}
    (hB : MeasurableSet B) (i : ℕ) :
    μ.prod (Measure.infinitePi fun _ : ℕ => ν₀) ((fun p : Ω × (ℕ → β) => p.2 i) ⁻¹' B) =
      ν₀ B := by
  have h := prod_infinitePi_preimage_fst_inter_biInter (μ := μ) ν₀ Set.univ
    (B := fun _ => B) (fun _ => hB) {i}
  simpa using h

/-- On the product of a probability space with an infinite product of copies of a probability
space `ν₀`, the first factor and the coordinates of the second factor are independent. -/
private theorem iIndep_comap_fst_comap_snd_apply [IsProbabilityMeasure μ] {β : Type*}
    [mβ : MeasurableSpace β] (ν₀ : Measure β) [IsProbabilityMeasure ν₀] :
    iIndep (fun o : Option ℕ => o.elim (m₀.comap Prod.fst)
      fun i => mβ.comap fun p : Ω × (ℕ → β) => p.2 i)
      (μ.prod (Measure.infinitePi fun _ : ℕ => ν₀)) := by
  classical
  rw [iIndep_iff]
  intro s f hf
  -- Write each set as a preimage, using the whole space for the indices outside `s`.
  have hA : ∃ A : Set Ω, MeasurableSet A ∧ (none ∈ s → Prod.fst ⁻¹' A = f none) ∧
      (none ∉ s → A = Set.univ) := by
    by_cases h : none ∈ s
    · obtain ⟨A, hA, hA'⟩ := hf none h
      exact ⟨A, hA, fun _ => hA', fun h' => absurd h h'⟩
    · exact ⟨Set.univ, MeasurableSet.univ, fun h' => absurd h' h, fun _ => rfl⟩
  have hB (i : ℕ) : ∃ B : Set β, MeasurableSet B ∧
      (some i ∈ s → (fun p : Ω × (ℕ → β) => p.2 i) ⁻¹' B = f (some i)) := by
    by_cases h : some i ∈ s
    · obtain ⟨B, hB, hB'⟩ := hf (some i) h
      exact ⟨B, hB, fun _ => hB'⟩
    · exact ⟨Set.univ, MeasurableSet.univ, fun h' => absurd h' h⟩
  obtain ⟨A, hAm, hAf, hAu⟩ := hA
  choose B hBm hBf using hB
  have hinter : ⋂ o ∈ s, f o =
      Prod.fst ⁻¹' A ∩ ⋂ i ∈ eraseNone s, (fun p : Ω × (ℕ → β) => p.2 i) ⁻¹' B i := by
    ext p
    simp only [Set.mem_iInter, Set.mem_inter_iff, mem_eraseNone]
    constructor
    · intro hp
      refine ⟨?_, fun i hi => ?_⟩
      · by_cases h : none ∈ s
        · rw [hAf h]
          exact hp none h
        · simp [hAu h]
      · rw [hBf i hi]
        exact hp (some i) hi
    · rintro ⟨hpA, hpB⟩ o ho
      cases o with
      | none => rw [← hAf ho]; exact hpA
      | some i => rw [← hBf i ho]; exact hpB i ho
  rw [hinter, prod_infinitePi_preimage_fst_inter_biInter ν₀ A hBm]
  by_cases h : none ∈ s
  · conv_rhs => rw [← insert_eq_of_mem h, ← insertNone_eraseNone, prod_insertNone]
    rw [← hAf h, measurePreserving_fst.measure_preimage hAm.nullMeasurableSet]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [← hBf i (mem_eraseNone.1 hi), prod_infinitePi_preimage_apply ν₀ (hBm i)]
  · conv_rhs => rw [← erase_eq_of_notMem h, ← map_some_eraseNone, prod_map]
    rw [hAu h, measure_univ, one_mul]
    refine prod_congr rfl fun i hi => ?_
    rw [Function.Embedding.some_apply, ← hBf i (mem_eraseNone.1 hi),
      prod_infinitePi_preimage_apply ν₀ (hBm i)]

/-- **Every scalar test transfers to a labelled test.** Let `ℱ` be a filtration on a probability
space and `a j` integrable real functions. On the product with infinitely many independent
labels uniform on `Fin N`, the filtration that reveals the `j`-th label after level `j` of `ℱ`
and the inputs `a j • e_(U j)` satisfy, for every finite set of steps `s` and every exponent
`r`,

`‖∑_(j ∈ s) ‖Δⱼ uⱼ‖‖ᵣ = (2 - 2 / N) ‖∑_(j ∈ s) |E[a j | ℱ j]|‖ᵣ` and
`‖∑_(j ∈ s) ‖uⱼ‖‖ᵣ = ‖∑_(j ∈ s) |a j|‖ᵣ`,

where `Δⱼ` is the conditional difference between the levels `2 j + 1` and `2 j`. -/
theorem exists_eLpNorm_sum_eNorm_condExp_sub_eq [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀)
    {a : ℕ → Ω → ℝ} (hai : ∀ j, Integrable (a j) μ) (N : ℕ) [NeZero N] :
    ∃ (μ' : Measure (Ω × (ℕ → Fin N)))
      (𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (Ω × (ℕ → Fin N))))
      (u : ℕ → Ω × (ℕ → Fin N) → lp (fun _ : ℕ => ℝ) 1), IsProbabilityMeasure μ' ∧
      ∀ (s : Finset ℕ) (r : ℝ≥0∞),
        eLpNorm (fun x => ∑ j ∈ s, ‖μ'[u j | 𝒢 (2 * j + 1)] x - μ'[u j | 𝒢 (2 * j)] x‖ₑ) r μ' =
          ENNReal.ofReal (2 - 2 / N) * eLpNorm (fun ω => ∑ j ∈ s, ‖μ[a j | ℱ j] ω‖ₑ) r μ ∧
        eLpNorm (fun x => ∑ j ∈ s, ‖u j x‖ₑ) r μ' = eLpNorm (fun ω => ∑ j ∈ s, ‖a j ω‖ₑ) r μ := by
  set ν₀ : Measure (Fin N) := uniformOn Set.univ
  set μ' := μ.prod (Measure.infinitePi fun _ : ℕ => ν₀)
  have hfst : MeasurePreserving Prod.fst μ' μ := measurePreserving_fst
  let ℱ' : Filtration ℕ (inferInstance : MeasurableSpace (Ω × (ℕ → Fin N))) :=
    { seq := fun j => (ℱ j).comap Prod.fst
      mono' := fun _ _ hij => MeasurableSpace.comap_mono (ℱ.mono hij)
      le' := fun j => (MeasurableSpace.comap_mono (ℱ.le j)).trans measurable_fst.comap_le }
  have h𝓛 (i : ℕ) : (inferInstance : MeasurableSpace (Fin N)).comap
      (fun p : Ω × (ℕ → Fin N) => p.2 i) ≤ (inferInstance : MeasurableSpace (Ω × (ℕ → Fin N))) :=
    ((measurable_pi_apply i).comp measurable_snd).comap_le
  have hlaw (j : ℕ) (k : Fin N) : μ' ((fun p : Ω × (ℕ → Fin N) => p.2 j) ⁻¹' {k}) =
      (N : ℝ≥0∞)⁻¹ := by
    rw [prod_infinitePi_preimage_apply ν₀ (measurableSet_singleton k), uniformOn_univ,
      Measure.count_singleton, Fintype.card_fin, one_div]
  have ha (j : ℕ) : AEStronglyMeasurable[m₀.comap Prod.fst] (fun x : Ω × (ℕ → Fin N) => a j x.1)
      μ' := ⟨(hai j).1.mk _ ∘ Prod.fst,
    (hai j).1.stronglyMeasurable_mk.comp_measurable (comap_measurable _),
    hfst.quasiMeasurePreserving.ae_eq_comp (hai j).1.ae_eq_mk⟩
  refine ⟨μ', ℱ'.interleave _ h𝓛, fun j x => a j x.1 • lp.single 1 (x.2 j : ℕ) 1,
    inferInstance, fun s r => ⟨?_, ?_⟩⟩
  · rw [Filtration.eLpNorm_sum_eNorm_condExp_interleave_lp_single_sub_eq (ℬ := m₀.comap Prod.fst)
      measurable_fst.comap_le (fun j => MeasurableSpace.comap_mono (ℱ.le j))
      (iIndep_comap_fst_comap_snd_apply ν₀) ha (fun j => hfst.integrable_comp_of_integrable (hai j))
      (fun j => comap_measurable _) hlaw (fun _ _ => rfl) s r]
    congr 1
    rw [← eLpNorm_comp_measurePreserving (by fun_prop) hfst]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun j => hfst.condExp_comap (ℱ.le j) (hai j).1] with x hx
    exact sum_congr rfl fun j _ => by
      rw [← Function.comp_def (a j) Prod.fst]
      exact congrArg _ (hx j)
  · beta_reduce
    rw [eLpNorm_sum_eNorm_smul_lp_single_eq (fun j (x : Ω × (ℕ → Fin N)) => a j x.1)
      (fun j (x : Ω × (ℕ → Fin N)) => x.2 j), ← eLpNorm_comp_measurePreserving (by fun_prop) hfst]
    rfl

/-- **The factor `2` of the conditional difference projection on `L¹(ℓ¹)` is sharp.** For every
`C < 2` there are a probability space, a filtration and an `ℓ¹`-valued function `u` whose
conditional difference between the first two levels has `L¹` norm larger than `C ‖u‖₁`. The
witness reveals a fresh label uniform on `N` points, with `2 - 2 / N > C`, and takes the unit
vector at that label. -/
theorem exists_mul_eLpNorm_lt_eLpNorm_condExp_sub_condExp {C : ℝ≥0∞} (hC : C < 2) :
    ∃ (S : Type) (mS : MeasurableSpace S) (μ : Measure S) (𝒢 : Filtration ℕ mS)
      (u : S → lp (fun _ : ℕ => ℝ) 1), IsProbabilityMeasure μ ∧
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
  -- Transfer the one-point test `a = 1` on the trivial filtration.
  obtain ⟨μ', 𝒢, u, hμ', h⟩ := exists_eLpNorm_sum_eNorm_condExp_sub_eq (μ := Measure.dirac ())
    (⊥ : Filtration ℕ (⊤ : MeasurableSpace Unit)) (a := fun _ _ => (1 : ℝ))
    (fun _ => integrable_const _) (N + 1)
  obtain ⟨hd, hu⟩ := h {0} 1
  simp only [sum_singleton, mul_zero, zero_add, condExp_const ((⊥ : Filtration ℕ _).le 0),
    eNorm_one] at hd hu
  have h1 : eLpNorm (fun _ : Unit => (1 : ℝ≥0∞)) 1 (Measure.dirac ()) = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm aestronglyMeasurable_const]
    simp
  refine ⟨_, _, μ', 𝒢, u 0, hμ', ?_⟩
  rw [hu, hd, h1, mul_one, mul_one]
  exact hlt

end TauCeti
