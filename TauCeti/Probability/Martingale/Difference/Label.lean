/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Probability.Process.Filtration.Interleave
import TauCeti.Analysis.Normed.Lp.UnitVector
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving
import TauCeti.MeasureTheory.Function.LpSeminorm.UnitVector
import TauCeti.MeasureTheory.Integral.Bochner.UnitVector
import TauCeti.Probability.Independence.InfinitePi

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
  satisfying both identities. The proof uses the product with independent uniform labels.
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
    have hg : StronglyMeasurable[𝓛 j]
        (fun x => (lp.single 1 (U j x : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1)) :=
      (StronglyMeasurable.of_discrete
        (f := fun k : Fin N => (lp.single 1 (k : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1))).comp_measurable
        (hU j hj)
    filter_upwards [condExp_interleave_sub_ae_eq hℬ (hℱ j hj) hind (ha j hj) (hai j hj)
      hg.aestronglyMeasurable (memLp_top_of_bound (hg.mono (h𝓛 j)).aestronglyMeasurable 1
        (.of_forall fun x => by simp [lp.norm_single]))] with ω hω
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

/-- **Every scalar test transfers to a labelled test.** Let `ℱ` be a filtration on a probability
space and `a j` integrable real functions. Then there are a probability measure `μ'` on
`Ω × (ℕ → Fin N)`, a filtration `𝒢` and integrable `ℓ¹`-valued inputs `uⱼ` such that, for every
finite set of steps `s` and every exponent `r`,

`‖∑_(j ∈ s) ‖Δⱼ uⱼ‖‖ᵣ = (2 - 2 / N) ‖∑_(j ∈ s) |E[a j | ℱ j]|‖ᵣ` and
`‖∑_(j ∈ s) ‖uⱼ‖‖ᵣ = ‖∑_(j ∈ s) |a j|‖ᵣ`,

where `Δⱼ` is the conditional difference between the levels `2 j + 1` and `2 j` of `𝒢`. The
statement does not record the witnesses. The proof takes for `μ'` the product of `μ` with
infinitely many independent labels uniform on `Fin N`, for `𝒢` the filtration that reveals the
`j`-th label after level `j` of `ℱ`, and for `uⱼ` the inputs `a j • e_(U j)`. -/
theorem exists_eLpNorm_sum_eNorm_condExp_sub_eq [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀)
    {a : ℕ → Ω → ℝ} (hai : ∀ j, Integrable (a j) μ) (N : ℕ) [NeZero N] :
    ∃ (μ' : Measure (Ω × (ℕ → Fin N)))
      (𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (Ω × (ℕ → Fin N))))
      (u : ℕ → Ω × (ℕ → Fin N) → lp (fun _ : ℕ => ℝ) 1), IsProbabilityMeasure μ' ∧
      (∀ j, Integrable (u j) μ') ∧ ∀ (s : Finset ℕ) (r : ℝ≥0∞),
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
  have hℱ' (j : ℕ) : ℱ' j = (ℱ j).comap Prod.fst := rfl
  have h𝓛 (i : ℕ) : (inferInstance : MeasurableSpace (Fin N)).comap
      (fun p : Ω × (ℕ → Fin N) => p.2 i) ≤ (inferInstance : MeasurableSpace (Ω × (ℕ → Fin N))) :=
    ((measurable_pi_apply i).comp measurable_snd).comap_le
  have hlaw (j : ℕ) (k : Fin N) : μ' ((fun p : Ω × (ℕ → Fin N) => p.2 j) ⁻¹' {k}) =
      (N : ℝ≥0∞)⁻¹ := by
    refine ((Probability.measurePreserving_eval_snd_prod_infinitePi (fun _ => ν₀)
      j).measure_preimage (measurableSet_singleton k).nullMeasurableSet).trans ?_
    rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
  have ha (j : ℕ) : AEStronglyMeasurable[m₀.comap Prod.fst] (fun x : Ω × (ℕ → Fin N) => a j x.1)
      μ' := ⟨(hai j).1.mk _ ∘ Prod.fst,
    (hai j).1.stronglyMeasurable_mk.comp_measurable (comap_measurable _),
    hfst.quasiMeasurePreserving.ae_eq_comp (hai j).1.ae_eq_mk⟩
  have hint (j : ℕ) : Integrable (fun x : Ω × (ℕ → Fin N) =>
      a j x.1 • (lp.single 1 (x.2 j : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1)) μ' :=
    (hfst.integrable_comp_of_integrable (hai j)).smul_of_top_left
      (memLp_top_of_bound ((StronglyMeasurable.of_discrete
        (f := fun k : Fin N => (lp.single 1 (k : ℕ) 1 : lp (fun _ : ℕ => ℝ) 1))).comp_measurable
          (by fun_prop)).aestronglyMeasurable 1 (.of_forall fun x => by simp [lp.norm_single]))
  refine ⟨μ', ℱ'.interleave _ h𝓛, fun j x => a j x.1 • lp.single 1 (x.2 j : ℕ) 1,
    inferInstance, hint, fun s r => ⟨?_, ?_⟩⟩
  · rw [Filtration.eLpNorm_sum_eNorm_condExp_interleave_lp_single_sub_eq (ℬ := m₀.comap Prod.fst)
      measurable_fst.comap_le (fun j _ => (hℱ' j).trans_le (MeasurableSpace.comap_mono (ℱ.le j)))
      (Probability.iIndep_comap_fst_comap_eval_prod_infinitePi ν₀) (fun j _ => ha j)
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
  · beta_reduce
    rw [eLpNorm_sum_eNorm_smul_lp_single_eq (fun j (x : Ω × (ℕ → Fin N)) => a j x.1)
      (fun j (x : Ω × (ℕ → Fin N)) => x.2 j), ← eLpNorm_comp_measurePreserving (by fun_prop) hfst,
      Function.comp_def]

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
  obtain ⟨μ', 𝒢, u, hμ', -, h⟩ := exists_eLpNorm_sum_eNorm_condExp_sub_eq (μ := Measure.dirac ())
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
