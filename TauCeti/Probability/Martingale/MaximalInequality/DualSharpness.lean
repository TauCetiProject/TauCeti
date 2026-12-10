/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Constructions.UnitInterval.Dyadic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.MeasurableSpace.Maximizer
import TauCeti.Probability.Martingale.MaximalInequality.BinarySharpness

/-!
# The constant in the dual Doob inequality is sharp

The dual Doob inequality `TauCeti.eLpNorm_sum_condLExp_le` bounds `‖∑ᵢ E[gᵢ | ℱ i]‖ₚ` by
`p ‖∑ᵢ gᵢ‖ₚ` for nonnegative `gᵢ` and `1 ≤ p < ∞`. This file shows that the factor `p` cannot be
improved, already for finitely many functions on the full binary generations of `[0, 1]`.

For `p > 1` the two inequalities are dual to each other. Let `q = p / (p - 1)` and let `h ≥ 0`
be a function whose maximal function `M = ⨆ i ∈ s, E[h | ℱ i]` has `L^q` norm larger than
`C ‖h‖_q`. Pick measurably, at each point, one index `i` at which `E[h | ℱ i]` attains `M`, and
put `gᵢ = φ` on the set where `i` is picked and `gᵢ = 0` elsewhere, where `φ = T ^ (q - 1)` for a
truncation `T ≤ M` with finite `q`-th moment. Then `∑ᵢ gᵢ = φ`, while self-adjointness of the
conditional expectations gives

`∫ (∑ᵢ E[gᵢ | ℱ i]) h = ∫ ∑ᵢ gᵢ E[h | ℱ i] = ∫ φ M ≥ ∫ T ^ q`.

Hölder's inequality turns this into `‖∑ᵢ E[gᵢ | ℱ i]‖ₚ > C ‖∑ᵢ gᵢ‖ₚ` once the `L^q` norm of `T` is
close to that of `M`. Doob's constant `q / (q - 1) = p` is sharp on the binary generations
(`TauCeti.unitInterval.exists_binary_doob_counterexample`), so the dual constant `p` is sharp
there too. At `p = 1` the dual inequality is an equality for every nonnegative family.

## Main results

* `TauCeti.exists_mul_eLpNorm_sum_lt_eLpNorm_sum_condLExp`: for finitely many sub-σ-algebras
  `ℱ i` on which the measure is σ-finite, not necessarily nested, a function `h` whose maximal
  function has `L^q` norm larger than `C ‖h‖_q` yields a nonnegative finite family `gᵢ` with
  `‖∑ᵢ gᵢ‖ₚ` finite and `C ‖∑ᵢ gᵢ‖ₚ < ‖∑ᵢ E[gᵢ | ℱ i]‖ₚ`, for conjugate `p` and `q`.
* `TauCeti.eLpNorm_biSup_condLExp_le_of_eLpNorm_sum_condLExp_le`: equivalently, a dual Doob bound
  with constant `K` at `p` implies Doob's bound `‖⨆ i ∈ s, E[h | ℱ i]‖_q ≤ K ‖h‖_q` with the same
  constant at the conjugate exponent.
* `TauCeti.unitInterval.exists_binary_dual_doob_counterexample`: for `1 ≤ p < ∞` and `C < p`
  there are a horizon `N` and nonnegative functions `g j`, `j ≤ N`, on `[0, 1]` with
  `C ‖∑ⱼ g j‖ₚ < ‖∑ⱼ E[g j | ℱ (2 ^ j)]‖ₚ` for the dyadic filtration `ℱ`.
* `TauCeti.unitInterval.exists_real_binary_dual_doob_counterexample`: the same with real inputs
  that are measurable for a finite dyadic level, by conditioning on that level.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer (2016), Section 3.2 (Doob's maximal inequality, its
  dual form and the optimality of the constants).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal unitInterval

namespace TauCeti

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### Duality between Doob and dual Doob -/

variable {ℱ : ι → MeasurableSpace Ω}

/-- The test family of the duality argument. For `φ ≥ 0`, let `gᵢ` be `φ` on the set where `i`
is the chosen index of `s` at which `E[h | ℱ i]` attains `M = ⨆ i ∈ s, E[h | ℱ i]`, and `0`
elsewhere. Then `∑ᵢ gᵢ = φ` and `∫ (∑ᵢ E[gᵢ | ℱ i]) h = ∫ φ M`. -/
private theorem exists_sum_eq_lintegral_sum_condLExp_mul_eq {s : Finset ι}
    (hℱ : ∀ i ∈ s, ℱ i ≤ m₀) (hσ : ∀ i (hi : i ∈ s), SigmaFinite (μ.trim (hℱ i hi)))
    (hs : s.Nonempty) {h : Ω → ℝ≥0∞} (hh : AEMeasurable h μ) {φ : Ω → ℝ≥0∞} (hφ : Measurable φ) :
    ∃ g : ι → Ω → ℝ≥0∞, (∀ i, Measurable (g i)) ∧ (fun ω ↦ ∑ i ∈ s, g i ω) = φ ∧
      ∫⁻ ω, (∑ i ∈ s, μ⁻[g i | ℱ i] ω) * h ω ∂μ =
        ∫⁻ ω, φ ω * ⨆ i ∈ s, μ⁻[h | ℱ i] ω ∂μ := by
  obtain ⟨r, hr⟩ := Set.countable_iff_exists_injOn.1 s.countable_toSet
  set F : ι → Ω → ℝ≥0∞ := fun i ↦ μ⁻[h | ℱ i]
  have hF (i : ι) : Measurable (F i) := measurable_condLExp' (ℱ i) μ h
  have hg (i : ι) : Measurable ((firstMaxSet s r F i).indicator φ) :=
    hφ.indicator (measurableSet_firstMaxSet s r hF i)
  refine ⟨fun i ↦ (firstMaxSet s r F i).indicator φ, hg,
    funext fun ω ↦ sum_indicator_firstMaxSet hs hr F φ ω, ?_⟩
  calc ∫⁻ ω, (∑ i ∈ s, μ⁻[(firstMaxSet s r F i).indicator φ | ℱ i] ω) * h ω ∂μ
      = ∑ i ∈ s, ∫⁻ ω, (firstMaxSet s r F i).indicator φ ω * F i ω ∂μ := by
        simp_rw [Finset.sum_mul]
        rw [lintegral_finsetSum' _ fun i _ ↦
          (measurable_condLExp' (ℱ i) μ _).aemeasurable.fun_mul hh]
        exact Finset.sum_congr rfl fun i hi ↦
          haveI := hσ i hi
          MeasureTheory.lintegral_condLExp_mul (hℱ i hi) (hg i).aemeasurable hh
    _ = ∫⁻ ω, φ ω * ⨆ i ∈ s, F i ω ∂μ := by
        rw [← lintegral_finsetSum _ fun i _ ↦ (hg i).fun_mul (hF i)]
        exact lintegral_congr fun ω ↦ sum_indicator_firstMaxSet_mul hs hr F φ ω

/-- **Doob counterexamples give dual Doob counterexamples.** Let `p` and `q` be conjugate
exponents and `h ≥ 0`. If the maximal function `⨆ i ∈ s, E[h | ℱ i]` has `L^q` norm larger than
`C ‖h‖_q`, then there are nonnegative measurable `gᵢ` with `‖∑ᵢ gᵢ‖ₚ` finite and

`C ‖∑ᵢ gᵢ‖ₚ < ‖∑ᵢ E[gᵢ | ℱ i]‖ₚ`, the sums running over `i ∈ s`.

So no constant smaller than the one in Doob's inequality at `q` works in the dual Doob inequality
`TauCeti.eLpNorm_sum_condLExp_le` at `p`. The sub-σ-algebras `ℱ i` need not be nested, only
the trimmed measures need to be σ-finite. The measure may be infinite. -/
theorem exists_mul_eLpNorm_sum_lt_eLpNorm_sum_condLExp {s : Finset ι}
    (hℱ : ∀ i ∈ s, ℱ i ≤ m₀) (hσ : ∀ i (hi : i ∈ s), SigmaFinite (μ.trim (hℱ i hi)))
    {h : Ω → ℝ≥0∞} (hh : AEMeasurable h μ) {p q : ℝ} (hpq : p.HolderConjugate q) {C : ℝ≥0∞}
    (hC : C * eLpNorm h (.ofReal q) μ <
      eLpNorm (fun ω ↦ ⨆ i ∈ s, μ⁻[h | ℱ i] ω) (.ofReal q) μ) :
    ∃ g : ι → Ω → ℝ≥0∞, (∀ i, Measurable (g i)) ∧
      eLpNorm (fun ω ↦ ∑ i ∈ s, g i ω) (.ofReal p) μ ≠ ∞ ∧
      C * eLpNorm (fun ω ↦ ∑ i ∈ s, g i ω) (.ofReal p) μ <
        eLpNorm (fun ω ↦ ∑ i ∈ s, μ⁻[g i | ℱ i] ω) (.ofReal p) μ := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  obtain ⟨i₀, hi₀⟩ : s.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty.1 hs] at hC
    simp at hC
  have : SigmaFinite μ := haveI := hσ i₀ hi₀; SigmaFinite.of_trim (hℱ i₀ hi₀)
  have hM : Measurable fun ω ↦ ⨆ i ∈ s, μ⁻[h | ℱ i] ω :=
    Measurable.biSup (s : Set ι) s.countable_toSet fun i _ ↦ measurable_condLExp' (ℱ i) μ h
  -- Truncate the maximal function to `T ≤ M` with finite `q`-th moment `A`.
  obtain ⟨T, hT, hTM, hTfin, hTC⟩ := exists_measurable_le_lt_eLpNorm
    (ENNReal.ofReal_ne_zero_iff.2 hq0) ENNReal.ofReal_ne_top hM.aemeasurable hC
  rw [eLpNorm_eq_lintegral_rpow (ENNReal.ofReal_ne_zero_iff.2 hq0) ENNReal.ofReal_ne_top
    hT.aemeasurable, ENNReal.toReal_ofReal hq0.le] at hTfin hTC
  set A := ∫⁻ ω, T ω ^ q ∂μ
  have hAfin : A ≠ ∞ := fun hA ↦ hTfin (by rw [hA, ENNReal.top_rpow_of_pos (one_div_pos.2 hq0)])
  have hA0 : A ≠ 0 := fun hA ↦ by
    rw [hA, ENNReal.zero_rpow_of_pos (one_div_pos.2 hq0)] at hTC
    simp at hTC
  -- The test functions split `T ^ (q - 1)`, which has `Lᵖ` norm `A ^ (1 / p)` as `(q - 1) p = q`.
  obtain ⟨g, hg, hsum, hpair⟩ := exists_sum_eq_lintegral_sum_condLExp_mul_eq hℱ hσ
    ⟨i₀, hi₀⟩ hh (hT.pow_const (q - 1))
  have hnorm : eLpNorm (fun ω ↦ ∑ i ∈ s, g i ω) (.ofReal p) μ = A ^ (1 / p) := by
    rw [hsum, eLpNorm_eq_lintegral_rpow (ENNReal.ofReal_ne_zero_iff.2 hp0) ENNReal.ofReal_ne_top
      (hT.pow_const _).aemeasurable, ENNReal.toReal_ofReal hp0.le]
    simp_rw [← ENNReal.rpow_mul, hpq.symm.sub_one_mul_conj]
    rfl
  -- Hölder's inequality: `A ≤ ∫ T ^ (q - 1) M = ∫ (∑ᵢ E[gᵢ | ℱ i]) h ≤ ‖∑ᵢ E[gᵢ | ℱ i]‖ₚ ‖h‖_q`.
  have hSmeas : Measurable fun ω ↦ ∑ i ∈ s, μ⁻[g i | ℱ i] ω :=
    Finset.measurable_sum _ fun i _ ↦ measurable_condLExp' (ℱ i) μ (g i)
  have hholder : A ≤ eLpNorm (fun ω ↦ ∑ i ∈ s, μ⁻[g i | ℱ i] ω) (.ofReal p) μ *
      eLpNorm h (.ofReal q) μ := by
    calc A = ∫⁻ ω, T ω ^ (q - 1) * T ω ∂μ := lintegral_congr fun ω ↦ by
          have := ENNReal.rpow_add_of_nonneg (x := T ω) _ _ hpq.symm.sub_one_pos.le zero_le_one
          rwa [sub_add_cancel, ENNReal.rpow_one] at this
      _ ≤ ∫⁻ ω, (∑ i ∈ s, μ⁻[g i | ℱ i] ω) * h ω ∂μ :=
          hpair ▸ lintegral_mono fun ω ↦ by gcongr; exact hTM ω
      _ ≤ _ := (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hSmeas.aemeasurable hh).trans_eq <| by
          rw [eLpNorm_eq_lintegral_rpow (ENNReal.ofReal_ne_zero_iff.2 hp0) ENNReal.ofReal_ne_top
            hSmeas.aemeasurable, eLpNorm_eq_lintegral_rpow (ENNReal.ofReal_ne_zero_iff.2 hq0)
            ENNReal.ofReal_ne_top hh, ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hq0.le]
  refine ⟨g, hg, hnorm ▸ ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hp0).le hAfin, ?_⟩
  rw [hnorm]
  exact ENNReal.mul_rpow_lt_of_lt_rpow_of_le_mul hpq hA0 hAfin hTC hholder

/-- **Doob's inequality from the dual Doob inequality.** Let `p` and `q` be conjugate exponents,
`s` a finite set of indices, and `ℱ i ≤ m₀`, `i ∈ s`, sub-σ-algebras on which `μ` is σ-finite;
they need not be nested. If `‖∑_{i ∈ s} E[gᵢ | ℱ i]‖ₚ ≤ K ‖∑_{i ∈ s} gᵢ‖ₚ` for every family of
measurable functions `gᵢ ≥ 0` with `‖∑_{i ∈ s} gᵢ‖ₚ < ∞`, then
`‖⨆ i ∈ s, E[h | ℱ i]‖_q ≤ K ‖h‖_q` for every a.e. measurable `h ≥ 0`. This is the contrapositive
of `TauCeti.exists_mul_eLpNorm_sum_lt_eLpNorm_sum_condLExp`. -/
theorem eLpNorm_biSup_condLExp_le_of_eLpNorm_sum_condLExp_le {s : Finset ι}
    (hℱ : ∀ i ∈ s, ℱ i ≤ m₀) (hσ : ∀ i (hi : i ∈ s), SigmaFinite (μ.trim (hℱ i hi)))
    {p q : ℝ} (hpq : p.HolderConjugate q) {K : ℝ≥0∞}
    (hK : ∀ g : ι → Ω → ℝ≥0∞, (∀ i, Measurable (g i)) →
      eLpNorm (fun ω ↦ ∑ i ∈ s, g i ω) (.ofReal p) μ < ∞ →
      eLpNorm (fun ω ↦ ∑ i ∈ s, μ⁻[g i | ℱ i] ω) (.ofReal p) μ ≤
        K * eLpNorm (fun ω ↦ ∑ i ∈ s, g i ω) (.ofReal p) μ)
    {h : Ω → ℝ≥0∞} (hh : AEMeasurable h μ) :
    eLpNorm (fun ω ↦ ⨆ i ∈ s, μ⁻[h | ℱ i] ω) (.ofReal q) μ ≤ K * eLpNorm h (.ofReal q) μ := by
  by_contra! hlt
  obtain ⟨g, hg, hfin, hgK⟩ := exists_mul_eLpNorm_sum_lt_eLpNorm_sum_condLExp hℱ hσ hh hpq hlt
  exact (hK g hg hfin.lt_top).not_gt hgK

end TauCeti

namespace TauCeti.unitInterval

/-- **The constant `p` in the dual Doob inequality is sharp on the binary generations of `[0, 1]`.**
For `1 ≤ p < ∞` and `C < p` there are a horizon `N` and nonnegative measurable functions `g j` on
`[0, 1]` such that `‖∑_{j ≤ N} g j‖ₚ` is finite and

`C ‖∑_{j ≤ N} g j‖ₚ < ‖∑_{j ≤ N} E[g j | ℱ (2 ^ j)]‖ₚ`,

where `ℱ (2 ^ j)` is the `σ`-algebra of the dyadic intervals of length `2 ^ (-j)`. This is the
optimality of `TauCeti.eLpNorm_sum_condLExp_le`. -/
theorem exists_binary_dual_doob_counterexample (p : ℝ) (hp : 1 ≤ p) (C : ℝ≥0) (hC : (C : ℝ) < p) :
    ∃ (N : ℕ) (g : ℕ → I → ℝ≥0∞), (∀ j, Measurable (g j)) ∧
      eLpNorm (fun ω ↦ ∑ j ∈ Finset.range (N + 1), g j ω) (.ofReal p) volume ≠ ∞ ∧
      (C : ℝ≥0∞) * eLpNorm (fun ω ↦ ∑ j ∈ Finset.range (N + 1), g j ω) (.ofReal p) volume <
        eLpNorm (fun ω ↦ ∑ j ∈ Finset.range (N + 1),
          volume⁻[g j | dyadicFiltration (2 ^ j)] ω) (.ofReal p) volume := by
  rcases hp.eq_or_lt with rfl | hp
  · -- At `p = 1` a single constant function is an example: both sides equal its norm.
    have h1 : eLpNorm (fun _ : I ↦ (1 : ℝ≥0∞)) 1 volume = 1 := by
      rw [eLpNorm_one_eq_lintegral_eNorm aestronglyMeasurable_const]
      simp
    refine ⟨0, fun _ _ ↦ 1, fun _ ↦ measurable_const, ?_, ?_⟩
    · simp [h1]
    · simp only [zero_add, Finset.range_one, Finset.sum_singleton,
        condLExp_const (dyadicFiltration.le _), ENNReal.ofReal_one, h1, mul_one]
      exact_mod_cast hC
  -- For `p > 1` dualize Doob's counterexample at the conjugate exponent `q`.
  have hpq := Real.HolderConjugate.conjExponent hp
  set q := p.conjExponent
  obtain ⟨N, f, hf, hfN, hlt⟩ := exists_binary_doob_counterexample q hpq.symm.lt
    C (by rwa [← hpq.symm.conjugate_eq])
  set s := (Finset.range (N + 1)).image (2 ^ ·)
  set h : I → ℝ≥0∞ := fun ω ↦ ‖f (2 ^ N) ω‖ₑ
  have hh : Measurable h := (hf.stronglyMeasurable (2 ^ N)).measurable.mono
    (dyadicFiltration.le _) le_rfl |>.eNorm
  -- The running maximum of `f` is dominated by the maximal function of `h`.
  have hdom : ∀ᵐ ω, ⨆ j : Fin (N + 1), ‖f (2 ^ (j : ℕ)) ω‖ₑ ≤
      ⨆ i ∈ s, volume⁻[h | dyadicFiltration i] ω := by
    have hj (j : Fin (N + 1)) : ∀ᵐ ω, ‖f (2 ^ (j : ℕ)) ω‖ₑ ≤
        volume⁻[h | dyadicFiltration (2 ^ (j : ℕ))] ω := by
      filter_upwards [hf.condExp_ae_eq (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 j.isLt)),
        MeasureTheory.eNorm_condExp_le (m := dyadicFiltration (2 ^ (j : ℕ))) (f (2 ^ N))]
        with ω hω hle
      rw [← hω]
      exact hle
    filter_upwards [ae_all_iff.2 hj] with ω hω
    exact iSup_le fun j ↦ (hω j).trans <| le_iSup₂_of_le (2 ^ (j : ℕ))
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 j.isLt)) le_rfl
  have hC' : (C : ℝ≥0∞) * eLpNorm h (.ofReal q) volume <
      eLpNorm (fun ω ↦ ⨆ i ∈ s, volume⁻[h | dyadicFiltration i] ω) (.ofReal q) volume := by
    rw [eLpNorm_eNorm _ hfN.aestronglyMeasurable]
    refine hlt.trans_le (eLpNorm_mono_eNorm_ae ?_ ?_)
    · exact (Measurable.iSup fun j ↦ ((hf.stronglyMeasurable _).measurable.mono
        (dyadicFiltration.le _) le_rfl).eNorm).aestronglyMeasurable
    · filter_upwards [hdom] with ω hω
      simpa only [eNorm_eq_self] using hω
  obtain ⟨g, hg, hfin, hgC⟩ :=
    exists_mul_eLpNorm_sum_lt_eLpNorm_sum_condLExp (ℱ := dyadicFiltration)
      (fun i _ ↦ dyadicFiltration.le i) (fun _ _ ↦ inferInstance) hh.aemeasurable hpq hC'
  have hinj : Set.InjOn (2 ^ · : ℕ → ℕ) (Finset.range (N + 1)) :=
    (Nat.pow_right_injective le_rfl).injOn
  refine ⟨N, fun j ↦ g (2 ^ j), fun j ↦ hg _, ?_, ?_⟩
  · simpa only [s, Finset.sum_image fun _ hi _ hj hij ↦ hinj hi hj hij] using hfin
  · simpa only [s, Finset.sum_image fun _ hi _ hj hij ↦ hinj hi hj hij] using hgC

/-- **Real inputs on a finite dyadic level suffice for the sharpness of the dual Doob constant.**
For `1 ≤ p < ∞` and `C < p` there are a horizon `K` and real functions `a j` on `[0, 1]`, all
measurable for the σ-algebra `ℱ (2 ^ K)` of the dyadic intervals of length `2 ^ (-K)`, with

`C ‖∑_{j < K} |a j|‖ₚ < ‖∑_{j < K} |E[a j | ℱ (2 ^ j)]|‖ₚ`.

In particular each `a j` takes finitely many values. -/
theorem exists_real_binary_dual_doob_counterexample (p : ℝ) (hp : 1 ≤ p) (C : ℝ≥0)
    (hC : (C : ℝ) < p) :
    ∃ (K : ℕ) (a : ℕ → I → ℝ), (∀ j, StronglyMeasurable[dyadicFiltration (2 ^ K)] (a j)) ∧
      (C : ℝ≥0∞) * eLpNorm (fun ω ↦ ∑ j ∈ Finset.range K, ‖a j ω‖ₑ) (.ofReal p) volume <
        eLpNorm (fun ω ↦ ∑ j ∈ Finset.range K, ‖volume[a j | dyadicFiltration (2 ^ j)] ω‖ₑ)
          (.ofReal p) volume := by
  obtain ⟨N, g, hg, hfin, hlt⟩ := exists_binary_dual_doob_counterexample p hp C hC
  set s := Finset.range (N + 1)
  have hp1 : (1 : ℝ≥0∞) ≤ .ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hsum : Measurable fun ω ↦ ∑ j ∈ s, g j ω := Finset.measurable_sum _ fun j _ ↦ hg j
  -- Each `g j` with `j ≤ N` has finite integral, at most the `Lᵖ` norm of the sum.
  have hint (j : ℕ) (hj : j ∈ s) : ∫⁻ ω, g j ω ≠ ∞ := by
    refine ne_top_of_le_ne_top hfin ?_
    calc ∫⁻ ω, g j ω ≤ ∫⁻ ω, ∑ i ∈ s, g i ω :=
          lintegral_mono fun ω ↦ Finset.single_le_sum (f := fun i ↦ g i ω) (fun _ _ ↦ bot_le) hj
      _ = eLpNorm (fun ω ↦ ∑ i ∈ s, g i ω) 1 volume := by
          simp [eLpNorm_one_eq_lintegral_eNorm hsum.aestronglyMeasurable]
      _ ≤ _ := eLpNorm_le_eLpNorm_of_exponent_le hp1
  -- The inputs are the conditional expectations `b j` onto the level `N + 1` of the nonnegative
  -- inputs `g j` of `exists_binary_dual_doob_counterexample`.
  set b : ℕ → I → ℝ≥0∞ := fun j ↦ volume⁻[g j | dyadicFiltration (2 ^ (N + 1))] with hb
  have hbm (j : ℕ) : Measurable (b j) := measurable_condLExp' _ _ _
  -- The conditional expectations of the real inputs at the earlier levels are those of `g j`.
  have hcond (j : ℕ) (hj : j ∈ s) :
      (fun ω ↦ ‖volume[fun ω ↦ (b j ω).toReal | dyadicFiltration (2 ^ j)] ω‖ₑ) =ᵐ[volume]
        volume⁻[g j | dyadicFiltration (2 ^ j)] := by
    have hjG : dyadicFiltration (2 ^ j) ≤ dyadicFiltration (2 ^ (N + 1)) :=
      dyadicFiltration.mono (Nat.pow_le_pow_right two_pos (by simp [s] at hj; omega))
    filter_upwards [toReal_condLExp (dyadicFiltration (2 ^ j)) (hbm j).aemeasurable
        (by rw [hb, lintegral_condLExp (dyadicFiltration.le _)]; exact hint j hj),
      MeasureTheory.condLExp_condLExp_of_le (P := volume) (X := g j) hjG (dyadicFiltration.le _),
      condLExp_lt_top (mΩ := dyadicFiltration (2 ^ j)) (hint j hj)] with ω h₁ h₂ h₃
    rw [← h₁, h₂, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h₃.ne]
  refine ⟨N + 1, fun j ω ↦ (b j ω).toReal,
    fun j ↦ (measurable_condLExp (dyadicFiltration (2 ^ (N + 1))) _ _).ennreal_toReal
      |>.stronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt ?_ (hlt.trans_eq (eLpNorm_congr_ae ?_))
  swap
  · filter_upwards [(Filter.eventually_all_finset s).2 hcond] with ω hω
    exact (Finset.sum_congr rfl hω).symm
  gcongr
  -- Conditioning on the level `N + 1` does not increase the `Lᵖ` norm of the sum.
  refine (eLpNorm_mono_eNorm_ae
    (g := volume⁻[fun ω ↦ ∑ j ∈ s, g j ω | dyadicFiltration (2 ^ (N + 1))])
    (Finset.aemeasurable_fun_sum _ fun j _ ↦
      (hbm j).ennreal_toReal.aemeasurable.eNorm).aestronglyMeasurable ?_).trans
    (MeasureTheory.eLpNorm_condLExp_le (dyadicFiltration.le _) hsum.aemeasurable hp1)
  filter_upwards [condLExp_finsetSum (dyadicFiltration (2 ^ (N + 1))) s
    (fun j ↦ (hg j).aemeasurable) (P := volume)] with ω hω
  rw [eNorm_eq_self, eNorm_eq_self, ← Finset.sum_fn, hω, Finset.sum_apply]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le

end TauCeti.unitInterval
