/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Constructions.UnitInterval.Dyadic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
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

* `TauCeti.exists_mul_eLpNorm_sum_lt_eLpNorm_sum_condLExp`: on a σ-finite filtration, a function
  `h` whose maximal function has `L^q` norm larger than `C ‖h‖_q` yields a nonnegative finite family
  `gᵢ` with `‖∑ᵢ gᵢ‖ₚ` finite and `C ‖∑ᵢ gᵢ‖ₚ < ‖∑ᵢ E[gᵢ | ℱ i]‖ₚ`, for conjugate `p` and `q`.
* `TauCeti.unitInterval.exists_binary_dual_doob_counterexample`: for `1 ≤ p < ∞` and `C < p`
  there are a horizon `N` and nonnegative functions `g j`, `j ≤ N`, on `[0, 1]` with
  `C ‖∑ⱼ g j‖ₚ < ‖∑ⱼ E[g j | ℱ (2 ^ j)]‖ₚ` for the dyadic filtration `ℱ`.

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

/-! ### A measurable choice of maximizer -/

/-- The set where `i` is the maximizer of `F` over `s` of least rank `r`: here `F i` attains
`⨆ j ∈ s, F j` and no `j ∈ s` of smaller rank does. -/
private def firstMaxSet (s : Finset ι) (r : ι → ℕ) (F : ι → Ω → ℝ≥0∞) (i : ι) : Set Ω :=
  {ω | ⨆ j ∈ s, F j ω ≤ F i ω} ∩ ⋂ j ∈ s.filter (r · < r i), {ω | F j ω < ⨆ k ∈ s, F k ω}

private theorem measurableSet_firstMaxSet (s : Finset ι) (r : ι → ℕ) {F : ι → Ω → ℝ≥0∞}
    (hF : ∀ i, Measurable (F i)) (i : ι) : MeasurableSet (firstMaxSet s r F i) := by
  have hM : Measurable fun ω ↦ ⨆ j ∈ s, F j ω :=
    Measurable.biSup (s : Set ι) s.countable_toSet fun j _ ↦ hF j
  exact (measurableSet_le hM (hF i)).inter
    (Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_lt (hF j) hM)

/-- If the rank `r` is injective on `s`, every point lies in exactly one of the sets
`firstMaxSet s r F i`, `i ∈ s`. -/
private theorem existsUnique_mem_firstMaxSet {s : Finset ι} (hs : s.Nonempty) {r : ι → ℕ}
    (hr : InjOn r s) (F : ι → Ω → ℝ≥0∞) (ω : Ω) :
    ∃ i ∈ s, ω ∈ firstMaxSet s r F i ∧ ∀ j ∈ s, j ≠ i → ω ∉ firstMaxSet s r F j := by
  set M := ⨆ k ∈ s, F k ω
  obtain ⟨i₁, hi₁, hmax⟩ := s.exists_max_image (F · ω) hs
  set t := s.filter fun i ↦ M ≤ F i ω
  obtain ⟨i, hit, hmin⟩ := t.exists_min_image r
    ⟨i₁, Finset.mem_filter.2 ⟨hi₁, iSup₂_le hmax⟩⟩
  obtain ⟨hi, hiM⟩ := Finset.mem_filter.1 hit
  -- An index of `s` of smaller rank than the chosen maximizer does not attain the maximum.
  have hlt {j : ι} (hj : j ∈ s) (hji : r j < r i) : F j ω < M :=
    lt_of_not_ge fun hle ↦ (hmin j (Finset.mem_filter.2 ⟨hj, hle⟩)).not_gt hji
  refine ⟨i, hi, ⟨hiM, mem_iInter₂.2 fun j hj ↦ ?_⟩, fun j hj hji hω ↦ ?_⟩
  · obtain ⟨hj, hji⟩ := Finset.mem_filter.1 hj
    exact hlt hj hji
  · rcases (hr.ne hj hi hji).lt_or_gt with hji | hji
    · exact (hlt hj hji).not_ge hω.1
    · exact (mem_iInter₂.1 hω.2 _ (Finset.mem_filter.2 ⟨hi, hji⟩)).not_ge hiM

/-- Placing `φ` on the sets `firstMaxSet s r F i` splits it into a family with sum `φ` whose
`F`-weighted sum is `φ ⨆ i ∈ s, F i`. -/
private theorem sum_indicator_firstMaxSet {s : Finset ι} (hs : s.Nonempty) {r : ι → ℕ}
    (hr : InjOn r s) (F : ι → Ω → ℝ≥0∞) (φ : Ω → ℝ≥0∞) (ω : Ω) :
    ∑ i ∈ s, (firstMaxSet s r F i).indicator φ ω = φ ω ∧
      ∑ i ∈ s, (firstMaxSet s r F i).indicator φ ω * F i ω = φ ω * ⨆ i ∈ s, F i ω := by
  obtain ⟨i, hi, hωi, hωj⟩ := existsUnique_mem_firstMaxSet hs hr F ω
  have hzero (j : ι) (hj : j ∈ s) (hji : j ≠ i) : (firstMaxSet s r F j).indicator φ ω = 0 :=
    indicator_of_notMem (hωj j hj hji) _
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_eq_single_of_mem i hi hzero, indicator_of_mem hωi]
  · rw [Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ by rw [hzero j hj hji, zero_mul],
      indicator_of_mem hωi, le_antisymm (le_iSup₂ (f := fun j _ ↦ F j ω) i hi) hωi.1]

/-! ### Exponent bookkeeping -/

/-- The exponent bookkeeping of the duality argument: if `C H < A ^ (1 / q)` and `A ≤ L H` for
conjugate `p, q` and `0 < A < ∞`, then `C A ^ (1 / p) < L`. -/
private theorem mul_rpow_lt_of_lt_rpow_of_le_mul {p q : ℝ} (hpq : p.HolderConjugate q)
    {A C H L : ℝ≥0∞} (hA0 : A ≠ 0) (hA : A ≠ ∞) (hC : C * H < A ^ (1 / q)) (hL : A ≤ L * H) :
    C * A ^ (1 / p) < L := by
  have hp : 0 < 1 / p := one_div_pos.2 hpq.pos
  have hAp0 : A ^ (1 / p) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hA0, hpq.nonneg]
  have hApt : A ^ (1 / p) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le hA
  -- `C H A^(1/p) < A^(1/q) A^(1/p) = A ≤ L H`, and `H` cancels.
  have h₁ : C * H * A ^ (1 / p) < A := by
    have hsplit : A ^ (1 / q) * A ^ (1 / p) = A := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (one_div_pos.2 hpq.symm.pos).le hp.le, add_comm,
        hpq.one_div_add_one_div, one_div_one, ENNReal.rpow_one]
    simpa only [hsplit] using ENNReal.mul_lt_mul_left hAp0 hApt hC
  refine lt_of_not_ge fun hle ↦ (h₁.trans_le hL).not_ge ?_
  calc L * H ≤ C * A ^ (1 / p) * H := by gcongr
    _ = C * H * A ^ (1 / p) := by ring

/-! ### Duality between Doob and dual Doob -/

variable [Preorder ι] {ℱ : Filtration ι m₀} [SigmaFiniteFiltration μ ℱ]

/-- The test family of the duality argument. For `φ ≥ 0`, let `gᵢ` be `φ` on the set where `i`
is the chosen index of `s` at which `E[h | ℱ i]` attains `M = ⨆ i ∈ s, E[h | ℱ i]`, and `0`
elsewhere. Then `∑ᵢ gᵢ = φ` and `∫ (∑ᵢ E[gᵢ | ℱ i]) h = ∫ φ M`. -/
private theorem exists_sum_eq_lintegral_sum_condLExp_mul_eq {s : Finset ι} (hs : s.Nonempty)
    {h : Ω → ℝ≥0∞} (hh : AEMeasurable h μ) {φ : Ω → ℝ≥0∞} (hφ : Measurable φ) :
    ∃ g : ι → Ω → ℝ≥0∞, (∀ i, Measurable (g i)) ∧ (fun ω ↦ ∑ i ∈ s, g i ω) = φ ∧
      ∫⁻ ω, (∑ i ∈ s, μ⁻[g i | ℱ i] ω) * h ω ∂μ =
        ∫⁻ ω, φ ω * ⨆ i ∈ s, μ⁻[h | ℱ i] ω ∂μ := by
  obtain ⟨r, hr⟩ := Set.countable_iff_exists_injOn.1 s.countable_toSet
  set F : ι → Ω → ℝ≥0∞ := fun i ↦ μ⁻[h | ℱ i]
  have hF (i : ι) : Measurable (F i) := measurable_condLExp' (ℱ i) μ h
  have hg (i : ι) : Measurable ((firstMaxSet s r F i).indicator φ) :=
    hφ.indicator (measurableSet_firstMaxSet s r hF i)
  refine ⟨fun i ↦ (firstMaxSet s r F i).indicator φ, hg,
    funext fun ω ↦ (sum_indicator_firstMaxSet hs hr F φ ω).1, ?_⟩
  calc ∫⁻ ω, (∑ i ∈ s, μ⁻[(firstMaxSet s r F i).indicator φ | ℱ i] ω) * h ω ∂μ
      = ∑ i ∈ s, ∫⁻ ω, (firstMaxSet s r F i).indicator φ ω * F i ω ∂μ := by
        simp_rw [Finset.sum_mul]
        rw [lintegral_finsetSum' _ fun i _ ↦
          (measurable_condLExp' (ℱ i) μ _).aemeasurable.fun_mul hh]
        exact Finset.sum_congr rfl fun i _ ↦
          MeasureTheory.lintegral_condLExp_mul (ℱ.le i) (hg i).aemeasurable hh
    _ = ∫⁻ ω, φ ω * ⨆ i ∈ s, F i ω ∂μ := by
        rw [← lintegral_finsetSum _ fun i _ ↦ (hg i).fun_mul (hF i)]
        exact lintegral_congr fun ω ↦ (sum_indicator_firstMaxSet hs hr F φ ω).2

/-- **Doob counterexamples give dual Doob counterexamples.** Let `p` and `q` be conjugate
exponents and `h ≥ 0`. If the maximal function `⨆ i ∈ s, E[h | ℱ i]` has `L^q` norm larger than
`C ‖h‖_q`, then there are nonnegative measurable `gᵢ` with `‖∑ᵢ gᵢ‖ₚ` finite and

`C ‖∑ᵢ gᵢ‖ₚ < ‖∑ᵢ E[gᵢ | ℱ i]‖ₚ`, the sums running over `i ∈ s`.

So no constant smaller than the one in Doob's inequality at `q` works in the dual Doob inequality
`TauCeti.eLpNorm_sum_condLExp_le` at `p`. The measure may be infinite. -/
theorem exists_mul_eLpNorm_sum_lt_eLpNorm_sum_condLExp {s : Finset ι} {h : Ω → ℝ≥0∞}
    (hh : AEMeasurable h μ) {p q : ℝ} (hpq : p.HolderConjugate q) {C : ℝ≥0∞}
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
  have : SigmaFinite μ := SigmaFinite.of_trim (ℱ.le i₀)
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
  obtain ⟨g, hg, hsum, hpair⟩ := exists_sum_eq_lintegral_sum_condLExp_mul_eq (ℱ := ℱ)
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
  exact mul_rpow_lt_of_lt_rpow_of_le_mul hpq hA0 hAfin hTC hholder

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
    exists_mul_eLpNorm_sum_lt_eLpNorm_sum_condLExp hh.aemeasurable hpq hC'
  have hinj : Set.InjOn (2 ^ · : ℕ → ℕ) (Finset.range (N + 1)) :=
    (Nat.pow_right_injective le_rfl).injOn
  refine ⟨N, fun j ↦ g (2 ^ j), fun j ↦ hg _, ?_, ?_⟩
  · simpa only [s, Finset.sum_image fun _ hi _ hj hij ↦ hinj hi hj hij] using hfin
  · simpa only [s, Finset.sum_image fun _ hi _ hj hij ↦ hinj hi hj hij] using hgC

end TauCeti.unitInterval
