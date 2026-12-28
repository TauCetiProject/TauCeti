/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sequences of random variables with subpolynomial moments

A sequence `f n` of random variables with values in a normed group has *subpolynomial moments* if
all the moments `E ‖f n‖ ^ q` are finite and `E ‖f n‖ ^ q = O(n ^ ε)` for every order `q` and every
`ε > 0`. Such sequences are negligible against every negative power of `n`, whatever the order of
the moment. In random matrix theory, the largest entry of a matrix of size `n` has subpolynomial
moments if the entries have moments of all orders, bounded uniformly. So does the operator norm of a
normalized Wigner matrix of size `n` if, in addition, its entries on and above the diagonal are
independent, and those above the diagonal are centred with a common second absolute moment.

It suffices that moments of arbitrarily large order are at most of one fixed polynomial order
`n ^ d`. Indeed, for `s > 0`, `t ≥ 0` and `q ≤ r`, `t ^ q ≤ s ^ q + t ^ r / s ^ (r - q)`. With `s`
a small power of `n` and `r` large, the expectation of the second term, at `t = ‖f n‖`, is bounded.

## Main definitions

* `TauCeti.HasSubpolynomialMoments`: the sequence `f` has subpolynomial moments.

## Main results

* `TauCeti.HasSubpolynomialMoments.of_norm_pow_le`: the criterion by moments of arbitrarily large
  order, dominated by random variables of expectation `O(n ^ d)`.
* `TauCeti.HasSubpolynomialMoments.const`, `TauCeti.HasSubpolynomialMoments.add` and
  `TauCeti.HasSubpolynomialMoments.sum`: constants, sums of two sequences and finite sums.
* `TauCeti.hasSubpolynomialMoments_norm_pi`: the supremum norms of vectors of `O(n ^ d)` random
  variables with uniformly bounded moments.
* `TauCeti.HasSubpolynomialMoments.tendsto_rpow_neg_mul_integral`: `n ^ (-a) E ‖f n‖ ^ q → 0` for
  `a > 0`.
* `TauCeti.HasSubpolynomialMoments.summable_rpow_neg_mul_integral`: `n ^ (-p) E ‖f n‖ ^ q` is
  summable for `p > 1`.
-/

public section

open MeasureTheory Filter Asymptotics Finset
open scoped Topology

namespace TauCeti

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E]

/-- A sequence of random variables has *subpolynomial moments* if its moments of every order are
finite and grow more slowly than every positive power of the index. -/
structure HasSubpolynomialMoments (P : Measure Ω) (f : ℕ → Ω → E) : Prop where
  /-- All the moments are finite. -/
  memLp (q n : ℕ) : MemLp (f n) q P
  /-- The moments of each order are `O(n ^ ε)` for every `ε > 0`. -/
  isBigO (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun n ↦ ∫ ω, ‖f n ω‖ ^ q ∂P) =O[atTop] fun n ↦ (n : ℝ) ^ ε

namespace HasSubpolynomialMoments

variable {f g : ℕ → Ω → E}

/-- **It suffices to dominate moments of arbitrarily large order.** If, for arbitrarily large `r`,
the random variables `‖f n‖ ^ r` are dominated by integrable random variables of expectation
`O(n ^ d)`, with `d` independent of `r`, then `f` has subpolynomial moments. -/
theorem of_norm_pow_le [IsFiniteMeasure P] {d : ℝ} (hm : ∀ n, AEStronglyMeasurable (f n) P)
    (h : ∀ q : ℕ, ∃ r ≥ q, ∃ G : ℕ → Ω → ℝ, (∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ^ r ≤ G n ω) ∧
      (∀ n, Integrable (G n) P) ∧ (fun n ↦ ∫ ω, G n ω ∂P) =O[atTop] fun n ↦ (n : ℝ) ^ d) :
    HasSubpolynomialMoments P f := by
  have hi (q n : ℕ) : Integrable (fun ω ↦ ‖f n ω‖ ^ q) P := by
    obtain ⟨r, hr, G, hG, hGi, -⟩ := h q
    exact integrable_norm_pow_of_le (hm n) hr ((hGi n).mono' ((hm n).norm.pow r)
      ((hG n).mono fun ω hω ↦ by rwa [Real.norm_of_nonneg (by positivity)]))
  refine ⟨fun q n ↦ ?_, fun q ε hε ↦ ?_⟩
  · rcases eq_or_ne q 0 with rfl | hq
    · simpa using memLp_zero_iff.2 ⟨hm n, measure_lt_top _ _⟩
    · refine (integrable_norm_rpow_iff (hm n) (by simpa) (by simp)).1 ?_
      simpa using hi q n
  -- Compare with a moment of order `r`, large in terms of `ε`, at the level `n ^ δ`.
  set δ := ε / (q + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨r, hr, G, hG, hGi, hGO⟩ := h (q + ⌈d / δ⌉₊)
  have hqr : q ≤ r := (Nat.le_add_right _ _).trans hr
  have hle : ∀ᶠ n : ℕ in atTop, ∫ ω, ‖f n ω‖ ^ q ∂P ≤
      ((n : ℝ) ^ δ) ^ q * P.real Set.univ + (((n : ℝ) ^ δ) ^ (r - q))⁻¹ * ∫ ω, G n ω ∂P := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    calc _ ≤ ∫ ω, ((n : ℝ) ^ δ) ^ q + (((n : ℝ) ^ δ) ^ (r - q))⁻¹ * G n ω ∂P := by
          refine integral_mono_ae (hi q n) ((integrable_const _).add ((hGi n).const_mul _)) ?_
          filter_upwards [hG n] with ω hω
          have hG0 : 0 ≤ G n ω := (by positivity : 0 ≤ ‖f n ω‖ ^ r).trans hω
          rcases le_total ‖f n ω‖ ((n : ℝ) ^ δ) with h | h
          · exact (pow_le_pow_left₀ (norm_nonneg _) h q).trans
              (le_add_of_nonneg_right (by positivity))
          · refine le_add_of_nonneg_of_le (by positivity)
              ((le_inv_mul_iff₀ (by positivity)).2 (le_trans ?_ hω))
            rw [← pow_sub_mul_pow _ hqr]
            gcongr
      _ = _ := by
          rw [integral_add (integrable_const _) ((hGi n).const_mul _), integral_const,
            integral_const_mul, smul_eq_mul, mul_comm (P.real _)]
  have hlow : (fun n : ℕ ↦ ((n : ℝ) ^ δ) ^ q * P.real Set.univ) =O[atTop] fun n ↦ (n : ℝ) ^ ε := by
    simp only [mul_comm _ (P.real _), ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    refine ((isBigO_rpow_rpow_atTop_of_le ?_).comp_tendsto
      tendsto_natCast_atTop_atTop).const_mul_left _
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hhigh : (fun n : ℕ ↦ (((n : ℝ) ^ δ) ^ (r - q))⁻¹ * ∫ ω, G n ω ∂P) =O[atTop]
      fun n ↦ (n : ℝ) ^ ε := by
    have hd : d ≤ δ * (r - q : ℕ) := (div_le_iff₀' hδ).1
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_sub_of_add_le' hr))
    refine ((isBigO_refl (fun n : ℕ ↦ (((n : ℝ) ^ δ) ^ (r - q))⁻¹) atTop).mul hGO).trans
      (((isBigO_rpow_rpow_atTop_of_le (a := -(δ * (r - q : ℕ)) + d) (by linarith)).comp_tendsto
        tendsto_natCast_atTop_atTop).congr' ?_ .rfl)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Function.comp_apply, Real.rpow_add (by exact_mod_cast hn), Real.rpow_neg (by positivity),
      Real.rpow_mul_natCast (by positivity)]
  refine .trans (.of_bound 1 (hle.mono fun n hn ↦ ?_)) (hlow.add hhigh)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity), one_mul]
  exact hn.trans (le_abs_self _)

/-- A constant sequence has subpolynomial moments. -/
protected theorem const [IsFiniteMeasure P] (c : E) :
    HasSubpolynomialMoments P fun _ _ ↦ c :=
  ⟨fun _ _ ↦ memLp_const c, fun q _ hε ↦ ((isLittleO_const_id_atTop (∫ _, ‖c‖ ^ q ∂P)).comp_tendsto
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop)).isBigO⟩

/-- The sum of two sequences with subpolynomial moments has subpolynomial moments. -/
protected theorem add [IsFiniteMeasure P] (hf : HasSubpolynomialMoments P f)
    (hg : HasSubpolynomialMoments P g) : HasSubpolynomialMoments P fun n ω ↦ f n ω + g n ω := by
  refine ⟨fun q n ↦ (hf.memLp q n).add (hg.memLp q n), fun q ε hε ↦
    (isBigO_of_le _ fun n ↦ ?_).trans (((hf.isBigO q hε).add (hg.isBigO q hε)).const_mul_left
      (2 ^ (q - 1)))⟩
  have hfi := (hf.memLp q n).integrable_norm_pow'
  have hgi := (hg.memLp q n).integrable_norm_pow'
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity), ← integral_add hfi hgi,
    ← integral_const_mul]
  refine (integral_mono ((hf.memLp q n).add (hg.memLp q n)).integrable_norm_pow'
    ((hfi.add hgi).const_mul _) fun ω ↦ ?_).trans (le_abs_self _)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) q).trans
    (add_pow_le (norm_nonneg _) (norm_nonneg _) q)

/-- A finite sum of sequences with subpolynomial moments has subpolynomial moments. -/
protected theorem sum [IsFiniteMeasure P] {κ : Type*} {s : Finset κ} {F : κ → ℕ → Ω → E}
    (hF : ∀ a ∈ s, HasSubpolynomialMoments P (F a)) :
    HasSubpolynomialMoments P fun n ω ↦ ∑ a ∈ s, F a n ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasSubpolynomialMoments.const (P := P) (0 : E)
  | insert a s ha ih =>
    simpa only [sum_insert ha] using (hF a (mem_insert_self a s)).add
      (ih fun b hb ↦ hF b (mem_insert_of_mem hb))

/-- The moments of a sequence with subpolynomial moments are negligible against every negative power
of the index. -/
theorem tendsto_rpow_neg_mul_integral (hf : HasSubpolynomialMoments P f) (q : ℕ) {a : ℝ}
    (ha : 0 < a) : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-a) * ∫ ω, ‖f n ω‖ ^ q ∂P) atTop (𝓝 0) := by
  refine ((isBigO_refl _ _).mul (hf.isBigO q (half_pos ha))).trans_tendsto
    (((tendsto_rpow_neg_atTop (half_pos ha)).comp tendsto_natCast_atTop_atTop).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply, ← Real.rpow_add (by exact_mod_cast hn)]
  congr 1
  ring

/-- The moments of a sequence with subpolynomial moments are summable against every power of the
index of exponent less than `-1`. -/
theorem summable_rpow_neg_mul_integral (hf : HasSubpolynomialMoments P f) (q : ℕ) {p : ℝ}
    (hp : 1 < p) : Summable fun n : ℕ ↦ (n : ℝ) ^ (-p) * ∫ ω, ‖f n ω‖ ^ q ∂P := by
  refine summable_of_isBigO_nat (Real.summable_nat_rpow.2 (by linarith : -p + (p - 1) / 2 < -1))
    (((isBigO_refl _ _).mul (hf.isBigO q (half_pos (sub_pos.2 hp)))).congr' .rfl ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.rpow_add (by exact_mod_cast hn)]

end HasSubpolynomialMoments

/-- **Suprema of polynomially many random variables.** Let `X n i`, `i : I n`, be `O(n ^ d)` random
variables whose moments of each order are finite and bounded uniformly in `n` and `i`. Then the
supremum norms of the vectors `X n` have subpolynomial moments. No independence is needed. -/
theorem hasSubpolynomialMoments_norm_pi [IsFiniteMeasure P] {I : ℕ → Type*} [∀ n, Fintype (I n)]
    {d : ℝ} (hI : (fun n ↦ (Fintype.card (I n) : ℝ)) =O[atTop] fun n ↦ (n : ℝ) ^ d)
    {X : ∀ n, I n → Ω → E} (hX : ∀ (q : ℕ) n i, MemLp (X n i) q P)
    (hB : ∀ q : ℕ, ∃ B, ∀ n i, ∫ ω, ‖X n i ω‖ ^ q ∂P ≤ B) :
    HasSubpolynomialMoments P fun n ω ↦ ‖fun i ↦ X n i ω‖ := by
  have hi (q n i) : Integrable (fun ω ↦ ‖X n i ω‖ ^ q) P := (hX q n i).integrable_norm_pow'
  refine .of_norm_pow_le (d := d)
    (fun n ↦ (memLp_pi_iff.2 fun i ↦ hX 0 n i).aestronglyMeasurable.norm)
    fun q ↦ ⟨q + 1, q.le_succ, fun n ω ↦ ∑ i, ‖X n i ω‖ ^ (q + 1), fun n ↦ .of_forall fun ω ↦ ?_,
      fun n ↦ integrable_finsetSum _ fun i _ ↦ hi _ n i, ?_⟩
  · rw [norm_norm]
    exact Pi.norm_pow_le_sum_norm_pow _ q.succ_ne_zero
  · obtain ⟨B, hB⟩ := hB (q + 1)
    refine (isBigO_of_le _ fun n ↦ ?_).trans (hI.const_mul_left |B|)
    rw [integral_finsetSum _ fun i _ ↦ hi _ n i,
      Real.norm_of_nonneg (sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ by positivity),
      Real.norm_of_nonneg (by positivity), mul_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ |B| fun i _ ↦ (hB n i).trans (le_abs_self B)

end TauCeti
