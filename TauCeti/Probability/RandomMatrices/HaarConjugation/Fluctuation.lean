/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.HaarConjugation.SchwingerDyson
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Trace.Normalized
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Traces of centred words in Haar conjugated matrices

Let `U i`, `i : ι`, be independent Haar distributed `n × n` unitary matrices, or more generally let
the family `U` have a left-invariant law. Consider a word of letters `(i, X)` in which consecutive
labels are different and every matrix `X` has trace zero, evaluated as the product of the conjugates
`U i * X * star (U i)` (`TauCeti.conjWord`). This file proves that the normalized trace of such an
alternating centred word has mean square `O(n⁻²)`, with a constant depending only on a bound for the
length of the word and for the operator norms of the letters
(`TauCeti.exists_integral_norm_sq_normalized_trace_conjWord_le`).

The proof is by induction on the length, and uses neither concentration of measure on the unitary
group nor a formula for the integrals of products of entries. If the first and last letters have
the same label, cyclicity of the trace merges them into one letter; splitting it into its centring
and a scalar gives two shorter alternating centred words. Otherwise, the Schwinger–Dyson equation
`TauCeti.integral_trace_conjWord_schwingerDyson` for the label of the last letter, tested against
the adjoint word, bounds the mean square by the traces of proper prefixes, which are again
alternating and centred, and by an error `O(n⁻²)`.

## Main results

* `TauCeti.exists_integral_norm_sq_normalized_trace_conjWord_le`: the uniform `O(n⁻²)` bound.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §5.4.
-/

public section

open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace TauCeti

universe u v

variable {n : Type v} {ι : Type u} [Fintype n] [DecidableEq n]

/-- The normalized trace of a word. -/
private noncomputable def wordTrace (U : ι → unitaryGroup n ℂ) (w : List (ι × Matrix n n ℂ)) : ℂ :=
  (Fintype.card n : ℂ)⁻¹ * (conjWord U w).trace

private theorem continuous_wordTrace (w : List (ι × Matrix n n ℂ)) :
    Continuous fun U : ι → unitaryGroup n ℂ ↦ wordTrace U w :=
  continuous_const.mul (continuous_conjWord w).matrix_trace

private theorem norm_wordTrace_le (U : ι → unitaryGroup n ℂ) {w : List (ι × Matrix n n ℂ)} {D : ℝ}
    (hw : ∀ x ∈ w, ‖x.2‖ ≤ D) : ‖wordTrace U w‖ ≤ D ^ w.length :=
  (norm_normalized_trace_le_l2_opNorm _).trans (l2_opNorm_conjWord_le U hw)

private theorem conj_wordTrace (U : ι → unitaryGroup n ℂ) (w : List (ι × Matrix n n ℂ)) :
    star (wordTrace U w) = wordTrace U (w.map (Prod.map id star)).reverse := by
  rw [wordTrace, wordTrace, ← star_conjWord, star_eq_conjTranspose, trace_conjTranspose, star_mul',
    star_inv₀, star_natCast]

/-- The normalized trace of a word whose single letter has trace zero vanishes. -/
private theorem wordTrace_singleton_of_trace_eq_zero (U : ι → unitaryGroup n ℂ)
    {x : ι × Matrix n n ℂ} (hx : x.2.trace = 0) : wordTrace U [x] = 0 := by
  rw [wordTrace, conjWord_cons, conjWord_nil, mul_one, trace_conjStarAlgAut, hx, mul_zero]

private theorem wordTrace_nil [Nonempty n] (U : ι → unitaryGroup n ℂ) :
    wordTrace U ([] : List (ι × Matrix n n ℂ)) = 1 := by
  simp [wordTrace]

/-- If the first and last letters `x` and `y` of a word have the same label, cyclicity of the trace
merges them into the letter `y.2 * x.2`, from which any scalar matrix can be split off. -/
private theorem wordTrace_cons_append_singleton (U : ι → unitaryGroup n ℂ)
    {x y : ι × Matrix n n ℂ} (hxy : x.1 = y.1) (v : List (ι × Matrix n n ℂ)) (s : ℂ) :
    wordTrace U (x :: (v ++ [y])) =
      wordTrace U ((x.1, y.2 * x.2 - s • 1) :: v) + s * wordTrace U v := by
  simp only [wordTrace, conjWord_cons, conjWord_append, conjWord_nil, map_sub, map_mul, map_smul,
    map_one, mul_one, ← hxy]
  rw [trace_mul_cycle' _ (conjWord U v), ← Matrix.mul_assoc]
  simp only [sub_mul, trace_sub, smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
  ring

/-- The hypotheses on a centred alternating word of length at most `m` with letters of norm at most
`D`. -/
private structure IsCentredWord (m : ℕ) (D : ℝ) (w : List (ι × Matrix n n ℂ)) : Prop where
  ne_nil : w ≠ []
  length_le : w.length ≤ m
  isChain : (w.map Prod.fst).IsChain (· ≠ ·)
  trace_eq_zero : ∀ x ∈ w, x.2.trace = 0
  norm_le : ∀ x ∈ w, ‖x.2‖ ≤ D

private theorem IsCentredWord.of_infix {m : ℕ} {D : ℝ} {w w' : List (ι × Matrix n n ℂ)}
    (hw : IsCentredWord m D w) (h : w' <:+: w) (hne : w' ≠ []) : IsCentredWord m D w' where
  ne_nil := hne
  length_le := h.length_le.trans hw.length_le
  isChain := hw.isChain.infix (h.map _)
  trace_eq_zero x hx := hw.trace_eq_zero x (h.subset hx)
  norm_le x hx := hw.norm_le x (h.subset hx)

private theorem IsCentredWord.mono_norm {m : ℕ} {D D' : ℝ} {w : List (ι × Matrix n n ℂ)}
    (hw : IsCentredWord m D w) (h : D ≤ D') : IsCentredWord m D' w where
  __ := hw
  norm_le x hx := (hw.norm_le x hx).trans h

section

variable [Countable ι] {μ : Measure (ι → unitaryGroup n ℂ)} [IsProbabilityMeasure μ]

private theorem integrable_norm_sq_wordTrace (w : List (ι × Matrix n n ℂ)) :
    Integrable (fun U ↦ ‖wordTrace U w‖ ^ 2) μ :=
  ((continuous_wordTrace w).norm.pow 2).integrable_of_compactSpace

/-- The induction step when the two ends of the word have the same label: by cyclicity of the trace
the two end letters merge, and the merged letter is the sum of its centring and of a scalar. -/
private theorem integral_norm_sq_wordTrace_cons_append_le {m : ℕ} {D K : ℝ} (hD : 1 ≤ D)
    (hK : ∀ w : List (ι × Matrix n n ℂ), IsCentredWord m (2 * D ^ 2) w →
      ∫ U, ‖wordTrace U w‖ ^ 2 ∂μ ≤ K)
    {x y : ι × Matrix n n ℂ} {v : List (ι × Matrix n n ℂ)} (hxy : x.1 = y.1)
    (hw : IsCentredWord (m + 1) D (x :: (v ++ [y]))) :
    ∫ U, ‖wordTrace U (x :: (v ++ [y]))‖ ^ 2 ∂μ ≤ (2 + 2 * D ^ 4) * K := by
  set s : ℂ := normalizedTraceCLM (y.2 * x.2)
  have hyx : ‖y.2 * x.2‖ ≤ D ^ 2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul (hw.norm_le y (by simp)) (hw.norm_le x (by simp))
      (norm_nonneg _) (zero_le_one.trans hD))
  have hsD : ‖s‖ ≤ D ^ 2 := (norm_normalizedTraceCLM_apply_le _).trans hyx
  have hD2 : D ≤ 2 * D ^ 2 := by nlinarith
  have hv : v ≠ [] := by
    rintro rfl
    simpa [hxy] using hw.isChain
  have hlen : v.length + 1 ≤ m := by simpa using hw.length_le
  have hinfix : v <:+: x :: (v ++ [y]) := ⟨[x], [y], by simp⟩
  have hv' : IsCentredWord m (2 * D ^ 2) v :=
    { (hw.of_infix hinfix hv).mono_norm hD2 with length_le := by omega }
  have hz' : IsCentredWord m (2 * D ^ 2) ((x.1, y.2 * x.2 - s • 1) :: v) := by
    refine ⟨List.cons_ne_nil _ _, hlen, ?_, ?_, ?_⟩
    · exact hw.isChain.infix (l₁ := x.1 :: v.map Prod.fst) ⟨[], [y.1], by simp⟩
    · exact List.forall_mem_cons.2
        ⟨trace_sub_normalizedTraceCLM_smul_one _, hv'.trace_eq_zero⟩
    · exact List.forall_mem_cons.2 ⟨(norm_sub_normalizedTraceCLM_smul_one_le _).trans
        (mul_le_mul_of_nonneg_left hyx zero_le_two), hv'.norm_le⟩
  have hint (w : List (ι × Matrix n n ℂ)) := integrable_norm_sq_wordTrace (μ := μ) w
  calc _ ≤ ∫ U, (2 * ‖wordTrace U ((x.1, y.2 * x.2 - s • 1) :: v)‖ ^ 2 +
        2 * D ^ 4 * ‖wordTrace U v‖ ^ 2) ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun U ↦ sq_nonneg _)
          (((hint _).const_mul _).add ((hint _).const_mul _)) (.of_forall fun U ↦ ?_)
        simp only [wordTrace_cons_append_singleton U hxy v s]
        calc _ ≤ (‖wordTrace U ((x.1, y.2 * x.2 - s • 1) :: v)‖ + D ^ 2 * ‖wordTrace U v‖) ^ 2 := by
              gcongr
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul]
              gcongr
          _ ≤ _ := add_sq_le.trans_eq (by ring)
    _ ≤ 2 * K + 2 * D ^ 4 * K := by
        rw [integral_add ((hint _).const_mul _) ((hint _).const_mul _), integral_const_mul,
          integral_const_mul]
        gcongr
        exacts [hK _ hz', hK _ hv']
    _ = _ := by ring

end

section SchwingerDyson

variable [DecidableEq ι]

/-- The two-trace term of the Schwinger–Dyson equation, in normalized traces. -/
private noncomputable def splitSum (i : ι) (U : ι → unitaryGroup n ℂ)
    (w : List (ι × Matrix n n ℂ)) : ℂ :=
  ∑ k ∈ range w.length, if (w.map Prod.fst)[k]? = some i then
    wordTrace U (w.take k) * wordTrace U (w.drop k) -
      wordTrace U (w.take (k + 1)) * wordTrace U (w.drop (k + 1)) else 0

/-- The one-trace term of the Schwinger–Dyson equation, in normalized traces. -/
private noncomputable def mergeSum (i : ι) (U : ι → unitaryGroup n ℂ)
    (w v : List (ι × Matrix n n ℂ)) : ℂ :=
  ∑ k ∈ range v.length, if (v.map Prod.fst)[k]? = some i then
    wordTrace U (w ++ v.drop k ++ v.take k) -
      wordTrace U (w ++ v.drop (k + 1) ++ v.take (k + 1)) else 0

/-- The bound for the terms of `splitSum` which come from proper prefixes. -/
private noncomputable def splitBound (i : ι) (D : ℝ) (U : ι → unitaryGroup n ℂ)
    (u : List (ι × Matrix n n ℂ)) : ℝ :=
  ∑ k ∈ range u.length, if (u.map Prod.fst)[k]? = some i then
    D ^ (u.length + 1) * (‖wordTrace U (u.take k)‖ + ‖wordTrace U (u.take (k + 1))‖) else 0

private theorem continuous_splitSum (i : ι) (w : List (ι × Matrix n n ℂ)) :
    Continuous fun U : ι → unitaryGroup n ℂ ↦ splitSum i U w := by
  refine continuous_finsetSum _ fun k _ ↦ ?_
  split_ifs
  · exact ((continuous_wordTrace _).mul (continuous_wordTrace _)).sub
      ((continuous_wordTrace _).mul (continuous_wordTrace _))
  · exact continuous_const

private theorem continuous_mergeSum (i : ι) (w v : List (ι × Matrix n n ℂ)) :
    Continuous fun U : ι → unitaryGroup n ℂ ↦ mergeSum i U w v := by
  refine continuous_finsetSum _ fun k _ ↦ ?_
  split_ifs
  · exact (continuous_wordTrace _).sub (continuous_wordTrace _)
  · exact continuous_const

private theorem continuous_splitBound (i : ι) (D : ℝ) (w : List (ι × Matrix n n ℂ)) :
    Continuous fun U : ι → unitaryGroup n ℂ ↦ splitBound i D U w := by
  refine continuous_finsetSum _ fun k _ ↦ ?_
  split_ifs
  · exact continuous_const.mul ((continuous_wordTrace _).norm.add (continuous_wordTrace _).norm)
  · exact continuous_const

/-- When the last letter `y` has trace zero, the last term of `splitSum` is minus the normalized
trace of the whole word, and the other terms only involve proper prefixes. -/
private theorem norm_splitSum_append_add_le [Nonempty n] {D : ℝ} (hD : 1 ≤ D)
    (U : ι → unitaryGroup n ℂ) {u : List (ι × Matrix n n ℂ)} {y : ι × Matrix n n ℂ}
    (hy : y.2.trace = 0) (hw : ∀ x ∈ u ++ [y], ‖x.2‖ ≤ D) :
    ‖splitSum y.1 U (u ++ [y]) + wordTrace U (u ++ [y])‖ ≤ splitBound y.1 D U u := by
  have hdrop (k : ℕ) : ‖wordTrace U ((u ++ [y]).drop k)‖ ≤ D ^ (u.length + 1) :=
    (norm_wordTrace_le U fun x hx ↦ hw x (List.mem_of_mem_drop hx)).trans
      (pow_le_pow_right₀ hD (by simp))
  have hlast : (if ((u ++ [y]).map Prod.fst)[u.length]? = some y.1 then
      wordTrace U ((u ++ [y]).take u.length) * wordTrace U ((u ++ [y]).drop u.length) -
        wordTrace U ((u ++ [y]).take (u.length + 1)) *
          wordTrace U ((u ++ [y]).drop (u.length + 1)) else 0) = -wordTrace U (u ++ [y]) := by
    rw [List.take_of_length_le (i := u.length + 1) (by simp),
      List.drop_of_length_le (i := u.length + 1) (by simp), List.drop_left, wordTrace_nil,
      wordTrace_singleton_of_trace_eq_zero U hy]
    simp
  rw [splitSum, List.length_append, List.length_singleton, sum_range_succ, hlast,
    neg_add_cancel_right]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
  rw [mem_range] at hk
  rw [List.map_append, List.getElem?_append_left (by simpa using hk),
    List.take_append_of_le_length hk.le, List.take_append_of_le_length hk]
  split_ifs
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_add, mul_comm ‖wordTrace U (u.take k)‖,
      mul_comm ‖wordTrace U (u.take (k + 1))‖]
    gcongr <;> exact hdrop _
  · simp

/-- The one-trace term is bounded in terms of the lengths and the letters only. -/
private theorem norm_mergeSum_le {D : ℝ} (hD : 1 ≤ D) (i : ι) (U : ι → unitaryGroup n ℂ)
    {w v : List (ι × Matrix n n ℂ)} (hw : ∀ x ∈ w, ‖x.2‖ ≤ D) (hv : ∀ x ∈ v, ‖x.2‖ ≤ D) :
    ‖mergeSum i U w v‖ ≤ 2 * v.length * D ^ (w.length + v.length) := by
  have hterm (k : ℕ) :
      ‖wordTrace U (w ++ v.drop k ++ v.take k)‖ ≤ D ^ (w.length + v.length) := by
    have hlen : (w ++ v.drop k ++ v.take k).length ≤ w.length + v.length := by
      simp only [List.length_append, List.length_drop, List.length_take]
      omega
    refine (norm_wordTrace_le U fun x hx ↦ ?_).trans (pow_le_pow_right₀ hD hlen)
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    exacts [hw x hx, hv x (List.mem_of_mem_drop hx), hv x (List.mem_of_mem_take hx)]
  calc ‖mergeSum i U w v‖ ≤ ∑ _k ∈ range v.length, 2 * D ^ (w.length + v.length) := by
        refine norm_sum_le_of_le _ fun k _ ↦ ?_
        split_ifs
        · exact (norm_sub_le _ _).trans ((add_le_add (hterm k) (hterm (k + 1))).trans_eq
            (two_mul _).symm)
        · rw [norm_zero]
          positivity
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

variable [Countable ι] {μ : Measure (ι → unitaryGroup n ℂ)} [IsProbabilityMeasure μ]

/-- The Schwinger–Dyson equation in normalized traces: dividing by the cube of the dimension leaves
the one-trace term with a factor `n⁻²`. -/
private theorem integral_splitSum_mul_wordTrace_add_mergeSum [μ.IsMulLeftInvariant]
    [Nonempty n] (i : ι)
    (w v : List (ι × Matrix n n ℂ)) :
    ∫ U, (splitSum i U w * wordTrace U v + (Fintype.card n : ℂ)⁻¹ ^ 2 * mergeSum i U w v) ∂μ =
      0 := by
  have hN : (Fintype.card n : ℂ) ≠ 0 := by simp
  have htr (U : ι → unitaryGroup n ℂ) (z : List (ι × Matrix n n ℂ)) :
      (conjWord U z).trace = Fintype.card n * wordTrace U z := by
    rw [wordTrace, mul_inv_cancel_left₀ hN]
  have h := integral_trace_conjWord_schwingerDyson (μ := μ) i w v
  have hscale (U : ι → unitaryGroup n ℂ) : (∑ k ∈ range w.length,
        if (w.map Prod.fst)[k]? = some i then
          (conjWord U (w.take k)).trace * (conjWord U (w.drop k)).trace -
            (conjWord U (w.take (k + 1))).trace * (conjWord U (w.drop (k + 1))).trace else 0) *
        (conjWord U v).trace + (∑ k ∈ range v.length, if (v.map Prod.fst)[k]? = some i then
        (conjWord U (w ++ v.drop k ++ v.take k)).trace -
          (conjWord U (w ++ v.drop (k + 1) ++ v.take (k + 1))).trace else 0) =
      (Fintype.card n : ℂ) ^ 3 *
        (splitSum i U w * wordTrace U v + (Fintype.card n : ℂ)⁻¹ ^ 2 * mergeSum i U w v) := by
    simp only [htr, mul_mul_mul_comm (Fintype.card n : ℂ), ← mul_sub, ← mul_ite_zero, ← mul_sum]
    rw [← splitSum, ← mergeSum]
    field_simp
  simp_rw [hscale, integral_const_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero 3 hN)

/-- The Schwinger–Dyson equation tested against the adjoint word, solved for the mean square of the
normalized trace of a word. -/
private theorem ofReal_integral_norm_sq_wordTrace [μ.IsMulLeftInvariant] [Nonempty n] (i : ι)
    (w : List (ι × Matrix n n ℂ)) :
    ((∫ U, ‖wordTrace U w‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∫ U, ((splitSum i U w + wordTrace U w) * star (wordTrace U w) +
        (Fintype.card n : ℂ)⁻¹ ^ 2 * mergeSum i U w (w.map (Prod.map id star)).reverse) ∂μ := by
  have hT : Continuous fun U : ι → unitaryGroup n ℂ ↦ wordTrace U w := continuous_wordTrace w
  have hTi := integrable_norm_sq_wordTrace (μ := μ) w
  have hi : Integrable (fun U ↦ (splitSum i U w + wordTrace U w) * star (wordTrace U w) +
      (Fintype.card n : ℂ)⁻¹ ^ 2 * mergeSum i U w (w.map (Prod.map id star)).reverse) μ :=
    ((((continuous_splitSum _ w).add hT).mul hT.star).add
      (continuous_const.mul (continuous_mergeSum _ w _))).integrable_of_compactSpace
  rw [← integral_complex_ofReal, eq_comm, ← sub_eq_zero]
  refine (integral_sub hi hTi.ofReal).symm.trans (Eq.trans ?_
    (integral_splitSum_mul_wordTrace_add_mergeSum (μ := μ) i w (w.map (Prod.map id star)).reverse))
  refine integral_congr_ae (.of_forall fun U ↦ ?_)
  simp only [RCLike.ofReal_pow, ← RCLike.mul_conj, starRingEnd_apply, ← conj_wordTrace]
  ring

/-- Mean square of the normalized trace of a word whose last letter has trace zero, in terms of the
normalized traces of its proper prefixes. -/
private theorem integral_norm_sq_wordTrace_append_le [μ.IsMulLeftInvariant] [Nonempty n]
    {D : ℝ} (hD : 1 ≤ D)
    {u : List (ι × Matrix n n ℂ)} {y : ι × Matrix n n ℂ} (hy : y.2.trace = 0)
    (hw : ∀ x ∈ u ++ [y], ‖x.2‖ ≤ D) :
    ∫ U, ‖wordTrace U (u ++ [y])‖ ^ 2 ∂μ ≤ ∫ U, splitBound y.1 D U u ^ 2 ∂μ +
      4 * (u.length + 1) * D ^ (2 * (u.length + 1)) / Fintype.card n ^ 2 := by
  set w := u ++ [y]
  set v := (w.map (Prod.map id star)).reverse with hvdef
  set c : ℝ := 2 * (u.length + 1) * D ^ (2 * (u.length + 1)) / Fintype.card n ^ 2 with hc
  have hv : ∀ x ∈ v, ‖x.2‖ ≤ D := by
    simp only [v, List.mem_reverse, List.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    simpa using hw x hx
  have hmerge (U : ι → unitaryGroup n ℂ) :
      ‖(Fintype.card n : ℂ)⁻¹ ^ 2 * mergeSum y.1 U w v‖ ≤ c := by
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast, inv_pow, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ((norm_mergeSum_le hD y.1 U hw hv).trans_eq ?_)
      (sq_nonneg _)
    simp [v, w, two_mul]
  have hTi := integrable_norm_sq_wordTrace (μ := μ) w
  have hBi : Integrable (fun U ↦ splitBound y.1 D U u ^ 2) μ :=
    ((continuous_splitBound y.1 D u).pow 2).integrable_of_compactSpace
  have hBT : Integrable (fun U ↦ splitBound y.1 D U u ^ 2 + ‖wordTrace U w‖ ^ 2) μ := hBi.add hTi
  have hbound : ∫ U, ‖wordTrace U w‖ ^ 2 ∂μ ≤
      ∫ U, ((splitBound y.1 D U u ^ 2 + ‖wordTrace U w‖ ^ 2) / 2 + c) ∂μ := by
    rw [← Real.norm_of_nonneg (integral_nonneg fun U ↦ sq_nonneg ‖wordTrace U w‖),
      ← Complex.norm_real, ofReal_integral_norm_sq_wordTrace y.1 w, ← hvdef]
    refine norm_integral_le_of_norm_le
      ((hBT.div_const 2).add (integrable_const c)) (.of_forall fun U ↦ ?_)
    refine (norm_add_le _ _).trans (add_le_add ?_ (hmerge U))
    rw [norm_mul, norm_star]
    nlinarith [norm_splitSum_append_add_le hD U hy hw, norm_nonneg (wordTrace U w),
      sq_nonneg (splitBound y.1 D U u - ‖wordTrace U w‖)]
  rw [integral_add (hBT.div_const 2) (integrable_const c), integral_div,
    integral_add hBi hTi, integral_const, probReal_univ, one_smul] at hbound
  have hc' : 4 * (u.length + 1) * D ^ (2 * (u.length + 1)) / Fintype.card n ^ 2 = 2 * c := by
    rw [hc]
    ring
  rw [hc']
  linarith

/-- The bound for the induction step when the two ends of the word have different labels: every
prefix which occurs in the Schwinger–Dyson equation is a shorter centred alternating word. -/
private theorem integral_splitBound_sq_le {m : ℕ} {D K : ℝ} (hD : 1 ≤ D)
    (hK : ∀ w : List (ι × Matrix n n ℂ), IsCentredWord m D w →
      ∫ U, ‖wordTrace U w‖ ^ 2 ∂μ ≤ K)
    {i : ι} {u : List (ι × Matrix n n ℂ)} (hu : IsCentredWord m D u)
    (hi : (u.map Prod.fst).head? ≠ some i) :
    ∫ U, splitBound i D U u ^ 2 ∂μ ≤ 4 * u.length ^ 2 * D ^ (2 * (u.length + 1)) * K := by
  have hint (w : List (ι × Matrix n n ℂ)) := integrable_norm_sq_wordTrace (μ := μ) w
  have hK0 : 0 ≤ K := (integral_nonneg fun U ↦ sq_nonneg _).trans (hK u hu)
  have hprefix {k : ℕ} (hk : k ≠ 0) : ∫ U, ‖wordTrace U (u.take k)‖ ^ 2 ∂μ ≤ K :=
    hK _ (hu.of_infix (List.take_prefix k u).isInfix (by simp [hk, hu.ne_nil]))
  have hterm (k : ℕ) : ∫ U, (if (u.map Prod.fst)[k]? = some i then D ^ (u.length + 1) *
      (‖wordTrace U (u.take k)‖ + ‖wordTrace U (u.take (k + 1))‖) else 0) ^ 2 ∂μ ≤
        4 * D ^ (2 * (u.length + 1)) * K := by
    split_ifs with h
    · have hk : k ≠ 0 := by
        rintro rfl
        exact hi (by rwa [List.head?_eq_getElem?])
      calc _ ≤ ∫ U, D ^ (2 * (u.length + 1)) * (2 * (‖wordTrace U (u.take k)‖ ^ 2 +
            ‖wordTrace U (u.take (k + 1))‖ ^ 2)) ∂μ := by
            refine integral_mono_of_nonneg (.of_forall fun U ↦ sq_nonneg _)
              ((((hint _).add (hint _)).const_mul 2).const_mul _) (.of_forall fun U ↦ ?_)
            simp only [mul_pow, ← pow_mul, mul_comm _ 2]
            gcongr
            exact add_sq_le
        _ ≤ D ^ (2 * (u.length + 1)) * (2 * (K + K)) := by
            rw [integral_const_mul, integral_const_mul, integral_add (hint _) (hint _)]
            gcongr
            exacts [hprefix hk, hprefix k.succ_ne_zero]
        _ = _ := by ring
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
      positivity
  have hterm_int (k : ℕ) : Integrable (fun U ↦ (if (u.map Prod.fst)[k]? = some i then
      D ^ (u.length + 1) * (‖wordTrace U (u.take k)‖ + ‖wordTrace U (u.take (k + 1))‖)
        else 0) ^ 2) μ := by
    refine Continuous.integrable_of_compactSpace (.pow ?_ 2)
    split_ifs
    · exact continuous_const.mul ((continuous_wordTrace _).norm.add (continuous_wordTrace _).norm)
    · exact continuous_const
  calc _ ≤ ∫ U, u.length * ∑ k ∈ range u.length, (if (u.map Prod.fst)[k]? = some i then
        D ^ (u.length + 1) * (‖wordTrace U (u.take k)‖ + ‖wordTrace U (u.take (k + 1))‖)
          else 0) ^ 2 ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun U ↦ sq_nonneg _)
          ((integrable_finsetSum _ fun k _ ↦ hterm_int k).const_mul _) (.of_forall fun U ↦ ?_)
        simp only [splitBound]
        simpa only [card_range] using sq_sum_le_card_mul_sum_sq (s := range u.length)
          (f := fun k ↦ if (u.map Prod.fst)[k]? = some i then D ^ (u.length + 1) *
            (‖wordTrace U (u.take k)‖ + ‖wordTrace U (u.take (k + 1))‖) else 0)
    _ ≤ u.length * ∑ _k ∈ range u.length, 4 * D ^ (2 * (u.length + 1)) * K := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hterm_int k]
        gcongr with k
        exact hterm k
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

end SchwingerDyson

/-- The induction step. A bound for centred alternating words of length at most `m` gives one for
length at most `m + 1`. -/
private theorem integral_norm_sq_wordTrace_le_succ [Countable ι] [Nonempty n]
    {μ : Measure (ι → unitaryGroup n ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {m : ℕ} {D K : ℝ} (hD : 1 ≤ D) (hK0 : 0 ≤ K)
    (hK : ∀ w : List (ι × Matrix n n ℂ), IsCentredWord m (2 * D ^ 2) w →
      ∫ U, ‖wordTrace U w‖ ^ 2 ∂μ ≤ K / Fintype.card n ^ 2)
    {w : List (ι × Matrix n n ℂ)} (hw : IsCentredWord (m + 1) D w) :
    ∫ U, ‖wordTrace U w‖ ^ 2 ∂μ ≤ ((2 + 2 * D ^ 4) * K + 4 * m ^ 2 * D ^ (2 * (m + 1)) * K +
      4 * (m + 1) * D ^ (2 * (m + 1))) / Fintype.card n ^ 2 := by
  classical
  obtain rfl | ⟨u, y, rfl⟩ := w.eq_nil_or_concat'
  · exact (hw.ne_nil rfl).elim
  have hy : y.2.trace = 0 := hw.trace_eq_zero y (by simp)
  rcases u with _ | ⟨x, v⟩
  · simp only [List.nil_append, wordTrace_singleton_of_trace_eq_zero _ hy, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity
  by_cases hxy : x.1 = y.1
  · refine (integral_norm_sq_wordTrace_cons_append_le hD hK hxy hw).trans ?_
    rw [← mul_div_assoc]
    gcongr
    have : 0 ≤ 4 * (m : ℝ) ^ 2 * D ^ (2 * (m + 1)) * K := by positivity
    have : 0 ≤ 4 * ((m : ℝ) + 1) * D ^ (2 * (m + 1)) := by positivity
    linarith
  · have hlen : (x :: v).length ≤ m := by simpa using hw.length_le
    have hu : IsCentredWord m D (x :: v) :=
      { hw.of_infix (List.prefix_append _ _).isInfix (List.cons_ne_nil _ _) with
        length_le := hlen }
    refine (integral_norm_sq_wordTrace_append_le hD hy hw.norm_le).trans ((add_le_add_left
      (integral_splitBound_sq_le hD (fun w hw ↦ hK w (hw.mono_norm (by nlinarith))) hu
        (by simpa using hxy)) _).trans ?_)
    rw [← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right
      (add_le_add (le_add_of_nonneg_of_le (by positivity) ?_) ?_) (sq_nonneg _) <;> gcongr

/-- **Traces of alternating centred words in Haar conjugates.** Let `ι` be countable. For every
length `m` and every `D` there is a constant `K` such that, for `n × n` unitary matrices `U i` with
a left-invariant joint law, for instance independent Haar distributed ones, every nonempty word of
at most `m` letters `(i, X)` with consecutive labels different, `tr X = 0` and `‖X‖ ≤ D` satisfies
`E |n⁻¹ tr (∏ U i * X * star (U i))|² ≤ K / n²`. The constant does not depend on `n`. -/
theorem exists_integral_norm_sq_normalized_trace_conjWord_le {ι : Type u} [Countable ι] (m : ℕ)
    (D : ℝ) :
    ∃ K : ℝ, ∀ {n : Type v} [Fintype n] [DecidableEq n] (μ : Measure (ι → unitaryGroup n ℂ))
      [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (w : List (ι × Matrix n n ℂ)),
      w ≠ [] → w.length ≤ m → (w.map Prod.fst).IsChain (· ≠ ·) → (∀ x ∈ w, x.2.trace = 0) →
      (∀ x ∈ w, ‖x.2‖ ≤ D) →
      ∫ U, ‖(Fintype.card n : ℂ)⁻¹ * (conjWord U w).trace‖ ^ 2 ∂μ ≤ K / Fintype.card n ^ 2 := by
  induction m generalizing D with
  | zero => exact ⟨0, fun _ _ _ w hw hlen ↦ (hw (List.length_eq_zero_iff.1 (by omega))).elim⟩
  | succ m ih =>
    obtain ⟨K, hK⟩ := ih (2 * max D 1 ^ 2)
    refine ⟨(2 + 2 * max D 1 ^ 4) * |K| + 4 * m ^ 2 * max D 1 ^ (2 * (m + 1)) * |K| +
      4 * (m + 1) * max D 1 ^ (2 * (m + 1)), fun {n} _ _ μ _ _ w hne hlen hchain htrace hnorm ↦ ?_⟩
    rcases isEmpty_or_nonempty n
    · simp
    exact integral_norm_sq_wordTrace_le_succ (le_max_right D 1) (abs_nonneg K)
      (fun w hw ↦ (hK μ w hw.ne_nil hw.length_le hw.isChain hw.trace_eq_zero hw.norm_le).trans
        (by gcongr; exact le_abs_self K))
      ⟨hne, hlen, hchain, htrace, fun x hx ↦ (hnorm x hx).trans (le_max_left D 1)⟩

end TauCeti
