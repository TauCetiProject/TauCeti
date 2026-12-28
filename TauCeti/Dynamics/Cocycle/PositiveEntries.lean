/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.Dynamics.Cocycle.LyapunovExponent
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Probability.HasLaw
import TauCeti.Analysis.Normed.Module.FiniteDimension.MatrixEntries
import TauCeti.Analysis.SpecificLimits.Cesaro.Basic
import TauCeti.Dynamics.BirkhoffSum.Integrable
import TauCeti.Dynamics.Cocycle.Measure
import TauCeti.Dynamics.Cocycle.NormedRing
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteDimensional
import TauCeti.Probability.Ergodic.IterateGrowth
import TauCeti.Probability.Ergodic.Kingman

/-!
# Cocycles of matrices with positive entries

Let `b` be a finite basis of a finite-dimensional real normed space `E`, let `T` preserve a finite
measure, and let the generator `A : Ω → E →L[ℝ] E` of a linear cocycle over `T` have, almost
everywhere, a matrix with positive entries in the basis `b`, the logarithm of each entry being
integrable (which makes `log⁺ ‖A‖` integrable). Then every entry of the matrix of
`A_n(x) = A(T^{n-1} x) ∘ ⋯ ∘ A(x)` grows at the same exponential rate as the operator norm
`‖A_n(x)‖`: when `E` carries an inner product, `(1 / n) log (A_n(x))_{ij}` converges almost
everywhere and in `L¹` to the top Lyapunov exponent `λ_0(x)`, for every pair of indices `(i, j)`.
No invertibility is assumed: Kingman's theorem applies directly to `log ‖A_n‖`.

The point is a comparison of an entry of the product with its norm that involves only the first
and the last factor. Write `A_n(x) = G C H` with `G = A(T^{n-1} x)`, `H = A(x)` and `C` the product
of the factors in between, whose entries are nonnegative. Then
`(G C H)_{ij} ≥ (min_k G_{ik}) (min_l H_{lj}) ∑_{k,l} C_{kl}`, and the entrywise sum
`∑_{k,l} C_{kl}` dominates `‖C‖` up to a constant depending only on `b`, while
`‖A_n(x)‖ ≤ ‖G‖ ‖C‖ ‖H‖`. So
`log ‖A_n(x)‖ - log (A_n(x))_{ij}` is bounded by `h(A(T^{n-1} x)) + h(A(x))` for an integrable
function `h`, and `h(A(T^{n-1} x)) / n → 0` almost everywhere by Birkhoff's theorem.

## Main results

* `MeasureTheory.AEStronglyMeasurable.integrable_posLog_norm_of_integrable_log_repr`: on a finite
  measure space, entries with integrable logarithms make `log⁺ ‖A‖` integrable.
* `MeasureTheory.MeasurePreserving.tendsto_log_norm_cocycle_of_repr_pos`: for a cocycle with
  positive entries, `(1 / n) log ‖A_n‖` converges to the top Lyapunov exponent almost everywhere
  and in `L¹`, and that exponent is integrable and invariant.
* `MeasureTheory.MeasurePreserving.tendsto_log_repr_cocycle`: the entries of a cocycle with
  positive entries grow at the rate of the top Lyapunov exponent, almost everywhere and in `L¹`.
* `Ergodic.tendsto_log_repr_cocycle`: over an ergodic map of a probability space, that rate is the
  constant `∫ λ_0`.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 25.21,
  p. 572.
* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019,
  Example 6.5.1, pp. 300–301.
-/

public section

open Filter MeasureTheory Module Topology
open scoped Ring

namespace TauCeti

variable {Ω E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Basis ι ℝ E)

/-! ### Entries of products -/

/-- The entries of a product of operators in a basis are given by matrix multiplication: the case
of `Module.Basis.repr_apply_eq_sum` for a product in `E →L[ℝ] E` and a single basis. -/
private theorem repr_mul_apply [Fintype ι] (G H : E →L[ℝ] E) (i j : ι) :
    b.repr ((G * H) (b j)) i = ∑ k, b.repr (G (b k)) i * b.repr (H (b j)) k := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, b.repr_apply_eq_sum b]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- A product of two operators with positive entries has positive entries. -/
private theorem repr_mul_pos [Finite ι] {G H : E →L[ℝ] E} (hG : ∀ k l, 0 < b.repr (G (b l)) k)
    (hH : ∀ k l, 0 < b.repr (H (b l)) k) (k l : ι) : 0 < b.repr ((G * H) (b l)) k := by
  have := Fintype.ofFinite ι
  rw [repr_mul_apply]
  exact Finset.sum_pos (fun m _ ↦ mul_pos (hG k m) (hH m l)) ⟨k, Finset.mem_univ k⟩

/-- The entries of `A_n(x)` are positive for `n ≥ 1` as soon as those of its factors are. -/
private theorem repr_cocycle_pos [Finite ι] {A : Ω → E →L[ℝ] E} {T : Ω → Ω} {x : Ω} {n : ℕ}
    (hn : 0 < n) (h : ∀ m < n, ∀ k l, 0 < b.repr (A (T^[m] x) (b l)) k) (k l : ι) :
    0 < b.repr (cocycle A T n x (b l)) k := by
  induction n, hn using Nat.le_induction generalizing k l with
  | base => simpa using h 0 one_pos k l
  | succ n _ ih =>
    rw [cocycle_succ]
    exact repr_mul_pos b (h n (Nat.lt_succ_self n))
      (ih fun p hp ↦ h p (hp.trans (Nat.lt_succ_self n))) k l

/-- The entries of `A_n(x)` are nonnegative, for every `n`, as soon as those of its factors are
positive. -/
private theorem repr_cocycle_nonneg [Finite ι] {A : Ω → E →L[ℝ] E} {T : Ω → Ω} {x : Ω} {n : ℕ}
    (h : ∀ m < n, ∀ k l, 0 < b.repr (A (T^[m] x) (b l)) k) (k l : ι) :
    0 ≤ b.repr (cocycle A T n x (b l)) k := by
  classical
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [cocycle_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, b.repr_self,
      Finsupp.single_apply]
    split_ifs <;> norm_num
  · exact (repr_cocycle_pos b hn h k l).le

/-- **Lower bound for an entry of a triple product.** If `C` has nonnegative entries, the entries
of row `i` of `G` are at least `a ≥ 0` and those of column `j` of `H` at least `c ≥ 0`, then
`(G C H)_{ij} ≥ a c ∑_{k,l} C_{kl}`. -/
private theorem mul_sum_le_repr_mul_mul [Fintype ι] {G C H : E →L[ℝ] E} {a c : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hC : ∀ k l, 0 ≤ b.repr (C (b l)) k) {i j : ι} (hG : ∀ k, a ≤ b.repr (G (b k)) i)
    (hH : ∀ l, c ≤ b.repr (H (b j)) l) :
    a * c * ∑ k, ∑ l, b.repr (C (b l)) k ≤ b.repr ((G * C * H) (b j)) i := by
  rw [mul_assoc G C H, repr_mul_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [repr_mul_apply]
  have hsum : c * ∑ l, b.repr (C (b l)) k ≤ ∑ l, b.repr (C (b l)) k * b.repr (H (b j)) l := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ ↦ by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hH l) (hC k l)
  calc a * c * ∑ l, b.repr (C (b l)) k = a * (c * ∑ l, b.repr (C (b l)) k) := mul_assoc _ _ _
    _ ≤ b.repr (G (b k)) i * ∑ l, b.repr (C (b l)) k * b.repr (H (b j)) l :=
        mul_le_mul (hG k) hsum (mul_nonneg hc (Finset.sum_nonneg fun l _ ↦ hC k l))
          (ha.trans (hG k))

/-- The sum `∑_{k,l} |log B_{kl}|` of the absolute logarithms of the entries of `B`. -/
private noncomputable def sumAbsLogRepr [Fintype ι] (B : E →L[ℝ] E) : ℝ :=
  ∑ k, ∑ l, |Real.log (b.repr (B (b l)) k)|

private theorem sumAbsLogRepr_nonneg [Fintype ι] (B : E →L[ℝ] E) : 0 ≤ sumAbsLogRepr b B :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Each `|log B_{kl}|` is at most `∑_{k,l} |log B_{kl}|`. -/
private theorem abs_log_repr_le_sumAbsLogRepr [Fintype ι] (B : E →L[ℝ] E) (k l : ι) :
    |Real.log (b.repr (B (b l)) k)| ≤ sumAbsLogRepr b B :=
  (Finset.single_le_sum (f := fun l ↦ |Real.log (b.repr (B (b l)) k)|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)).trans
    (Finset.single_le_sum (f := fun k ↦ ∑ l, |Real.log (b.repr (B (b l)) k)|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))

/-- Every entry of `B` has logarithm at least `-∑_{k,l} |log B_{kl}|`. -/
private theorem neg_sumAbsLogRepr_le_log_repr [Fintype ι] (B : E →L[ℝ] E) (k l : ι) :
    -sumAbsLogRepr b B ≤ Real.log (b.repr (B (b l)) k) := by
  linarith [neg_abs_le (Real.log (b.repr (B (b l)) k)), abs_log_repr_le_sumAbsLogRepr b B k l]

/-- A positive entry of `B` is at least `exp (-∑_{k,l} |log B_{kl}|)`. -/
private theorem exp_neg_sumAbsLogRepr_le [Fintype ι] {B : E →L[ℝ] E} {k l : ι}
    (hB : 0 < b.repr (B (b l)) k) : Real.exp (-sumAbsLogRepr b B) ≤ b.repr (B (b l)) k :=
  (Real.exp_le_exp.2 (neg_sumAbsLogRepr_le_log_repr b B k l)).trans_eq (Real.exp_log hB)

/-- Every entry of `B`, of any sign, has norm at most `exp (∑_{k,l} |log B_{kl}|)`. -/
private theorem norm_repr_le_exp_sumAbsLogRepr [Fintype ι] (B : E →L[ℝ] E) (k l : ι) :
    ‖b.repr (B (b l)) k‖ ≤ Real.exp (sumAbsLogRepr b B) := by
  rcases eq_or_ne (b.repr (B (b l)) k) 0 with h | h
  · rw [h, norm_zero]
    exact (Real.exp_pos _).le
  · rw [Real.norm_eq_abs, ← Real.exp_log (abs_pos.2 h), Real.log_abs]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (abs_log_repr_le_sumAbsLogRepr b B k l))

/-- If the logarithm of each entry of `A` is integrable, so is `∑_{k,l} |log A_{kl}|`. -/
private theorem integrable_sumAbsLogRepr [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A : Ω → E →L[ℝ] E}
    (hlog : ∀ k l, Integrable (fun x ↦ Real.log (b.repr (A x (b l)) k)) μ) :
    Integrable (fun x ↦ sumAbsLogRepr b (A x)) μ :=
  integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hlog k l).abs

/-- A map `A` whose matrix entries in `b` are almost everywhere positive, with almost everywhere
strongly measurable logarithms, is almost everywhere strongly measurable: each entry is almost
everywhere the exponential of its logarithm, and each `A(x) v` is a combination of the basis vectors
with coefficients linear in the entries. -/
private theorem aestronglyMeasurable_of_repr_pos [Finite ι] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A : Ω → E →L[ℝ] E} (hpos : ∀ᵐ x ∂μ, ∀ k l, 0 < b.repr (A x (b l)) k)
    (hlog : ∀ k l, AEStronglyMeasurable (fun x ↦ Real.log (b.repr (A x (b l)) k)) μ) :
    AEStronglyMeasurable A μ := by
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  have hentry (k l : ι) : AEStronglyMeasurable (fun x ↦ b.repr (A x (b l)) k) μ :=
    (Real.continuous_exp.comp_aestronglyMeasurable (hlog k l)).congr <| by
      filter_upwards [hpos] with x hx
      exact Real.exp_log (hx k l)
  refine aestronglyMeasurable_clm_apply_iff.2 fun v ↦ ?_
  have hv : (fun x ↦ A x v) = fun x ↦ ∑ l, b.repr v l • ∑ k, b.repr (A x (b l)) k • b k := by
    simp_rw [b.sum_repr, ← map_smul, ← map_sum, b.sum_repr]
  rw [hv]
  exact Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦
    (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (hentry k l).smul_const (b k)).const_smul _

/-- **Lower bound for the entries of a cocycle.** If the factors `A(T^m x)`, `m < n`, have positive
entries and `n ≥ 1`, then `log (A_n(x))_{ij} ≥ -∑_{m < n} ∑_{k,l} |log A(T^m x)_{kl}|`. -/
private theorem neg_birkhoffSum_le_log_repr_cocycle [Fintype ι] {A : Ω → E →L[ℝ] E} {T : Ω → Ω}
    {x : Ω} {n : ℕ} (hn : 0 < n) (h : ∀ m < n, ∀ k l, 0 < b.repr (A (T^[m] x) (b l)) k)
    (i j : ι) :
    -birkhoffSum T (fun y ↦ sumAbsLogRepr b (A y)) n x ≤
      Real.log (b.repr (cocycle A T n x (b j)) i) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using neg_sumAbsLogRepr_le_log_repr b (A x) i j
  | succ n hn ih =>
    have hP := repr_cocycle_pos b hn (fun p hp ↦ h p (hp.trans (Nat.lt_succ_self n))) i j
    have hG := h n (Nat.lt_succ_self n)
    -- Keep only the diagonal term `G_{ii} P_{ij}` of `(G P)_{ij} = ∑_k G_{ik} P_{kj}`.
    have hdiag : b.repr (A (T^[n] x) (b i)) i * b.repr (cocycle A T n x (b j)) i ≤
        b.repr (cocycle A T (n + 1) x (b j)) i := by
      rw [cocycle_succ, repr_mul_apply]
      exact Finset.single_le_sum (f := fun k ↦
          b.repr (A (T^[n] x) (b k)) i * b.repr (cocycle A T n x (b j)) k)
        (fun k _ ↦ (mul_pos (hG i k) (repr_cocycle_pos b hn
          (fun p hp ↦ h p (hp.trans (Nat.lt_succ_self n))) k j)).le) (Finset.mem_univ i)
    have hlog := Real.log_le_log (mul_pos (hG i i) hP) hdiag
    rw [Real.log_mul (hG i i).ne' hP.ne'] at hlog
    rw [birkhoffSum_succ_apply]
    linarith [ih fun p hp ↦ h p (hp.trans (Nat.lt_succ_self n)),
      neg_sumAbsLogRepr_le_log_repr b (A (T^[n] x)) i i]

/-! ### Comparison of the entries with the norm -/

/-- For a single operator, `log ‖B‖ - log B_{ij} ≤ log⁺ ‖B‖ + ∑_{k,l} |log B_{kl}|`. -/
private theorem log_norm_sub_log_repr_le [Fintype ι] (B : E →L[ℝ] E) (i j : ι) :
    Real.log ‖B‖ - Real.log (b.repr (B (b j)) i) ≤ Real.posLog ‖B‖ + sumAbsLogRepr b B := by
  have h : Real.log ‖B‖ ≤ Real.posLog ‖B‖ := le_max_right _ _
  linarith [neg_sumAbsLogRepr_le_log_repr b B i j]

/-- **Entries versus norm for a triple product.** Let `‖u‖ ≤ K ∑_{k,l} |u_{kl}|` for every
operator `u`. If `G` and `H` have positive entries, `C` has nonnegative entries and `G C H ≠ 0`,
then `log ‖G C H‖ - log (G C H)_{ij}` is at most
`log K + (log⁺ ‖G‖ + ∑ |log G_{kl}|) + (log⁺ ‖H‖ + ∑ |log H_{kl}|)`. -/
private theorem log_norm_mul_mul_sub_log_repr_le [Fintype ι] {K : ℝ} (hK : 0 < K)
    (hnorm : ∀ u : E →L[ℝ] E, ‖u‖ ≤ K * ∑ i, ∑ k, ‖b.repr (u (b i)) k‖) {G C H : E →L[ℝ] E}
    (hG : ∀ k l, 0 < b.repr (G (b l)) k) (hH : ∀ k l, 0 < b.repr (H (b l)) k)
    (hC : ∀ k l, 0 ≤ b.repr (C (b l)) k) (hP : 0 < ‖G * C * H‖) (i j : ι) :
    Real.log ‖G * C * H‖ - Real.log (b.repr ((G * C * H) (b j)) i) ≤
      Real.log K + (Real.posLog ‖G‖ + sumAbsLogRepr b G) +
        (Real.posLog ‖H‖ + sumAbsLogRepr b H) := by
  have hlow := mul_sum_le_repr_mul_mul b (Real.exp_pos _).le (Real.exp_pos _).le hC
    (fun k ↦ exp_neg_sumAbsLogRepr_le b (hG i k)) (fun l ↦ exp_neg_sumAbsLogRepr_le b (hH l j))
  have hCsum : ‖C‖ ≤ K * ∑ k, ∑ l, b.repr (C (b l)) k := by
    refine (hnorm C).trans_eq ?_
    simp only [Real.norm_eq_abs, abs_of_nonneg (hC _ _)]
    rw [Finset.sum_comm]
  set Y := max 1 ‖G‖ * max 1 ‖H‖ * K *
    (Real.exp (sumAbsLogRepr b G) * Real.exp (sumAbsLogRepr b H)) with hYdef
  have hY : 0 < Y := by positivity
  have hexp : Real.exp (-sumAbsLogRepr b G) * Real.exp (-sumAbsLogRepr b H) *
      (Real.exp (sumAbsLogRepr b G) * Real.exp (sumAbsLogRepr b H)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    ring
  -- The norm is at most `Y` times the entry.
  have hPY : ‖G * C * H‖ ≤ Y * b.repr ((G * C * H) (b j)) i := calc
    ‖G * C * H‖ ≤ ‖G‖ * ‖C‖ * ‖H‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ max 1 ‖G‖ * ‖C‖ * max 1 ‖H‖ := by gcongr <;> exact le_max_right _ _
    _ ≤ max 1 ‖G‖ * (K * ∑ k, ∑ l, b.repr (C (b l)) k) * max 1 ‖H‖ := by gcongr
    _ = Y * (Real.exp (-sumAbsLogRepr b G) * Real.exp (-sumAbsLogRepr b H) *
          ∑ k, ∑ l, b.repr (C (b l)) k) := by
        linear_combination (max 1 ‖G‖ * max 1 ‖H‖ * K * ∑ k, ∑ l, b.repr (C (b l)) k) * hexp.symm
    _ ≤ _ := by gcongr
  have hPij : 0 < b.repr ((G * C * H) (b j)) i := pos_of_mul_pos_right (hP.trans_le hPY) hY.le
  have hlog : Real.log ‖G * C * H‖ ≤ Real.log Y + Real.log (b.repr ((G * C * H) (b j)) i) := by
    rw [← Real.log_mul hY.ne' hPij.ne']
    exact Real.log_le_log hP hPY
  -- Expand `log Y` factor by factor.
  have hlogY : Real.log Y = Real.posLog ‖G‖ + Real.posLog ‖H‖ + Real.log K +
      (sumAbsLogRepr b G + sumAbsLogRepr b H) := by
    simp (disch := positivity) only [hYdef, Real.log_mul, Real.log_exp,
      Real.posLog_eq_log_max_one]
  linarith [hlog, hlogY]

/-- If the entries of every operator `u` are at most `K ‖u‖`, an operator `P` with a positive entry
`P_{ij}` has positive norm, and `log P_{ij} ≤ log K + log ‖P‖`. -/
private theorem norm_pos_and_log_repr_le {K : ℝ} (hK : 0 < K)
    (hentry : ∀ (u : E →L[ℝ] E) i k, ‖b.repr (u (b i)) k‖ ≤ K * ‖u‖) {P : E →L[ℝ] E} {i j : ι}
    (hP : 0 < b.repr (P (b j)) i) :
    0 < ‖P‖ ∧ Real.log (b.repr (P (b j)) i) ≤ Real.log K + Real.log ‖P‖ := by
  have hPle : b.repr (P (b j)) i ≤ K * ‖P‖ := (Real.le_norm_self _).trans (hentry P j i)
  have hPn : 0 < ‖P‖ := pos_of_mul_pos_right (hP.trans_le hPle) hK.le
  refine ⟨hPn, ?_⟩
  rw [← Real.log_mul hK.ne' hPn.ne']
  exact Real.log_le_log hP hPle

/-- The error term in the comparison of the entries of a cocycle with its norm: a constant `K`,
plus `log⁺ ‖B‖`, plus the sum of the absolute logarithms of the entries of `B`. -/
private noncomputable def entryDefect [Fintype ι] (K : ℝ) (B : E →L[ℝ] E) : ℝ :=
  K + Real.posLog ‖B‖ + sumAbsLogRepr b B

/-- **Entries versus norm along a cocycle with positive entries.** There is a constant `K ≥ 0`,
depending only on the basis, such that whenever the factors `A(T^m x)`, `m < n`, have positive
entries and `n ≥ 1`, every entry of `A_n(x)` satisfies
`|log ‖A_n(x)‖ - log (A_n(x))_{ij}| ≤ h(A(T^{n-1} x)) + h(A(x))`, where `h = entryDefect b K`. -/
private theorem exists_abs_log_norm_sub_log_repr_le [Fintype ι] :
    ∃ K, 0 ≤ K ∧ ∀ (A : Ω → E →L[ℝ] E) (T : Ω → Ω) (x : Ω) (n : ℕ), 0 < n →
      (∀ m < n, ∀ k l, 0 < b.repr (A (T^[m] x) (b l)) k) → ∀ i j,
      |Real.log ‖cocycle A T n x‖ - Real.log (b.repr (cocycle A T n x (b j)) i)| ≤
        entryDefect b K (A (T^[n - 1] x)) + entryDefect b K (A x) := by
  obtain ⟨K₁, hK₁, hentry⟩ := Basis.exists_norm_repr_apply_le_mul_opNorm b b
  obtain ⟨K₂, hK₂, hnorm⟩ := Basis.exists_opNorm_le_mul_sum_norm_repr b b
  refine ⟨|Real.log K₁| + |Real.log K₂|, by positivity, fun A T x n hn hpos i j ↦ ?_⟩
  have hD (B : E →L[ℝ] E) : 0 ≤ Real.posLog ‖B‖ + sumAbsLogRepr b B :=
    add_nonneg Real.posLog_nonneg (sumAbsLogRepr_nonneg b B)
  set P := cocycle A T n x
  obtain ⟨hPn, hup⟩ :=
    norm_pos_and_log_repr_le b hK₁ hentry (P := P) (repr_cocycle_pos b hn hpos i j)
  have hdown : Real.log ‖P‖ - Real.log (b.repr (P (b j)) i) ≤ |Real.log K₂| +
      (Real.posLog ‖A (T^[n - 1] x)‖ + sumAbsLogRepr b (A (T^[n - 1] x))) +
        (Real.posLog ‖A x‖ + sumAbsLogRepr b (A x)) := by
    rcases n with _ | _ | m
    · omega
    · -- `n = 1`: compare the entries of `A x` with its norm directly.
      have h := log_norm_sub_log_repr_le b (A x) i j
      simp only [P, zero_add, Nat.sub_self, Function.iterate_zero_apply, cocycle_one]
      linarith [abs_nonneg (Real.log K₂), hD (A x)]
    · -- `n = m + 2`: `A_n(x) = A(T^{m+1} x) A_m(T x) A(x)`, a triple product.
      have hPGCH : P = A (T^[m + 1] x) * cocycle A T m (T x) * A x :=
        (cocycle_succ A T (m + 1) x).trans <|
          (congrArg (A (T^[m + 1] x) * ·) (cocycle_succ' A T m x)).trans (mul_assoc _ _ _).symm
      have hC : ∀ k l, 0 ≤ b.repr (cocycle A T m (T x) (b l)) k :=
        repr_cocycle_nonneg b fun p hp k l ↦ by
          rw [← Function.iterate_succ_apply]
          exact hpos (p + 1) (by omega) k l
      rw [hPGCH] at hPn ⊢
      have h := log_norm_mul_mul_sub_log_repr_le b hK₂ hnorm (hpos (m + 1) (by omega))
        (by simpa using hpos 0 (by omega)) hC hPn i j
      simp only [Nat.add_sub_cancel]
      linarith [le_abs_self (Real.log K₂)]
  simp only [entryDefect]
  rw [abs_le]
  constructor <;> linarith [le_abs_self (Real.log K₁), neg_abs_le (Real.log K₁),
    abs_nonneg (Real.log K₂), abs_nonneg (Real.log K₁), hD (A x), hD (A (T^[n - 1] x))]

/-- An operator whose matrix in `b` has positive entries is zero if `ι` is empty, and otherwise
has positive norm. In both cases `log ‖P Q‖ ≤ log ‖P‖ + log ‖Q‖` for two such operators. -/
private theorem log_norm_mul_le_of_repr_pos [Finite ι] {P Q : E →L[ℝ] E}
    (hP : ∀ k l, 0 < b.repr (P (b l)) k) (hQ : ∀ k l, 0 < b.repr (Q (b l)) k) :
    Real.log ‖P * Q‖ ≤ Real.log ‖P‖ + Real.log ‖Q‖ := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · have h0 (B : E →L[ℝ] E) : B = 0 :=
      ContinuousLinearMap.coe_injective (b.ext fun i ↦ isEmptyElim i)
    simp [h0 P, h0 Q]
  · have hpos {B : E →L[ℝ] E} (hB : ∀ k l, 0 < b.repr (B (b l)) k) : 0 < ‖B‖ :=
      norm_pos_iff.2 fun h ↦ by simpa [h] using hB i i
    rw [← Real.log_mul (hpos hP).ne' (hpos hQ).ne']
    exact Real.log_le_log (hpos (repr_mul_pos b hP hQ)) (norm_mul_le P Q)

/-- **Two-sided bound for the norm of a cocycle with positive entries.** There is a constant
`K ≥ 0`, depending only on the basis, such that whenever the factors `A(T^m x)`, `m < n`, have
positive entries and `n ≥ 1`, `|log ‖A_n(x)‖|` is at most `K` plus the Birkhoff sums of `log⁺ ‖A‖`
and of `∑_{k,l} |log A_{kl}|`. -/
private theorem exists_abs_log_norm_cocycle_le [Fintype ι] :
    ∃ K, 0 ≤ K ∧ ∀ (A : Ω → E →L[ℝ] E) (T : Ω → Ω) (x : Ω) (n : ℕ), 0 < n →
      (∀ m < n, ∀ k l, 0 < b.repr (A (T^[m] x) (b l)) k) →
      |Real.log ‖cocycle A T n x‖| ≤ K + birkhoffSum T (fun y ↦ Real.posLog ‖A y‖) n x +
        birkhoffSum T (fun y ↦ sumAbsLogRepr b (A y)) n x := by
  obtain ⟨K₁, hK₁, hentry⟩ := Basis.exists_norm_repr_apply_le_mul_opNorm b b
  refine ⟨|Real.log K₁|, abs_nonneg _, fun A T x n hn hpos ↦ ?_⟩
  have hB : 0 ≤ birkhoffSum T (fun y ↦ Real.posLog ‖A y‖) n x :=
    Finset.sum_nonneg fun _ _ ↦ Real.posLog_nonneg
  have hS : 0 ≤ birkhoffSum T (fun y ↦ sumAbsLogRepr b (A y)) n x :=
    Finset.sum_nonneg fun _ _ ↦ sumAbsLogRepr_nonneg b _
  set P := cocycle A T n x
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · have h0 : P = 0 := ContinuousLinearMap.coe_injective (b.ext fun i ↦ isEmptyElim i)
    rw [h0, norm_zero, Real.log_zero, abs_zero]
    linarith [abs_nonneg (Real.log K₁)]
  have hup : Real.log ‖P‖ ≤ birkhoffSum T (fun y ↦ Real.posLog ‖A y‖) n x :=
    (le_max_right _ _).trans (posLog_norm_cocycle_le_birkhoffSum A T hn x)
  have hlow := (norm_pos_and_log_repr_le b hK₁ hentry (P := P) (repr_cocycle_pos b hn hpos i i)).2
  rw [abs_le]
  constructor <;> linarith [neg_birkhoffSum_le_log_repr_cocycle b hn hpos i i,
    le_abs_self (Real.log K₁), neg_abs_le (Real.log K₁)]

/-! ### Integrability of the norm -/

/-- **Integrability of `log⁺ ‖A‖` from the entries.** Let `μ` be a finite measure and let `A` be
almost everywhere strongly measurable. If, in a basis `b`, the logarithm of each entry of the
matrix of `A(x)` is integrable, then `log⁺ ‖A‖` is integrable. The entries may have any sign. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.integrable_posLog_norm_of_integrable_log_repr
    [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → E →L[ℝ] E} (hA : AEStronglyMeasurable A μ) (b : Basis ι ℝ E)
    (hlog : ∀ k l, Integrable (fun x ↦ Real.log (b.repr (A x (b l)) k)) μ) :
    Integrable (fun x ↦ Real.posLog ‖A x‖) μ := by
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite ι
  obtain ⟨K, hK, hnorm⟩ := b.exists_opNorm_le_mul_sum_norm_repr b
  set c := K * (Fintype.card ι * Fintype.card ι)
  refine Integrable.mono' ((integrable_const (Real.posLog c)).add
      (integrable_sumAbsLogRepr b hlog))
    (Real.continuous_posLog.comp_aestronglyMeasurable hA.norm) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg]
  set S := sumAbsLogRepr b (A x)
  -- Every entry is at most `exp S`, so `‖A x‖ ≤ c * exp S`.
  have hle : ‖A x‖ ≤ c * Real.exp S := by
    refine (hnorm (A x)).trans ?_
    calc K * ∑ i, ∑ k, ‖b.repr (A x (b i)) k‖ ≤ K * ∑ _i : ι, ∑ _k : ι, Real.exp S := by
          gcongr with i _ k
          exact norm_repr_le_exp_sumAbsLogRepr b (A x) k i
      _ = c * Real.exp S := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
          ring
  have hS : Real.posLog (Real.exp S) = S := by
    have h1 : 1 ≤ |Real.exp S| := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.one_le_exp (sumAbsLogRepr_nonneg b _)
    rw [Real.posLog_eq_log h1, Real.log_exp]
  calc Real.posLog ‖A x‖ ≤ Real.posLog (c * Real.exp S) :=
        Real.posLog_le_posLog (by linarith [norm_nonneg (A x)]) hle
    _ ≤ Real.posLog c + Real.posLog (Real.exp S) := Real.posLog_mul
    _ = _ := by rw [hS, Pi.add_apply]

end TauCeti

/-! ### The growth rate of the norm and of the entries -/

namespace MeasureTheory.MeasurePreserving

open TauCeti

variable {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω}
  [NormedAddCommGroup E]

section NormedSpace

variable [NormedSpace ℝ E] {A : Ω → E →L[ℝ] E}

/-- For a cocycle with positive entries whose logarithms are integrable, `log ‖A_n‖` is integrable
for every `n`. -/
private theorem integrable_log_norm_cocycle_of_repr_pos [Finite ι] (hT : MeasurePreserving T μ μ)
    (hA : AEStronglyMeasurable A μ) (b : Basis ι ℝ E)
    (hpos : ∀ᵐ x ∂μ, ∀ k l, 0 < b.repr (A x (b l)) k)
    (hlog : ∀ k l, Integrable (fun x ↦ Real.log (b.repr (A x (b l)) k)) μ) (n : ℕ) :
    Integrable (fun x ↦ Real.log ‖cocycle A T n x‖) μ := by
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [cocycle_zero]
    exact integrable_const _
  obtain ⟨K, -, hK⟩ := exists_abs_log_norm_cocycle_le (Ω := Ω) b
  refine (((integrable_const K).add (integrable_birkhoffSum (n := n) hT
      (hA.integrable_posLog_norm_of_integrable_log_repr b hlog))).add
      (integrable_birkhoffSum (n := n) hT (integrable_sumAbsLogRepr b hlog))).mono'
    (Real.measurable_log.comp_aemeasurable
      (hA.cocycle hT.quasiMeasurePreserving n).norm.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.2 fun m ↦ (hT.quasiMeasurePreserving.iterate m).ae hpos] with x hx
  exact hK A T x n hn fun m _ ↦ hx m

/-- For a cocycle with positive entries, `log ‖A_n‖` is a subadditive process. -/
private theorem isSubadditiveProcess_log_norm_cocycle_of_repr_pos [Finite ι]
    (hT : MeasurePreserving T μ μ) (hA : AEStronglyMeasurable A μ) (b : Basis ι ℝ E)
    (hpos : ∀ᵐ x ∂μ, ∀ k l, 0 < b.repr (A x (b l)) k)
    (hlog : ∀ k l, Integrable (fun x ↦ Real.log (b.repr (A x (b l)) k)) μ) :
    IsSubadditiveProcess μ T fun n x ↦ Real.log ‖cocycle A T n x‖ where
  aestronglyMeasurable n _ :=
    (integrable_log_norm_cocycle_of_repr_pos hT hA b hpos hlog n).aestronglyMeasurable
  ae_le m n hm hn := by
    filter_upwards [ae_all_iff.2 fun p ↦ (hT.quasiMeasurePreserving.iterate p).ae hpos]
      with x hx
    rw [cocycle_add, add_comm (Real.log ‖cocycle A T m x‖)]
    exact log_norm_mul_le_of_repr_pos b
      (repr_cocycle_pos b hn fun p _ ↦ by rw [← Function.iterate_add_apply]; exact hx _)
      (repr_cocycle_pos b hm fun p _ ↦ hx p)

/-- For a cocycle with positive entries whose logarithms are integrable, the growth constant of
`log ‖A_n‖` is not `⊥`: `∫ log ‖A_n‖` is bounded below by a linear function of `n`. -/
private theorem bot_lt_subadditiveRate_log_norm_cocycle_of_repr_pos [Finite ι]
    (hT : MeasurePreserving T μ μ) (hA : AEStronglyMeasurable A μ) (b : Basis ι ℝ E)
    (hpos : ∀ᵐ x ∂μ, ∀ k l, 0 < b.repr (A x (b l)) k)
    (hlog : ∀ k l, Integrable (fun x ↦ Real.log (b.repr (A x (b l)) k)) μ) :
    ⊥ < subadditiveRate μ fun n x ↦ Real.log ‖cocycle A T n x‖ := by
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  obtain ⟨K, hK0, hK⟩ := exists_abs_log_norm_cocycle_le (Ω := Ω) b
  have hA₁ := hA.integrable_posLog_norm_of_integrable_log_repr b hlog
  have hS := integrable_sumAbsLogRepr b hlog
  set I₁ := ∫ x, Real.posLog ‖A x‖ ∂μ
  set I₂ := ∫ x, sumAbsLogRepr b (A x) ∂μ
  refine bot_lt_subadditiveRate_of_eventually_mul_le_integral
    (c := -(K * μ.real Set.univ + I₁ + I₂)) ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  -- `log ‖A_n‖ ≥ -(K + ∑_{m < n} log⁺ ‖A ∘ T^m‖ + ∑_{m < n} ∑_{k,l} |log (A ∘ T^m)_{kl}|)`.
  have hB₁ := integrable_birkhoffSum (n := n) hT hA₁
  have hB₂ := integrable_birkhoffSum (n := n) hT hS
  have hKB : Integrable (fun x ↦ K + birkhoffSum T (fun y ↦ Real.posLog ‖A y‖) n x) μ :=
    (integrable_const K).add hB₁
  have hlow : ∫ x, -(K + birkhoffSum T (fun y ↦ Real.posLog ‖A y‖) n x +
      birkhoffSum T (fun y ↦ sumAbsLogRepr b (A y)) n x) ∂μ ≤
      ∫ x, Real.log ‖cocycle A T n x‖ ∂μ := by
    refine integral_mono_ae (hKB.add hB₂).neg
      (integrable_log_norm_cocycle_of_repr_pos hT hA b hpos hlog n) ?_
    filter_upwards [ae_all_iff.2 fun m ↦ (hT.quasiMeasurePreserving.iterate m).ae hpos]
      with x hx
    exact neg_le_of_abs_le (hK A T x n hn fun m _ ↦ hx m)
  rw [integral_neg, integral_add hKB hB₂, integral_add (integrable_const K) hB₁, integral_const,
    hT.integral_birkhoffSum hA₁, hT.integral_birkhoffSum hS, smul_eq_mul, nsmul_eq_mul,
    nsmul_eq_mul] at hlow
  have hKμ : K * μ.real Set.univ * 1 ≤ K * μ.real Set.univ * n :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (mul_nonneg hK0 measureReal_nonneg)
  linarith

/-- Almost everywhere along the orbit, the normalised logarithms of the entries of `A_n(x)` and of
its norm differ by at most `(h(T^{n-1} x) + h(x)) / n`, for an integrable `h`. -/
private theorem exists_ae_abs_inv_mul_log_repr_sub_le [Finite ι] (hT : MeasurePreserving T μ μ)
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ) (b : Basis ι ℝ E)
    (hpos : ∀ᵐ x ∂μ, ∀ k l, 0 < b.repr (A x (b l)) k)
    (hlog : ∀ k l, Integrable (fun x ↦ Real.log (b.repr (A x (b l)) k)) μ) :
    ∃ h : Ω → ℝ, Integrable h μ ∧ ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → ∀ i j,
      |(n : ℝ)⁻¹ * Real.log (b.repr (cocycle A T n x (b j)) i) -
        (n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖| ≤ (n : ℝ)⁻¹ * (h (T^[n - 1] x) + h x) := by
  have := Fintype.ofFinite ι
  obtain ⟨K, -, hcmp⟩ := exists_abs_log_norm_sub_log_repr_le (Ω := Ω) b
  refine ⟨fun x ↦ entryDefect b K (A x), ?_, ?_⟩
  · unfold entryDefect
    exact ((integrable_const K).add hA₁).add (integrable_sumAbsLogRepr b hlog)
  · filter_upwards [ae_all_iff.2 fun m ↦ (hT.quasiMeasurePreserving.iterate m).ae hpos]
      with x hx n hn i j
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hcmp A T x n hn (fun m _ ↦ hx m) i j) (by positivity)

end NormedSpace

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Ω → E →L[ℝ] E}

/-- **Norm growth of a cocycle with positive entries.** Let `T` preserve a finite measure. Suppose
that, in a basis `b`, the matrix of the generator `A(x)` has positive entries for almost every `x`,
and that the logarithm of each entry is integrable. Then `(1 / n) log ‖A_n‖` converges almost
everywhere and in `L¹` to the top Lyapunov exponent `λ_0`, which is integrable and almost everywhere
`T`-invariant. No invertibility is assumed: the proof applies Kingman's theorem to `log ‖A_n‖`
directly. -/
theorem tendsto_log_norm_cocycle_of_repr_pos (hT : MeasurePreserving T μ μ) (b : Basis ι ℝ E)
    (hpos : ∀ᵐ x ∂μ, ∀ k l, 0 < b.repr (A x (b l)) k)
    (hlog : ∀ k l, Integrable (fun x ↦ Real.log (b.repr (A x (b l)) k)) μ) :
    (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖) atTop
      (𝓝 (lyapunovExponent A T 0 x))) ∧
    Integrable (lyapunovExponent A T 0) μ ∧
    lyapunovExponent A T 0 ∘ T =ᵐ[μ] lyapunovExponent A T 0 ∧
    Tendsto (fun n : ℕ ↦ ∫ x, |(n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖ -
      lyapunovExponent A T 0 x| ∂μ) atTop (𝓝 0) := by
  have := Module.Finite.finite_basis b
  have hA := aestronglyMeasurable_of_repr_pos b hpos fun k l ↦ (hlog k l).aestronglyMeasurable
  have hf := isSubadditiveProcess_log_norm_cocycle_of_repr_pos hT hA b hpos hlog
  obtain ⟨g, hg, hgT, hlim, hL1, -⟩ :=
    hf.exists_tendsto_integral_abs_sub_and_integral_eq_subadditiveRate hT
      (fun n _ ↦ integrable_log_norm_cocycle_of_repr_pos hT hA b hpos hlog n)
      (bot_lt_subadditiveRate_log_norm_cocycle_of_repr_pos hT hA b hpos hlog)
  simp only [div_eq_inv_mul] at hlim hL1
  -- Where the limit exists, it is the top exponent.
  have hg_eq : lyapunovExponent A T 0 =ᵐ[μ] g := hlim.mono fun x hx ↦ by
    rw [lyapunovExponent_zero]
    exact lyapunovSum_eq_of_tendsto (by simpa only [ContinuousLinearMap.wedgeNorm_one] using hx)
  refine ⟨?_, hg.congr hg_eq.symm,
    ((hT.quasiMeasurePreserving.ae_eq_comp hg_eq).trans hgT).trans hg_eq.symm,
    hL1.congr fun n ↦ integral_congr_ae ?_⟩
  · filter_upwards [hlim, hg_eq] with x hx hgx
    rwa [hgx]
  · filter_upwards [hg_eq] with x hgx
    rw [hgx]

/-- **Entries of a cocycle with positive entries.** Let `T` preserve a finite measure. Suppose that,
in a basis `b`, the matrix of the generator `A(x)` has positive entries for almost every `x`, and
that the logarithm of each entry is integrable (which makes `log⁺ ‖A‖` integrable). Then for every
pair of indices `(i, j)`, the entry `(A_n(x))_{ij}` grows at the rate of the top Lyapunov exponent:
`(1 / n) log (A_n(x))_{ij} → λ_0(x)` almost everywhere and in `L¹`. No invertibility is assumed. -/
theorem tendsto_log_repr_cocycle (hT : MeasurePreserving T μ μ) (b : Basis ι ℝ E)
    (hpos : ∀ᵐ x ∂μ, ∀ k l, 0 < b.repr (A x (b l)) k)
    (hlog : ∀ k l, Integrable (fun x ↦ Real.log (b.repr (A x (b l)) k)) μ) :
    (∀ᵐ x ∂μ, ∀ i j, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (b.repr (cocycle A T n x (b j)) i))
      atTop (𝓝 (lyapunovExponent A T 0 x))) ∧
    ∀ i j, Tendsto (fun n : ℕ ↦ ∫ x, |(n : ℝ)⁻¹ * Real.log (b.repr (cocycle A T n x (b j)) i) -
      lyapunovExponent A T 0 x| ∂μ) atTop (𝓝 0) := by
  have := Module.Finite.finite_basis b
  have hA := aestronglyMeasurable_of_repr_pos b hpos fun k l ↦ (hlog k l).aestronglyMeasurable
  have hA₁ := hA.integrable_posLog_norm_of_integrable_log_repr b hlog
  obtain ⟨h, hh, hpt⟩ := exists_ae_abs_inv_mul_log_repr_sub_le hT hA₁ b hpos hlog
  obtain ⟨hnorm, hexp, -, hL1⟩ := hT.tendsto_log_norm_cocycle_of_repr_pos b hpos hlog
  constructor
  · -- Almost everywhere: the norm term converges to `λ_0`, and the difference is
    -- `O((h(T^{n-1} x) + h(x)) / n)`, which tends to `0` by Birkhoff's theorem.
    filter_upwards [hnorm, hpt, hT.ae_tendsto_inv_smul_iterate hh] with x hx hxpt hxh i j
    have hdiff : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (b.repr (cocycle A T n x (b j)) i) -
        (n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖) atTop (𝓝 0) := by
      have hbd := (tendsto_inv_smul_sub_one hxh).add
        (tendsto_inv_atTop_nhds_zero_nat.mul_const (h x))
      rw [zero_mul, add_zero] at hbd
      refine squeeze_zero_norm' ?_ (by simpa only [smul_eq_mul, ← mul_add] using hbd)
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact hxpt n hn i j
    simpa using hdiff.add hx
  · -- In `L¹`: integrate the same bound, using that `∫ h ∘ T^{n-1} = ∫ h`.
    intro i j
    have hlim : Tendsto (fun n : ℕ ↦ ∫ x, |(n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖ -
        lyapunovExponent A T 0 x| ∂μ + (n : ℝ)⁻¹ * (2 * ∫ x, h x ∂μ)) atTop (𝓝 0) := by
      simpa using hL1.add (tendsto_inv_atTop_nhds_zero_nat.mul_const (2 * ∫ x, h x ∂μ))
    refine squeeze_zero' (.of_forall fun n ↦ integral_nonneg fun x ↦ abs_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hhT : Integrable (fun x ↦ h (T^[n - 1] x)) μ :=
      (hT.iterate (n - 1)).integrable_comp_of_integrable hh
    have hI₁ : Integrable (fun x ↦ |(n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖ -
        lyapunovExponent A T 0 x|) μ :=
      (((integrable_log_norm_cocycle_of_repr_pos hT hA b hpos hlog n).const_mul _).sub hexp).abs
    have hI₂ : Integrable (fun x ↦ (n : ℝ)⁻¹ * (h (T^[n - 1] x) + h x)) μ :=
      (hhT.add hh).const_mul _
    calc ∫ x, |(n : ℝ)⁻¹ * Real.log (b.repr (cocycle A T n x (b j)) i) -
          lyapunovExponent A T 0 x| ∂μ
        ≤ ∫ x, (|(n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖ - lyapunovExponent A T 0 x| +
          (n : ℝ)⁻¹ * (h (T^[n - 1] x) + h x)) ∂μ := by
          refine integral_mono_of_nonneg (.of_forall fun x ↦ abs_nonneg _) (hI₁.add hI₂) ?_
          filter_upwards [hpt] with x hx
          exact (abs_sub_le _ ((n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖) _).trans
            (by linarith [hx n hn i j])
      _ = _ := by
          have hcomp : ∫ x, h (T^[n - 1] x) ∂μ = ∫ x, h x ∂μ :=
            (hT.iterate (n - 1)).hasLaw.integral_comp hh.aestronglyMeasurable
          rw [integral_add hI₁ hI₂, integral_const_mul, integral_add hhT hh, hcomp, two_mul]

end MeasureTheory.MeasurePreserving

namespace Ergodic

open TauCeti

variable {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Ω → E →L[ℝ] E}

/-- **Entries of a cocycle with positive entries, ergodic case.** Let `T` be an ergodic map of a
probability space. Suppose that, in a basis `b`, the matrix of the generator `A(x)` has positive
entries for almost every `x`, and that the logarithm of each entry is integrable. Then for every
pair of indices `(i, j)`, `(1 / n) log (A_n(x))_{ij}` converges, almost everywhere and in `L¹`, to
the constant `∫ λ_0`, the integral of the top Lyapunov exponent. No invertibility is assumed. -/
theorem tendsto_log_repr_cocycle (hT : Ergodic T μ) (b : Basis ι ℝ E)
    (hpos : ∀ᵐ x ∂μ, ∀ k l, 0 < b.repr (A x (b l)) k)
    (hlog : ∀ k l, Integrable (fun x ↦ Real.log (b.repr (A x (b l)) k)) μ) :
    (∀ᵐ x ∂μ, ∀ i j, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (b.repr (cocycle A T n x (b j)) i))
      atTop (𝓝 (∫ y, lyapunovExponent A T 0 y ∂μ))) ∧
    ∀ i j, Tendsto (fun n : ℕ ↦ ∫ x, |(n : ℝ)⁻¹ * Real.log (b.repr (cocycle A T n x (b j)) i) -
      ∫ y, lyapunovExponent A T 0 y ∂μ| ∂μ) atTop (𝓝 0) := by
  obtain ⟨hae, hL1⟩ := hT.toMeasurePreserving.tendsto_log_repr_cocycle b hpos hlog
  -- The top exponent is invariant, hence almost everywhere equal to its integral by ergodicity.
  obtain ⟨-, hint, hinvar, -⟩ :=
    hT.toMeasurePreserving.tendsto_log_norm_cocycle_of_repr_pos b hpos hlog
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp_ae hint.aestronglyMeasurable hinvar
  have hI : ∫ y, lyapunovExponent A T 0 y ∂μ = c := by
    simp only [integral_congr_ae hc, Function.const_apply, integral_const, probReal_univ, one_smul]
  rw [hI]
  refine ⟨?_, fun i j ↦ (hL1 i j).congr fun n ↦ integral_congr_ae ?_⟩
  · filter_upwards [hae, hc] with x hx hcx i j
    simpa only [hcx, Function.const_apply] using hx i j
  · filter_upwards [hc] with x hcx
    rw [hcx, Function.const_apply]

end Ergodic
