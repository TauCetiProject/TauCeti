/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Cocycle.FurstenbergKesten
import Mathlib.Probability.HasLaw
import TauCeti.Analysis.Normed.Module.FiniteDimension.MatrixEntries
import TauCeti.Probability.Ergodic.IterateGrowth

/-!
# Cocycles of matrices with positive entries

Let `b` be a finite basis of a finite-dimensional real inner product space `E` and let the
generator `A : Ω → E →L[ℝ] E` of a linear cocycle over a measure-preserving map `T` have, almost
everywhere, a matrix with positive entries in the basis `b`. Then every entry of the matrix of
`A_n(x) = A(T^{n-1} x) ∘ ⋯ ∘ A(x)` grows at the same exponential rate as the operator norm
`‖A_n(x)‖`. If `A` is almost everywhere invertible with `log⁺ ‖A⁻¹‖` integrable and the logarithm
of each entry of `A` is integrable (which makes `log⁺ ‖A‖` integrable, so that the
Furstenberg–Kesten theorem applies), then `(1 / n) log (A_n(x))_{ij}` converges almost everywhere
and in `L¹` to the top Lyapunov exponent `λ_0(x)`, for every pair of indices `(i, j)`.

The point is a comparison of an entry of the product with its norm that involves only the first
and the last factor. Write `A_n(x) = G C H` with `G = A(T^{n-1} x)`, `H = A(x)` and `C` the product
of the factors in between, whose entries are nonnegative. Then
`(G C H)_{ij} ≥ (min_k G_{ik}) (min_l H_{lj}) ∑_{k,l} C_{kl}`, and the entrywise sum
`∑_{k,l} C_{kl}` dominates `‖C‖` up to a constant depending only on `b`, while
`‖A_n(x)‖ ≤ ‖G‖ ‖C‖ ‖H‖`. So
`log ‖A_n(x)‖ - log (A_n(x))_{ij}` is bounded by `h(A(T^{n-1} x)) + h(A(x))` for an integrable
function `h`, and `h(A(T^{n-1} x)) / n → 0` almost everywhere by Birkhoff's theorem.

## Main results

* `MeasureTheory.AEStronglyMeasurable.integrable_posLog_norm_of_integrable_log_repr`: positive
  entries with integrable logarithms make `log⁺ ‖A‖` integrable.
* `MeasureTheory.MeasurePreserving.tendsto_log_repr_cocycle`: the entries of a cocycle with
  positive entries grow at the rate of the top Lyapunov exponent, almost everywhere and in `L¹`.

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

variable {Ω E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : Basis ι ℝ E)

/-! ### Entries of products -/

/-- The entries of a product of operators in a basis are given by matrix multiplication. -/
private theorem repr_mul_apply [Fintype ι] (G H : E →L[ℝ] E) (i j : ι) :
    b.repr ((G * H) (b j)) i = ∑ k, b.repr (G (b k)) i * b.repr (H (b j)) k := by
  classical
  have h := congrFun (congrFun
    (LinearMap.toMatrix_comp b b b (G : E →ₗ[ℝ] E) (H : E →ₗ[ℝ] E)) i) j
  simpa [LinearMap.toMatrix_apply, Matrix.mul_apply] using h

/-- The entries of `A_n(x)` are positive for `n ≥ 1` as soon as those of its factors are. -/
private theorem repr_cocycle_pos [Finite ι] {A : Ω → E →L[ℝ] E} {T : Ω → Ω} {x : Ω} {n : ℕ}
    (hn : 0 < n) (h : ∀ m < n, ∀ k l, 0 < b.repr (A (T^[m] x) (b l)) k) (k l : ι) :
    0 < b.repr (cocycle A T n x (b l)) k := by
  have := Fintype.ofFinite ι
  induction n, hn using Nat.le_induction generalizing k l with
  | base => simpa using h 0 one_pos k l
  | succ n _ ih =>
    rw [cocycle_succ, repr_mul_apply]
    exact Finset.sum_pos (fun m _ ↦ mul_pos (h n (Nat.lt_succ_self n) k m)
      (ih (fun p hp ↦ h p (hp.trans (Nat.lt_succ_self n))) m l)) ⟨k, Finset.mem_univ k⟩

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
  set eG := Real.exp (sumAbsLogRepr b G)
  set eH := Real.exp (sumAbsLogRepr b H)
  set Y := max 1 ‖G‖ * max 1 ‖H‖ * K * (eG * eH)
  have hY : 0 < Y := by positivity
  have hexp : Real.exp (-sumAbsLogRepr b G) * Real.exp (-sumAbsLogRepr b H) * (eG * eH) = 1 := by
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
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_exp, ← Real.posLog_eq_log_max_one (norm_nonneg _),
    ← Real.posLog_eq_log_max_one (norm_nonneg _)] at hlog
  linarith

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
  have hP : 0 < b.repr (P (b j)) i := repr_cocycle_pos b hn hpos i j
  have hPle : b.repr (P (b j)) i ≤ K₁ * ‖P‖ := (Real.le_norm_self _).trans (hentry P j i)
  have hPn : 0 < ‖P‖ := pos_of_mul_pos_right (hP.trans_le hPle) hK₁.le
  have hup : Real.log (b.repr (P (b j)) i) ≤ Real.log K₁ + Real.log ‖P‖ := by
    rw [← Real.log_mul hK₁.ne' hPn.ne']
    exact Real.log_le_log hP hPle
  have hdown : Real.log ‖P‖ - Real.log (b.repr (P (b j)) i) ≤ |Real.log K₂| +
      (Real.posLog ‖A (T^[n - 1] x)‖ + sumAbsLogRepr b (A (T^[n - 1] x))) +
        (Real.posLog ‖A x‖ + sumAbsLogRepr b (A x)) := by
    rcases n with _ | _ | m
    · omega
    · -- `n = 1`: compare the entries of `A x` with its norm directly.
      have h := log_norm_sub_log_repr_le b (A x) i j
      simp only [P, zero_add, cocycle_one] at h ⊢
      linarith [abs_nonneg (Real.log K₂), hD (A (T^[0 + 1 - 1] x))]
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

/-! ### Integrability of the norm -/

/-- **Integrability of `log⁺ ‖A‖` from the entries.** If, in a basis `b`, the matrix of `A(x)` has
positive entries for almost every `x` and the logarithm of each entry is integrable, then
`log⁺ ‖A‖` is integrable. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.integrable_posLog_norm_of_integrable_log_repr
    [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → E →L[ℝ] E} (hA : AEStronglyMeasurable A μ) (b : Basis ι ℝ E)
    (hpos : ∀ᵐ x ∂μ, ∀ k l, 0 < b.repr (A x (b l)) k)
    (hlog : ∀ k l, Integrable (fun x ↦ Real.log (b.repr (A x (b l)) k)) μ) :
    Integrable (fun x ↦ Real.posLog ‖A x‖) μ := by
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite ι
  obtain ⟨K, hK, hnorm⟩ := b.exists_opNorm_le_mul_sum_norm_repr b
  set c := K * (Fintype.card ι * Fintype.card ι)
  refine Integrable.mono' ((integrable_const (Real.posLog c)).add (integrable_finsetSum .univ
      fun k _ ↦ integrable_finsetSum .univ fun l _ ↦ (hlog k l).abs))
    (Real.continuous_posLog.comp_aestronglyMeasurable hA.norm) ?_
  filter_upwards [hpos] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg]
  set S := sumAbsLogRepr b (A x)
  -- Every entry is at most `exp S`, so `‖A x‖ ≤ c * exp S`.
  have hle : ‖A x‖ ≤ c * Real.exp S := by
    refine (hnorm (A x)).trans ?_
    have hentry (i k : ι) : ‖b.repr (A x (b i)) k‖ ≤ Real.exp S := by
      rw [Real.norm_eq_abs, abs_of_pos (hx k i), ← Real.exp_log (hx k i)]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (abs_log_repr_le_sumAbsLogRepr b _ k i))
    calc K * ∑ i, ∑ k, ‖b.repr (A x (b i)) k‖ ≤ K * ∑ _i : ι, ∑ _k : ι, Real.exp S := by
          gcongr with i _ k
          exact hentry i k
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
    _ = _ := by rw [hS]; rfl

end TauCeti

/-! ### The growth rate of the entries -/

/-- If `u ≥ 0` and `u n / n → 0`, then `(u (n - 1) + c) / n → 0`. -/
private theorem tendsto_inv_mul_add_of_nonneg {u : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n)
    (hu : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * u n) atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (u (n - 1) + c)) atTop (𝓝 0) := by
  have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * u (n - 1)) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (.of_forall fun n ↦ mul_nonneg (by positivity) (hu0 n)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by exact_mod_cast hn) (by linarith))
      (hu0 n)
  simpa [mul_add] using hshift.add (tendsto_inv_atTop_nhds_zero_nat.mul_const c)

namespace MeasureTheory.MeasurePreserving

open TauCeti

variable {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Ω → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
/-- Almost everywhere along the orbit, the normalised logarithms of the entries of `A_n(x)` and of
its norm differ by at most `(h(T^{n-1} x) + h(x)) / n`, for an integrable `h ≥ 0`. -/
private theorem exists_ae_abs_inv_mul_log_repr_sub_le [Finite ι] (hT : MeasurePreserving T μ μ)
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ) (b : Basis ι ℝ E)
    (hpos : ∀ᵐ x ∂μ, ∀ k l, 0 < b.repr (A x (b l)) k)
    (hlog : ∀ k l, Integrable (fun x ↦ Real.log (b.repr (A x (b l)) k)) μ) :
    ∃ h : Ω → ℝ, Integrable h μ ∧ (∀ x, 0 ≤ h x) ∧ ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → ∀ i j,
      |(n : ℝ)⁻¹ * Real.log (b.repr (cocycle A T n x (b j)) i) -
        (n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖| ≤ (n : ℝ)⁻¹ * (h (T^[n - 1] x) + h x) := by
  have := Fintype.ofFinite ι
  obtain ⟨K, hK, hcmp⟩ := exists_abs_log_norm_sub_log_repr_le (Ω := Ω) b
  refine ⟨fun x ↦ entryDefect b K (A x), ?_, fun x ↦ ?_, ?_⟩
  · unfold entryDefect sumAbsLogRepr
    exact ((integrable_const K).add hA₁).add
      (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hlog k l).abs)
  · unfold entryDefect
    have := sumAbsLogRepr_nonneg b (A x)
    have := Real.posLog_nonneg (x := ‖A x‖)
    linarith
  · filter_upwards [ae_all_iff.2 fun m ↦ (hT.quasiMeasurePreserving.iterate m).ae hpos]
      with x hx n hn i j
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hcmp A T x n hn (fun m _ ↦ hx m) i j) (by positivity)

/-- **Entries of a cocycle with positive entries.** Let `T` preserve a finite measure and let the
generator `A` be almost everywhere strongly measurable and invertible, with `log⁺ ‖A⁻¹‖`
integrable. Suppose that, in a basis `b`, the matrix of `A(x)` has positive entries for almost every
`x`, and that the logarithm of each entry is integrable (which makes `log⁺ ‖A‖` integrable). Then
for every pair of indices `(i, j)`, the entry `(A_n(x))_{ij}` grows at the rate of the top Lyapunov
exponent: `(1 / n) log (A_n(x))_{ij} → λ_0(x)` almost everywhere and in `L¹`. -/
theorem tendsto_log_repr_cocycle (hT : MeasurePreserving T μ μ) (hA : AEStronglyMeasurable A μ)
    (hinv : ∀ᵐ x ∂μ, IsUnit (A x)) (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ)
    (b : Basis ι ℝ E) (hpos : ∀ᵐ x ∂μ, ∀ k l, 0 < b.repr (A x (b l)) k)
    (hlog : ∀ k l, Integrable (fun x ↦ Real.log (b.repr (A x (b l)) k)) μ) :
    (∀ᵐ x ∂μ, ∀ i j, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (b.repr (cocycle A T n x (b j)) i))
      atTop (𝓝 (lyapunovExponent A T 0 x))) ∧
    ∀ i j, Tendsto (fun n : ℕ ↦ ∫ x, |(n : ℝ)⁻¹ * Real.log (b.repr (cocycle A T n x (b j)) i) -
      lyapunovExponent A T 0 x| ∂μ) atTop (𝓝 0) := by
  have := Module.Finite.finite_basis b
  have hA₁ := hA.integrable_posLog_norm_of_integrable_log_repr b hpos hlog
  obtain ⟨h, hh, hh0, hpt⟩ := exists_ae_abs_inv_mul_log_repr_sub_le hT hA₁ b hpos hlog
  constructor
  · -- Almost everywhere: the norm term converges by Furstenberg–Kesten, and the difference is
    -- `O((h(T^{n-1} x) + h(x)) / n)`, which tends to `0` by Birkhoff's theorem.
    filter_upwards [hT.tendsto_log_norm_cocycle hA hinv hA₁ hA₂, hpt,
      hT.ae_tendsto_inv_smul_iterate hh] with x hx hxpt hxh i j
    have hdiff : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (b.repr (cocycle A T n x (b j)) i) -
        (n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_inv_mul_add_of_nonneg (fun n ↦ hh0 _)
        (by simpa only [smul_eq_mul] using hxh) (h x))
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact hxpt n hn i j
    simpa using hdiff.add hx.1
  · -- In `L¹`: integrate the same bound, using that `∫ h ∘ T^{n-1} = ∫ h`.
    intro i j
    obtain ⟨hL1, -⟩ := hT.tendsto_integral_log_norm_cocycle hA hinv hA₁ hA₂
    have hlim : Tendsto (fun n : ℕ ↦ ∫ x, |(n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖ -
        lyapunovExponent A T 0 x| ∂μ + (n : ℝ)⁻¹ * (2 * ∫ x, h x ∂μ)) atTop (𝓝 0) := by
      simpa using hL1.add (tendsto_inv_atTop_nhds_zero_nat.mul_const (2 * ∫ x, h x ∂μ))
    refine squeeze_zero' (.of_forall fun n ↦ integral_nonneg fun x ↦ abs_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnorm : Integrable (fun x ↦ Real.log ‖cocycle A T n x‖) μ := by
      simpa only [ContinuousLinearMap.wedgeNorm_one] using
        hT.integrable_log_wedgeNorm_cocycle hA hinv hA₁ hA₂ 1 n
    have hhT : Integrable (fun x ↦ h (T^[n - 1] x)) μ :=
      (hT.iterate (n - 1)).integrable_comp_of_integrable hh
    have hI₁ : Integrable (fun x ↦ |(n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖ -
        lyapunovExponent A T 0 x|) μ :=
      ((hnorm.const_mul _).sub (hT.integrable_lyapunovExponent hA hinv hA₁ hA₂ 0)).abs
    have hI₂ : Integrable (fun x ↦ (n : ℝ)⁻¹ * (h (T^[n - 1] x) + h x)) μ :=
      (hhT.add hh).const_mul _
    calc ∫ x, |(n : ℝ)⁻¹ * Real.log (b.repr (cocycle A T n x (b j)) i) -
          lyapunovExponent A T 0 x| ∂μ
        ≤ ∫ x, (|(n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖ - lyapunovExponent A T 0 x| +
          (n : ℝ)⁻¹ * (h (T^[n - 1] x) + h x)) ∂μ := by
          refine integral_mono_of_nonneg (.of_forall fun x ↦ abs_nonneg _) (hI₁.add hI₂) ?_
          filter_upwards [hpt] with x hx
          calc _ = |((n : ℝ)⁻¹ * Real.log (b.repr (cocycle A T n x (b j)) i) -
                (n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖) +
                ((n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖ - lyapunovExponent A T 0 x)| := by
                ring_nf
            _ ≤ _ := (abs_add_le _ _).trans (by linarith [hx n hn i j])
      _ = _ := by
          have hcomp : ∫ x, h (T^[n - 1] x) ∂μ = ∫ x, h x ∂μ :=
            (hT.iterate (n - 1)).hasLaw.integral_comp hh.aestronglyMeasurable
          rw [integral_add hI₁ hI₂, integral_const_mul, integral_add hhT hh, hcomp, two_mul]

end MeasureTheory.MeasurePreserving
