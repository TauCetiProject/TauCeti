/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Basic
public import TauCeti.Analysis.Matrix.InfiniteDeterminant
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.SumIntegralComparisons
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Hill's infinite determinant for Mathieu's equation

The Fourier coefficients `cₙ` of a `π`-periodic solution of Mathieu's equation
`w'' + (a - 2q cos 2z) w = 0` satisfy `(a - 4n²) cₙ - q (cₙ₋₁ + cₙ₊₁) = 0`. For `a ∉ {4m² | m ∈ ℤ}`,
dividing the row `m` of this system by `a - 4m²` gives the system `(1 + B) c = 0`, where
`B = mathieuHillMatrix a q` is the matrix on `ℤ × ℤ` with entries `-q / (a - 4m²)` at `(m, m ± 1)`
and `0` elsewhere. *Hill's determinant* `D(a, q)` is the infinite determinant of `1 + B`. It is
defined here as the sum of all principal minors of `B` (`TauCeti.mathieuInfiniteHillDet`), and
proved to be the limit of the determinants of `1 + B` on `[-N, N]²` (`TauCeti.mathieuHillDet`).

The entries of `B` are absolutely summable, locally uniformly in `(a, q)` away from the points
`a = 4m²`, so `D(·, q)` is holomorphic there. Near `a₀`, for `a ≠ a₀`, multiplying each row
with a pole at `a₀` by `a - 4m²` multiplies the determinant by the product of those factors.
The scaled rows extend holomorphically across `a₀`, so the same argument gives a holomorphic
extension of the product and proves meromorphy of `D(·, q)`.

At `a = 4m₀²` the convention `x / 0 = 0` makes the rows `±m₀` of `B` vanish. The determinants still
converge there, to a value that has no meaning for Mathieu's equation.

## Main definitions

* `TauCeti.mathieuHillDet a q N`: Hill's determinant, truncated to `[-N, N]²`.
* `TauCeti.mathieuHillMatrix a q`: the matrix `B`.
* `TauCeti.mathieuInfiniteHillDet a q`: Hill's determinant `D(a, q)`.

## Main results

* `TauCeti.tendsto_mathieuHillDet_mathieuInfiniteHillDet`: the truncated determinants converge to
  `D(a, q)`.
* `TauCeti.differentiableOn_mathieuInfiniteHillDet`: `D(·, q)` is holomorphic off
  `{4m² | m ∈ ℤ}`.
* `TauCeti.meromorphic_mathieuInfiniteHillDet`: `D(·, q)` is meromorphic on `ℂ`.
* `TauCeti.differentiable_mathieuInfiniteHillDet_right`: `D(a, ·)` is entire.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge
  University Press, 1927, §§19.41–19.42, pp. 413–417, and §§2.8–2.82, pp. 36–38.
-/

public section

noncomputable section

open Filter Finset Matrix
open scoped Topology Asymptotics

namespace TauCeti

/-- **Hill's determinant for Mathieu's equation, truncated**: the determinant on
`|m|, |n| ≤ N` of the matrix with entries `1` at `(m, m)`, `-q / (a - 4m²)` at `(m, m ± 1)` and `0`
elsewhere. The row `i` carries the index `m = i - N`. -/
def mathieuHillDet (a q : ℂ) (N : ℕ) : ℂ :=
  det (of fun i j : Fin (2 * N + 1) ↦ (if i = j then 1 else 0) -
    (if (i : ℕ) = j + 1 ∨ (j : ℕ) = i + 1 then q / (a - 4 * (((i : ℤ) - N : ℤ) : ℂ) ^ 2) else 0))

/-- The truncated determinant in its original finite indexing. -/
theorem mathieuHillDet_def (a q : ℂ) (N : ℕ) :
    mathieuHillDet a q N =
      det (of fun i j : Fin (2 * N + 1) ↦ (if i = j then 1 else 0) -
        (if (i : ℕ) = j + 1 ∨ (j : ℕ) = i + 1 then
          q / (a - 4 * (((i : ℤ) - N : ℤ) : ℂ) ^ 2) else 0)) :=
  (rfl)

/-- The truncation at index zero consists of a single diagonal entry equal to one. -/
@[simp]
theorem mathieuHillDet_zero (a q : ℂ) : mathieuHillDet a q 0 = 1 := by
  simp [mathieuHillDet_def]

/-- The off-diagonal part of Hill's determinant for Mathieu's equation: the matrix on `ℤ × ℤ` with
entries `-q / (a - 4m²)` at `(m, m ± 1)` and `0` elsewhere. For `a = 4m²` the row `m` is `0`. -/
def mathieuHillMatrix (a q : ℂ) : Matrix ℤ ℤ ℂ :=
  of fun m n ↦ if m = n + 1 ∨ n = m + 1 then -(q / (a - 4 * (m : ℂ) ^ 2)) else 0

/-- The entries of `mathieuHillMatrix`. -/
theorem mathieuHillMatrix_apply (a q : ℂ) (m n : ℤ) : mathieuHillMatrix a q m n =
    if m = n + 1 ∨ n = m + 1 then -(q / (a - 4 * (m : ℂ) ^ 2)) else 0 :=
  (rfl)

/-- The diagonal of the perturbation in Hill's determinant vanishes. -/
@[simp]
theorem mathieuHillMatrix_apply_diag (a q : ℂ) (m : ℤ) : mathieuHillMatrix a q m m = 0 := by
  simp [mathieuHillMatrix_apply]

/-- The entry immediately above the diagonal in row `m`. -/
@[simp]
theorem mathieuHillMatrix_apply_add_one (a q : ℂ) (m : ℤ) :
    mathieuHillMatrix a q m (m + 1) = -(q / (a - 4 * (m : ℂ) ^ 2)) := by
  simp [mathieuHillMatrix_apply]

/-- The entry immediately below the diagonal in row `m`. -/
@[simp]
theorem mathieuHillMatrix_apply_sub_one (a q : ℂ) (m : ℤ) :
    mathieuHillMatrix a q m (m - 1) = -(q / (a - 4 * (m : ℂ) ^ 2)) := by
  simp [mathieuHillMatrix_apply]

/-- **Hill's determinant for Mathieu's equation**, `D(a, q)`: the infinite determinant of
`1 + mathieuHillMatrix a q`, defined as the sum of all principal minors of `mathieuHillMatrix a q`.
It is the limit of the truncated determinants (`tendsto_mathieuHillDet_mathieuInfiniteHillDet`). For
`a = 4m²` its value is a convention. -/
def mathieuInfiniteHillDet (a q : ℂ) : ℂ :=
  ∑' s : Finset ℤ, (mathieuHillMatrix a q).principalMinor s

/-- Hill's determinant as a sum of principal minors, unfolded. -/
theorem mathieuInfiniteHillDet_def (a q : ℂ) :
    mathieuInfiniteHillDet a q = ∑' s : Finset ℤ, (mathieuHillMatrix a q).principalMinor s :=
  (rfl)

/-- The truncated determinant is the determinant of `1 + mathieuHillMatrix a q` on the indices
`[-N, N]`. -/
theorem mathieuHillDet_eq_det_one_add_submatrix (a q : ℂ) (N : ℕ) :
    mathieuHillDet a q N = det (1 + (mathieuHillMatrix a q).submatrix
      (Subtype.val : Icc (-(N : ℤ)) N → ℤ) Subtype.val) := by
  let e : Fin (2 * N + 1) ≃ Icc (-(N : ℤ)) N :=
    { toFun i := ⟨i - N, by rw [mem_Icc]; omega⟩
      invFun m := ⟨(m + N : ℤ).toNat, by have := mem_Icc.1 m.property; omega⟩
      left_inv i := by ext; simp
      right_inv m := by ext; have := mem_Icc.1 m.property; simp; omega }
  have he (i : Fin (2 * N + 1)) : (e i : ℤ) = i - N := rfl
  rw [mathieuHillDet, ← det_submatrix_equiv_self e]
  congr 1
  ext i j
  have hij : ((i : ℕ) = j + 1 ∨ (j : ℕ) = i + 1) ↔
      ((e i : ℤ) = e j + 1 ∨ (e j : ℤ) = e i + 1) := by
    simp only [he]; omega
  simp only [submatrix_apply, Matrix.add_apply, Matrix.one_apply, e.injective.eq_iff,
    of_apply, mathieuHillMatrix_apply, ← hij]
  simp only [he]
  split_ifs <;> ring

/-! ### Summability of the entries -/

/-- Locally uniformly in `a`, the distances `‖a - 4m²‖` grow at least like `m² + 1`. The integers
`m` with `4m² = a₀` are left out. -/
private theorem exists_eventually_mul_le_norm_sub (a₀ : ℂ) : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ a in 𝓝 a₀, ∀ m : ℤ, a₀ ≠ 4 * (m : ℂ) ^ 2 →
      c * ((m : ℝ) ^ 2 + 1) ≤ ‖a - 4 * (m : ℂ) ^ 2‖ := by
  have hnorm (m : ℤ) : ‖4 * (m : ℂ) ^ 2‖ = 4 * (m : ℝ) ^ 2 := by simp
  have hO : (fun m : ℤ ↦ (m : ℝ) ^ 2 + 1) =O[cofinite] (fun m ↦ a₀ - 4 * (m : ℂ) ^ 2) := by
    refine Asymptotics.isBigO_iff.2 ⟨1, ?_⟩
    have ht := tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding Int.isClosedEmbedding_coe_real
    filter_upwards [ht.eventually (eventually_ge_atTop (‖a₀‖ + 1))] with m hm
    have h1 := norm_sub_norm_le (4 * (m : ℂ) ^ 2) a₀
    rw [hnorm, norm_sub_rev] at h1
    rw [Function.comp_apply, Real.norm_eq_abs] at hm
    rw [Real.norm_of_nonneg (by positivity), one_mul]
    nlinarith [sq_abs (m : ℝ), norm_nonneg a₀]
  obtain ⟨B, hB, hbound⟩ := Asymptotics.bound_of_isBigO_cofinite hO
  have hc : 0 < B⁻¹ := by positivity
  have hcm (m : ℤ) (hm : a₀ ≠ 4 * (m : ℂ) ^ 2) :
      B⁻¹ * ((m : ℝ) ^ 2 + 1) ≤ ‖a₀ - 4 * (m : ℂ) ^ 2‖ := by
    rw [inv_mul_le_iff₀ hB]
    simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (m : ℝ) ^ 2 + 1)] using
      hbound (x := m) (sub_ne_zero.2 hm)
  refine ⟨B⁻¹ / 2, half_pos hc, ?_⟩
  filter_upwards [Metric.ball_mem_nhds a₀ (half_pos hc)] with a ha m hm
  have h1 := norm_sub_le_norm_sub_add_norm_sub a₀ a (4 * (m : ℂ) ^ 2)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at ha
  nlinarith [hcm m hm, sq_nonneg (m : ℝ)]

/-! ### Clearing the poles -/

/-- Away from the selected poles, `1 + clearedHillMatrix S a q` scales each row `m ∈ S` of
`1 + mathieuHillMatrix a q` by `a - 4m²`. At a selected pole the row is defined by holomorphic
extension, with adjacent entries `-q` even when the scaling factor vanishes. -/
private def clearedHillMatrix (S : Finset ℤ) (a q : ℂ) : Matrix ℤ ℤ ℂ :=
  of fun m n ↦ (if m = n then (if m ∈ S then a - 4 * (m : ℂ) ^ 2 - 1 else 0) else 0) +
    if m = n + 1 ∨ n = m + 1 then -(if m ∈ S then q else q / (a - 4 * (m : ℂ) ^ 2)) else 0

/-- With no row multiplied, `clearedHillMatrix` is `mathieuHillMatrix`. -/
private theorem clearedHillMatrix_empty (a q : ℂ) :
    clearedHillMatrix ∅ a q = mathieuHillMatrix a q := by
  ext m n
  simp [clearedHillMatrix, mathieuHillMatrix_apply]

/-- If every `m` with `4m² = a₀` lies in `S`, then the entries of `clearedHillMatrix S a q` are
bounded, for `a` near `a₀` and `‖q‖ ≤ Q`, by a summable family. -/
private theorem exists_summable_forall_norm_clearedHillMatrix_le (S : Finset ℤ) {a₀ : ℂ}
    (ha₀ : ∀ m : ℤ, m ∉ S → a₀ ≠ 4 * (m : ℂ) ^ 2) (Q : ℝ) :
    ∃ u : ℤ × ℤ → ℝ, Summable u ∧ ∀ᶠ a in 𝓝 a₀, ∀ q : ℂ, ‖q‖ ≤ Q → ∀ m n,
      ‖clearedHillMatrix S a q m n‖ ≤ u (m, n) := by
  obtain ⟨c, hc, hca⟩ := exists_eventually_mul_le_norm_sub a₀
  let v : ℤ → ℝ := fun m ↦ (if m ∈ S then |Q| else 0) + |Q| / c / ((m : ℝ) ^ 2 + 1)
  have hv : Summable v := by
    refine (summable_of_ne_finset_zero (s := S) fun m hm ↦ ite_eq_right hm).add ?_
    simpa [Real.rpow_neg_one, div_eq_mul_inv] using
      (summable_int_add_sq_add_sq_rpow_neg 0 1 (s := 1) (by norm_num)).mul_left (|Q| / c)
  let d : ℤ × ℤ → ℝ := fun p ↦
    if p.1 = p.2 ∧ p.1 ∈ S then ‖a₀ - 4 * (p.1 : ℂ) ^ 2 - 1‖ + 1 else 0
  have hd : Summable d := summable_of_ne_finset_zero (s := S ×ˢ S) fun p hp ↦
    ite_eq_right fun ⟨h₁, h₂⟩ ↦ hp (mem_product.2 ⟨h₂, h₁ ▸ h₂⟩)
  refine ⟨_, hd.add hv.ite_adjacent, ?_⟩
  filter_upwards [hca, Metric.ball_mem_nhds a₀ one_pos] with a ha hball q hq m n
  have hqQ : ‖q‖ ≤ |Q| := hq.trans (le_abs_self Q)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · by_cases h : m = n ∧ m ∈ S
    · obtain ⟨rfl, hmS⟩ := h
      have h1 := norm_add_le (a₀ - 4 * (m : ℂ) ^ 2 - 1) (a - a₀)
      rw [Metric.mem_ball, dist_eq_norm] at hball
      have h2 : a₀ - 4 * (m : ℂ) ^ 2 - 1 + (a - a₀) = a - 4 * (m : ℂ) ^ 2 - 1 := by ring
      rw [h2] at h1
      simp only [d, hmS, and_self, ite_true]
      exact h1.trans (by gcongr)
    · have : (if m = n then (if m ∈ S then a - 4 * (m : ℂ) ^ 2 - 1 else 0) else 0) = 0 := by
        split_ifs <;> tauto
      simp [this, d, h]
  · by_cases h : m = n + 1 ∨ n = m + 1
    · simp only [h, ite_true, norm_neg]
      by_cases hm : m ∈ S
      · simp only [v, hm, ite_true]
        exact hqQ.trans (le_add_of_nonneg_right (by positivity))
      · simp only [v, hm, ite_false, zero_add, norm_div, div_div]
        have := ha m (ha₀ m hm)
        gcongr
    · simp [h]

/-- The infinite determinant of `1 + clearedHillMatrix S a q`. -/
private def clearedHillDet (S : Finset ℤ) (a q : ℂ) : ℂ :=
  ∑' s : Finset ℤ, (clearedHillMatrix S a q).principalMinor s

/-- Only finitely many integers `m` satisfy `4m² = a`. -/
private theorem finite_setOf_eq_four_mul_sq (a : ℂ) : {m : ℤ | a = 4 * (m : ℂ) ^ 2}.Finite := by
  obtain h | ⟨m, hm⟩ := {m : ℤ | a = 4 * (m : ℂ) ^ 2}.eq_empty_or_nonempty
  · simp [h]
  refine (Set.toFinite {m, -m}).subset fun n hn ↦ sq_eq_sq_iff_eq_or_eq_neg.1 ?_
  have h : (4 : ℂ) * (n : ℂ) ^ 2 = 4 * (m : ℂ) ^ 2 := hn.symm.trans hm
  exact_mod_cast mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h

/-- At fixed `a`, the entry norms admit a summable bound uniform for bounded `q`,
even if a pole lies outside `S`. -/
private theorem exists_summable_forall_norm_clearedHillMatrix_le_fixed (S : Finset ℤ)
    (a : ℂ) (Q : ℝ) :
    ∃ u : ℤ × ℤ → ℝ, Summable u ∧ ∀ q : ℂ, ‖q‖ ≤ Q → ∀ m n,
      ‖clearedHillMatrix S a q m n‖ ≤ u (m, n) := by
  let T := S ∪ (finite_setOf_eq_four_mul_sq a).toFinset
  have hT (m : ℤ) : m ∈ T ↔ m ∈ S ∨ a = 4 * (m : ℂ) ^ 2 := by simp [T]
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_clearedHillMatrix_le T
    (a₀ := a) (fun m hm h ↦ hm ((hT m).2 (.inr h))) Q
  refine ⟨u, hu, fun q hq m n ↦ le_trans ?_ (hle.self_of_nhds q hq m n)⟩
  by_cases hm : m ∈ S
  · simp [clearedHillMatrix, hT, hm]
  by_cases he : a = 4 * (m : ℂ) ^ 2
  · simp [clearedHillMatrix, hm, ← he]
  · simp [clearedHillMatrix, hT, hm, he]

private theorem summable_norm_clearedHillMatrix (S : Finset ℤ) (a q : ℂ) :
    Summable fun p : ℤ × ℤ ↦ ‖clearedHillMatrix S a q p.1 p.2‖ := by
  obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_clearedHillMatrix_le_fixed S a ‖q‖
  exact .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ hle q le_rfl p.1 p.2) hu

/-- The entries of the Hill matrix are absolutely summable, including at the poles. -/
theorem summable_norm_mathieuHillMatrix (a q : ℂ) :
    Summable fun p : ℤ × ℤ ↦ ‖mathieuHillMatrix a q p.1 p.2‖ := by
  simpa only [clearedHillMatrix_empty] using summable_norm_clearedHillMatrix ∅ a q

/-- The determinants of `1 + clearedHillMatrix S a q` on `[-N, N]²` converge. -/
private theorem tendsto_det_clearedHillMatrix (S : Finset ℤ) (a q : ℂ) :
    Tendsto (fun N : ℕ ↦ det (1 + (clearedHillMatrix S a q).submatrix
      (Subtype.val : Icc (-(N : ℤ)) N → ℤ) Subtype.val)) atTop (𝓝 (clearedHillDet S a q)) := by
  exact (tendsto_det_one_add_submatrix_of_summable_norm _
    (summable_norm_clearedHillMatrix S a q)).comp Finset.tendsto_Icc_neg

/-- The complement of the points `4m²` with `m ∉ S` is open. -/
private theorem isOpen_setOf_forall_notMem_ne (S : Finset ℤ) :
    IsOpen {a : ℂ | ∀ m : ℤ, m ∉ S → a ≠ 4 * (m : ℂ) ^ 2} := by
  refine isOpen_iff_mem_nhds.2 fun a₀ ha₀ ↦ ?_
  obtain ⟨c, hc, hca⟩ := exists_eventually_mul_le_norm_sub a₀
  filter_upwards [hca] with a ha m hm h
  have := ha m (ha₀ m hm)
  rw [h, sub_self, norm_zero] at this
  exact absurd this (not_le.2 (by positivity))

/-- The nonresonant domain of Hill's determinant is open. -/
theorem isOpen_setOf_forall_ne_four_mul_sq :
    IsOpen {a : ℂ | ∀ m : ℤ, a ≠ 4 * (m : ℂ) ^ 2} := by
  simpa using isOpen_setOf_forall_notMem_ne ∅

/-- `clearedHillDet S a q` is holomorphic in `a` off the points `4m²` with `m ∉ S`. -/
private theorem differentiableOn_clearedHillDet (S : Finset ℤ) (q : ℂ) :
    DifferentiableOn ℂ (fun a ↦ clearedHillDet S a q)
      {a : ℂ | ∀ m : ℤ, m ∉ S → a ≠ 4 * (m : ℂ) ^ 2} := by
  refine differentiableOn_tsum_principalMinor (isOpen_setOf_forall_notMem_ne S) (fun m n ↦ ?_)
    fun a₀ ha₀ ↦ ?_
  · intro a ha
    refine DifferentiableAt.differentiableWithinAt ?_
    simp only [clearedHillMatrix, of_apply]
    split_ifs with h₁ h₂ h₃ h₄ h₅ <;> try fun_prop
    all_goals
      have := sub_ne_zero.2 (ha m ‹_›)
      fun_prop (disch := assumption)
  · obtain ⟨u, hu, hle⟩ := exists_summable_forall_norm_clearedHillMatrix_le S ha₀ ‖q‖
    exact ⟨u, hu, hle.mono fun a ha ↦ ha q le_rfl⟩

/-- When all selected factors are nonzero, clearing the rows in `S` multiplies the infinite
determinant by their product. -/
private theorem clearedHillDet_eq_prod_mul (S : Finset ℤ) {a : ℂ}
    (ha : ∀ m ∈ S, a ≠ 4 * (m : ℂ) ^ 2) (q : ℂ) :
    clearedHillDet S a q = (∏ m ∈ S, (a - 4 * (m : ℂ) ^ 2)) * mathieuInfiniteHillDet a q := by
  have h₀ := tendsto_det_clearedHillMatrix ∅ a q
  refine tendsto_nhds_unique (tendsto_det_clearedHillMatrix S a q) ?_
  have hD : clearedHillDet ∅ a q = mathieuInfiniteHillDet a q := by
    simp only [clearedHillDet, clearedHillMatrix_empty, mathieuInfiniteHillDet]
  rw [← hD]
  refine (h₀.const_mul (∏ m ∈ S, (a - 4 * (m : ℂ) ^ 2))).congr' ?_
  filter_upwards [Finset.tendsto_Icc_neg.eventually_ge_atTop S] with N hN
  have hprod : ∏ m ∈ S, (a - 4 * (m : ℂ) ^ 2) =
      ∏ m : Icc (-(N : ℤ)) N, if (m : ℤ) ∈ S then a - 4 * ((m : ℤ) : ℂ) ^ 2 else 1 := by
    rw [prod_coe_sort (Icc (-(N : ℤ)) N) fun m ↦ if m ∈ S then a - 4 * (m : ℂ) ^ 2 else 1,
      prod_ite_mem, inter_eq_right.2 hN]
  rw [hprod, ← det_mul_column]
  congr 1
  ext m n
  simp only [of_apply, Matrix.add_apply, submatrix_apply, Matrix.one_apply, clearedHillMatrix,
    notMem_empty, ite_false, ← Subtype.ext_iff]
  by_cases h : (m : ℤ) ∈ S
  · have hm := sub_ne_zero.2 (ha m h)
    split_ifs <;> field_simp <;> ring
  · simp [h]

/-! ### Convergence, holomorphy and meromorphy -/

/-- **Convergence of Hill's determinant**: for all `a` and `q` the truncated determinants converge
to `mathieuInfiniteHillDet a q`. -/
theorem tendsto_mathieuHillDet_mathieuInfiniteHillDet (a q : ℂ) :
    Tendsto (mathieuHillDet a q) atTop (𝓝 (mathieuInfiniteHillDet a q)) := by
  simpa only [funext (mathieuHillDet_eq_det_one_add_submatrix a q), clearedHillMatrix_empty,
    clearedHillDet, mathieuInfiniteHillDet_def] using tendsto_det_clearedHillMatrix ∅ a q

/-- Hill's determinant `D(a, q)` is holomorphic in `a` off the points `4m²`, `m ∈ ℤ`. -/
theorem differentiableOn_mathieuInfiniteHillDet (q : ℂ) :
    DifferentiableOn ℂ (fun a ↦ mathieuInfiniteHillDet a q)
      {a | ∀ m : ℤ, a ≠ 4 * (m : ℂ) ^ 2} := by
  have h := differentiableOn_clearedHillDet ∅ q
  simpa only [clearedHillDet, clearedHillMatrix_empty, notMem_empty, not_false_eq_true,
    true_imp_iff, ← mathieuInfiniteHillDet_def] using h

/-- Hill's determinant `D(a, q)` is meromorphic in `a` on the whole plane, for every `q`. -/
theorem meromorphic_mathieuInfiniteHillDet (q : ℂ) :
    Meromorphic fun a ↦ mathieuInfiniteHillDet a q := by
  intro a₀
  -- Clear the rows whose pole is `a₀`. The remaining poles are not at `a₀`.
  have hfin := finite_setOf_eq_four_mul_sq a₀
  set S := hfin.toFinset
  have hS : ∀ m : ℤ, m ∉ S → a₀ ≠ 4 * (m : ℂ) ^ 2 := fun m hm h ↦ hm (hfin.mem_toFinset.2 h)
  have hopen := (isOpen_setOf_forall_notMem_ne S).mem_nhds hS
  have hD := ((differentiableOn_clearedHillDet S q).analyticAt hopen).meromorphicAt
  have hP : MeromorphicAt (fun a : ℂ ↦ ∏ m ∈ S, (a - 4 * (m : ℂ) ^ 2)) a₀ := by
    fun_prop
  refine (hP.inv.mul hD).congr ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hne (m : ℤ) (hm : m ∈ S) : a ≠ 4 * (m : ℂ) ^ 2 :=
    fun h ↦ ha (h.trans (hfin.mem_toFinset.1 hm).symm)
  have hprod : ∏ m ∈ S, (a - 4 * (m : ℂ) ^ 2) ≠ 0 :=
    prod_ne_zero_iff.2 fun m hm ↦ sub_ne_zero.2 (hne m hm)
  simp [clearedHillDet_eq_prod_mul S hne q, hprod]

/-- Hill's determinant `D(a, q)` is entire in `q`, for every `a`. -/
theorem differentiable_mathieuInfiniteHillDet_right (a : ℂ) :
    Differentiable ℂ (mathieuInfiniteHillDet a) := by
  refine differentiableOn_univ.1 (differentiableOn_tsum_principalMinor isOpen_univ
    (fun m n ↦ ?_) fun q₀ _ ↦ ?_)
  · simp only [mathieuHillMatrix_apply]
    split_ifs <;> fun_prop
  · obtain ⟨u, hu, hle⟩ :=
      exists_summable_forall_norm_clearedHillMatrix_le_fixed ∅ a (‖q₀‖ + 1)
    simp only [clearedHillMatrix_empty] at hle
    refine ⟨u, hu, ?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      (lt_add_one ‖q₀‖)] with q hq using hle q hq.le

/-- At `q = 0` the matrix `mathieuHillMatrix a q` vanishes. -/
@[simp]
theorem mathieuHillMatrix_zero_right (a : ℂ) : mathieuHillMatrix a 0 = 0 := by
  ext m n
  simp [mathieuHillMatrix_apply]

/-- At `q = 0` the truncated determinants are `1`. -/
@[simp]
theorem mathieuHillDet_zero_right (a : ℂ) (N : ℕ) : mathieuHillDet a 0 N = 1 := by
  simp [mathieuHillDet_eq_det_one_add_submatrix]

/-- At `q = 0` Hill's determinant is `1`. -/
@[simp]
theorem mathieuInfiniteHillDet_zero_right (a : ℂ) : mathieuInfiniteHillDet a 0 = 1 :=
  tendsto_nhds_unique (tendsto_mathieuHillDet_mathieuInfiniteHillDet a 0)
    (tendsto_const_nhds.congr fun N ↦ (mathieuHillDet_zero_right a N).symm)

end TauCeti
