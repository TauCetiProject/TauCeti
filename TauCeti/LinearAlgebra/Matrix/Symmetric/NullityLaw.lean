/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.Symmetric.RankCount

/-!
# The nullity law of uniform symmetric matrices over a finite field

`TauCeti.symmetricKernelLaw F r n` is the probability that a uniformly random symmetric `r × r`
matrix over the finite field `F` has a kernel of dimension `n`. The diagonal is unrestricted, so in
characteristic two the alternating matrices are counted together with the others. There are
`q ^ ((r + 1).choose 2) = q ^ (r (r + 1) / 2)` symmetric matrices, where `q = |F|`
(`Matrix.natCard_isSymm`), and by rank–nullity a symmetric matrix has kernel of dimension `n`
exactly when its rank is `r - n`.

The laws for `n = 0, …, r` sum to one (`TauCeti.sum_symmetricKernelLaw`), vanish for `n > r`
and give mass `q ^ (-(r + 1).choose 2)` to the zero matrix at `n = r`. MacWilliams's count of
symmetric matrices of each rank (`Matrix.natCard_isSymm_rank_eq_prod`) gives the closed form
`TauCeti.symmetricKernelLaw_eq_prod`: for `n ≤ r` and `h = ⌊(r - n) / 2⌋`,
`P(r, n) = ∏_{i=1}^{r} (1 - q⁻ⁱ) / (∏_{i=1}^{h} (1 - q⁻²ⁱ) ∏_{i=1}^{n} (qⁱ - 1))`.
As `r → ∞` the numerator and the first denominator product become convergent infinite products;
`TauCeti.LinearAlgebra.Matrix.Symmetric.KernelLimit` computes the limit law.

## References

* P. Koymans and C. Pagano, *On Stevenhagen's conjecture*, §7.3 and the proof of Theorem 7.13,
  arXiv:2201.13424v1.
* R. P. Stanley, *Spanning trees and a conjecture of Kontsevich*, Ann. Comb. 2 (1998), 351–363,
  §4, First proof (J. MacWilliams), equations (4.2)–(4.3).
-/

public section

namespace TauCeti

open Finset Matrix

variable (F : Type*) [Field F]

/-- The probability that a uniformly random symmetric `r × r` matrix over the finite field `F` has
a kernel of dimension `n`: the number of such matrices divided by the number
`|F| ^ ((r + 1).choose 2)` of all symmetric `r × r` matrices. -/
noncomputable def symmetricKernelLaw (r n : ℕ) : ℚ :=
  Nat.card {M : Matrix (Fin r) (Fin r) F //
    M.IsSymm ∧ Module.finrank F (LinearMap.ker M.mulVecLin) = n} /
    (Nat.card F : ℚ) ^ (r + 1).choose 2

theorem symmetricKernelLaw_def (r n : ℕ) :
    symmetricKernelLaw F r n =
      Nat.card {M : Matrix (Fin r) (Fin r) F //
        M.IsSymm ∧ Module.finrank F (LinearMap.ker M.mulVecLin) = n} /
        (Nat.card F : ℚ) ^ (r + 1).choose 2 :=
  (rfl)

/-- A symmetric `r × r` matrix has a kernel of dimension `n ≤ r` exactly when its rank is
`r - n`, so the law counts the symmetric matrices of rank `r - n`. -/
theorem symmetricKernelLaw_eq_natCard_rank {r n : ℕ} (h : n ≤ r) :
    symmetricKernelLaw F r n =
      Nat.card {M : Matrix (Fin r) (Fin r) F // M.IsSymm ∧ M.rank = r - n} /
        (Nat.card F : ℚ) ^ (r + 1).choose 2 := by
  have hcard : Nat.card {M : Matrix (Fin r) (Fin r) F //
        M.IsSymm ∧ Module.finrank F (LinearMap.ker M.mulVecLin) = n} =
      Nat.card {M : Matrix (Fin r) (Fin r) F // M.IsSymm ∧ M.rank = r - n} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun (M : Matrix (Fin r) (Fin r) F) ↦
      and_congr_right fun _ ↦ ?_)
    have hM := M.rank_le_card_width
    rw [Fintype.card_fin] at hM
    rw [finrank_ker_mulVecLin, Fintype.card_fin]
    omega
  rw [symmetricKernelLaw_def, hcard]

/-- No symmetric `r × r` matrix has a kernel of dimension greater than `r`. -/
theorem symmetricKernelLaw_eq_zero_of_lt {r n : ℕ} (h : r < n) : symmetricKernelLaw F r n = 0 := by
  rw [symmetricKernelLaw_def, div_eq_zero_iff, Nat.cast_eq_zero, Nat.card_eq_zero]
  refine Or.inl (Or.inl ⟨fun ⟨M, _, hM⟩ ↦ ?_⟩)
  have := Submodule.finrank_le (LinearMap.ker M.mulVecLin)
  rw [Module.finrank_fin_fun] at this
  omega

/-- The symmetric nullity law is a probability, in particular nonnegative. -/
theorem symmetricKernelLaw_nonneg (r n : ℕ) : 0 ≤ symmetricKernelLaw F r n := by
  rw [symmetricKernelLaw_def]
  positivity

variable [Finite F]

/-- The kernel dimensions `0, …, r` exhaust the symmetric `r × r` matrices, so their probabilities
sum to one. -/
theorem sum_symmetricKernelLaw (r : ℕ) :
    ∑ n ∈ range (r + 1), symmetricKernelLaw F r n = 1 := by
  classical
  have := Fintype.ofFinite F
  have hq : (Nat.card F : ℚ) ^ (r + 1).choose 2 ≠ 0 := by
    have : 0 < Nat.card F := Nat.card_pos
    positivity
  simp_rw [symmetricKernelLaw_def, ← sum_div, div_eq_one_iff_eq hq]
  rw [show (r + 1).choose 2 = (Fintype.card (Fin r) + 1).choose 2 by simp, ← Nat.cast_pow,
    ← natCard_isSymm]
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun M ↦ Module.finrank F (LinearMap.ker M.mulVecLin))
    (t := range (r + 1)) fun M _ ↦ ?_]
  · push_cast
    simp [filter_filter]
  · have := Submodule.finrank_le (LinearMap.ker M.mulVecLin)
    rw [Module.finrank_fin_fun] at this
    exact mem_range.2 (Nat.lt_succ_of_le this)

/-- The symmetric nullity law is a probability, in particular at most one. -/
theorem symmetricKernelLaw_le_one (r n : ℕ) : symmetricKernelLaw F r n ≤ 1 := by
  rcases lt_or_ge r n with h | h
  · rw [symmetricKernelLaw_eq_zero_of_lt F h]
    exact zero_le_one
  · rw [← sum_symmetricKernelLaw F r]
    exact single_le_sum (fun i _ ↦ symmetricKernelLaw_nonneg F r i)
      (mem_range.2 (Nat.lt_succ_of_le h))

/-- Only the zero matrix has a kernel of full dimension `r`. -/
@[simp]
theorem symmetricKernelLaw_self (r : ℕ) :
    symmetricKernelLaw F r r = ((Nat.card F : ℚ) ^ (r + 1).choose 2)⁻¹ := by
  rw [symmetricKernelLaw_eq_natCard_rank F le_rfl, Nat.sub_self,
    natCard_isSymm_rank_eq_prod F (Fin r) 0]
  simp

/-- **The closed form of the symmetric nullity law.** For `n ≤ r`, with `q = |F|` and
`h = ⌊(r - n) / 2⌋`, a uniformly random symmetric `r × r` matrix over `F` has a kernel of
dimension `n` with probability
`∏_{i=1}^{r} (1 - q⁻ⁱ) / (∏_{i=1}^{h} (1 - q⁻²ⁱ) ∏_{i=1}^{n} (qⁱ - 1))`. -/
theorem symmetricKernelLaw_eq_prod {r n : ℕ} (h : n ≤ r) :
    symmetricKernelLaw F r n =
      (∏ i ∈ range r, (1 - (Nat.card F : ℚ)⁻¹ ^ (i + 1))) /
        ((∏ i ∈ range ((r - n) / 2), (1 - ((Nat.card F : ℚ)⁻¹ ^ 2) ^ (i + 1))) *
          ∏ i ∈ range n, ((Nat.card F : ℚ) ^ (i + 1) - 1)) := by
  set q : ℚ := (Nat.card F : ℚ) with hq_def
  have hq : 1 < q := by
    rw [hq_def]
    exact_mod_cast Finite.one_lt_card (α := F)
  have hq₀ : q ≠ 0 := by positivity
  have hpow (m : ℕ) : 1 < q ^ (m + 1) := one_lt_pow₀ hq m.succ_ne_zero
  -- `∏_{i=1}^{m} (qⁱ - 1) = q ^ ((m + 1).choose 2) ∏_{i=1}^{m} (1 - q⁻ⁱ)`
  have hG (m : ℕ) : ∏ i ∈ range m, (q ^ (i + 1) - 1) =
      q ^ (m + 1).choose 2 * ∏ i ∈ range m, (1 - q⁻¹ ^ (i + 1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, prod_range_succ, ih, Nat.choose_succ_succ (m + 1), Nat.choose_one_right,
        pow_add, inv_pow]
      field_simp
      ring
  -- the factors `q ^ (r - i) - 1` for `i < r - n` complete `∏_{i=1}^{n} (qⁱ - 1)` to
  -- `∏_{i=1}^{r} (qⁱ - 1)`
  have hrefl : (∏ i ∈ range (r - n), (q ^ (r - i) - 1)) * ∏ i ∈ range n, (q ^ (i + 1) - 1) =
      ∏ i ∈ range r, (q ^ (i + 1) - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, prod_range_add, mul_comm,
      ← prod_range_reflect (fun i ↦ q ^ (n + k - i) - 1) k]
    refine congrArg _ (prod_congr rfl fun i hi ↦ ?_)
    rw [mem_range] at hi
    congr 2
    omega
  have hE : ∏ i ∈ range ((r - n) / 2), q ^ (2 * (i + 1)) / (q ^ (2 * (i + 1)) - 1) =
      (∏ i ∈ range ((r - n) / 2), (1 - (q⁻¹ ^ 2) ^ (i + 1)))⁻¹ := by
    rw [← prod_inv_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    have := hpow (2 * i + 1)
    rw [← pow_mul, inv_pow, show 2 * i + 1 + 1 = 2 * (i + 1) by ring] at *
    field_simp
  have hGn : ∏ i ∈ range n, (q ^ (i + 1) - 1) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ ↦ (sub_pos.2 (hpow i)).ne'
  have hEh : ∏ i ∈ range ((r - n) / 2), (1 - (q⁻¹ ^ 2) ^ (i + 1)) ≠ 0 := by
    have hq₂ : q⁻¹ ^ 2 < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) two_ne_zero
    exact prod_ne_zero_iff.2 fun i _ ↦
      (sub_pos.2 (pow_lt_one₀ (by positivity) hq₂ i.succ_ne_zero)).ne'
  have hQ : q ^ (r + 1).choose 2 ≠ 0 := pow_ne_zero _ hq₀
  rw [symmetricKernelLaw_eq_natCard_rank F h, natCard_isSymm_rank_eq_prod, Fintype.card_fin,
    ← hq_def, hE, inv_mul_eq_div, div_div, div_eq_div_iff (mul_ne_zero hEh hQ)
    (mul_ne_zero hEh hGn)]
  linear_combination (∏ i ∈ range ((r - n) / 2), (1 - (q⁻¹ ^ 2) ^ (i + 1))) *
    (hrefl.trans (hG r))

end TauCeti
