/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DividedDifference.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Order.Fin.Basic

/-!
# Leibniz's rule for divided differences

On nondecreasing real nodes `x₀ ≤ ⋯ ≤ xₙ`, possibly repeated, the divided difference of a
product is given by Leibniz's rule
`[x₀, …, xₙ] (f g) = ∑ₖ [x₀, …, xₖ] f · [xₖ, …, xₙ] g`,
for `f` and `g` that are `n` times continuously differentiable at the nodes. As a consequence, the
`n`-th divided difference of a polynomial of degree at most `n` is its coefficient of `Xⁿ`; in
particular it vanishes on polynomials of degree less than `n` and equals one on `(· - a) ^ n`.

The proof of Leibniz's rule runs by induction on the number of nodes, through the identity
`(xₙ - x₀) [x₀, …, xₙ] f = [x₁, …, xₙ] f - [x₀, …, xₙ₋₁] f`. By definition it holds when
`x₀ ≠ xₙ`; on nondecreasing nodes it also holds when `x₀ = xₙ`, since then all the nodes are equal
and both sides vanish. Monotonicity is needed: on the nodes `(0, 1, 0)` the definition takes the
derivative branch, and the divided difference of `y ↦ y³` on the nodes `(0, 1, 0, 2)` is `3 / 2`,
not the coefficient `1` of `X³`. The case of a single repeated node is Leibniz's rule for iterated
derivatives, Mathlib's `iteratedDeriv_mul`. The polynomial rule follows from Leibniz's rule applied
to `p = X * p.divX + C (p.coeff 0)`, by induction on the degree.

## Main results

* `TauCeti.sub_mul_dividedDifference_succ`: on nondecreasing nodes,
  `(xₙ₊₁ - x₀) [x₀, …, xₙ₊₁] f = [x₁, …, xₙ₊₁] f - [x₀, …, xₙ] f`.
* `TauCeti.sub_mul_dividedDifference_succ_comp_add`: the same on consecutive nodes
  `x i, …, x (i + m + 1)` of a nondecreasing sequence `x : ℕ → ℝ`.
* `TauCeti.dividedDifference_mul`: Leibniz's rule.
* `TauCeti.dividedDifference_polynomial`: on nondecreasing nodes, the `n`-th divided difference of
  a polynomial of degree at most `n` is its coefficient of `Xⁿ`.
* `Monotone.dividedDifference_sub_pow_eq_one`: the shifted monomial case.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer (1993), Chapter 4, §7, pp. 120-121: properties (b), (d) and (j),
  and (7.10).
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Texts in Applied
  Mathematics 12, Springer (2002), (2.4.5.1), p. 117.
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press (2007),
  Theorem 2.51, (2.94), p. 47.
-/

public section

open Finset Polynomial

namespace TauCeti

variable (f : ℝ → ℝ)

/-- On nondecreasing nodes, `(xₙ₊₁ - x₀) [x₀, …, xₙ₊₁] f = [x₁, …, xₙ₊₁] f - [x₀, …, xₙ] f`. For
`x₀ ≠ xₙ₊₁` this is the defining recurrence; for `x₀ = xₙ₊₁` all the nodes are equal and both
sides vanish. -/
theorem sub_mul_dividedDifference_succ {n : ℕ} {x : Fin (n + 2) → ℝ} (hx : Monotone x) :
    (x (Fin.last (n + 1)) - x 0) * dividedDifference f (n + 1) x =
      dividedDifference f n (Fin.tail x) - dividedDifference f n (Fin.init x) := by
  by_cases h : x 0 = x (Fin.last (n + 1))
  · have hc := hx.eq_apply_zero_of_zero_eq_last h
    rw [sub_eq_zero.2 h.symm, zero_mul,
      dividedDifference_eq_iteratedDeriv_of_forall_eq f (x := Fin.tail x) fun i ↦ hc _,
      dividedDifference_eq_iteratedDeriv_of_forall_eq f (x := Fin.init x) fun i ↦ hc _, sub_self]
  · rw [dividedDifference_succ_of_ne f h, mul_div_cancel₀ _ (sub_ne_zero.2 (Ne.symm h))]

/-- The recurrence `TauCeti.sub_mul_dividedDifference_succ` on the consecutive nodes
`x i, …, x (i + m + 1)` of a nondecreasing sequence `x : ℕ → ℝ`. -/
theorem sub_mul_dividedDifference_succ_comp_add {x : ℕ → ℝ} (hx : Monotone x) (i m : ℕ) :
    (x (i + m + 1) - x i) * dividedDifference f (m + 1) (fun j : Fin (m + 2) ↦ x (i + j)) =
      dividedDifference f m (fun j : Fin (m + 1) ↦ x (i + 1 + j)) -
        dividedDifference f m (fun j : Fin (m + 1) ↦ x (i + j)) := by
  have h := sub_mul_dividedDifference_succ f (hx.comp_add_val i (m + 2))
  simpa only [Fin.tail_def, Fin.init_def, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
    Fin.val_zero, add_zero, add_assoc, add_comm 1] using h

/-! ### Divided differences on consecutive nodes of a sequence

The induction behind Leibniz's rule passes to the divided differences on the consecutive nodes
`x i, …, x (i + m)` of a nondecreasing sequence `x : ℕ → ℝ`, indexed by natural numbers. -/

/-- The divided difference of `f` on the consecutive nodes `x i, …, x (i + m)`. -/
private noncomputable def dd (x : ℕ → ℝ) (i m : ℕ) : ℝ :=
  dividedDifference f m fun j : Fin (m + 1) ↦ x (i + j)

private theorem dd_zero (x : ℕ → ℝ) (i : ℕ) : dd f x i 0 = f (x i) := by
  simp [dd]

/-- On a nondecreasing sequence with `x a = x l`, the nodes `x i, …, x (i + m)` lying between
`a` and `l` all equal `x a`, so their divided difference is a derivative at `x a`. -/
private theorem dd_of_eq {x : ℕ → ℝ} (hx : Monotone x) {a l : ℕ} (h : x a = x l) (i m : ℕ)
    (ha : a ≤ i) (hl : i + m ≤ l) : dd f x i m = iteratedDeriv m f (x a) / m.factorial :=
  dividedDifference_eq_iteratedDeriv_of_forall_eq f fun j ↦
    hx.eq_of_ge_of_le h (by omega) (by have := j.isLt; omega)

private theorem dd_add {g : ℝ → ℝ} (x : ℕ → ℝ) (i m : ℕ) (hf : ∀ j, ContDiffAt ℝ m f (x j))
    (hg : ∀ j, ContDiffAt ℝ m g (x j)) :
    dd (fun y ↦ f y + g y) x i m = dd f x i m + dd g x i m :=
  dividedDifference_add f (fun _ ↦ hf _) fun _ ↦ hg _

private theorem dd_const (c : ℝ) (x : ℕ → ℝ) (i m : ℕ) :
    dd (fun _ ↦ c) x i m = if m = 0 then c else 0 :=
  dividedDifference_const c m _

private theorem sub_mul_dd_succ {x : ℕ → ℝ} (hx : Monotone x) (i m : ℕ) :
    (x (i + m + 1) - x i) * dd f x i (m + 1) = dd f x (i + 1) m - dd f x i m :=
  sub_mul_dividedDifference_succ_comp_add f hx i m

private theorem dd_succ_of_ne {x : ℕ → ℝ} (hx : Monotone x) {i m : ℕ}
    (h : x i ≠ x (i + m + 1)) :
    dd f x i (m + 1) = (dd f x (i + 1) m - dd f x i m) / (x (i + m + 1) - x i) := by
  rw [← sub_mul_dd_succ f hx, mul_div_cancel_left₀ _ (sub_ne_zero.2 (Ne.symm h))]

/-- Leibniz's rule on the consecutive nodes `x i, …, x (i + n)` of a nondecreasing sequence. -/
private theorem dd_mul {g : ℝ → ℝ} {x : ℕ → ℝ} (hx : Monotone x) (n : ℕ)
    (hf : ∀ j, ContDiffAt ℝ n f (x j)) (hg : ∀ j, ContDiffAt ℝ n g (x j)) (i : ℕ) :
    dd (fun y ↦ f y * g y) x i n =
      ∑ k ∈ range (n + 1), dd f x i k * dd g x (i + k) (n - k) := by
  induction n generalizing i with
  | zero => simp [dd_zero]
  | succ n ih =>
    have hle : ((n : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast n.le_succ
    have ih' := ih (fun j ↦ (hf j).of_le hle) (fun j ↦ (hg j).of_le hle)
    by_cases h : x i = x (i + n + 1)
    · -- All the nodes are equal: Leibniz's rule for iterated derivatives.
      rw [dd_of_eq _ hx h i (n + 1) le_rfl (by omega), iteratedDeriv_fun_mul (hf i) (hg i),
        sum_div]
      refine sum_congr rfl fun k hk ↦ ?_
      have hk : k ≤ n + 1 := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rw [dd_of_eq f hx h i k le_rfl (by omega),
        dd_of_eq g hx h (i + k) (n + 1 - k) (by omega) (by omega), Nat.cast_choose ℝ hk]
      field_simp
    · -- Split `x (i + n + 1) - x i` at the node `x (i + k)` in the `k`-th term and telescope.
      rw [← mul_right_inj' (sub_ne_zero.2 (Ne.symm h)), sub_mul_dd_succ _ hx, ih', ih', mul_sum]
      have hsplit : ∀ k ∈ range (n + 2), (x (i + n + 1) - x i) *
          (dd f x i k * dd g x (i + k) (n + 1 - k)) =
          (x (i + k) - x i) * dd f x i k * dd g x (i + k) (n + 1 - k) +
            dd f x i k * ((x (i + n + 1) - x (i + k)) * dd g x (i + k) (n + 1 - k)) :=
        fun k _ ↦ by ring
      have hA : ∑ k ∈ range (n + 2), (x (i + k) - x i) * dd f x i k * dd g x (i + k) (n + 1 - k) =
          ∑ k ∈ range (n + 1), (dd f x (i + 1) k - dd f x i k) * dd g x (i + k + 1) (n - k) := by
        rw [sum_range_succ', add_zero, sub_self, zero_mul, zero_mul, add_zero]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [← add_assoc, sub_mul_dd_succ f hx, show n + 1 - (k + 1) = n - k by omega]
      have hB : ∑ k ∈ range (n + 2),
          dd f x i k * ((x (i + n + 1) - x (i + k)) * dd g x (i + k) (n + 1 - k)) =
          ∑ k ∈ range (n + 1),
            dd f x i k * (dd g x (i + k + 1) (n - k) - dd g x (i + k) (n - k)) := by
        rw [sum_range_succ, ← add_assoc i n 1, sub_self, zero_mul, mul_zero, add_zero]
        refine sum_congr rfl fun k hk ↦ ?_
        have hk : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
        rw [show i + n + 1 = i + k + (n - k) + 1 by omega, Nat.succ_sub hk, sub_mul_dd_succ g hx]
      rw [sum_congr rfl hsplit, sum_add_distrib, hA, hB, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [show i + 1 + k = i + k + 1 by omega]
      ring

private theorem dd_id_one {x : ℕ → ℝ} (hx : Monotone x) (i : ℕ) :
    dd (fun y ↦ y) x i 1 = 1 := by
  by_cases h : x i = x (i + 0 + 1)
  · rw [dd_of_eq _ hx h i 1 le_rfl (by omega)]
    simp
  · rw [dd_succ_of_ne _ hx h, dd_zero, dd_zero, div_self (sub_ne_zero.2 (Ne.symm h))]

private theorem dd_id_add_two {x : ℕ → ℝ} (hx : Monotone x) (k i : ℕ) :
    dd (fun y ↦ y) x i (k + 2) = 0 := by
  induction k generalizing i with
  | zero =>
    by_cases h : x i = x (i + 1 + 1)
    · rw [dd_of_eq _ hx h i 2 le_rfl (by omega)]
      simp [iteratedDeriv_fun_id]
    · rw [dd_succ_of_ne _ hx h, dd_id_one hx, dd_id_one hx, sub_self, zero_div]
  | succ k ih =>
    by_cases h : x i = x (i + (k + 2) + 1)
    · rw [dd_of_eq _ hx h i (k + 1 + 2) le_rfl (by omega)]
      simp [iteratedDeriv_fun_id]
    · rw [dd_succ_of_ne _ hx h, ih, ih, sub_self, zero_div]

/-- The polynomial rule on the consecutive nodes of a nondecreasing sequence, for all orders at
least the degree. -/
private theorem dd_eval {x : ℕ → ℝ} (hx : Monotone x) (d : ℕ) :
    ∀ p : ℝ[X], p.natDegree ≤ d → ∀ n, d ≤ n → ∀ i,
      dd (fun y ↦ p.eval y) x i n = p.coeff n := by
  induction d with
  | zero =>
    intro p hp n _ i
    rw [eq_C_of_natDegree_le_zero hp]
    simp [dd_const, coeff_C]
  | succ d ih =>
    intro p hp n hn i
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hq : p.divX.natDegree ≤ d := by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
    have hfun : (fun y ↦ p.eval y) = fun y ↦ y * p.divX.eval y + p.coeff 0 := by
      funext y
      nth_rewrite 1 [← divX_mul_X_add p]
      rw [eval_add, eval_mul, eval_X, eval_C, mul_comm]
    have hqd : ContDiff ℝ (m + 1 : ℕ) fun y ↦ p.divX.eval y := by
      simpa using contDiff_aeval (𝕜 := ℝ) p.divX (m + 1 : ℕ)
    rw [hfun, dd_add _ x i (m + 1) (fun j ↦ contDiffAt_fun_id.mul hqd.contDiffAt)
      fun j ↦ contDiffAt_const, dd_const]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, add_zero]
    rw [dd_mul _ hx _ (fun j ↦ contDiffAt_fun_id) (fun j ↦ hqd.contDiffAt),
      sum_range_succ', sum_range_succ']
    simp only [dd_id_add_two hx, zero_mul, sum_const_zero, zero_add, dd_id_one hx, one_mul,
      dd_zero, add_zero, Nat.sub_zero, show m + 1 - (0 + 1) = m by omega]
    rw [ih _ hq m (by omega), ih _ hq (m + 1) (by omega), coeff_divX, coeff_divX,
      coeff_eq_zero_of_natDegree_lt (n := m + 1 + 1) (by omega)]
    ring

/-! ### Leibniz's rule and the polynomial rule on tuples of nodes -/

/-- A tuple of nodes `x 0, …, x n` extended to a sequence by repeating the last node. -/
private def extend {n : ℕ} (x : Fin (n + 1) → ℝ) (j : ℕ) : ℝ :=
  x ⟨min j n, by omega⟩

private theorem monotone_extend {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Monotone x) :
    Monotone (extend x) :=
  fun _ _ hab ↦ hx (Fin.mk_le_mk.2 (min_le_min_right n hab))

private theorem dd_extend {n i m : ℕ} (x : Fin (n + 1) → ℝ) (h : i + m ≤ n)
    {z : Fin (m + 1) → ℝ} (hz : ∀ j : Fin (m + 1), z j = x ⟨i + j, by have := j.isLt; omega⟩) :
    dd f (extend x) i m = dividedDifference f m z := by
  unfold dd
  congr 1
  funext j
  rw [hz j, extend]
  congr 1
  exact Fin.ext (min_eq_left (by have := j.isLt; omega))

/-- **Leibniz's rule for divided differences.** On nondecreasing nodes `x₀ ≤ ⋯ ≤ xₙ`,
`[x₀, …, xₙ] (f g) = ∑ₖ [x₀, …, xₖ] f · [xₖ, …, xₙ] g`, for `f` and `g` that are `n` times
continuously differentiable at the nodes. The differentiability is used only at repeated nodes,
where the divided differences are derivatives. -/
theorem dividedDifference_mul (g : ℝ → ℝ) (n : ℕ) {x : Fin (n + 1) → ℝ} (hx : Monotone x)
    (hf : ∀ i, ContDiffAt ℝ n f (x i)) (hg : ∀ i, ContDiffAt ℝ n g (x i)) :
    dividedDifference (fun y ↦ f y * g y) n x =
      ∑ k : Fin (n + 1),
        dividedDifference f k (fun i : Fin (k + 1) ↦ x (Fin.castLE (Nat.succ_le_of_lt k.isLt) i)) *
          dividedDifference g (n - k)
            (fun i : Fin (n - k + 1) ↦ x ⟨k + i, by have := i.isLt; have := k.isLt; omega⟩) := by
  rw [← dd_extend _ x (i := 0) (zero_add n).le fun j ↦ by simp,
    dd_mul f (monotone_extend hx) n (fun j ↦ hf _) (fun j ↦ hg _) 0,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ dd f (extend x) 0 k * dd g (extend x) (0 + k) (n - k))]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  congr 1
  · exact dd_extend f x (by omega) fun j ↦ by simp [Fin.castLE]
  · exact dd_extend g x (by omega) fun j ↦ by simp

/-- **Divided differences of polynomials.** On nondecreasing nodes, the `n`-th divided difference
of a polynomial of degree at most `n` is its coefficient of `Xⁿ`; in particular it vanishes on
polynomials of degree less than `n`. -/
theorem dividedDifference_polynomial (p : ℝ[X]) (n : ℕ) (hp : p.natDegree ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : Monotone x) :
    dividedDifference (fun y ↦ p.eval y) n x = p.coeff n := by
  rw [← dd_extend _ x (i := 0) (zero_add n).le fun j ↦ by simp]
  exact dd_eval (monotone_extend hx) n p hp n le_rfl 0

/-- On nondecreasing real nodes, the divided difference of order `n` of the shifted
monomial `(· - a) ^ n` is one, including when nodes repeat. -/
@[simp↓] theorem _root_.Monotone.dividedDifference_sub_pow_eq_one {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : Monotone x) (a : ℝ) :
    dividedDifference (fun y ↦ (y - a) ^ n) n x = 1 := by
  have hp := dividedDifference_polynomial ((X - C a) ^ n) n (by simp) hx
  simpa [sub_eq_add_neg, ← map_neg, coeff_X_add_C_pow] using hp

end TauCeti
