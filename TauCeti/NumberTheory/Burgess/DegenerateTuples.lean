/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Data.Fintype.Fiber
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.Data.Nat.Factorial.DoubleFactorial

/-!
# Degenerate tuples in Burgess's moment bound

Expanding the moment `∑_{x mod p} |∑_{1 ≤ b ≤ H} χ(x + b)|^{2r}` of short sums of a character `χ`
of order `d` modulo a prime `p` gives one complete character sum `∑_x χ(f(x))` for each pair
`(b, c)` of `r`-tuples of shifts, with `f(X) = ∏_i (X + b_i) ∏_i (X + c_i)^{d - 1}`. The polynomial
`f` is a constant times a `d`-th power exactly when the pair is *`d`-degenerate*: every value occurs
in `b` as often as in `c`, modulo `d`. Weil's bound does not apply to these pairs, which are bounded
trivially, so their number gives the main term `(2r - 1)‼ H^r p` of Burgess's moment bound. This
file proves that for every `d ≥ 2` (indeed every `d ≠ 1`), and values in any finite type `α` with
`H` elements, there are at most `(2r - 1)‼ H^r` such pairs.

## Main results

* `TauCeti.burgessDegenerateTuples α r d`: the `d`-degenerate pairs of `r`-tuples with values
  in `α`.
* `TauCeti.sum_norm_sum_stdAddChar_pow`: the sum of `|∑_{v ∈ α} e(y_v / n)|^{2r}` over all
  `y : α → ZMod n` is `n^{|α|}` times the number of `n`-degenerate pairs. Equivalently, that number
  is the `2r`-th moment of a sum of `|α|` independent uniformly distributed `n`-th roots of unity.
* `TauCeti.card_burgessDegenerateTuples_le_of_even`: for even `d` there are at most
  `(2r - 1)‼ H^r` such pairs, and `TauCeti.card_burgessDegenerateTuples_le_of_lt`: for `r < d`
  at most `r! H^r`.
* `TauCeti.card_burgessDegenerateTuples_le`: for every `d ≠ 1`, at most `(2r - 1)‼ H^r`.

## Implementation notes

For even `d`, every value occurs an even number of times in the concatenation of `b` and `c`,
which is then constant on the pairs of one of the `(2r - 1)‼` perfect matchings of the `2r`
positions (`Function.card_filter_forall_even_occCount_le`). For `d > r` the counts agree exactly,
so `c` is a rearrangement of `b` (`Function.card_filter_forall_occCount_eq_le`).

For odd `d` with `3 ≤ d ≤ r`, the moment identity is used twice. Rotating each `d`-th root of unity
by an independent uniformly distributed `e(k / (d m))`, `0 ≤ k < m`, makes it uniformly distributed
on the `(d m)`-th roots of unity and multiplies the expected sum by `σ / m`, where
`σ = ∑_{k < m} e(k / (d m))` has modulus `sin (π / d) / sin (π / (d m))`. By Jensen's inequality
the number of `d`-degenerate pairs is at most `(m / |σ|)^{2r}` times the number of
`(d m)`-degenerate pairs, which is at most `r! H^r` once `d m > r`. Taking `m = r`, concavity of
`sin` gives `|σ|² ≥ (2 / 3) m²`, and `(3 / 2)^r r! ≤ (2r - 1)‼` for `r ≥ 5`. In the remaining cases
`d = 3`, `r ∈ {3, 4}`, taking `m = 2` gives `|σ|² = 3`, and `(4 / 3)^r r! ≤ (2r - 1)‼`.

## References

* E. Treviño, *The least k-th power non-residue*, J. Number Theory 149 (2015), 201–224,
  Theorem 1.2.
* A. R. Booker, *Quadratic class numbers and character sums*, Math. Comp. 75 (2006), 1481–1492,
  for the case `d = 2`.
-/

public section

open Finset Function
open scoped Nat

namespace TauCeti

variable {α : Type*} [Fintype α]

/-- The pairs `(b, c)` of `r`-tuples with values in `α` that are `d`-degenerate: every value
occurs in `b` as often as in `c`, modulo `d`. -/
noncomputable def burgessDegenerateTuples (α : Type*) [Fintype α] (r d : ℕ) :
    Finset ((Fin r → α) × (Fin r → α)) :=
  {bc | ∀ v, (occCount bc.1 v : ZMod d) = occCount bc.2 v}

/-- A pair is `d`-degenerate when the occurrence counts of every value agree modulo `d`. -/
@[simp]
theorem mem_burgessDegenerateTuples {r d : ℕ} {bc : (Fin r → α) × (Fin r → α)} :
    bc ∈ burgessDegenerateTuples α r d ↔ ∀ v, (occCount bc.1 v : ZMod d) = occCount bc.2 v := by
  simp [burgessDegenerateTuples]

section Degenerate

/-- For even `d`, concatenating a `d`-degenerate pair gives a tuple of length `2r` in which every
value occurs an even number of times, so there are at most `(2r - 1)‼ |α|ʳ` such pairs. -/
theorem card_burgessDegenerateTuples_le_of_even {r d : ℕ} (hd : Even d) :
    #(burgessDegenerateTuples α r d) ≤ (2 * r - 1)‼ * Fintype.card α ^ r := by
  refine le_trans ?_ (card_filter_forall_even_occCount_le α r)
  rw [two_mul]
  refine card_le_card_of_injOn (fun bc ↦ Fin.append bc.1 bc.2) (fun bc hbc ↦ ?_)
    (fun bc _ bc' _ h ↦ ?_)
  · refine mem_filter.2 ⟨mem_univ _, fun v ↦ ?_⟩
    have h := mem_burgessDegenerateTuples.1 (mem_coe.1 hbc) v
    rw [ZMod.natCast_eq_natCast_iff'] at h
    obtain ⟨e, rfl⟩ := hd
    have h₂ := congrArg (· % 2) h
    simp only [Nat.mod_mod_of_dvd _ (even_iff_two_dvd.1 ⟨e, rfl⟩)] at h₂
    rw [occCount_append, Nat.even_iff]
    omega
  · have h' := congrFun h
    exact Prod.ext (funext fun i ↦ by simpa only [Fin.append_left] using h' (Fin.castAdd r i))
      (funext fun i ↦ by simpa only [Fin.append_right] using h' (Fin.natAdd r i))

/-- If `r < d`, the counts in a `d`-degenerate pair of `r`-tuples are equal, so the second tuple
is a rearrangement of the first and there are at most `r! |α|ʳ` such pairs. -/
theorem card_burgessDegenerateTuples_le_of_lt {r d : ℕ} (hrd : r < d) :
    #(burgessDegenerateTuples α r d) ≤ r ! * Fintype.card α ^ r := by
  classical
  refine le_trans (card_le_card fun bc hbc ↦ mem_filter.2 ⟨mem_univ _, fun v ↦ ?_⟩)
    (card_filter_forall_occCount_eq_le α r)
  have h := mem_burgessDegenerateTuples.1 hbc v
  have hle (t : Fin r → α) : occCount t v < d := by
    rw [occCount_eq_card_filter]
    exact (card_filter_le _ _).trans_lt (by simpa using hrd)
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hle _), Nat.mod_eq_of_lt (hle _)] at h

end Degenerate

section Moment

open ZMod

/-- The `2r`-th moment of `∑_{v ∈ α} Z_v`, for independent uniformly distributed `n`-th roots of
unity `Z_v`, is the number of `n`-degenerate pairs of `r`-tuples with values in `α`. -/
theorem sum_norm_sum_stdAddChar_pow (α : Type*) [Fintype α] [DecidableEq α] (r n : ℕ)
    [NeZero n] :
    ∑ y : α → ZMod n, ‖∑ v, stdAddChar (y v)‖ ^ (2 * r) =
      n ^ Fintype.card α * #(burgessDegenerateTuples α r n) := by
  let k (bc : (Fin r → α) × (Fin r → α)) (v : α) : ZMod n := occCount bc.1 v - occCount bc.2 v
  -- `|z|^(2r) = z^r conj(z)^r`
  have hnorm (z : ℂ) : (‖z‖ : ℂ) ^ (2 * r) = z ^ r * starRingEnd ℂ z ^ r := by
    rw [pow_mul, ← Complex.mul_conj', mul_pow]
  -- `e(t)^a conj(e(t))^b = e(t (a - b))`
  have hchar (t : ZMod n) (a b : ℕ) :
      stdAddChar t ^ a * starRingEnd ℂ (stdAddChar t) ^ b =
        stdAddChar (t * ((a : ZMod n) - (b : ZMod n))) := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow,
      ← AddChar.map_add_eq_mul]
    congr 1
    simp only [nsmul_eq_mul]
    ring
  -- expand the power as a sum over pairs of tuples
  have hterm (y : α → ZMod n) :
      (‖∑ v, stdAddChar (y v)‖ : ℂ) ^ (2 * r) = ∑ bc, ∏ v, stdAddChar (y v * k bc v) := by
    rw [hnorm, map_sum (starRingEnd ℂ), Fintype.sum_pow, Fintype.sum_pow, sum_mul_sum,
      ← univ_product_univ, sum_product]
    refine sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
    rw [← prod_occCount_pow b (T := univ) (fun _ ↦ mem_univ _) (fun v ↦ stdAddChar (y v)),
      ← prod_occCount_pow c (T := univ) (fun _ ↦ mem_univ _)
        (fun v ↦ starRingEnd ℂ (stdAddChar (y v))),
      ← prod_mul_distrib]
    exact prod_congr rfl fun v _ ↦ hchar _ _ _
  have hsum (bc : (Fin r → α) × (Fin r → α)) :
      ∑ y : α → ZMod n, ∏ v, stdAddChar (y v * k bc v) =
        if bc ∈ burgessDegenerateTuples α r n then (n : ℂ) ^ Fintype.card α else 0 := by
    rw [← Fintype.prod_sum (fun v t ↦ stdAddChar (t * k bc v))]
    simp only [AddChar.sum_mulShift _ (isPrimitive_stdAddChar n), ZMod.card, Nat.cast_ite,
      Nat.cast_zero, prod_ite_zero,
      prod_const, card_univ, mem_univ, true_implies, mem_burgessDegenerateTuples, k, sub_eq_zero]
  apply Complex.ofReal_injective
  push_cast
  simp only [hterm]
  rw [sum_comm]
  simp only [hsum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  ring

end Moment

section Rotation

open ZMod

/-- `‖e(2x) - 1‖ = 2 sin x` for `0 ≤ x ≤ π`. -/
private theorem norm_exp_two_mul_sub_one {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ Real.pi) :
    ‖Complex.exp (Complex.I * ↑(2 * x)) - 1‖ = 2 * Real.sin x := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ two_ne_zero, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi hx₀ hx))]

/-- The sum `σ = ∑_{k < m} e(k / (d m))` has modulus `sin (π / d) / sin (π / (d m))`. -/
private theorem norm_sum_stdAddChar_mul_sin {d m : ℕ} [NeZero d] [NeZero m] :
    ‖∑ k : Fin m, stdAddChar ((k : ℕ) : ZMod (d * m))‖ * (2 * Real.sin (Real.pi / (d * m))) =
      2 * Real.sin (Real.pi / d) := by
  have hd₀ : (d : ℂ) ≠ 0 := NeZero.ne _
  have hm₀ : (m : ℂ) ≠ 0 := NeZero.ne _
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  set ζ : ℂ := Complex.exp (Complex.I * ↑(2 * (Real.pi / (d * m)))) with hζ
  have hk (k : ℕ) : stdAddChar ((k : ℕ) : ZMod (d * m)) = ζ ^ k := by
    rw [stdAddChar_apply, toCircle_natCast, hζ, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hζm : ζ ^ m = Complex.exp (Complex.I * ↑(2 * (Real.pi / d))) := by
    rw [hζ, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  have h₁ : ‖ζ ^ m - 1‖ = 2 * Real.sin (Real.pi / d) := by
    rw [hζm]
    exact norm_exp_two_mul_sub_one (by positivity) (div_le_self Real.pi_pos.le hd)
  have h₂ : ‖ζ - 1‖ = 2 * Real.sin (Real.pi / (d * m)) :=
    norm_exp_two_mul_sub_one (by positivity) (div_le_self Real.pi_pos.le (by nlinarith))
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ stdAddChar ((k : ℕ) : ZMod (d * m))) m]
  simp_rw [hk]
  rw [← h₁, ← h₂, ← norm_mul, geom_sum_mul]

/-- The map `(y, w) ↦ m y + w` from `(ZMod d)^α × (Fin m)^α` to `(ZMod (d m))^α`, which rotates
each `d`-th root of unity `e(y_v / d)` by the `(d m)`-th root of unity `e(w_v / (d m))`. -/
private def rotate (d m : ℕ) (p : (α → ZMod d) × (α → Fin m)) : α → ZMod (d * m) :=
  fun v ↦ ((m * (p.1 v).val + (p.2 v : ℕ) : ℕ) : ZMod (d * m))

omit [Fintype α] in
private theorem injective_rotate (d m : ℕ) [NeZero d] [NeZero m] :
    Injective (rotate (α := α) d m) := by
  rintro ⟨y, w⟩ ⟨y', w'⟩ h
  have hlt (a : ZMod d) (b : Fin m) : m * a.val + b < d * m := by
    have := a.val_lt
    have := b.isLt
    nlinarith
  have hv (v : α) : (y v).val = (y' v).val ∧ (w v : ℕ) = w' v := by
    have hv := congrFun h v
    simp only [rotate] at hv
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at hv
    have h₁ := congrArg (· / m) hv
    have h₂ := congrArg (· % m) hv
    simp only [Nat.mul_add_div (NeZero.pos m), Nat.div_eq_of_lt (w v).isLt,
      Nat.div_eq_of_lt (w' v).isLt, Nat.mul_add_mod, Nat.mod_eq_of_lt (w v).isLt,
      Nat.mod_eq_of_lt (w' v).isLt, add_zero] at h₁ h₂
    exact ⟨h₁, h₂⟩
  exact Prod.ext (funext fun v ↦ ZMod.val_injective _ (hv v).1) (funext fun v ↦ Fin.ext (hv v).2)

omit [Fintype α] in
/-- The value of the standard character at a rotated point. -/
private theorem stdAddChar_rotate (d m : ℕ) [NeZero d] [NeZero m]
    (p : (α → ZMod d) × (α → Fin m)) (v : α) :
    stdAddChar (rotate d m p v) = stdAddChar (p.1 v) * stdAddChar ((p.2 v : ℕ) : ZMod (d * m)) := by
  have hm₀ : (m : ℂ) ≠ 0 := NeZero.ne _
  rw [rotate, Nat.cast_add, AddChar.map_add_eq_mul]
  congr 1
  conv_rhs => rw [← ZMod.natCast_zmod_val (p.1 v)]
  rw [stdAddChar_apply, stdAddChar_apply, toCircle_natCast, toCircle_natCast]
  congr 1
  push_cast
  field_simp

/-- Averaging the rotated sums over the rotations multiplies the sum by `σ / m`, where
`σ = ∑_{k < m} e(k / (d m))`. -/
private theorem sum_sum_stdAddChar_rotate (d m : ℕ) [NeZero d] [NeZero m] [DecidableEq α]
    (y : α → ZMod d) :
    ∑ w : α → Fin m, ∑ v, stdAddChar (rotate d m (y, w) v) =
      (m : ℂ) ^ (Fintype.card α - 1) * (∑ k : Fin m, stdAddChar ((k : ℕ) : ZMod (d * m))) *
        ∑ v, stdAddChar (y v) := by
  simp only [stdAddChar_rotate]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← mul_sum, ← Fintype.piFinset_univ,
    Fintype.sum_piFinset_apply (fun k : Fin m ↦ stdAddChar ((k : ℕ) : ZMod (d * m))) univ v,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Jensen's inequality over the rotations: the `2r`-th power of the rotated sum, averaged over the
`m ^ |α|` rotations, is at least the `2r`-th power of `σ / m` times the sum. -/
private theorem pow_card_mul_norm_pow_le_sum_rotate (d m : ℕ) [NeZero d] [NeZero m]
    [DecidableEq α] (r : ℕ) (y : α → ZMod d) :
    (m : ℝ) ^ Fintype.card α * (‖∑ k : Fin m, stdAddChar ((k : ℕ) : ZMod (d * m))‖ ^ (2 * r + 2) *
        ‖∑ v, stdAddChar (y v)‖ ^ (2 * r + 2)) ≤
      (m : ℝ) ^ (2 * r + 2) *
        ∑ w : α → Fin m, ‖∑ v, stdAddChar (rotate d m (y, w) v)‖ ^ (2 * r + 2) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · rw [Fintype.sum_empty (fun v ↦ stdAddChar (y v)), norm_zero, zero_pow (by omega), mul_zero,
      mul_zero]
    positivity
  obtain ⟨H, hH⟩ : ∃ H, Fintype.card α = H + 1 :=
    ⟨Fintype.card α - 1, by have := Fintype.card_pos (α := α); omega⟩
  set σ := ∑ k : Fin m, stdAddChar ((k : ℕ) : ZMod (d * m))
  set A := fun w : α → Fin m ↦ ‖∑ v, stdAddChar (rotate d m (y, w) v)‖
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  -- the triangle inequality and the power mean inequality over the `m ^ (H + 1)` rotations
  have h := norm_sum_le univ fun w : α → Fin m ↦ ∑ v, stdAddChar (rotate d m (y, w) v)
  rw [sum_sum_stdAddChar_rotate, hH, Nat.add_sub_cancel, norm_mul, norm_mul, norm_pow,
    Complex.norm_natCast] at h
  have hj := pow_sum_le_card_mul_sum_pow (s := univ) (f := A) (fun _ _ ↦ norm_nonneg _) (2 * r + 1)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, hH] at hj
  have h₂ := (pow_le_pow_left₀ (by positivity) h (2 * r + 1 + 1)).trans hj
  push_cast at h₂
  rw [hH]
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < ((m : ℝ) ^ H) ^ (2 * r + 2) by positivity)
  calc ((m : ℝ) ^ H) ^ (2 * r + 2) * ((m : ℝ) ^ (H + 1) *
        (‖σ‖ ^ (2 * r + 2) * ‖∑ v, stdAddChar (y v)‖ ^ (2 * r + 2)))
      = (m : ℝ) ^ (H + 1) * ((m : ℝ) ^ H * ‖σ‖ * ‖∑ v, stdAddChar (y v)‖) ^ (2 * r + 1 + 1) := by
        ring
    _ ≤ (m : ℝ) ^ (H + 1) * (((m : ℝ) ^ (H + 1)) ^ (2 * r + 1) * ∑ w, A w ^ (2 * r + 1 + 1)) := by
        gcongr
    _ = ((m : ℝ) ^ H) ^ (2 * r + 2) * ((m : ℝ) ^ (2 * r + 2) * ∑ w, A w ^ (2 * r + 2)) := by
        ring

/-- Rotating each `d`-th root of unity by an independent uniformly distributed `(d m)`-th root of
unity `e(k / (d m))`, `0 ≤ k < m`, makes it uniformly distributed on the `(d m)`-th roots of unity
and multiplies the expected sum by `σ / m`, where `σ = ∑_{k < m} e(k / (d m))`. Jensen's inequality
then compares the `2r`-th moments, and so the numbers of degenerate pairs: `|σ|^{2r}` times the
number of `d`-degenerate pairs is at most `m^{2r}` times the number of `(d m)`-degenerate pairs. -/
private theorem norm_sum_stdAddChar_pow_mul_card_le (α : Type*) [Fintype α]
    (r : ℕ) {d m : ℕ} [NeZero d] [NeZero m] :
    ‖∑ k : Fin m, stdAddChar ((k : ℕ) : ZMod (d * m))‖ ^ (2 * r) *
        #(burgessDegenerateTuples α r d) ≤
      (m : ℝ) ^ (2 * r) * #(burgessDegenerateTuples α r (d * m)) := by
  classical
  rcases r with _ | r
  · -- for `r = 0` the only pair is degenerate for every modulus
    have h (e : ℕ) : #(burgessDegenerateTuples α 0 e) = 1 :=
      card_eq_one.2 ⟨(Fin.elim0, Fin.elim0), eq_singleton_iff_unique_mem.2
        ⟨by simp, fun bc _ ↦ Prod.ext (funext fun i ↦ i.elim0) (funext fun i ↦ i.elim0)⟩⟩
    simp [h]
  set σ := ∑ k : Fin m, stdAddChar ((k : ℕ) : ZMod (d * m))
  set H := Fintype.card α
  -- the rotated points are distinct, so their moments are part of the `(d m)`-moment
  have hinj : ∑ y : α → ZMod d, ∑ w : α → Fin m,
        ‖∑ v, stdAddChar (rotate d m (y, w) v)‖ ^ (2 * (r + 1)) ≤
      ∑ y : α → ZMod (d * m), ‖∑ v, stdAddChar (y v)‖ ^ (2 * (r + 1)) := by
    rw [← Fintype.sum_prod_type'
      fun y w ↦ ‖∑ v, stdAddChar (rotate d m (y, w) v)‖ ^ (2 * (r + 1))]
    exact sum_le_sum_of_injOn (rotate d m) (injective_rotate d m).injOn (subset_univ _)
      (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)
  have hsum := sum_le_sum fun (y : α → ZMod d) (_ : y ∈ univ) ↦
    pow_card_mul_norm_pow_le_sum_rotate d m r y
  rw [← mul_sum, ← mul_sum, ← mul_sum, show 2 * r + 2 = 2 * (r + 1) by ring,
    sum_norm_sum_stdAddChar_pow] at hsum
  rw [sum_norm_sum_stdAddChar_pow] at hinj
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (d : ℝ) ^ H * (m : ℝ) ^ H by
    have : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
    have : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    positivity)
  calc (d : ℝ) ^ H * (m : ℝ) ^ H * (‖σ‖ ^ (2 * (r + 1)) * #(burgessDegenerateTuples α (r + 1) d))
      = (m : ℝ) ^ H * (‖σ‖ ^ (2 * (r + 1)) *
          ((d : ℝ) ^ H * #(burgessDegenerateTuples α (r + 1) d))) := by ring
    _ ≤ (m : ℝ) ^ (2 * (r + 1)) * ∑ y : α → ZMod d, ∑ w : α → Fin m,
          ‖∑ v, stdAddChar (rotate d m (y, w) v)‖ ^ (2 * (r + 1)) := hsum
    _ ≤ (m : ℝ) ^ (2 * (r + 1)) *
          (((d * m : ℕ) : ℝ) ^ H * #(burgessDegenerateTuples α (r + 1) (d * m))) := by
        gcongr
    _ = (d : ℝ) ^ H * (m : ℝ) ^ H *
          ((m : ℝ) ^ (2 * (r + 1)) * #(burgessDegenerateTuples α (r + 1) (d * m))) := by
        push_cast
        ring

/-- For `d ≥ 3` the rotation sum is large: `2 m² ≤ 3 |σ|²`. This uses
`sin (π / d) ≥ (3 / d) sin (π / 3)`, by concavity, `sin (π / (d m)) ≤ π / (d m)` and `π² < 10`. -/
private theorem two_mul_sq_le_three_mul_norm_sum_stdAddChar_sq {d m : ℕ} [NeZero d] [NeZero m]
    (hd : 3 ≤ d) :
    2 * (m : ℝ) ^ 2 ≤ 3 * ‖∑ k : Fin m, stdAddChar ((k : ℕ) : ZMod (d * m))‖ ^ 2 := by
  set s := ‖∑ k : Fin m, stdAddChar ((k : ℕ) : ZMod (d * m))‖
  have h := norm_sum_stdAddChar_mul_sin (d := d) (m := m)
  have hd₀ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hsin₁ : Real.sin (Real.pi / (d * m)) ≤ Real.pi / (d * m) := Real.sin_le (by positivity)
  have hsin₂ : 3 / d * (√3 / 2) ≤ Real.sin (Real.pi / d) := by
    have hx : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hy : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have ha : (0 : ℝ) ≤ 3 / d := by positivity
    have hb : (0 : ℝ) ≤ 1 - 3 / d := sub_nonneg.2 ((div_le_one (by positivity)).2 hd₀)
    have := strictConcaveOn_sin_Icc.concaveOn.2 hx hy ha hb (by ring)
    simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero, Real.sin_pi_div_three] at this
    rwa [show 3 / (d : ℝ) * (Real.pi / 3) = Real.pi / d by field_simp] at this
  have hs : 0 ≤ s := norm_nonneg _
  have h₁ : 3 / d * (√3 / 2) ≤ s * (Real.pi / (d * m)) := by
    nlinarith [mul_le_mul_of_nonneg_left hsin₁ hs]
  have h₂ : 3 * √3 * m ≤ 2 * Real.pi * s := by
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ 2 * d * m by positivity)
    rwa [show 2 * d * m * (3 / d * (√3 / 2)) = 3 * √3 * (m : ℝ) by field_simp,
      show 2 * d * m * (s * (Real.pi / (d * m))) = 2 * Real.pi * s by field_simp] at h₃
  have h₄ := pow_le_pow_left₀ (by positivity) h₂ 2
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hπ : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  nlinarith [sq_nonneg s, sq_nonneg (m : ℝ)]

/-- For `d = 3` and `m = 2` the rotation sum is `σ = 1 + e(1 / 6)`, with `|σ|² = 3`. -/
private theorem norm_sum_stdAddChar_three_two_sq :
    ‖∑ k : Fin 2, stdAddChar ((k : ℕ) : ZMod (3 * 2))‖ ^ 2 = 3 := by
  have h := norm_sum_stdAddChar_mul_sin (d := 3) (m := 2)
  have h₆ : Real.pi / (((3 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = Real.pi / 6 := by norm_num
  have h₃ : Real.pi / ((3 : ℕ) : ℝ) = Real.pi / 3 := by norm_num
  rw [h₆, h₃, Real.sin_pi_div_six, Real.sin_pi_div_three] at h
  have hσ : ‖∑ k : Fin 2, stdAddChar ((k : ℕ) : ZMod (3 * 2))‖ = √3 := by linarith
  rw [hσ, Real.sq_sqrt (by norm_num)]

end Rotation

section Main

open ZMod

/-- The case `d = 3`, `r ∈ {3, 4}`: rotation by `m = 2`, with `|σ|² = 3 = (3 / 4) m²`. -/
private theorem card_burgessDegenerateTuples_three_le {r : ℕ} (hr₃ : 3 ≤ r) (hr₄ : r ≤ 4) :
    #(burgessDegenerateTuples α r 3) ≤ (2 * r - 1)‼ * Fintype.card α ^ r := by
  have hrot := norm_sum_stdAddChar_pow_mul_card_le α r (d := 3) (m := 2)
  rw [pow_mul, norm_sum_stdAddChar_three_two_sq] at hrot
  have hlt := card_burgessDegenerateTuples_le_of_lt (α := α) (r := r) (d := 3 * 2) (by omega)
  have hnum : 4 ^ r * r ! ≤ 3 ^ r * (2 * r - 1)‼ := by
    interval_cases r <;> norm_num [Nat.factorial, Nat.doubleFactorial]
  have hreal : (3 : ℝ) ^ r * #(burgessDegenerateTuples α r 3) ≤
      4 ^ r * (r ! * Fintype.card α ^ r) := by
    refine hrot.trans ?_
    rw [pow_mul, show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num]
    gcongr
    exact_mod_cast hlt
  refine Nat.le_of_mul_le_mul_left ((by exact_mod_cast hreal :
    3 ^ r * #(burgessDegenerateTuples α r 3) ≤ 4 ^ r * (r ! * Fintype.card α ^ r)).trans ?_)
    (by positivity : 0 < 3 ^ r)
  rw [← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hnum

/-- The case `d ≥ 3`, `r ≥ 5`: rotation by `m = r`, with `|σ|² ≥ (2 / 3) m²`. -/
private theorem card_burgessDegenerateTuples_le_of_three_le_of_five_le {r d : ℕ} (hd : 3 ≤ d)
    (hr : 5 ≤ r) :
    #(burgessDegenerateTuples α r d) ≤ (2 * r - 1)‼ * Fintype.card α ^ r := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero r := ⟨by omega⟩
  set D := #(burgessDegenerateTuples α r d)
  set H := Fintype.card α
  set σ := ∑ k : Fin r, stdAddChar ((k : ℕ) : ZMod (d * r))
  have hrot := norm_sum_stdAddChar_pow_mul_card_le α r (d := d) (m := r)
  have hσ := two_mul_sq_le_three_mul_norm_sum_stdAddChar_sq (d := d) (m := r) hd
  have hlt := card_burgessDegenerateTuples_le_of_lt (α := α) (r := r) (d := d * r) (by nlinarith)
  have hreal : (2 : ℝ) ^ r * D ≤ 3 ^ r * (r ! * H ^ r) := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (r : ℝ) ^ (2 * r) by positivity)
    calc (r : ℝ) ^ (2 * r) * (2 ^ r * D) = (2 * (r : ℝ) ^ 2) ^ r * D := by ring
      _ ≤ (3 * ‖σ‖ ^ 2) ^ r * D :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hσ r) (by positivity)
      _ = 3 ^ r * (‖σ‖ ^ (2 * r) * D) := by ring
      _ ≤ 3 ^ r * ((r : ℝ) ^ (2 * r) * #(burgessDegenerateTuples α r (d * r))) := by gcongr
      _ ≤ 3 ^ r * ((r : ℝ) ^ (2 * r) * (r ! * H ^ r)) := by gcongr; exact_mod_cast hlt
      _ = (r : ℝ) ^ (2 * r) * (3 ^ r * (r ! * H ^ r)) := by ring
  refine Nat.le_of_mul_le_mul_left ((by exact_mod_cast hreal :
    2 ^ r * D ≤ 3 ^ r * (r ! * H ^ r)).trans ?_) (by positivity : 0 < 2 ^ r)
  rw [← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.three_pow_mul_factorial_le_two_pow_mul_doubleFactorial hr)

/-- **The number of degenerate tuples in Burgess's moment bound.** For `d ≠ 1`, there are at
most `(2r - 1)‼ |α|ʳ` pairs `(b, c)` of `r`-tuples with values in `α` such that every value occurs
in `b` as often as in `c`, modulo `d` (for `d = 0`, exactly as often). -/
theorem card_burgessDegenerateTuples_le {r d : ℕ} (hd : d ≠ 1) :
    #(burgessDegenerateTuples α r d) ≤ (2 * r - 1)‼ * Fintype.card α ^ r := by
  rcases Nat.even_or_odd d with hde | hdo
  · exact card_burgessDegenerateTuples_le_of_even hde
  rcases lt_or_ge r d with hrd | hdr
  · exact (card_burgessDegenerateTuples_le_of_lt hrd).trans
      (Nat.mul_le_mul_right _ (Nat.factorial_le_doubleFactorial_two_mul_sub_one r))
  -- `d` is odd with `3 ≤ d ≤ r`
  have hd₃ : 3 ≤ d := by obtain ⟨e, rfl⟩ := hdo; omega
  rcases le_or_gt r 4 with hr₄ | hr₅
  · obtain rfl : d = 3 := by obtain ⟨e, rfl⟩ := hdo; omega
    exact card_burgessDegenerateTuples_three_le hdr hr₄
  · exact card_burgessDegenerateTuples_le_of_three_le_of_five_le hd₃ hr₅

end Main

end TauCeti
