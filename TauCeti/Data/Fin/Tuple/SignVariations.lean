/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import TauCeti.Data.List.SignVariations
import Mathlib.Data.List.OfFn

/-!
# Upper sign variations of a vector

For a vector `x : Fin n → R` over a linearly ordered ring, `S⁻(x)` is the number of sign changes
of its entries once the zero entries are deleted, `(List.ofFn x).signVariations`. The upper count
`S⁺(x) = TauCeti.maxSignVariations x` is the largest `S⁻` of a vector obtained from `x` by
replacing each zero entry by `1` or `-1` (`TauCeti.fillSigns`). So `S⁻(x) ≤ S⁺(x)`, with equality
when `x` has no zero entry, and `S⁺(0) = n` for the zero vector of `Fin (n + 1) → R`.

The two counts are dual under alternating the signs of the entries: for `x : Fin (n + 1) → R`
and `x' i = (-1) ^ i * x i`, `S⁺(x) + S⁻(x') = n`
(`TauCeti.maxSignVariations_add_signVariations_alternate`). For a vector without zero entries
this says that each of the `n` adjacent pairs is a sign change of exactly one of `x` and `x'`
(`TauCeti.signVariations_add_signVariations_alternate_of_ne_zero`). These counts express the
variation-diminishing property of totally positive matrices.

## References

* P. N. Choudhury, *Characterizing total positivity: single vector tests via linear
  complementarity, sign non-reversal, and variation diminution*, Bull. London Math. Soc. 54
  (2022), arXiv:2103.05624, Lemma 5.5 (numbering of arXiv v4; from A. Pinkus, *Totally
  Positive Matrices*), for `x ≠ 0`.
-/

public section

namespace TauCeti

open List

section Zero

variable {R : Type*} [Zero R] [LinearOrder R]

/-- Replacing some entries of a vector by zero does not increase its sign variations. -/
theorem signVariations_ofFn_le_of_forall {n : ℕ} {x y : Fin n → R}
    (h : ∀ i, x i = 0 ∨ x i = y i) :
    (List.ofFn x).signVariations ≤ (List.ofFn y).signVariations :=
  signVariations_le_of_forall₂ <| forall₂_iff_get.2 ⟨by simp, fun i _ _ => by simpa using h _⟩

end Zero

variable {R : Type*} [Ring R] [LinearOrder R]

/-- The vector obtained from `x` by giving each zero entry the value `1` (where `e` is `true`) or
`-1` (where `e` is `false`); the nonzero entries are kept. -/
def fillSigns {n : ℕ} (x : Fin n → R) (e : Fin n → Bool) : Fin n → R :=
  fun i => if x i = 0 then (if e i then 1 else -1) else x i

@[simp]
theorem fillSigns_of_eq_zero {n : ℕ} {x : Fin n → R} (e : Fin n → Bool) {i : Fin n}
    (hi : x i = 0) : fillSigns x e i = if e i then 1 else -1 :=
  ite_eq_left_iff.2 fun h => absurd hi h

@[simp]
theorem fillSigns_of_ne_zero {n : ℕ} {x : Fin n → R} (e : Fin n → Bool) {i : Fin n}
    (hi : x i ≠ 0) : fillSigns x e i = x i :=
  ite_eq_right_iff.2 fun h => absurd h hi

theorem fillSigns_ne_zero [Nontrivial R] {n : ℕ} (x : Fin n → R) (e : Fin n → Bool) (i : Fin n) :
    fillSigns x e i ≠ 0 := by
  by_cases hi : x i = 0 <;> cases h : e i <;> simp [fillSigns, hi, h]

/-- `S⁺(x)`: the largest number of sign changes of a vector obtained from `x` by replacing each
zero entry by `1` or `-1`. -/
def maxSignVariations {n : ℕ} (x : Fin n → R) : ℕ :=
  Finset.univ.sup fun e : Fin n → Bool => (List.ofFn (fillSigns x e)).signVariations

theorem signVariations_ofFn_fillSigns_le_maxSignVariations {n : ℕ} (x : Fin n → R)
    (e : Fin n → Bool) :
    (List.ofFn (fillSigns x e)).signVariations ≤ maxSignVariations x :=
  Finset.le_sup (f := fun e => (List.ofFn (fillSigns x e)).signVariations) (Finset.mem_univ e)

theorem maxSignVariations_le_iff {n : ℕ} {x : Fin n → R} {k : ℕ} :
    maxSignVariations x ≤ k ↔ ∀ e, (List.ofFn (fillSigns x e)).signVariations ≤ k := by
  simp [maxSignVariations]

/-- `S⁺(x)` is attained by some way of filling the zero entries of `x`. -/
theorem exists_signVariations_ofFn_fillSigns_eq_maxSignVariations {n : ℕ} (x : Fin n → R) :
    ∃ e, (List.ofFn (fillSigns x e)).signVariations = maxSignVariations x := by
  obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun e : Fin n → Bool => (List.ofFn (fillSigns x e)).signVariations
  exact ⟨e, he.symm⟩

/-- `S⁻(x) ≤ S⁺(x)`. -/
theorem signVariations_le_maxSignVariations {n : ℕ} (x : Fin n → R) :
    (List.ofFn x).signVariations ≤ maxSignVariations x :=
  (signVariations_ofFn_le_of_forall fun i => by
    by_cases hi : x i = 0 <;> simp [hi]).trans
    (signVariations_ofFn_fillSigns_le_maxSignVariations x fun _ => true)

/-- For a vector without zero entries, `S⁺(x) = S⁻(x)`. -/
theorem maxSignVariations_eq_signVariations {n : ℕ} {x : Fin n → R} (hx : ∀ i, x i ≠ 0) :
    maxSignVariations x = (List.ofFn x).signVariations := by
  refine le_antisymm (maxSignVariations_le_iff.2 fun e => ?_)
    (signVariations_le_maxSignVariations x)
  have : fillSigns x e = x := funext fun i => fillSigns_of_ne_zero e (hx i)
  rw [this]

variable [IsStrictOrderedRing R]

/-- Each of the `n` adjacent pairs of a vector of length `n + 1` without zero entries is a sign
change of exactly one of `x` and its alternation `x' i = (-1) ^ i * x i`, so
`S⁻(x) + S⁻(x') = n`. -/
theorem signVariations_add_signVariations_alternate_of_ne_zero {n : ℕ} {x : Fin (n + 1) → R}
    (hx : ∀ i, x i ≠ 0) :
    (List.ofFn x).signVariations +
      (List.ofFn fun i : Fin (n + 1) => (-1) ^ (i : ℕ) * x i).signVariations = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (x := fun i => x i.succ) fun i => hx _
    obtain ⟨T, hT⟩ : ∃ T, (List.ofFn fun i : Fin (n + 1) => x i.succ) = x 1 :: T :=
      ⟨_, List.ofFn_succ⟩
    obtain ⟨U, hU⟩ : ∃ U,
        (List.ofFn fun i : Fin (n + 1) => (-1) ^ (i : ℕ) * x i.succ) = x 1 :: U :=
      ⟨List.ofFn fun i : Fin n => (-1) ^ ((i : ℕ) + 1) * x i.succ.succ, by simp [List.ofFn_succ]⟩
    have hx' : List.ofFn x = x 0 :: x 1 :: T := by simp [← hT]
    have halt : (List.ofFn fun i : Fin (n + 2) => (-1) ^ (i : ℕ) * x i) =
        x 0 :: -x 1 :: U.map Neg.neg := by
      simpa [List.ofFn_succ (n := n + 1), List.map_ofFn, Function.comp_def, pow_succ] using
        congrArg (x 0 :: ·.map Neg.neg) hU
    have hU' : (-x 1 :: U.map Neg.neg).signVariations = (x 1 :: U).signVariations := by
      simpa using signVariations_map_of_sign_eq_neg Left.sign_neg (x 1 :: U)
    rw [hT, hU] at h
    simp only [hx', halt, hU', signVariations_cons_cons_of_ne_zero _ (hx 0) (hx 1),
      signVariations_cons_cons_of_ne_zero _ (hx 0) (neg_ne_zero.2 (hx 1)), Left.sign_neg]
    have h0 := sign_ne_zero.2 (hx 0)
    have h1 := sign_ne_zero.2 (hx 1)
    generalize SignType.sign (x 0) = s at h0 ⊢
    generalize SignType.sign (x 1) = t at h1 ⊢
    cases s <;> cases t <;> simp_all <;> omega

/-- The zeros of `x` can be filled so that the alternation of the filled vector has no more sign
changes than the alternation of `x`. -/
private theorem exists_signVariations_alternate_fillSigns_le {n : ℕ} (x : Fin n → R) :
    ∃ e, (List.ofFn fun i : Fin n => (-1) ^ (i : ℕ) * fillSigns x e i).signVariations ≤
      (List.ofFn fun i : Fin n => (-1) ^ (i : ℕ) * x i).signVariations := by
  -- fill the zeros of the alternation `x'` of `x` without new sign changes, getting `z`
  obtain ⟨m, hm, hle⟩ :=
    exists_forall₂_signVariations_eq (List.ofFn fun i : Fin n => (-1) ^ (i : ℕ) * x i)
  obtain ⟨hlen, hget⟩ := forall₂_iff_get.1 hm
  have hlen' : m.length = n := by simpa using hlen.symm
  set z : Fin n → R := fun i => m.get (i.cast hlen'.symm) with hz
  have hzm : List.ofFn z = m :=
    List.ext_get (by simpa using hlen'.symm) fun k h₁ h₂ => by simp [hz]
  have hzi : ∀ i, z i ≠ 0 ∧ ((-1) ^ (i : ℕ) * x i ≠ 0 → z i = (-1) ^ (i : ℕ) * x i) :=
    fun i => by simpa [hz] using hget i (by simp) (by simp [hlen'])
  -- the filling of `x` whose alternation has the signs of `z`
  refine ⟨fun i => decide (0 < (-1) ^ (i : ℕ) * z i), le_of_eq ?_⟩
  rw [← hle, ← hzm]
  refine signVariations_congr ?_
  simp only [List.map_ofFn]
  congr 1
  funext i
  have hpow : ((-1 : R) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  have hpow0 : ((-1 : R) ^ (i : ℕ)) ≠ 0 := pow_ne_zero _ (by simp)
  simp only [Function.comp_apply]
  by_cases hi : x i = 0
  · have hw : (-1) ^ (i : ℕ) * z i ≠ 0 := mul_ne_zero hpow0 (hzi i).1
    have hz' : z i = (-1) ^ (i : ℕ) * ((-1) ^ (i : ℕ) * z i) := by
      rw [← mul_assoc, hpow, one_mul]
    rw [fillSigns_of_eq_zero _ hi]
    conv_rhs => rw [hz']
    rw [sign_mul, sign_mul (_ ^ _)]
    generalize (-1) ^ (i : ℕ) * z i = w at hw ⊢
    rcases hw.lt_or_gt with h | h
    · simp [h.not_gt, sign_neg h]
    · simp [h, sign_pos h]
  · rw [fillSigns_of_ne_zero _ hi, (hzi i).2 (mul_ne_zero hpow0 hi)]

/-- The duality of the sign-change counts `S⁺` and `S⁻`: for `x : Fin (n + 1) → R` and its
alternation `x' i = (-1) ^ i * x i`, `S⁺(x) + S⁻(x') = n`. -/
theorem maxSignVariations_add_signVariations_alternate {n : ℕ} (x : Fin (n + 1) → R) :
    maxSignVariations x +
      (List.ofFn fun i : Fin (n + 1) => (-1) ^ (i : ℕ) * x i).signVariations = n := by
  apply le_antisymm
  · -- every filling `y` of `x` has `S⁻(y) = n - S⁻(y') ≤ n - S⁻(x')`
    obtain ⟨e, he⟩ := exists_signVariations_ofFn_fillSigns_eq_maxSignVariations x
    have hy := signVariations_add_signVariations_alternate_of_ne_zero (fillSigns_ne_zero x e)
    have hle : (List.ofFn fun i : Fin (n + 1) => (-1) ^ (i : ℕ) * x i).signVariations ≤
        (List.ofFn fun i : Fin (n + 1) => (-1) ^ (i : ℕ) * fillSigns x e i).signVariations :=
      signVariations_ofFn_le_of_forall fun i => by
        by_cases hi : x i = 0 <;> simp [hi]
    omega
  · -- some filling `y` of `x` has `S⁻(y') ≤ S⁻(x')`
    obtain ⟨e, he⟩ := exists_signVariations_alternate_fillSigns_le x
    have hy := signVariations_add_signVariations_alternate_of_ne_zero (fillSigns_ne_zero x e)
    have hmax := signVariations_ofFn_fillSigns_le_maxSignVariations x e
    omega

/-- `S⁺(0) = n` for the zero vector of length `n + 1`. -/
@[simp]
theorem maxSignVariations_zero {n : ℕ} : maxSignVariations (0 : Fin (n + 1) → R) = n := by
  simpa using maxSignVariations_add_signVariations_alternate (0 : Fin (n + 1) → R)

/-- `S⁺(x) ≤ n` for a vector of length `n + 1`. -/
theorem maxSignVariations_le {n : ℕ} (x : Fin (n + 1) → R) : maxSignVariations x ≤ n := by
  have := maxSignVariations_add_signVariations_alternate x
  omega

end TauCeti
