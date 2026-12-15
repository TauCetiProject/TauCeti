/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.Forall2
public import TauCeti.Data.List.SignVariations.Filling

/-!
# Maximal sign variations of a vector

For a vector `x : Fin n → R` over an ordered ring, `S⁻(x)` is the number of sign changes of `x`
after its zero entries are deleted (`List.signVariations (List.ofFn x)`), and `S⁺(x)` is the
largest number of sign changes of a vector obtained from `x` by replacing every zero entry by `1`
or `-1`. These are the two sign-change counts of the variation diminishing property of totally
positive and totally nonnegative matrices.

## Main definitions

* `fillSigns x e`: the vector obtained from `x` by replacing each zero entry `x i` by `1` if
  `e i` holds and by `-1` otherwise.
* `maxSignVariations x`: `S⁺(x)`, the maximum of the sign variations of `fillSigns x e` over all
  `e : Fin n → Bool`. With this definition `S⁺(0) = n - 1` for the zero vector of length `n ≥ 1`.

## Main results

* `signVariations_le_maxSignVariations`: `S⁻(x) ≤ S⁺(x)`, with equality for vectors without zero
  entries (`maxSignVariations_eq_signVariations`).
* `maxSignVariations_add_signVariations_alternate`: for every `x : Fin (n + 1) → R` and its
  alternation `x'ᵢ = (-1)ⁱ xᵢ`, `S⁺(x) + S⁻(x') = n`. This includes `x = 0`, so
  `S⁺(0) = n` (`maxSignVariations_zero`), the largest value, since `S⁺(x) ≤ n` always
  (`maxSignVariations_le`).

## References

* P. N. Choudhury, *Characterizing total positivity: single vector tests via linear
  complementarity, sign non-reversal, and variation diminution*, Bull. London Math. Soc. 54
  (2022), Lemma 5.5 (stated there for `x ≠ 0`, with the convention `S⁺(0) = n + 1`).
* A. Pinkus, *Totally Positive Matrices*, Cambridge Tracts in Mathematics 181, Cambridge
  University Press, 2010.
-/

public section

namespace TauCeti

variable {R : Type*}

section Definitions

variable [Zero R] [One R] [Neg R] [LinearOrder R]

/-- The vector obtained from `x` by giving each zero entry the value `1` (where `e` is `true`) or
`-1` (where `e` is `false`); the nonzero entries are kept. -/
def fillSigns {n : ℕ} (x : Fin n → R) (e : Fin n → Bool) : Fin n → R :=
  fun i ↦ if x i = 0 then (if e i then 1 else -1) else x i

/-- `S⁺(x)`: the largest number of sign variations of a vector obtained from `x` by giving each
zero entry the value `1` or `-1`. -/
def maxSignVariations {n : ℕ} (x : Fin n → R) : ℕ :=
  Finset.univ.sup fun e : Fin n → Bool ↦ (List.ofFn (fillSigns x e)).signVariations

section FillSigns

variable {n : ℕ} {x : Fin n → R} {e : Fin n → Bool} {i : Fin n}

/-- The entries of `fillSigns x e`. -/
theorem fillSigns_apply : fillSigns x e i = if x i = 0 then (if e i then 1 else -1) else x i :=
  (rfl)

/-- `fillSigns x e` keeps the nonzero entries of `x`. -/
@[simp]
theorem fillSigns_of_ne_zero (h : x i ≠ 0) : fillSigns x e i = x i := by
  simp [fillSigns_apply, h]

/-- `fillSigns x e` gives a zero entry of `x` the value `1` or `-1` according to `e`. -/
@[simp]
theorem fillSigns_of_eq_zero (h : x i = 0) : fillSigns x e i = if e i then 1 else -1 := by
  simp [fillSigns_apply, h]

/-- `fillSigns x e = x` when `x` has no zero entries. -/
theorem fillSigns_eq_self (h : ∀ i, x i ≠ 0) : fillSigns x e = x :=
  funext fun i ↦ fillSigns_of_ne_zero (h i)

end FillSigns

section MaxSignVariations

variable {n : ℕ} {x : Fin n → R}

/-- `S⁺(x)` is the supremum of the sign variations of the fillings of `x`. -/
theorem maxSignVariations_def :
    maxSignVariations x =
      Finset.univ.sup fun e : Fin n → Bool ↦ (List.ofFn (fillSigns x e)).signVariations :=
  (rfl)

/-- Every filling of the zero entries of `x` has at most `S⁺(x)` sign variations. -/
theorem signVariations_fillSigns_le_maxSignVariations (e : Fin n → Bool) :
    (List.ofFn (fillSigns x e)).signVariations ≤ maxSignVariations x :=
  Finset.le_sup (f := fun e : Fin n → Bool ↦ (List.ofFn (fillSigns x e)).signVariations)
    (Finset.mem_univ e)

/-- `S⁺(x) ≤ m` exactly when every filling of the zero entries of `x` has at most `m` sign
variations. -/
theorem maxSignVariations_le_iff {m : ℕ} :
    maxSignVariations x ≤ m ↔
      ∀ e : Fin n → Bool, (List.ofFn (fillSigns x e)).signVariations ≤ m := by
  simp [maxSignVariations_def]

/-- `S⁺(x)` is attained by some choice of signs for the zero entries. -/
theorem exists_signVariations_fillSigns_eq_maxSignVariations (x : Fin n → R) :
    ∃ e : Fin n → Bool, (List.ofFn (fillSigns x e)).signVariations = maxSignVariations x := by
  obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n → Bool))
    Finset.univ_nonempty fun e ↦ (List.ofFn (fillSigns x e)).signVariations
  exact ⟨e, he.symm⟩

/-- Giving the zero entries of `x` the values `±1` never decreases its number of sign changes:
`S⁻(x) ≤ S⁺(x)`. -/
theorem signVariations_le_maxSignVariations (x : Fin n → R) :
    (List.ofFn x).signVariations ≤ maxSignVariations x :=
  (List.signVariations_le_of_forall₂ (List.forall₂_ofFn_left_iff.2
    ⟨fillSigns x fun _ ↦ true, fun _ h ↦ fillSigns_of_ne_zero h, rfl⟩)).trans
    (signVariations_fillSigns_le_maxSignVariations _)

/-- For a vector without zero entries, `S⁺(x) = S⁻(x)`. -/
theorem maxSignVariations_eq_signVariations (h : ∀ i, x i ≠ 0) :
    maxSignVariations x = (List.ofFn x).signVariations :=
  le_antisymm (maxSignVariations_le_iff.2 fun e ↦ by rw [fillSigns_eq_self h])
    (signVariations_le_maxSignVariations x)

end MaxSignVariations

/-- `S⁺(x) ≤ n` for a vector of length `n + 1`. -/
theorem maxSignVariations_le {n : ℕ} (x : Fin (n + 1) → R) : maxSignVariations x ≤ n :=
  maxSignVariations_le_iff.2 fun e ↦ by
    have h := ((List.destutter_sublist (· ≠ ·) _).trans (List.filter_sublist (p := (· ≠ 0))
      (l := (List.ofFn (fillSigns x e)).map SignType.sign))).length_le
    simp only [List.length_map, List.length_ofFn] at h
    unfold List.signVariations
    omega

end Definitions

/-- Every entry of `fillSigns x e` is nonzero. -/
theorem fillSigns_ne_zero [AddGroup R] [One R] [NeZero (1 : R)] [LinearOrder R] {n : ℕ}
    {x : Fin n → R} {e : Fin n → Bool} {i : Fin n} : fillSigns x e i ≠ 0 := by
  rcases eq_or_ne (x i) 0 with h | h
  · rw [fillSigns_of_eq_zero h]
    split_ifs <;> simp
  · rwa [fillSigns_of_ne_zero h]

section Duality

variable [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Every filling `y` of the zero entries of `x` satisfies `S⁻(y) + S⁻(x') ≤ n`: the alternation
`y'` fills the zero entries of `x'`, and `S⁻(y) + S⁻(y') = n`. -/
private theorem signVariations_fillSigns_add_signVariations_alternate_le {n : ℕ}
    (x : Fin (n + 1) → R) (e : Fin (n + 1) → Bool) :
    (List.ofFn (fillSigns x e)).signVariations +
      (List.ofFn fun i : Fin (n + 1) ↦ (-1) ^ (i : ℕ) * x i).signVariations ≤ n := by
  have hy := List.signVariations_ofFn_add_signVariations_ofFn_alternate (fillSigns x e)
    fun _ ↦ fillSigns_ne_zero
  have hle := List.signVariations_le_of_forall₂
    ((List.forall₂_ofFn_left_iff (f := fun i : Fin (n + 1) ↦ (-1) ^ (i : ℕ) * x i)).2
    ⟨fun i : Fin (n + 1) ↦ (-1) ^ (i : ℕ) * fillSigns x e i,
      fun i h ↦ congrArg ((-1) ^ (i : ℕ) * ·) (fillSigns_of_ne_zero (right_ne_zero_of_mul h)),
      rfl⟩)
  omega

/-- Some filling `y` of the zero entries of `x` satisfies `S⁻(y) + S⁻(x') = n`: fill the zero
entries of `x'` by `±1` without changing `S⁻(x')`, and take for `y` the alternation of the
result. -/
private theorem exists_signVariations_fillSigns_add_signVariations_alternate_eq {n : ℕ}
    (x : Fin (n + 1) → R) : ∃ e : Fin (n + 1) → Bool,
      (List.ofFn (fillSigns x e)).signVariations +
        (List.ofFn fun i : Fin (n + 1) ↦ (-1) ^ (i : ℕ) * x i).signVariations = n := by
  obtain ⟨l, hl, hS⟩ :=
    List.exists_forall₂_signVariations_eq (List.ofFn fun i : Fin (n + 1) ↦ (-1) ^ (i : ℕ) * x i)
  obtain ⟨z, hz, rfl⟩ := List.forall₂_ofFn_left_iff.1 hl
  -- Multiplying twice by `(-1) ^ k` is the identity.
  have hinv (k : ℕ) (a : R) : (-1) ^ k * ((-1) ^ k * a) = a := by
    rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨k, rfl⟩, one_mul]
  refine ⟨fun i ↦ decide (0 < (-1) ^ (i : ℕ) * z i), ?_⟩
  -- The alternation of `z` is the filling of `x` by these signs.
  have hfill (i : Fin (n + 1)) :
      fillSigns x (fun i ↦ decide (0 < (-1) ^ (i : ℕ) * z i)) i = (-1) ^ (i : ℕ) * z i := by
    rcases eq_or_ne (x i) 0 with h | h
    · rw [fillSigns_of_eq_zero h]
      rcases (hz i).2 (by simp [h]) with hzi | hzi <;>
        rcases neg_one_pow_eq_or R (i : ℕ) with hp | hp <;> simp [hzi, hp]
    · rw [fillSigns_of_ne_zero h, (hz i).1 (by simp [h]), hinv]
  have hy := List.signVariations_ofFn_add_signVariations_ofFn_alternate
    (fun i : Fin (n + 1) ↦ (-1) ^ (i : ℕ) * z i) fun i ↦ hfill i ▸ fillSigns_ne_zero
  simp only [hinv] at hy
  rw [funext hfill, ← hS, hy]

/-- For `x : Fin (n + 1) → R` and its alternation `x'ᵢ = (-1)ⁱ xᵢ`, `S⁺(x) + S⁻(x') = n`. The zero
vector is included: `S⁺(0) = n` and `S⁻(0) = 0`. -/
theorem maxSignVariations_add_signVariations_alternate {n : ℕ} (x : Fin (n + 1) → R) :
    maxSignVariations x + (List.ofFn fun i : Fin (n + 1) ↦ (-1) ^ (i : ℕ) * x i).signVariations
      = n := by
  obtain ⟨e, he⟩ := exists_signVariations_fillSigns_eq_maxSignVariations x
  obtain ⟨e', he'⟩ := exists_signVariations_fillSigns_add_signVariations_alternate_eq x
  have h₁ := signVariations_fillSigns_add_signVariations_alternate_le x e
  have h₂ := signVariations_fillSigns_le_maxSignVariations (x := x) e'
  omega

/-- `S⁺(0) = n` for the zero vector of length `n + 1`. -/
@[simp]
theorem maxSignVariations_zero {n : ℕ} : maxSignVariations (0 : Fin (n + 1) → R) = n := by
  simpa using maxSignVariations_add_signVariations_alternate (0 : Fin (n + 1) → R)

end Duality

end TauCeti
