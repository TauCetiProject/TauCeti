/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Fin.Tuple.Basic
public import TauCeti.Data.SignType.Specializes
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Int
import TauCeti.Data.SignType.Basic

/-!
# The label bounds in Tucker's lemma are optimal

The octahedral Tucker lemma `TauCeti.octahedral_tucker` labels the nonzero sign vectors of length
`n` by integers of absolute value below `n`, and Tucker's lemma on the lattice cross-polytope
`TauCeti.lattice_tucker` labels the integer points of an `ℓ¹`-ball in `ℤⁿ` by integers of absolute
value at most `n`. This file shows that neither bound can be raised by one, in any dimension.

Both counterexamples use one labelling, `TauCeti.signedLeastNonzeroLabel`: a nonzero vector
`x : Fin n → ℤ` whose first nonzero coordinate is `x i` gets the label `±(i + 1)`, with the sign of
`x i`, and the zero vector gets `n + 1`. It is antipodal away from `0`, and two vectors with
opposite labels have a common coordinate where they are nonzero of opposite signs
(`TauCeti.exists_sign_eq_neg_of_signedLeastNonzeroLabel_eq_neg`). Such a coordinate is preserved
when a sign vector is enlarged for specialization, and it puts two integer vectors at distance at
least `2` in that coordinate. Hence:

* sign vectors, labelled by `±1, …, ±n`, never carry opposite labels on a comparable pair
  (`TauCeti.exists_antipodal_label_forall_signSpecializes_ne_neg`);
* integer vectors, labelled by `±1, …, ±(n + 1)`, never carry opposite labels on a pair that
  differs by at most one in every coordinate
  (`TauCeti.exists_antipodal_label_forall_abs_sub_le_one_ne_neg`).
  The labelling is antipodal at every nonzero point, so on the boundary sphere of every `ℓ¹`-ball
  of positive radius.

## Main results

* `TauCeti.exists_antipodal_label_forall_signSpecializes_ne_neg`: the bound `|lab X| < n` of the
  octahedral Tucker lemma cannot be weakened to `|lab X| ≤ n`.
* `TauCeti.exists_antipodal_label_forall_abs_sub_le_one_ne_neg`: the bound `|lab x| ≤ n` of Tucker's
  lemma on the lattice cross-polytope cannot be weakened to `|lab x| ≤ n + 1`.

## References

The lemmas whose bounds are shown optimal here are stated in

* G. M. Ziegler, *Generalized Kneser coloring theorems with combinatorial proofs*, Invent. Math.
  147 (2002), 671–691, arXiv:math/0103146: Lemma 4.1 (p. 5).
* J. Matoušek, *A combinatorial proof of Kneser's conjecture*, Combinatorica 24 (2004),
  163–170: Lemma 2.1.
-/

public section

namespace TauCeti

variable {n : ℕ}

/-- The signed position of the first nonzero coordinate. If `x i` is the first nonzero coordinate
of `x`, the label is `i + 1` with the sign of `x i`; the zero vector gets the label `n + 1`. -/
def signedLeastNonzeroLabel (x : Fin n → ℤ) : ℤ :=
  if h : ∃ i, x i ≠ 0 then (x (Fin.find _ h)).sign * ((Fin.find _ h : ℕ) + 1) else n + 1

/-- The defining equation of `TauCeti.signedLeastNonzeroLabel`. -/
theorem signedLeastNonzeroLabel_def (x : Fin n → ℤ) :
    signedLeastNonzeroLabel x =
      if h : ∃ i, x i ≠ 0 then (x (Fin.find _ h)).sign * ((Fin.find _ h : ℕ) + 1) else n + 1 :=
  (rfl)

/-- The zero vector has the label `n + 1`. -/
@[simp] theorem signedLeastNonzeroLabel_zero : signedLeastNonzeroLabel (0 : Fin n → ℤ) = n + 1 := by
  simp [signedLeastNonzeroLabel]

/-- If the coordinates of `x` before `i` vanish and `x i` does not, the label of `x` is `i + 1`
with the sign of `x i`. -/
theorem signedLeastNonzeroLabel_eq_of_forall_lt {x : Fin n → ℤ} {i : Fin n}
    (hlt : ∀ j < i, x j = 0) (hi : x i ≠ 0) :
    signedLeastNonzeroLabel x = (x i).sign * ((i : ℕ) + 1) := by
  have h : ∃ j, x j ≠ 0 := ⟨i, hi⟩
  simp only [signedLeastNonzeroLabel, h, ↓reduceDIte,
    (Fin.find_eq_iff h).2 ⟨hi, fun j hj => not_not.2 (hlt j hj)⟩]

/-- A nonzero vector has a first nonzero coordinate, which gives its label. -/
theorem exists_signedLeastNonzeroLabel_eq {x : Fin n → ℤ} (hx : x ≠ 0) :
    ∃ i, x i ≠ 0 ∧ (∀ j < i, x j = 0) ∧
      signedLeastNonzeroLabel x = (x i).sign * ((i : ℕ) + 1) := by
  have h : ∃ j, x j ≠ 0 := Function.ne_iff.1 hx
  have hlt : ∀ j < Fin.find _ h, x j = 0 := fun j hj => not_not.1 (Fin.find_min h hj)
  exact ⟨_, Fin.find_spec h, hlt, signedLeastNonzeroLabel_eq_of_forall_lt hlt (Fin.find_spec h)⟩

/-- A nonzero vector has a label of absolute value at most `n`. -/
theorem abs_signedLeastNonzeroLabel_le_of_ne_zero {x : Fin n → ℤ} (hx : x ≠ 0) :
    |signedLeastNonzeroLabel x| ≤ n := by
  obtain ⟨i, hi, -, h⟩ := exists_signedLeastNonzeroLabel_eq hx
  have := i.isLt
  rw [h, abs_mul, Int.abs_sign_of_ne_zero hi, one_mul, abs_le]
  omega

/-- Every label has absolute value at most `n + 1`. -/
theorem abs_signedLeastNonzeroLabel_le (x : Fin n → ℤ) : |signedLeastNonzeroLabel x| ≤ n + 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [signedLeastNonzeroLabel_zero, abs_le]
    omega
  · have := abs_signedLeastNonzeroLabel_le_of_ne_zero hx
    omega

/-- No label is zero. -/
@[simp]
theorem signedLeastNonzeroLabel_ne_zero (x : Fin n → ℤ) : signedLeastNonzeroLabel x ≠ 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [signedLeastNonzeroLabel_zero]
    omega
  · obtain ⟨i, hi, -, h⟩ := exists_signedLeastNonzeroLabel_eq hx
    rw [h]
    exact mul_ne_zero (Int.sign_eq_zero_iff_zero.not.2 hi) (by omega)

/-- The labelling is antipodal away from the zero vector. -/
@[simp] theorem signedLeastNonzeroLabel_neg {x : Fin n → ℤ} (hx : x ≠ 0) :
    signedLeastNonzeroLabel (-x) = -signedLeastNonzeroLabel x := by
  obtain ⟨i, hi, hlt, h⟩ := exists_signedLeastNonzeroLabel_eq hx
  rw [h, signedLeastNonzeroLabel_eq_of_forall_lt (i := i) (fun j hj => by simp [hlt j hj])
    (by simpa using hi), Pi.neg_apply, Int.sign_neg, Int.neg_mul]

/-- Two vectors with opposite labels have a common coordinate where both are nonzero, with
opposite signs. -/
theorem exists_sign_eq_neg_of_signedLeastNonzeroLabel_eq_neg {x y : Fin n → ℤ}
    (h : signedLeastNonzeroLabel x = -signedLeastNonzeroLabel y) :
    ∃ i, x i ≠ 0 ∧ (y i).sign = -(x i).sign := by
  -- the label of `0` is `n + 1`, and no label is `-(n + 1)`
  have hne (z : Fin n → ℤ) : signedLeastNonzeroLabel z ≠ -(n + 1) := by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [signedLeastNonzeroLabel_zero]
      omega
    · have := abs_le.1 (abs_signedLeastNonzeroLabel_le_of_ne_zero hz)
      omega
  rcases eq_or_ne x 0 with rfl | hx
  · rw [signedLeastNonzeroLabel_zero] at h
    exact absurd (by omega) (hne y)
  rcases eq_or_ne y 0 with rfl | hy
  · rw [signedLeastNonzeroLabel_zero] at h
    exact absurd h (hne x)
  obtain ⟨i, hi, -, hxi⟩ := exists_signedLeastNonzeroLabel_eq hx
  obtain ⟨j, hj, -, hyj⟩ := exists_signedLeastNonzeroLabel_eq hy
  -- the labels `±(i + 1)` and `±(j + 1)` are opposite only for `i = j` and opposite signs
  rw [hxi, hyj, Int.sign_eq_sign, Int.sign_eq_sign] at h
  obtain ⟨hs, hij⟩ := sign_eq_and_eq_of_sign_mul_eq (a := -x i) (a' := y j)
    (d := -((i : ℕ) + 1)) (d' := -((j : ℕ) + 1)) (neg_ne_zero.2 hi) (by omega) (by omega)
    (by rw [Left.sign_neg, SignType.coe_neg, neg_mul_neg, h, mul_neg])
  obtain rfl : i = j := Fin.ext (by omega)
  refine ⟨i, hi, ?_⟩
  rw [Int.sign_eq_sign, ← hs, Left.sign_neg, SignType.coe_neg, Int.sign_eq_sign]

/-- Two integer vectors which differ by at most one in every coordinate never carry opposite
labels. -/
theorem signedLeastNonzeroLabel_ne_neg_of_abs_sub_le_one {x y : Fin n → ℤ}
    (hxy : ∀ i, |x i - y i| ≤ 1) : signedLeastNonzeroLabel x ≠ -signedLeastNonzeroLabel y := by
  intro h
  obtain ⟨i, hi, hs⟩ := exists_sign_eq_neg_of_signedLeastNonzeroLabel_eq_neg h
  have := abs_le.1 (hxy i)
  rcases hi.lt_or_gt with hx | hx
  · rw [Int.sign_eq_neg_one_of_neg hx, neg_neg, Int.sign_eq_one_iff_pos] at hs
    omega
  · rw [Int.sign_eq_one_of_pos hx, Int.sign_eq_neg_one_iff_neg] at hs
    omega

/-- Two comparable sign vectors, read as integer vectors, never carry opposite labels. -/
theorem signedLeastNonzeroLabel_ne_neg_of_signSpecializes {A B : Fin n → SignType}
    (hAB : SignSpecializes A B) :
    signedLeastNonzeroLabel (fun i => (A i : ℤ)) ≠ -signedLeastNonzeroLabel fun i => (B i : ℤ) := by
  intro h
  obtain ⟨i, hi, hs⟩ := exists_sign_eq_neg_of_signedLeastNonzeroLabel_eq_neg h
  have hA : A i ≠ 0 := fun h0 => hi (by simp [h0])
  rw [hAB.apply_eq hA] at hs
  rcases hA' : A i <;> simp [hA'] at hA hs

/-- **The bound in the octahedral Tucker lemma is optimal.** For every `n` there is a labelling of
the nonzero sign vectors of length `n` by nonzero integers of absolute value at most `n`,
antipodal (`lab (-X) = -lab X`), such that no two sign vectors `A` and `B` with `A` a
specialization of `B` carry opposite labels. So the bound `|lab X| < n` of
`TauCeti.octahedral_tucker` cannot be weakened to `|lab X| ≤ n`. -/
theorem exists_antipodal_label_forall_signSpecializes_ne_neg (n : ℕ) :
    ∃ lab : (Fin n → SignType) → ℤ, (∀ X, X ≠ 0 → lab X ≠ 0 ∧ |lab X| ≤ n) ∧
      (∀ X, X ≠ 0 → lab (-X) = -lab X) ∧ ∀ A B, SignSpecializes A B → lab A ≠ -lab B := by
  have hcast {X : Fin n → SignType} (hX : X ≠ 0) : (fun i => (X i : ℤ)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hX
    refine Function.ne_iff.2 ⟨i, ?_⟩
    rcases hX' : X i <;> simp_all
  refine ⟨fun X => signedLeastNonzeroLabel fun i => (X i : ℤ), fun X hX =>
    ⟨signedLeastNonzeroLabel_ne_zero _, abs_signedLeastNonzeroLabel_le_of_ne_zero (hcast hX)⟩,
    fun X hX => ?_, fun A B => signedLeastNonzeroLabel_ne_neg_of_signSpecializes⟩
  simpa [Pi.neg_def] using signedLeastNonzeroLabel_neg (hcast hX)

/-- **The bound in Tucker's lemma on the lattice cross-polytope is optimal.** For every `n` there
is a labelling of `ℤⁿ` by nonzero integers of absolute value at most `n + 1`, antipodal at every
nonzero point, such that no two points which differ by at most one in every coordinate carry
opposite labels. For `m ≥ 1` the points `x` with `∑ i, |x i| = m` are nonzero, so the bound
`|lab x| ≤ n` of `TauCeti.lattice_tucker` cannot be weakened to `|lab x| ≤ n + 1`. -/
theorem exists_antipodal_label_forall_abs_sub_le_one_ne_neg (n : ℕ) :
    ∃ lab : (Fin n → ℤ) → ℤ, (∀ x, lab x ≠ 0 ∧ |lab x| ≤ n + 1) ∧
      (∀ x, x ≠ 0 → lab (-x) = -lab x) ∧
      ∀ x y, (∀ i, |x i - y i| ≤ 1) → lab x ≠ -lab y :=
  ⟨signedLeastNonzeroLabel, fun x =>
    ⟨signedLeastNonzeroLabel_ne_zero x, abs_signedLeastNonzeroLabel_le x⟩,
    fun _ => signedLeastNonzeroLabel_neg,
    fun _ _ => signedLeastNonzeroLabel_ne_neg_of_abs_sub_le_one⟩

end TauCeti
