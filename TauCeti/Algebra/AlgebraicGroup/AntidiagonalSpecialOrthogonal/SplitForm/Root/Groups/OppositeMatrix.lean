/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.Root.Groups.Index

/-!
# The relation between opposite root matrices of the split quadratic form

Let `x_α(a)` be the root matrices of `ker(det) ⊆ O(q_l)`
(`TauCeti.AntidiagonalSpecialOrthogonal.splitFormRootMatrix`), over any commutative ring. If
`c = 1 + ab` is a unit, then

* for a long root index `(i, j)`, `x_ij(a) x_ji(b) = x_ji(b / c) h x_ij(a / c)`, with `h` diagonal,
  equal to `c` at `i` and `j'`, to `c⁻¹` at `j` and `i'`, and to `1` elsewhere;
* for a short root index `(i, m)`, `x_i(a) x_{i'}(-b) = x_{i'}(-b / c) h x_i(a / c)`, with `h`
  diagonal, equal to `c²` at `i`, to `c⁻²` at `i'`, and to `1` elsewhere.

These are `rootMatrix_mul_rootMatrix_opposite` and
`splitFormShortRootMatrix_mul_splitFormShortRootMatrix_opposite`, in the namespace
`TauCeti.AntidiagonalSpecialOrthogonal`; this file states them uniformly for all roots. In both
cases `h` is the value at `c` of the coroot. The sign in the second relation is absorbed by
`TauCeti.AntidiagonalSpecialOrthogonal.SplitFormRootIndex.sign`, which is `-1` for the short roots
`(i, m)` with `m ≤ i`: with `y_α(a) = x_α(sign α · a)`, the relation is
`y_α(a) y_{-α}(b) = y_{-α}(b / c) α^∨(c) y_α(a / c)` for every root `α`.

## Main declarations

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal`:

* `SplitFormRootIndex.sign`: the sign of a root index.
* `splitFormRootMatrix_mul_splitFormRootMatrix_opposite`: the relation for all roots.

## References

* B. Conrad, *Reductive group schemes*, Theorem 4.2.6 (the relation between opposite root groups).
-/

public section

open Matrix

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u w

variable {l : ℕ}

variable {A : Type w} [CommRing A]

/-- The sign of a root index: `-1` for the short roots `(i, m)` with `m ≤ i`, and `1` otherwise. -/
def SplitFormRootIndex.sign : SplitFormRootIndex l → ℤˣ
  | .long _ => 1
  | .short s => if s.i < s.m then 1 else -1

@[simp]
theorem SplitFormRootIndex.sign_long (r : RootSubgroupIndex l) :
    (SplitFormRootIndex.long r).sign = 1 :=
  (rfl)

/-- The sign of the short root index `(i, m)` is `1` if `i < m` and `-1` otherwise. -/
@[simp]
theorem SplitFormRootIndex.sign_short (s : ShortRootIndex l) :
    (SplitFormRootIndex.short s).sign = if s.i < s.m then 1 else -1 :=
  (rfl)

/-- Opposite short roots have opposite signs. -/
theorem SplitFormRootIndex.sign_opposite_short (s : ShortRootIndex l) :
    (SplitFormRootIndex.short s).opposite.sign = -(SplitFormRootIndex.short s).sign := by
  have h : s.i.rev < s.m ↔ ¬ s.i < s.m := by
    have h1 := congrArg Fin.val s.rev_m
    have h2 : (s.i : ℕ) ≠ s.m := Fin.val_ne_of_ne s.ne
    simp only [Fin.lt_def, Fin.val_rev] at h1 ⊢
    omega
  rw [opposite_short, sign_short, sign_short, ShortRootIndex.i_opposite, ShortRootIndex.m_opposite]
  by_cases hs : s.i < s.m <;> simp [h, hs]

/-- The pairing of a weight `w_k` with the coroot of a long root `α` is `w_k · α`. -/
private theorem eq_dotProduct_root_long {r : RootSubgroupIndex l} {e : Fin l → ℤ}
    (he : ∀ k, ((SplitFormRootIndex.long r).root.{u} ⬝ᵥ (SplitFormRootIndex.long r).root.{u}) *
      e k = 2 * (diagonalTorusWeight.{u} l k ⬝ᵥ (SplitFormRootIndex.long r).root.{u}))
    (k : Fin l) :
    e k = ((if k = r.i then 1 else 0) - (if k = r.i.rev then 1 else 0)) -
      ((if k = r.j then 1 else 0) - (if k = r.j.rev then 1 else 0)) := by
  have h := he k
  rw [SplitFormRootIndex.root_long_dotProduct_self,
    SplitFormRootIndex.diagonalTorusWeight_dotProduct_root, SplitFormRootIndex.i_long,
    SplitFormRootIndex.j_long] at h
  exact mul_left_cancel₀ two_ne_zero h

/-- The pairing of a weight `w_k` with the coroot of a short root `α` is `2 (w_k · α)`. -/
private theorem eq_two_mul_dotProduct_root_short {s : ShortRootIndex l} {e : Fin l → ℤ}
    (he : ∀ k, ((SplitFormRootIndex.short s).root.{u} ⬝ᵥ (SplitFormRootIndex.short s).root.{u}) *
      e k = 2 * (diagonalTorusWeight.{u} l k ⬝ᵥ (SplitFormRootIndex.short s).root.{u}))
    (k : Fin l) :
    e k = 2 * ((if k = s.i then 1 else 0) - (if k = s.i.rev then 1 else 0)) := by
  have h := he k
  rwa [SplitFormRootIndex.root_short_dotProduct_self, one_mul, SplitFormRootIndex.root_short,
    diagonalTorusWeight_dotProduct] at h

/-- `splitFormRootMatrix_mul_splitFormRootMatrix_opposite` for the short roots. -/
private theorem splitFormRootMatrix_short_mul_opposite (s : ShortRootIndex l) {a b : A}
    {c : Aˣ} (hc : (c : A) = 1 + a * b) {e : Fin l → ℤ}
    (he : ∀ k, ((SplitFormRootIndex.short s).root.{u} ⬝ᵥ (SplitFormRootIndex.short s).root.{u}) *
      e k = 2 * (diagonalTorusWeight.{u} l k ⬝ᵥ (SplitFormRootIndex.short s).root.{u})) :
    splitFormRootMatrix (.short s) (((SplitFormRootIndex.short s).sign : ℤ) * a) *
        splitFormRootMatrix (SplitFormRootIndex.short s).opposite
          (((SplitFormRootIndex.short s).opposite.sign : ℤ) * b) =
      splitFormRootMatrix (SplitFormRootIndex.short s).opposite
          (((SplitFormRootIndex.short s).opposite.sign : ℤ) * (((c⁻¹ : Aˣ) : A) * b)) *
          diagonal (fun k ↦ ((c ^ e k : Aˣ) : A)) *
        splitFormRootMatrix (.short s)
          (((SplitFormRootIndex.short s).sign : ℤ) * (((c⁻¹ : Aˣ) : A) * a)) := by
  have h1 := s.i_ne_rev
  have hi : e s.i = 2 := by simp [eq_two_mul_dotProduct_root_short he, h1]
  have hi' : e s.i.rev = -2 := by simp [eq_two_mul_dotProduct_root_short he, h1.symm]
  have hk (k : Fin l) (k1 : k ≠ s.i) (k2 : k ≠ s.i.rev) : e k = 0 := by
    simp [eq_two_mul_dotProduct_root_short he, k1, k2]
  have h (a b : A) (hc : (c : A) = 1 + a * b) :=
    splitFormShortRootMatrix_mul_splitFormShortRootMatrix_opposite s hc c.mul_inv
      (d := fun k ↦ ((c ^ e k : Aˣ) : A))
      (by simp only [hi, zpow_ofNat, Units.val_pow_eq_pow_val])
      (by simp only [hi', _root_.zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val])
      (fun k k1 k2 ↦ by simp [hk k k1 k2])
  rw [SplitFormRootIndex.sign_opposite_short, SplitFormRootIndex.opposite_short,
    splitFormRootMatrix_short, splitFormRootMatrix_short, splitFormRootMatrix_short,
    splitFormRootMatrix_short]
  rcases Int.units_eq_one_or (SplitFormRootIndex.short s).sign with hs | hs
  · rw [hs]
    simpa using h a b hc
  · rw [hs]
    simpa using h (-a) (-b) (by rw [neg_mul_neg]; exact hc)

/-- **The relation between opposite root matrices.** Let `e k` be the pairings of the weights `w_k`
of the diagonal torus with the coroot of `α`, so that `(α · α) e_k = 2 (w_k · α)`. With
`y_α(a) = x_α(sign α · a)`, if `1 + ab` is a unit `c`, then
`y_α(a) y_{-α}(b) = y_{-α}(b / c) h y_α(a / c)`, where `h` is the diagonal matrix with entries
`c ^ e k`. -/
theorem splitFormRootMatrix_mul_splitFormRootMatrix_opposite (α : SplitFormRootIndex l) {a b : A}
    {c : Aˣ} (hc : (c : A) = 1 + a * b) {e : Fin l → ℤ}
    (he : ∀ k, (α.root.{u} ⬝ᵥ α.root.{u}) * e k = 2 * (diagonalTorusWeight.{u} l k ⬝ᵥ α.root.{u})) :
    splitFormRootMatrix α (((α.sign : ℤ) : A) * a) *
        splitFormRootMatrix α.opposite (((α.opposite.sign : ℤ) : A) * b) =
      splitFormRootMatrix α.opposite (((α.opposite.sign : ℤ) : A) * (((c⁻¹ : Aˣ) : A) * b)) *
          diagonal (fun k ↦ ((c ^ e k : Aˣ) : A)) *
        splitFormRootMatrix α (((α.sign : ℤ) : A) * (((c⁻¹ : Aˣ) : A) * a)) := by
  cases α with
  | long r =>
    have h1 := r.ne
    have h2 := r.i_ne_rev
    have h3 := r.j_ne_rev
    have h4 := r.j_ne_rev_i
    have h5 : r.i ≠ r.j.rev := r.i_ne_rev_j
    have hi : e r.i = 1 := by simp [eq_dotProduct_root_long he, h1, h2, h5]
    have hj : e r.j = -1 := by simp [eq_dotProduct_root_long he, h1.symm, h3, h4]
    have hi' : e r.i.rev = -1 := by
      simp [eq_dotProduct_root_long he, h1, h2.symm, h4.symm]
    have hj' : e r.j.rev = 1 := by
      simp [eq_dotProduct_root_long he, h1.symm, h3.symm, h5.symm]
    simp only [SplitFormRootIndex.opposite_long, SplitFormRootIndex.sign_long, Units.val_one,
      Int.cast_one, one_mul, splitFormRootMatrix_long]
    refine rootMatrix_mul_rootMatrix_opposite r hc c.mul_inv ?_ ?_ ?_ ?_ fun k k1 k2 k3 k4 ↦ ?_
    · simp [hi]
    · simp [hj]
    · simp [hi']
    · simp [hj']
    · simp [eq_dotProduct_root_long he, k1, k2, k3, k4]
  | short s => exact splitFormRootMatrix_short_mul_opposite s hc he

end TauCeti.AntidiagonalSpecialOrthogonal
