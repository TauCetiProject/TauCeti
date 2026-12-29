/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.RootGroups.Index

/-!
# The relation between opposite root matrices of the split quadratic form

Let `x_α(a)` be the root matrices of `ker(det) ⊆ O(q_l)`
(`TauCeti.AntidiagonalSpecialOrthogonal.splitFormRootMatrix`), over any commutative ring. If
`c = 1 + ab` is a unit, then

* for a long root index `(i, j)`, `x_ij(a) x_ji(b) = x_ji(b / c) h x_ij(a / c)`, with `h` diagonal,
  equal to `c` at `i` and `j'`, to `c⁻¹` at `j` and `i'`, and to `1` elsewhere;
* for a short root index `(i, m)`, `x_i(a) x_{i'}(-b) = x_{i'}(-b / c) h x_i(a / c)`, with `h`
  diagonal, equal to `c²` at `i`, to `c⁻²` at `i'`, and to `1` elsewhere.

In both cases `h` is the value at `c` of the coroot. The sign in the second relation is absorbed by
`TauCeti.AntidiagonalSpecialOrthogonal.SplitFormRootIndex.sign`, which is `-1` for the short roots
`(i, m)` with `m ≤ i`: with `y_α(a) = x_α(sign α · a)`, the relation is
`y_α(a) y_{-α}(b) = y_{-α}(b / c) α^∨(c) y_α(a / c)` for every root `α`.

## Main declarations

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal`:

* `rootMatrix_mul_rootMatrix_opposite` and
  `splitFormShortRootMatrix_mul_splitFormShortRootMatrix_opposite`: the two relations.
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

/-- **The relation between opposite long root matrices**: if `c = 1 + ab` is invertible with inverse
`c'`, then `x_ij(a) x_ji(b) = x_ji(c' b) h x_ij(c' a)`, where `h` is the diagonal matrix with `c` at
`i` and `j'`, `c'` at `j` and `i'`, and `1` elsewhere. -/
theorem rootMatrix_mul_rootMatrix_opposite (r : RootSubgroupIndex l) {a b c c' : A}
    (hc : c = 1 + a * b) (hcc : c * c' = 1) {d : Fin l → A} (hi : d r.i = c) (hj : d r.j = c')
    (hi' : d r.i.rev = c') (hj' : d r.j.rev = c)
    (hd : ∀ k, k ≠ r.i → k ≠ r.j → k ≠ r.i.rev → k ≠ r.j.rev → d k = 1) :
    rootMatrix r a * rootMatrix r.opposite b =
      rootMatrix r.opposite (c' * b) * diagonal d * rootMatrix r (c' * a) := by
  have h1 := r.ne
  have h2 := r.i_ne_rev
  have h3 := r.j_ne_rev
  have h4 := r.j_ne_rev_i
  have h5 : r.i ≠ r.j.rev := fun h ↦ h4 (by rw [h, Fin.rev_rev])
  refine mulVec_injective (funext fun x ↦ ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  ext p
  simp only [rootMatrix_mulVec, mulVec_diagonal, RootSubgroupIndex.i_opposite,
    RootSubgroupIndex.j_opposite, Pi.add_apply, Pi.single_apply, h4, h4.symm, h5, h5.symm, hi,
    hj', ite_true, ite_false, add_zero]
  by_cases e1 : p = r.i
  · subst e1; simp only [h1, h2, h5, hi, ite_true, ite_false]; grind
  by_cases e2 : p = r.j
  · subst e2; simp only [h1.symm, h3, h4, hj, ite_true, ite_false]; grind
  by_cases e3 : p = r.i.rev
  · subst e3; simp only [h2.symm, h4.symm, Fin.rev_inj, h1, hi', ite_true, ite_false]; grind
  by_cases e4 : p = r.j.rev
  · subst e4; simp only [h5.symm, h3.symm, Fin.rev_inj, h1.symm, hj', ite_true, ite_false]; grind
  simp only [e1, e2, e3, e4, hd p e1 e2 e3 e4, ite_false]
  ring

/-- **The relation between opposite short root matrices**: if `c = 1 + ab` is invertible with
inverse `c'`, then `x_i(a) x_{i'}(-b) = x_{i'}(-c' b) h x_i(c' a)`, where `h` is the diagonal
matrix with `c²` at `i`, `c'²` at `i'`, and `1` elsewhere. -/
theorem splitFormShortRootMatrix_mul_splitFormShortRootMatrix_opposite (s : ShortRootIndex l)
    {a b c c' : A} (hc : c = 1 + a * b) (hcc : c * c' = 1) {d : Fin l → A} (hi : d s.i = c ^ 2)
    (hi' : d s.i.rev = c' ^ 2) (hd : ∀ k, k ≠ s.i → k ≠ s.i.rev → d k = 1) :
    splitFormShortRootMatrix s a * splitFormShortRootMatrix s.opposite (-b) =
      splitFormShortRootMatrix s.opposite (-(c' * b)) * diagonal d *
        splitFormShortRootMatrix s (c' * a) := by
  have h1 := s.ne
  have h2 := s.i_ne_rev
  have h3 := s.rev_ne_m
  have hm : d s.m = 1 := hd _ h1.symm h3.symm
  refine mulVec_injective (funext fun x ↦ ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  ext p
  simp only [splitFormShortRootMatrix_mulVec, mulVec_diagonal, ShortRootIndex.i_opposite,
    ShortRootIndex.m_opposite, Fin.rev_rev, Pi.add_apply, Pi.single_apply, h1, h1.symm, h3,
    h3.symm, hi, hm, ite_true, ite_false, add_zero]
  by_cases e1 : p = s.i
  · subst e1; simp only [h1, h2, hi, ite_true, ite_false]; grind
  by_cases e2 : p = s.i.rev
  · subst e2; simp only [h3, h2.symm, hi', ite_true, ite_false]; grind
  by_cases e3 : p = s.m
  · subst e3; simp only [h1.symm, h3.symm, hm, ite_true, ite_false]; grind
  simp only [e1, e2, e3, hd p e1 e2, ite_false]
  ring

/-- The sign of a root index: `-1` for the short roots `(i, m)` with `m ≤ i`, and `1` otherwise. -/
def SplitFormRootIndex.sign : SplitFormRootIndex l → ℤˣ
  | .long _ => 1
  | .short s => if s.i < s.m then 1 else -1

@[simp]
theorem SplitFormRootIndex.sign_long (r : RootSubgroupIndex l) :
    (SplitFormRootIndex.long r).sign = 1 :=
  (rfl)

/-- The sign of the short root index `(i, m)` is `1` if `i < m` and `-1` otherwise. -/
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

/-- `splitFormRootMatrix_mul_splitFormRootMatrix_opposite` for the short roots. -/
private theorem splitFormRootMatrix_short_mul_opposite {α : SplitFormRootIndex l}
    {s : ShortRootIndex l} (hα : α = .short s) {a b : A}
    {c : Aˣ} (hc : (c : A) = 1 + a * b) {e : Fin l → ℤ}
    (he : ∀ k, (α.root.{u} ⬝ᵥ α.root.{u}) * e k = 2 * (diagonalTorusWeight.{u} l k ⬝ᵥ α.root.{u})) :
    splitFormRootMatrix α (((α.sign : ℤ) : A) * a) *
        splitFormRootMatrix α.opposite (((α.opposite.sign : ℤ) : A) * b) =
      splitFormRootMatrix α.opposite (((α.opposite.sign : ℤ) : A) * (((c⁻¹ : Aˣ) : A) * b)) *
          diagonal (fun k ↦ ((c ^ e k : Aˣ) : A)) *
        splitFormRootMatrix α (((α.sign : ℤ) : A) * (((c⁻¹ : Aˣ) : A) * a)) := by
  subst hα
  have h1 := s.i_ne_rev
  simp only [SplitFormRootIndex.root_short_dotProduct_self] at he
  simp only [SplitFormRootIndex.root_short, diagonalTorusWeight_dotProduct] at he
  have hi : e s.i = 2 := by have := he s.i; simp only [h1, ite_true, ite_false] at this; omega
  have hi' : e s.i.rev = -2 := by
    have := he s.i.rev; simp only [h1.symm, ite_true, ite_false] at this; omega
  have hk (k : Fin l) (k1 : k ≠ s.i) (k2 : k ≠ s.i.rev) : e k = 0 := by
    have := he k; simp only [k1, k2, ite_false] at this; omega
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
  · simpa [hs] using h a b hc
  · simpa [hs] using h (-a) (-b) (by rw [neg_mul_neg]; exact hc)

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
    have h5 : r.i ≠ r.j.rev := fun h ↦ h4 (by rw [h, Fin.rev_rev])
    simp only [SplitFormRootIndex.root_long_dotProduct_self,
      SplitFormRootIndex.diagonalTorusWeight_dotProduct_root, SplitFormRootIndex.i_long,
      SplitFormRootIndex.j_long] at he
    have hi : e r.i = 1 := by
      have := he r.i; simp only [h1, h2, h5, ite_true, ite_false] at this; omega
    have hj : e r.j = -1 := by
      have := he r.j; simp only [h1.symm, h3, h4, ite_true, ite_false] at this; omega
    have hi' : e r.i.rev = -1 := by
      have := he r.i.rev
      simp only [Fin.rev_inj, h1, h2.symm, h4.symm, ite_true, ite_false] at this
      omega
    have hj' : e r.j.rev = 1 := by
      have := he r.j.rev
      simp only [Fin.rev_inj, h1.symm, h3.symm, h5.symm, ite_true, ite_false] at this
      omega
    simp only [SplitFormRootIndex.opposite_long, SplitFormRootIndex.sign_long, Units.val_one,
      Int.cast_one, one_mul, splitFormRootMatrix_long]
    refine rootMatrix_mul_rootMatrix_opposite r hc c.mul_inv ?_ ?_ ?_ ?_ fun k k1 k2 k3 k4 ↦ ?_
    · simp [hi]
    · simp [hj]
    · simp [hi']
    · simp [hj']
    · have hk : e k = 0 := by
        have := he k; simp only [k1, k2, k3, k4, ite_false] at this; omega
      simp [hk]
  | short s => exact splitFormRootMatrix_short_mul_opposite rfl hc he

end TauCeti.AntidiagonalSpecialOrthogonal
