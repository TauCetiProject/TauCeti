/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic

/-!
# Cocycle-twisted regular matrices of a finite group set

Let a finite group `G` act on a type `X`, and let `b g h x` be unit scalars
of a commutative semiring `k`. Give the coordinate basis vector `e_r` of `k^G`
the degree `r • x₀`, for a base point `x₀ : X`. The matrix
`cocycleRegularMatrix b x₀ g` has the scalar `b g r ((g * r) • x₀)` at index
`(g * r, r)`, and zero at all other indices of column `r`. It moves each
degree `d` to `g • d`, it is invertible, and its products equal a matrix at `g * h`
times a diagonal matrix of scalars.

## Main definitions

* `TauCeti.cocycleRegularMatrix`: the cocycle-twisted regular matrix of `g` at `x₀`.

## Main results

* `TauCeti.cocycleRegularMatrix_apply`: the entries of the matrix.
* `TauCeti.cocycleRegularMatrix_smul_eq_of_ne_zero`: a nonzero entry moves degrees by `g`.
* `TauCeti.cocycleRegularMatrix_one`: the identity element gives the identity matrix.
* `TauCeti.cocycleRegularMatrix_mul`: the product law, up to a diagonal matrix of scalars.
* `TauCeti.isUnit_cocycleRegularMatrix`: each matrix is invertible.

## References

* C. Goff and G. Mason, *Generalized Twisted Quantum Doubles and the McKay Correspondence*,
  arXiv:0912.0300 (2009), §2.
-/

public section

namespace TauCeti

variable {G X k : Type*} [Group G] [DecidableEq G] [Fintype G] [MulAction G X]
  [CommSemiring k]

omit [Fintype G] in
/-- The matrix of the cocycle-twisted regular action of `g` at the base point `x₀`.
Column `r` is the coordinate basis vector of degree `r • x₀`. Its only possibly nonzero
entry in column `r` has index `g * r` and equals the scalar `b g r ((g * r) • x₀)`. -/
def cocycleRegularMatrix (b : G → G → X → kˣ) (x₀ : X) (g : G) : Matrix G G k :=
  Matrix.of fun s r => if s = g * r then ((b g r (s • x₀) : kˣ) : k) else 0

omit [Fintype G] in
/-- The entry of `cocycleRegularMatrix` at index `(s, r)` is the scalar `b g r (s • x₀)`
when `s = g * r`, and zero otherwise. -/
@[simp]
theorem cocycleRegularMatrix_apply (b : G → G → X → kˣ) (x₀ : X) (g s r : G) :
    cocycleRegularMatrix b x₀ g s r =
      if s = g * r then ((b g r (s • x₀) : kˣ) : k) else 0 := by
  simp [cocycleRegularMatrix]

omit [Fintype G] in
/-- If the entry of `cocycleRegularMatrix b x₀ g` at index `(s, r)` is nonzero,
then `s • x₀ = g • (r • x₀)`. -/
theorem cocycleRegularMatrix_smul_eq_of_ne_zero (b : G → G → X → kˣ) (x₀ : X) (g s r : G)
    (h : cocycleRegularMatrix b x₀ g s r ≠ 0) : s • x₀ = g • r • x₀ := by
  rw [cocycleRegularMatrix_apply] at h
  by_cases hs : s = g * r
  · rw [hs, mul_smul]
  · simp [hs] at h

omit [Fintype G] in
/-- The identity element gives the identity matrix when the scalars at `1` are one. -/
theorem cocycleRegularMatrix_one (b : G → G → X → kˣ) (x₀ : X)
    (hb : ∀ (g : G) (x : X), b 1 g x = 1) : cocycleRegularMatrix b x₀ 1 = 1 := by
  ext s r
  simp [cocycleRegularMatrix_apply, Matrix.one_apply, hb]

/-- The product of the matrices at `g` and `h` equals the matrix at `g * h` times
the diagonal matrix of the scalars `b g h ((g * h * r) • x₀)`, under the cocycle law `hc`. -/
theorem cocycleRegularMatrix_mul (b : G → G → X → kˣ) (x₀ : X)
    (hc : ∀ (g h l : G) (x : X),
      b h l (g⁻¹ • x) * b g (h * l) x = b g h x * b (g * h) l x)
    (g h : G) :
    cocycleRegularMatrix b x₀ g * cocycleRegularMatrix b x₀ h =
      cocycleRegularMatrix b x₀ (g * h) *
        Matrix.diagonal (fun r => ((b g h ((g * h * r) • x₀) : kˣ) : k)) := by
  ext s r
  -- The diagonal factor on the right gives one term, so the right side needs no sum.
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  rw [Finset.sum_eq_single (h * r)]
  · simp only [cocycleRegularMatrix_apply]
    by_cases hs : s = g * h * r
    · subst hs
      have hA : g * h * r = g * (h * r) := mul_assoc g h r
      have hY : g⁻¹ • (g * h * r) • x₀ = (h * r) • x₀ := by
        simp only [mul_smul, inv_smul_smul]
      have key := hc g h r ((g * h * r) • x₀)
      rw [hY] at key
      have key' := congrArg Units.val key
      simp only [Units.val_mul, hA] at key'
      simp only [hA, ↓reduceIte]
      exact (mul_comm _ _).trans (key'.trans (mul_comm _ _))
    · have hs' : ¬ s = g * (h * r) := by
        rw [← mul_assoc]
        exact hs
      simp [hs, hs']
  · intro j _ hj
    simp [hj]
  · intro hj
    exact absurd (Finset.mem_univ _) hj

/-- Each cocycle-twisted regular matrix is invertible.
Its inverse has the inverse scalars. -/
theorem isUnit_cocycleRegularMatrix (b : G → G → X → kˣ) (x₀ : X) (g : G) :
    IsUnit (cocycleRegularMatrix b x₀ g) := by
  refine isUnit_iff_exists.2 ⟨Matrix.of fun r s =>
    if s = g * r then (((b g r (s • x₀))⁻¹ : kˣ) : k) else 0, ?_, ?_⟩
  · ext i j
    simp only [cocycleRegularMatrix_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (g⁻¹ * i)]
    · by_cases hij : i = j
      · subst hij
        simp
      · have hj : ¬ j = i := fun e => hij e.symm
        simp [hij, hj]
    · intro l _ hl
      have hil : ¬ i = g * l := fun e => hl (by rw [e, inv_mul_cancel_left])
      simp [hil]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · ext r c
    simp only [cocycleRegularMatrix_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (g * r)]
    · by_cases hrc : r = c
      · subst hrc
        simp
      · simp [hrc]
    · intro l _ hl
      simp [hl]
    · intro h'
      exact absurd (Finset.mem_univ _) h'

end TauCeti
