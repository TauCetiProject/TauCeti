/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.GroupTheory.SpecificGroups.Oscillator

/-!
# The matrix realization of the oscillator group

The oscillator group `TauCeti.Oscillator`, with coordinates `(w, α, δ)`, is realized by the
complex `3 × 3` matrices

`s(w, α, δ) = !![1, e^{-iα} conj w / 2, i δ - |w|² / 8; 0, e^{-iα}, -w / 2; 0, 0, 1]`,

the matrices of Miller, *Lie Theory and Special Functions*, §4-11, (4.95), p. 113, with `(3, 3)`
entry `1` (printed there as `0`, which makes every such matrix singular). The realization is
multiplicative, and its kernel consists of the elements `(0, 2πk, 0)`, `k ∈ ℤ`: the angle of
`Oscillator` is not reduced modulo `2π`, and the matrix only sees it modulo `2π`.

## Main statements

* `TauCeti.Oscillator.toMatrix`: the matrix `s(w, α, δ)` of an element of the oscillator group.
* `TauCeti.Oscillator.toMatrix_mul`: `toMatrix` is multiplicative.
* `TauCeti.Oscillator.toMatrix_eq_one_iff`: `toMatrix g = 1` exactly when `w = 0`, `δ = 0` and
  `α ∈ 2πℤ`.

The same statements are formalized, for a differently constructed oscillator group, in lean-SFVK
(<https://github.com/bjbraams/lean-SFVK>, Apache-2.0, `SFVK/AffineHeisenberg/Groups.lean`); the
proofs here are adapted from there to the coordinates and group law of `TauCeti.Oscillator`.

## References

* W. Miller, Jr., *Lie Theory and Special Functions*, Academic Press, 1968, §4-11, (4.95)–(4.97),
  p. 113.
* A. U. Klimyk and N. Ya. Vilenkin, *Representations of Lie Groups and Special Functions*, in
  A. A. Kirillov (ed.), *Representation Theory and Noncommutative Harmonic Analysis II*,
  Encyclopaedia of Mathematical Sciences 59, Springer, 1995, Part II, Chapter 1, §1.6,
  (14)–(15), p. 160.
-/

public section

namespace TauCeti.Oscillator

open Complex Matrix
open scoped ComplexConjugate

/-- The matrix realization of the oscillator group:
`s(w, α, δ) = !![1, e^{-iα} conj w / 2, i δ - |w|² / 8; 0, e^{-iα}, -w / 2; 0, 0, 1]`, with the
rotation factor `e^{-iα}` written as `Circle.exp (-α)`, as in the group law of `Oscillator`. -/
noncomputable def toMatrix (g : Oscillator) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, (Circle.exp (-g.angle) : ℂ) * conj g.w / 2, (g.delta : ℂ) * I - (normSq g.w : ℂ) / 8;
    0, (Circle.exp (-g.angle) : ℂ), -g.w / 2;
    0, 0, 1]

/-- Unfolding `toMatrix`. -/
theorem toMatrix_def (g : Oscillator) : toMatrix g =
    !![1, (Circle.exp (-g.angle) : ℂ) * conj g.w / 2, (g.delta : ℂ) * I - (normSq g.w : ℂ) / 8;
      0, (Circle.exp (-g.angle) : ℂ), -g.w / 2;
      0, 0, 1] :=
  (rfl)

/-- **Matrix realization of the oscillator group**: `toMatrix` is multiplicative. -/
@[simp] theorem toMatrix_mul (g h : Oscillator) : toMatrix (g * h) = toMatrix g * toMatrix h := by
  have hu : (Circle.exp (-g.angle) : ℂ) * conj (Circle.exp (-g.angle) : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have hnorm (z : ℂ) : (normSq z : ℂ) = z * conj z := (mul_conj z).symm
  have him (z : ℂ) : (z.im : ℂ) * I = (z - conj z) / 2 := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  simp only [toMatrix_def, mul_w, mul_angle, mul_delta, neg_add, Circle.exp_add, Circle.coe_mul]
  push_cast [-Circle.coe_exp]
  simp only [sub_mul, div_mul_eq_mul_div, him, hnorm]
  generalize (Circle.exp (-g.angle) : ℂ) = u at hu ⊢
  generalize (Circle.exp (-h.angle) : ℂ) = v
  ext i j : 2
  fin_cases i <;> fin_cases j
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination (v * conj h.w / 2) * hu
  · linear_combination -(h.w * conj h.w / 8) * hu
  · ring

/-- **Kernel of the matrix realization**: `toMatrix g = 1` exactly when `w = 0`, `δ = 0` and the
angle is an integer multiple of `2π`. -/
theorem toMatrix_eq_one_iff (g : Oscillator) :
    toMatrix g = 1 ↔ g.w = 0 ∧ g.delta = 0 ∧ ∃ k : ℤ, g.angle = 2 * Real.pi * k := by
  have hexp : (Circle.exp (-g.angle) : ℂ) = 1 ↔ ∃ k : ℤ, g.angle = 2 * Real.pi * k := by
    rw [Circle.coe_eq_one, Circle.exp_eq_one]
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨-n, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨-k, ?_⟩⟩
    · push_cast
      linarith
    · push_cast
      linarith
  rw [toMatrix_def, ← hexp]
  constructor
  · intro h
    have hw : -g.w / 2 = 0 := by simpa using congrFun (congrFun h 1) 2
    have hw' : g.w = 0 := by linear_combination -2 * hw
    have hd : (g.delta : ℂ) * I - (normSq g.w : ℂ) / 8 = 0 := by
      simpa using congrFun (congrFun h 0) 2
    refine ⟨hw', ?_, by simpa using congrFun (congrFun h 1) 1⟩
    simpa [hw'] using hd
  · rintro ⟨hw, hd, he⟩
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [hw, hd, he, -Circle.coe_exp, -Circle.exp_neg]

/-- Two oscillators have the same matrix precisely when their displacements and central
coordinates agree and their rotation angles agree modulo `2π`. -/
theorem toMatrix_eq_toMatrix_iff {g h : Oscillator} :
    g.toMatrix = h.toMatrix ↔
      g.w = h.w ∧ (g.angle : Real.Angle) = h.angle ∧ g.delta = h.delta := by
  have ha : (Circle.exp (-g.angle) : ℂ) = Circle.exp (-h.angle) ↔
      (g.angle : Real.Angle) = h.angle := by
    rw [Circle.coe_inj, Circle.exp_neg, Circle.exp_neg, inv_inj,
      ← AddCircle.homeomorphCircle'_apply_mk, ← AddCircle.homeomorphCircle'_apply_mk]
    exact AddCircle.homeomorphCircle'.injective.eq_iff
  rw [toMatrix_def, toMatrix_def, ← ha]
  constructor
  · intro e
    have hw : g.w = h.w := by simpa using congrFun (congrFun e 1) 2
    refine ⟨hw, by simpa using congrFun (congrFun e 1) 1, ?_⟩
    simpa [hw] using congrFun (congrFun e 0) 2
  · rintro ⟨hw, he, hd⟩
    rw [hw, he, hd]

/-- The matrix realization sends the identity oscillator to the identity matrix. -/
@[simp] theorem toMatrix_one : toMatrix 1 = 1 :=
  (toMatrix_eq_one_iff 1).2 ⟨one_w, one_delta, 0, by simp⟩

/-- The matrix realization of the oscillator group as a monoid homomorphism. -/
noncomputable def toMatrixHom : Oscillator →* Matrix (Fin 3) (Fin 3) ℂ where
  toFun := toMatrix
  map_one' := toMatrix_one
  map_mul' := toMatrix_mul

/-- The underlying function of `toMatrixHom` is `toMatrix`. -/
@[simp] theorem coe_toMatrixHom : ⇑toMatrixHom = toMatrix :=
  (rfl)

end TauCeti.Oscillator
