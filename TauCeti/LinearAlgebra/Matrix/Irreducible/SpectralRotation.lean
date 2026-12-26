/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.Irreducible.Period

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.LinearAlgebra.Matrix.Irreducible.CyclicClasses

/-!
# The rotation of the spectrum of an irreducible matrix

Let `c : n → ZMod m` be a cyclic labelling of a square matrix `B`, so that `c k = c j + 1`
whenever `B j k ≠ 0`, and let `ζ` be an `m`-th root of unity. With `E j = ζ ^ (c j).val`, every
nonzero entry satisfies `E k = ζ * E j`, so `B * diagonal E = ζ • (diagonal E * B)`. Hence `ζ • B`
is conjugate to `B` by the invertible diagonal matrix `diagonal E`, the two have the same
characteristic polynomial, and `ζ * μ` and `μ` have the same multiplicity as roots of it.

An irreducible real matrix `A` of period `d = A.period i` has a cyclic labelling by `ZMod d`
(`Matrix.exists_cyclicClasses`). So `A`, viewed as a complex matrix, is conjugate by a diagonal
matrix with entries of modulus one to `ζ • A` for every `d`-th root of unity `ζ`, in particular
for `ζ = exp(2πi/d)`, and its spectrum, with algebraic multiplicities, is invariant under the
rotation by the angle `2π/d`. This is the first step towards the description of the eigenvalues
of modulus equal to the Perron root.

## Main statements

* `Matrix.mul_diagonal_eq_smul_diagonal_mul_of_forall_eq_add_one`: for a cyclic labelling `c` by
  `ZMod m` of `B` and `ζ ^ m = 1`, `B * diagonal E = ζ • (diagonal E * B)` with
  `E j = ζ ^ (c j).val`.
* `Matrix.diagonal_mul_mul_diagonal_eq_smul_of_forall_eq_add_one`: in that situation, if moreover
  `ζ' * ζ = 1`, then `diagonal E' * B * diagonal E = ζ • B` with `E' j = ζ' ^ (c j).val`.
* `Matrix.charpoly_smul_eq_of_forall_eq_add_one`: in that situation `ζ • B` and `B` have the
  same characteristic polynomial.
* `Matrix.rootMultiplicity_charpoly_mul_of_forall_eq_add_one`: in that situation `ζ * μ` and `μ`
  have the same multiplicity as roots of the characteristic polynomial of `B`.
* `Matrix.rootMultiplicity_charpoly_map_mul_of_pow_period_eq_one`: for an irreducible `A`, a ring
  map `f` to a commutative ring and `ζ ^ A.period i = 1`, `ζ * μ` and `μ` have the same
  multiplicity as roots of the characteristic polynomial of `A.map f`.
* `Matrix.exists_diagonal_conj_eq_smul_of_pow_period_eq_one`: an irreducible real matrix is
  conjugate to `ζ • A` by a diagonal matrix with entries of modulus one, for every complex
  `ζ` with `ζ ^ A.period i = 1`.
* `Matrix.exists_diagonal_conj_eq_exp_smul` and `Matrix.rootMultiplicity_charpoly_exp_mul`: the
  case `ζ = exp(2πi/d)`.

## References

* M. Boyle, *Notes on the Perron–Frobenius theory of nonnegative matrices*, Proposition 3.6
  (p. 4), with the diagonal similarity written out for period 3 in its proof.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer (2012), Theorem 2.2.1 (iii),
  p. 30.
-/

public section

open Polynomial

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

section Labelling

variable {m : ℕ} [NeZero m] {c : n → ZMod m}

/-- **Diagonal similarity of `B` and `ζ • B`**, inverse-free form. If `c` is a cyclic labelling
of `B` by `ZMod m`, so that `c k = c j + 1` whenever `B j k ≠ 0`, and `ζ ^ m = 1`, then
`B * diagonal E = ζ • (diagonal E * B)` for `E j = ζ ^ (c j).val`. -/
theorem mul_diagonal_eq_smul_diagonal_mul_of_forall_eq_add_one
    {R : Type*} [CommSemiring R] {ζ : R} {B : Matrix n n R}
    (hc : ∀ j k, B j k ≠ 0 → c k = c j + 1) (hζ : ζ ^ m = 1) :
    B * diagonal (fun j ↦ ζ ^ (c j).val) = ζ • (diagonal (fun j ↦ ζ ^ (c j).val) * B) := by
  ext j k
  rw [mul_diagonal, Matrix.smul_apply, diagonal_mul, smul_eq_mul]
  by_cases h : B j k = 0
  · simp [h]
  · -- `(c j + 1).val ≡ (c j).val + 1 [MOD m]` and `ζ ^ m = 1`.
    have hval : (c j + 1).val = ((c j).val + 1) % m := by
      rw [← ZMod.val_natCast, Nat.cast_succ, ZMod.natCast_zmod_val]
    rw [hc j k h, hval, ← pow_eq_pow_mod _ hζ, pow_succ]
    ring

/-- **Diagonal similarity of `B` and `ζ • B`.** If `c` is a cyclic labelling of `B` by `ZMod m`,
`ζ ^ m = 1` and `ζ' * ζ = 1`, then conjugating `B` by the diagonal matrix with entries
`ζ ^ (c j).val`, whose inverse has entries `ζ' ^ (c j).val`, gives `ζ • B`. -/
theorem diagonal_mul_mul_diagonal_eq_smul_of_forall_eq_add_one
    {R : Type*} [CommSemiring R] {ζ ζ' : R} {B : Matrix n n R}
    (hc : ∀ j k, B j k ≠ 0 → c k = c j + 1) (hζ' : ζ' * ζ = 1) (hζ : ζ ^ m = 1) :
    diagonal (fun j ↦ ζ' ^ (c j).val) * B * diagonal (fun j ↦ ζ ^ (c j).val) = ζ • B := by
  rw [mul_assoc, mul_diagonal_eq_smul_diagonal_mul_of_forall_eq_add_one hc hζ, mul_smul_comm,
    ← mul_assoc, diagonal_mul_diagonal]
  simp only [← mul_pow, hζ', one_pow, diagonal_one, one_mul]

variable {R : Type*} [CommRing R] {ζ : R} {B : Matrix n n R}

/-- If `c` is a cyclic labelling of `B` by `ZMod m` and `ζ ^ m = 1`, then `ζ • B` and `B` have the
same characteristic polynomial: they are conjugate by the diagonal matrix with entries
`ζ ^ (c j).val`. -/
theorem charpoly_smul_eq_of_forall_eq_add_one (hc : ∀ j k, B j k ≠ 0 → c k = c j + 1)
    (hζ : ζ ^ m = 1) : (ζ • B).charpoly = B.charpoly := by
  obtain ⟨u, rfl⟩ := IsUnit.of_pow_eq_one hζ (NeZero.ne m)
  rw [← diagonal_mul_mul_diagonal_eq_smul_of_forall_eq_add_one hc u.inv_mul hζ, charpoly_mul_comm,
    ← mul_assoc, diagonal_mul_diagonal]
  simp only [← mul_pow, u.mul_inv, one_pow, diagonal_one, one_mul]

/-- **Rotation of the root multiplicities.** If `c` is a cyclic labelling of `B` by `ZMod m` and
`ζ ^ m = 1`, then `ζ * μ` and `μ` have the same multiplicity as roots of the characteristic
polynomial of `B`. -/
theorem rootMultiplicity_charpoly_mul_of_forall_eq_add_one
    (hc : ∀ j k, B j k ≠ 0 → c k = c j + 1) (hζ : ζ ^ m = 1) (μ : R) :
    B.charpoly.rootMultiplicity (ζ * μ) = B.charpoly.rootMultiplicity μ := by
  have h := rootMultiplicity_scaleRoots B.charpoly (a := μ)
    (IsUnit.of_pow_eq_one hζ (NeZero.ne m)).isRegular.left
  rwa [← charpoly_smul_eq_scaleRoots, charpoly_smul_eq_of_forall_eq_add_one hc hζ] at h

end Labelling

section Irreducible

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix n n R}

/-- An irreducible matrix of period `d` has, after any ring map `f`, a cyclic labelling by
`ZMod d` of the nonzero entries of `A.map f`. -/
private theorem exists_forall_map_ne_zero_eq_add_one {K : Type*} [Ring K] (hA : A.IsIrreducible)
    (i : n) (f : R →+* K) :
    ∃ c : n → ZMod (A.period i), ∀ j k, A.map f j k ≠ 0 → c k = c j + 1 := by
  obtain ⟨c, -, hc, -⟩ := exists_cyclicClasses hA i
  refine ⟨c, fun j k h ↦ hc j k ((hA.nonneg j k).lt_of_ne' fun h0 ↦ h ?_)⟩
  rw [map_apply, h0, map_zero]

/-- **Rotation of the spectrum of an irreducible matrix.** Let `A` be irreducible with period
`d = A.period i`, and let `f` be a ring map to a commutative ring. For every `ζ` with
`ζ ^ d = 1`, the numbers `ζ * μ` and `μ` have the same multiplicity as roots of the
characteristic polynomial of `A.map f`. -/
theorem rootMultiplicity_charpoly_map_mul_of_pow_period_eq_one {K : Type*} [CommRing K]
    (hA : A.IsIrreducible) (i : n) (f : R →+* K) {ζ : K} (hζ : ζ ^ A.period i = 1) (μ : K) :
    (A.map f).charpoly.rootMultiplicity (ζ * μ) = (A.map f).charpoly.rootMultiplicity μ := by
  have : NeZero (A.period i) := ⟨Nat.one_le_iff_ne_zero.mp (period_mem_Icc hA i).1⟩
  obtain ⟨c, hc⟩ := exists_forall_map_ne_zero_eq_add_one hA i f
  exact rootMultiplicity_charpoly_mul_of_forall_eq_add_one hc hζ μ

end Irreducible

section Complex

open Complex Real

variable {A : Matrix n n ℝ}

/-- **Diagonal similarity of `A` and `ζ • A`.** Let `A` be an irreducible real matrix of period
`d = A.period i`. For every complex `ζ` with `ζ ^ d = 1` there is `D : n → ℂ` with `‖D j‖ = 1` for
every `j` and `diagonal D * A * diagonal D⁻¹ = ζ • A`, with `A` viewed as a complex matrix. -/
theorem exists_diagonal_conj_eq_smul_of_pow_period_eq_one (hA : A.IsIrreducible) (i : n)
    {ζ : ℂ} (hζ : ζ ^ A.period i = 1) :
    ∃ D : n → ℂ, (∀ j, ‖D j‖ = 1) ∧
      diagonal D * A.map (↑) * diagonal D⁻¹ = ζ • A.map (↑) := by
  have hd := Nat.one_le_iff_ne_zero.mp (period_mem_Icc hA i).1
  have : NeZero (A.period i) := ⟨hd⟩
  obtain ⟨c, hc⟩ := exists_forall_map_ne_zero_eq_add_one hA i ofRealHom
  rw [show A.map ofRealHom = A.map (↑) from congrArg A.map (funext ofRealHom_eq_coe)] at hc
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    exact zero_ne_one ((zero_pow hd).symm.trans hζ)
  refine ⟨fun j ↦ ζ⁻¹ ^ (c j).val, fun j ↦ ?_, ?_⟩
  · rw [norm_pow, norm_inv, norm_eq_one_of_pow_eq_one hζ hd, inv_one, one_pow]
  · have hD : (fun j ↦ ζ⁻¹ ^ (c j).val)⁻¹ = fun j ↦ ζ ^ (c j).val :=
      funext fun j ↦ by rw [Pi.inv_apply, inv_pow, inv_inv]
    rw [hD]
    exact diagonal_mul_mul_diagonal_eq_smul_of_forall_eq_add_one hc (inv_mul_cancel₀ hζ0) hζ

/-- **Diagonal similarity of `A` and `exp(2πi/d) • A`.** An irreducible real matrix `A` of period
`d = A.period i` is conjugate, by a diagonal matrix with entries of modulus one, to its multiple by
`exp(2πi/d)`, with `A` viewed as a complex matrix. -/
theorem exists_diagonal_conj_eq_exp_smul (hA : A.IsIrreducible) (i : n) :
    ∃ D : n → ℂ, (∀ j, ‖D j‖ = 1) ∧
      diagonal D * A.map (↑) * diagonal D⁻¹ = exp (2 * π * I / A.period i) • A.map (↑) :=
  exists_diagonal_conj_eq_smul_of_pow_period_eq_one hA i
    ((isPrimitiveRoot_exp _ (Nat.one_le_iff_ne_zero.mp (period_mem_Icc hA i).1)).pow_eq_one)

/-- **Rotation of the spectrum by the angle `2π/d`.** For an irreducible real matrix `A` of period
`d = A.period i` and every `μ : ℂ`, the numbers `exp(2πi/d) * μ` and `μ` have the same
multiplicity as roots of the characteristic polynomial of `A`, viewed as a complex matrix. -/
theorem rootMultiplicity_charpoly_exp_mul (hA : A.IsIrreducible) (i : n) (μ : ℂ) :
    (A.map (↑)).charpoly.rootMultiplicity (exp (2 * π * I / A.period i) * μ) =
      (A.map (↑)).charpoly.rootMultiplicity μ :=
  rootMultiplicity_charpoly_map_mul_of_pow_period_eq_one hA i ofRealHom
    ((isPrimitiveRoot_exp _ (Nat.one_le_iff_ne_zero.mp (period_mem_Icc hA i).1)).pow_eq_one) μ

end Complex

end Matrix
