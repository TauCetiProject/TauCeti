/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Vacuum.Symbol
public import TauCeti.Algebra.Lie.Current.Vacuum.VectorField
public import TauCeti.LinearAlgebra.Matrix.Manin
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.Matrix.Single
import TauCeti.Algebra.Ring.Commutator
import TauCeti.LinearAlgebra.Matrix.Commute.Single
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Higher Segal--Sugawara states of the vacuum module

Let `V` be the vacuum module (`TauCeti.CurrentAlgebra.VacuumModule`) of the affine Lie algebra of
`L`, for an invariant symmetric form `Φ` and central value `a`, let `T` be its translation operator
(`TauCeti.CurrentAlgebra.vacuumTranslation`), and let `φ : gl n → L` be a morphism of Lie algebras.
Write `φ(X)ᵣ` for the mode of index `r` of the current of `φ X`. The endomorphisms

`Mᵢⱼ = δᵢⱼ T + φ(Eᵢⱼ)₋₁`

of `V` are the entries of a matrix `M = T + E₋₁`
(`TauCeti.CurrentAlgebra.translationCurrentMatrix`), and this file studies the states

`Sₘ = tr (M ^ m) |0⟩`

(`TauCeti.CurrentAlgebra.traceSugawaraVacuum`) of conformal weight `m`. The zeroth modes of the
image of `φ` kill them at every level. At the **critical level** of `gl n`, that is when

`a Φ(φ X, φ Y) = n tr (X Y) - tr X tr Y`,

which is half of the Killing form of `gl n`, they are killed by all nonnegative modes of the image
of `φ` when `V` is torsion-free, for instance over a `ℚ`-algebra
(`TauCeti.CurrentAlgebra.ncoeff_currentField_traceSugawaraVacuum_eq_zero`). So if moreover `φ` is
surjective, then every `Sₘ` lies in the center of the affine vertex algebra
(`TauCeti.CurrentAlgebra.traceSugawaraVacuum_mem_center`).

## The proof

The relations `[T, xᵣ] = -r xᵣ₋₁` and `[xᵣ, yₛ] = [x, y]ᵣ₊ₛ + a s δᵣ₊ₛ Φ(x, y)` imply that `M` is a
Manin matrix (`TauCeti.CurrentAlgebra.isManin_translationCurrentMatrix`). They also give the
commutators of the entries of `M` with the modes of index `0` and `1`:

* `[φ(Eᵢⱼ)₀, Mₖₗ] = δⱼₖ Mᵢₗ - δₗᵢ Mₖⱼ`, which passes to the powers of `M`, so that the zeroth modes
  commute with `tr (M ^ m)`;
* `[φ(Eᵢⱼ)₁, Mₖₗ] = δₖₗ φ(Eᵢⱼ)₀ + δⱼₖ φ(Eᵢₗ)₀ - δₗᵢ φ(Eₖⱼ)₀ + δᵢⱼ δₖₗ - n δⱼₖ δₗᵢ` at the critical
  level. On the vacuum, the commutator of `φ(Eᵢⱼ)₁` with `tr (M ^ (m + 1))` is then
  `∑_{a + b = m} (∑ₚ (M ^ a)ₚⱼ (M ^ b)ᵢₚ - (M ^ m)ᵢⱼ - (M ^ a)ᵢⱼ tr (M ^ b) + tr (M ^ a) (M ^ b)ᵢⱼ)`
  and vanishes by the relation for the traces of the powers of a Manin matrix
  (`Matrix.IsManin.sum_antidiagonal_pow_apply_mul_trace_sub`).

The commutators of the modes of index `1` and `r + 1` are the modes of index `r + 2` of the
commutators in `gl n`, that is of the trace-zero matrices. Up to the factor `n`, only the modes of
the identity matrix remain, and these kill all the vectors `(M ^ m)ᵢⱼ |0⟩`.

This computation only uses the commutation relations, so it takes place in an associative algebra
acting on a module.

## Main definitions

* `TauCeti.CurrentAlgebra.translationCurrentMatrix`: the matrix `T + E₋₁` over `End V`.
* `TauCeti.CurrentAlgebra.traceSugawaraVacuum`: the state `Sₘ = tr ((T + E₋₁) ^ m) |0⟩`.

## Main results

* `TauCeti.CurrentAlgebra.isManin_translationCurrentMatrix`: `T + E₋₁` is a Manin matrix.
* `TauCeti.CurrentAlgebra.traceSugawaraVacuum_zero`,
  `TauCeti.CurrentAlgebra.traceSugawaraVacuum_one`,
  `TauCeti.CurrentAlgebra.traceSugawaraVacuum_two`: the states `S₀ = n |0⟩`, `S₁ = φ(1)₋₁ |0⟩` and
  `S₂ = φ(1)₋₂ |0⟩ + ∑ᵢⱼ φ(Eᵢⱼ)₋₁ φ(Eⱼᵢ)₋₁ |0⟩`.
* `TauCeti.CurrentAlgebra.traceSugawaraVacuum_mem_eigenspace_vacuumDegreeOperator`: `Sₘ` has
  conformal weight `m`.
* `TauCeti.CurrentAlgebra.traceSugawaraVacuum_mem_vacuumDegreePiece`: over a field, `Sₘ`
  lies in the degree `m` piece of the vacuum module.
* `TauCeti.CurrentAlgebra.hasVacuumSymbol_traceSugawaraVacuum`: over a field, the symbol of `Sₘ` in
  degree `m` is the trace of the `m`-th power of the matrix of the `φ(Eᵢⱼ)` over `S(L)`, evaluated
  at the origin of the arcs of `L*`.
* `TauCeti.CurrentAlgebra.ncoeff_zero_currentField_traceSugawaraVacuum_eq_zero`: the zeroth modes
  kill `Sₘ`, at every level.
* `TauCeti.CurrentAlgebra.ncoeff_currentField_traceSugawaraVacuum_eq_zero`: all nonnegative modes
  kill `Sₘ`, at the critical level, if the vacuum module is torsion-free.
* `TauCeti.CurrentAlgebra.traceSugawaraVacuum_mem_center`: `Sₘ` lies in the center of the affine
  vertex algebra at the critical level, if `φ` is surjective and the vacuum module is torsion-free.

## References

* A. Chervov, D. Talalaev, *Quantum spectral curves, quantum integrable systems and the geometric
  Langlands correspondence*, arXiv:hep-th/0604128, for the Segal--Sugawara vectors of `gl n` which
  come from the matrix `T + E₋₁`.
* A. Chervov, A. Molev, *On higher-order Sugawara operators*, Int. Math. Res. Not. IMRN 2009,
  1612–1635, for the states `tr ((T + E₋₁) ^ m) |0⟩`.
* A. Molev, *Sugawara Operators for Classical Lie Algebras*, Mathematical Surveys and Monographs
  229, American Mathematical Society, 2018.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, §3.3, for the center of the affine vertex
  algebra and its identification with the `L[[t]]`-invariants.
-/

public section

noncomputable section

open scoped TensorProduct LaurentSeries VertexOperator
open Finset Matrix LieAlgebra
open LieAlgebra.ofTwoCocycle (envelopingι)

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

/-! ### The invariance computation in an associative algebra -/

section Abstract

variable {A W n : Type*} [Ring A] [AddCommGroup W] [Module A W] [Fintype n] [DecidableEq n]
  {M : Matrix n n A} {e₀ e₁ : n → n → A} {v : W}

/-- The elements `e₀ i j` commute with the entries of `M` like the zeroth modes of the matrix units
with those of `T + E₋₁`, and kill the vector `v`. -/
private structure IsZerothModes (M : Matrix n n A) (e₀ : n → n → A) (v : W) : Prop where
  mul_sub_mul : ∀ i j k l, e₀ i j * M k l - M k l * e₀ i j =
    (if j = k then M i l else 0) - if l = i then M k j else 0
  smul_eq_zero : ∀ i j, e₀ i j • v = 0

/-- The elements `e₀ i j` and `e₁ i j` commute with the entries of `M` like the zeroth and first
modes of the matrix units with those of `T + E₋₁` at the critical level, and kill the vector `v`. -/
private structure IsCriticalModes (M : Matrix n n A) (e₀ e₁ : n → n → A) (v : W) : Prop where
  zeroth : IsZerothModes M e₀ v
  mul_sub_mul : ∀ i j k l, e₁ i j * M k l - M k l * e₁ i j =
    (if k = l then e₀ i j else 0) +
      ((if j = k then e₀ i l else 0) - if l = i then e₀ k j else 0) +
      ((if i = j then if k = l then 1 else 0 else 0) -
        if j = k then if l = i then (Fintype.card n : A) else 0 else 0)
  smul_eq_zero : ∀ i j, e₁ i j • v = 0

/-- The commutator relations of `e₀ i j` with `M`, evaluated on a vector killed by the `e₀ i j`. -/
private theorem smul_pow_apply_smul
    (h₀ : IsZerothModes M e₀ v) (b : ℕ) (i j k l : n) :
    e₀ i j • (M ^ b) k l • v =
      (if j = k then (M ^ b) i l • v else 0) - if l = i then (M ^ b) k j • v else 0 := by
  have h := congrArg (· • v) (mul_pow_apply_sub_pow_apply_mul (h₀.mul_sub_mul i j) b k l)
  simpa [sub_smul, mul_smul, h₀.smul_eq_zero, ite_smul] using h

/-- One summand of the commutator of `e₁ i j` with a power of `M`, evaluated on `v`. -/
private theorem sum_commutator_smul_pow_apply_smul
    (h : IsCriticalModes M e₀ e₁ v) (b : ℕ) (i j k p : n) :
    ∑ l, (e₁ i j * M k l - M k l * e₁ i j) • (M ^ b) l p • v =
      (if j = k then (M ^ b) i p • v else 0) - (if p = i then (M ^ b) k j • v else 0) -
        (if j = k then if p = i then trace (M ^ b) • v else 0 else 0) +
        if p = k then (M ^ b) i j • v else 0 := by
  have htr : ∑ x, (M ^ b) x x • v = trace (M ^ b) • v := by simp [trace, sum_smul]
  simp only [h.mul_sub_mul, add_smul, sub_smul, ite_smul, zero_smul, one_smul, sum_add_distrib,
    sum_sub_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ite_true, smul_pow_apply_smul h.zeroth,
    sum_ite_irrel, sum_const_zero, sum_const, card_univ, Nat.cast_smul_eq_nsmul, htr,
    eq_comm (a := j) (b := i)]
  split_ifs <;> abel

/-- The elements `e₀ i j` kill the vectors `tr (M ^ m) v`. -/
private theorem smul_trace_pow_smul_eq_zero
    (h₀ : IsZerothModes M e₀ v) (m : ℕ) (i j : n) : e₀ i j • trace (M ^ m) • v = 0 := by
  simp [trace, sum_smul, smul_sum, smul_pow_apply_smul h₀]

/-- **The critical cancellation.** The elements `e₁ i j` kill the vectors `tr (M ^ m) v` for a Manin
matrix `M` whose commutators with `e₀` and `e₁` are those of the zeroth and first modes of the
matrix units at the critical level. -/
private theorem smul_trace_pow_smul_eq_zero_of_isManin (hM : M.IsManin)
    (h : IsCriticalModes M e₀ e₁ v) (m : ℕ) (i j : n) :
    e₁ i j • trace (M ^ m) • v = 0 := by
  obtain _ | m := m
  · simp [Nat.cast_smul_eq_nsmul, smul_comm (e₁ i j), h.smul_eq_zero]
  set X := scalar n (e₁ i j)
  -- The commutator of `e₁ i j` with the trace, as a sum over the position of the commutator.
  have hcomm : e₁ i j • trace (M ^ (m + 1)) • v =
      ∑ p ∈ antidiagonal m, trace (M ^ p.1 * (X * M - M * X) * M ^ p.2) • v := by
    have htr : trace (X * M ^ (m + 1) - M ^ (m + 1) * X) =
        e₁ i j * trace (M ^ (m + 1)) - trace (M ^ (m + 1)) * e₁ i j := by
      simp [X, trace, mul_sum, sum_mul]
    rw [← sum_smul, ← trace_sum, ← Associative.mul_pow_succ_sub_pow_succ_mul, htr]
    simp [sub_smul, mul_smul, h.smul_eq_zero]
  have hterm (a b : ℕ) : trace (M ^ a * (X * M - M * X) * M ^ b) • v =
      (∑ p, (M ^ a) p j * (M ^ b) i p - (M ^ (a + b)) i j - (M ^ a) i j * trace (M ^ b) +
        trace (M ^ a) * (M ^ b) i j) • v := by
    have hX (k l : n) : (X * M - M * X) k l = e₁ i j * M k l - M k l * e₁ i j := by
      simp [X]
    have hexp : trace (M ^ a * (X * M - M * X) * M ^ b) • v =
        ∑ p, ∑ k, (M ^ a) p k • ∑ l, (e₁ i j * M k l - M k l * e₁ i j) • (M ^ b) l p • v := by
      simp only [trace, diag_apply, Matrix.mul_assoc, Matrix.mul_apply (M := M ^ a),
        Matrix.mul_apply (N := M ^ b), hX, sum_smul, mul_smul]
    simp only [hexp, sum_commutator_smul_pow_apply_smul h, smul_add, smul_sub, smul_ite,
      smul_zero, sum_add_distrib, sum_sub_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq,
      sum_ite_eq', mem_univ, ite_true]
    rw [pow_add, Matrix.mul_apply (M := M ^ a) (N := M ^ b)]
    simp only [trace, diag_apply, add_smul, sub_smul, sum_smul, sum_mul, mul_smul]
  have hflip : ∑ p ∈ antidiagonal m, trace (M ^ p.1) * (M ^ p.2) i j =
      ∑ p ∈ antidiagonal m, trace (M ^ p.2) * (M ^ p.1) i j :=
    (Nat.sum_antidiagonal_swap (f := fun p ↦ trace (M ^ p.1) * (M ^ p.2) i j)).symm
  have hzero := hM.sum_antidiagonal_pow_apply_mul_trace_sub m i j
  have hpow : ∑ p ∈ antidiagonal m, (M ^ (p.1 + p.2)) i j = ∑ _p ∈ antidiagonal m, (M ^ m) i j :=
    sum_congr rfl fun p hp ↦ by rw [mem_antidiagonal.1 hp]
  rw [hcomm, sum_congr rfl fun p _ ↦ hterm p.1 p.2, ← sum_smul]
  convert zero_smul A v
  simp only [sum_add_distrib, sum_sub_distrib] at hzero ⊢
  linear_combination (norm := abel) hflip - hpow - hzero

end Abstract

/-! ### Affine modes and a derivation in an associative algebra -/

section Modes

variable {R L A W n : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]
  [AddCommGroup W] [Module A W] [Fintype n] [DecidableEq n]
  {Φ : LinearMap.BilinForm R L} {a : R} {φ : Matrix n n R →ₗ⁅R⁆ L}
  {x : ℤ → L →ₗ[R] A} {T : A} {M : Matrix n n A} {v : W}

/-- The commutation relations of the affine modes `x r y = yᵣ` at the central value `a` with each
other and with the derivation `T`, for the matrix `M = T + E₋₁` of a morphism `φ : gl n → L`. -/
private structure IsAffineModes (Φ : LinearMap.BilinForm R L) (a : R) (φ : Matrix n n R →ₗ⁅R⁆ L)
    (x : ℤ → L →ₗ[R] A) (T : A) (M : Matrix n n A) : Prop where
  mul_sub_mul : ∀ y z r s, x r y * x s z - x s z * x r y =
    x (r + s) ⁅y, z⁆ + algebraMap R A (if r + s = 0 then a * s * Φ y z else 0)
  mul_translation_sub : ∀ y r, x r y * T - T * x r y = (r : R) • x (r - 1) y
  matrix_apply : ∀ i j, M i j = (if i = j then T else 0) + x (-1) (φ (single i j 1))

/-- The commutator of a mode with an entry of `T + E₋₁`. -/
private theorem mode_mul_apply_sub
    (h : IsAffineModes Φ a φ x T M) (y : L) (r : ℤ) (k l : n) :
    x r y * M k l - M k l * x r y =
      (if k = l then (r : R) • x (r - 1) y else 0) + x (r - 1) ⁅y, φ (single k l 1)⁆ -
        algebraMap R A (if r = 1 then a * Φ y (φ (single k l 1)) else 0) := by
  have hx := h.mul_sub_mul y (φ (single k l 1)) r (-1)
  have hT : x r y * (if k = l then T else 0) - (if k = l then T else 0) * x r y =
      if k = l then (r : R) • x (r - 1) y else 0 := by
    split_ifs <;> simp [h.mul_translation_sub]
  have hΦ : (if r + -1 = 0 then a * ((-1 : ℤ) : R) * Φ y (φ (single k l 1)) else 0) =
      -if r = 1 then a * Φ y (φ (single k l 1)) else 0 := by
    simp only [add_neg_eq_zero]
    split_ifs <;> simp
  rw [hΦ, map_neg, ← sub_eq_add_neg r 1] at hx
  simp only [h.matrix_apply, mul_add, add_mul]
  linear_combination (norm := abel) hx + hT

/-- A mode of the bracket of two matrix units. -/
private theorem mode_lie_single_single (i j k l : n) (r : ℤ) :
    x r ⁅φ (single i j 1), φ (single k l 1)⁆ =
      (if j = k then x r (φ (single i l 1)) else 0) -
        if l = i then x r (φ (single k j 1)) else 0 := by
  simp only [← LieHom.map_lie, lie_single_single, mul_one, map_sub, apply_ite φ, apply_ite (x r),
    map_zero]

/-- The matrix `T + E₋₁` is a Manin matrix. -/
private theorem isManin_of_modes
    (h : IsAffineModes Φ a φ x T M) : M.IsManin := by
  have hM (i j k l : n) : M i j * M k l - M k l * M i j =
      ((if i = j then x (-2) (φ (single k l 1)) else 0) -
        if k = l then x (-2) (φ (single i j 1)) else 0) +
        ((if j = k then x (-2) (φ (single i l 1)) else 0) -
          if l = i then x (-2) (φ (single k j 1)) else 0) := by
    have hx : x (-1) (φ (single i j 1)) * M k l - M k l * x (-1) (φ (single i j 1)) =
        -(if k = l then x (-2) (φ (single i j 1)) else 0) +
          ((if j = k then x (-2) (φ (single i l 1)) else 0) -
            if l = i then x (-2) (φ (single k j 1)) else 0) := by
      rw [mode_mul_apply_sub h, mode_lie_single_single,
        ite_eq_right (show ¬(-1 : ℤ) = 1 by decide)]
      split_ifs <;> simp
    have hT : (if i = j then T else 0) * M k l - M k l * (if i = j then T else 0) =
        if i = j then x (-2) (φ (single k l 1)) else 0 := by
      have h' := h.mul_translation_sub (φ (single k l 1)) (-1)
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, Int.reduceNeg, Int.reduceSub]
        at h'
      split_ifs
      · rw [h.matrix_apply k l]
        split_ifs <;> linear_combination (norm := noncomm_ring) -h'
      · simp
    rw [h.matrix_apply i j, add_mul, mul_add]
    linear_combination (norm := abel) hx + hT
  refine ⟨fun i k j ↦ ?_, fun i j k l ↦ ?_⟩
  · rw [commute_iff_eq, ← sub_eq_zero, hM]
    simp only [eq_comm (a := j)]
    abel
  · rw [hM, hM]
    simp only [eq_comm (a := j), eq_comm (a := l)]
    abel

/-- The zeroth modes of the matrix units act on `T + E₋₁` by the commutator of matrix units. -/
private theorem mode_zero_mul_apply_sub
    (h : IsAffineModes Φ a φ x T M) (i j k l : n) :
    x 0 (φ (single i j 1)) * M k l - M k l * x 0 (φ (single i j 1)) =
      (if j = k then M i l else 0) - if l = i then M k j else 0 := by
  rw [mode_mul_apply_sub h, mode_lie_single_single]
  simp only [h.matrix_apply, eq_comm (a := i) (b := l), eq_comm (a := k) (b := j)]
  by_cases hjk : j = k <;> by_cases hli : l = i <;> simp [hjk, hli]

/-! From here on the central value is critical for `gl n`. -/

variable (hlevel : ∀ X Y, a * Φ (φ X) (φ Y) = Fintype.card n * trace (X * Y) - trace X * trace Y)

include hlevel in
/-- The first modes of the matrix units act on `T + E₋₁` at the critical level. -/
private theorem mode_one_mul_apply_sub
    (h : IsAffineModes Φ a φ x T M)
    (i j k l : n) :
    x 1 (φ (single i j 1)) * M k l - M k l * x 1 (φ (single i j 1)) =
      (if k = l then x 0 (φ (single i j 1)) else 0) +
        ((if j = k then x 0 (φ (single i l 1)) else 0) -
          if l = i then x 0 (φ (single k j 1)) else 0) +
        ((if i = j then if k = l then 1 else 0 else 0) -
          if j = k then if l = i then (Fintype.card n : A) else 0 else 0) := by
  have htr (p q : n) : trace (single p q (1 : R)) = if p = q then 1 else 0 := by
    split_ifs with h
    · rw [h, trace_single_eq_same]
    · exact trace_single_eq_of_ne p q 1 h
  rw [mode_mul_apply_sub h, mode_lie_single_single]
  simp only [ite_true, hlevel, htr, trace_single_mul, single_apply, Int.cast_one, one_smul,
    sub_self, eq_comm (a := k) (b := j), ite_and]
  split_ifs <;> simp [sub_eq_add_neg, add_assoc]

/-- A scalar multiple of a mode acts on `W` through the structure map of `A`. -/
private theorem mode_smul_smul (r : ℤ) (c : R) (X : Matrix n n R) (w : W) :
    x r (φ (c • X)) • w = algebraMap R A c • x r (φ X) • w := by
  rw [map_smul, map_smul, Algebra.smul_def, mul_smul]

/-- A vector killed by a mode of every matrix unit is killed by that mode of every matrix. -/
private theorem mode_smul_eq_zero_of_single {w : W} {r : ℤ}
    (h : ∀ i j, x r (φ (single i j 1)) • w = 0) (X : Matrix n n R) : x r (φ X) • w = 0 := by
  have hX : X = ∑ i, ∑ j, X i j • single i j (1 : R) := by
    simpa [smul_single] using matrix_eq_sum_single X
  rw [hX]
  simp only [map_sum, sum_smul, mode_smul_smul, h, smul_zero, sum_const_zero]

/-- A vector killed by a mode of every commutator is killed by that mode of every trace-zero
matrix. -/
private theorem mode_smul_eq_zero_of_trace_eq_zero {w : W} {r : ℤ}
    (h : ∀ Y Z : Matrix n n R, x r (φ ⁅Y, Z⁆) • w = 0) {X : Matrix n n R} (hX : trace X = 0) :
    x r (φ X) • w = 0 := by
  let N : Submodule R (Matrix n n R) :=
    { carrier := {Y | x r (φ Y) • w = 0}
      zero_mem' := by simp
      add_mem' := fun hY hZ ↦ by
        rw [Set.mem_ofPred_eq] at hY hZ ⊢
        rw [map_add, map_add, add_smul, hY, hZ, add_zero]
      smul_mem' := fun c Y hY ↦ by
        rw [Set.mem_ofPred_eq] at hY ⊢
        rw [mode_smul_smul, hY, smul_zero] }
  refine mem_of_trace_eq_zero_of_single_mem (N := N) (fun {p q} hpq c ↦ ?_) (fun p q c ↦ ?_) hX
  · rw [← lie_single_self_single_of_ne hpq c]
    exact h _ _
  · rw [← lie_single_single_eq_sub p q c]
    exact h _ _

include hlevel in
/-- The nonnegative modes of the identity matrix kill the entries of the powers of `T + E₋₁`,
applied to `v`. -/
private theorem mode_one_matrix_smul_pow_apply_smul
    (h : IsAffineModes Φ a φ x T M)
    (hv : ∀ y r, 0 ≤ r → x r y • v = 0) (b : ℕ) {r : ℤ} (hr : 0 ≤ r) (k l : n) :
    x r (φ 1) • (M ^ b) k l • v = 0 := by
  induction b generalizing r k with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp [hv _ _ hr]
  | succ b ih =>
    -- The commutator with an entry of `T + E₋₁` only involves the previous mode of the identity.
    have hcomm (p : n) : x r (φ 1) * M k p = M k p * x r (φ 1) +
        if k = p then (r : R) • x (r - 1) (φ 1) else 0 := by
      rw [← sub_eq_iff_eq_add', mode_mul_apply_sub h, hlevel, ← LieHom.map_lie, Ring.lie_def]
      simp [Matrix.trace_one]
    have hprev (p : n) : ((r : R) • x (r - 1) (φ 1)) • (M ^ b) p l • v = 0 := by
      obtain rfl | hr := hr.eq_or_lt
      · simp
      · rw [Algebra.smul_def, mul_smul, ih (by lia), smul_zero]
    simp only [pow_succ', Matrix.mul_apply, sum_smul, smul_sum, mul_smul]
    refine sum_eq_zero fun p _ ↦ ?_
    rw [← mul_smul, hcomm]
    simp only [add_smul, mul_smul, ih hr, smul_zero, zero_add, ite_smul, hprev, zero_smul, ite_self]

include hlevel in
/-- The nonnegative modes kill the vectors `tr ((T + E₋₁) ^ m) v`. -/
private theorem mode_smul_trace_pow_smul_eq_zero [HasUniqueDiv W]
    (h : IsAffineModes Φ a φ x T M)
    (hv : ∀ y r, 0 ≤ r → x r y • v = 0) (m r : ℕ) (X : Matrix n n R) :
    x r (φ X) • trace (M ^ m) • v = 0 := by
  have hv' (r : ℕ) (i j : n) : x r (φ (single i j 1)) • v = 0 := hv _ _ (Int.natCast_nonneg r)
  have hzeroth : IsZerothModes M (fun i j ↦ x 0 (φ (single i j 1))) v :=
    ⟨mode_zero_mul_apply_sub h, hv' 0⟩
  have h₀ (X : Matrix n n R) : x 0 (φ X) • trace (M ^ m) • v = 0 :=
    mode_smul_eq_zero_of_single (smul_trace_pow_smul_eq_zero hzeroth m) X
  have h₁ (X : Matrix n n R) : x 1 (φ X) • trace (M ^ m) • v = 0 :=
    mode_smul_eq_zero_of_single (smul_trace_pow_smul_eq_zero_of_isManin
      (isManin_of_modes h) ⟨hzeroth, mode_one_mul_apply_sub hlevel h, hv' 1⟩ m) X
  obtain hn | hn := isEmpty_or_nonempty n
  · simp [trace]
  induction r using Nat.twoStepInduction generalizing X with
  | zero => exact h₀ X
  | one => exact h₁ X
  | more r _ ih =>
    -- The mode `r + 2` of a commutator is a commutator of modes `1` and `r + 1`.
    have hlie (Y Z : Matrix n n R) :
        x (r + 2 : ℕ) (φ ⁅Y, Z⁆) • trace (M ^ m) • v = 0 := by
      have hsum : (1 + (r + 1 : ℕ) : ℤ) = (r + 2 : ℕ) := by lia
      have hne : ((r + 2 : ℕ) : ℤ) ≠ 0 := by lia
      have hx := h.mul_sub_mul (φ Y) (φ Z) 1 (r + 1 : ℕ)
      simp only [hsum, hne, ite_false, map_zero, add_zero] at hx
      rw [LieHom.map_lie, ← hx]
      simp only [sub_smul, mul_smul, h₁, ih, smul_zero, sub_zero]
    -- Up to the factor `card n`, every matrix is a trace-zero matrix plus a scalar matrix.
    have hone : x (r + 2 : ℕ) (φ 1) • trace (M ^ m) • v = 0 := by
      simp only [trace, diag_apply, sum_smul, smul_sum]
      exact sum_eq_zero fun k _ ↦
        mode_one_matrix_smul_pow_apply_smul hlevel h hv m (Int.natCast_nonneg _) k k
    have hX := mode_smul_eq_zero_of_trace_eq_zero hlie
      (X := (Fintype.card n : R) • X - trace X • 1) (by simp [mul_comm])
    simp only [map_sub, sub_smul, mode_smul_smul, hone, smul_zero, sub_zero, map_natCast] at hX
    rw [Nat.cast_smul_eq_nsmul] at hX
    exact (nsmul_eq_zero_iff_right Fintype.card_ne_zero).1 hX

end Modes

/-! ### The trace states of the vacuum module -/

section Affine

variable {R L n : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Fintype n] [DecidableEq n]
variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)
  (φ : Matrix n n R →ₗ⁅R⁆ L)

local notation "J" => currentField (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a)
  (Iff.mpr (isSmooth_envelopingAction_iff Φ hΦ hΦs a)
    (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0))

/-- The matrix `T + E₋₁` over the endomorphisms of the vacuum module, for a morphism of Lie algebras
`φ : gl n → L`. Its entries are `δᵢⱼ T + φ(Eᵢⱼ)₋₁`, where `T` is the translation operator. -/
def translationCurrentMatrix : Matrix n n (Module.End R (VacuumModule Φ hΦ hΦs a)) :=
  of fun i j ↦ (if i = j then vacuumTranslation Φ hΦ hΦs a else 0) + (J (φ (single i j 1)))[[-1]]

local notation "𝓜" => translationCurrentMatrix Φ hΦ hΦs a φ

/-- The **trace states** `Sₘ = tr ((T + E₋₁) ^ m) |0⟩` of the vacuum module, for a morphism of Lie
algebras `φ : gl n → L`. If the vacuum module is torsion-free, for instance over a `ℚ`-algebra, then
at the critical level of `gl n` they are killed by the nonnegative modes of the image of `φ`
(`ncoeff_currentField_traceSugawaraVacuum_eq_zero`), so they are Segal--Sugawara states if `φ` is
surjective. -/
def traceSugawaraVacuum (m : ℕ) : VacuumModule Φ hΦ hΦs a :=
  trace (𝓜 ^ m) (vacuum Φ hΦ hΦs a)

variable {Φ hΦ hΦs a}

/-- The entries of `T + E₋₁` are `δᵢⱼ T + φ(Eᵢⱼ)₋₁`. -/
theorem translationCurrentMatrix_apply (i j : n) :
    𝓜 i j = (if i = j then vacuumTranslation Φ hΦ hΦs a else 0) +
      (J (φ (single i j 1)))[[-1]] := by
  rw [translationCurrentMatrix, of_apply]

/-- The trace states are the traces of the powers of `T + E₋₁`, applied to the vacuum. -/
theorem traceSugawaraVacuum_def (m : ℕ) :
    traceSugawaraVacuum Φ hΦ hΦs a φ m = trace (𝓜 ^ m) (vacuum Φ hΦ hΦs a) :=
  (rfl)

/-- The modes of the currents on the vacuum module, as linear maps on `L`. -/
private def mode (r : ℤ) : L →ₗ[R] Module.End R (VacuumModule Φ hΦ hΦs a) :=
  envelopingAction Φ hΦ hΦs a ∘ₗ TensorProduct.mk R R⸨X⸩ L (HahnSeries.single r 1)

/-- The mode of index `r` is the coefficient of index `r` of the current field. -/
private theorem mode_apply (r : ℤ) (y : L) :
    mode (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) r y = (J y)[[r]] := by
  simp [mode]

/-- The commutator formula for the modes on the vacuum module. -/
private theorem mode_mul_sub_mul (y z : L) (r s : ℤ) :
    mode (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) r y * mode s z - mode s z * mode r y =
      mode (r + s) ⁅y, z⁆ + algebraMap R (Module.End R (VacuumModule Φ hΦ hΦs a))
        (if r + s = 0 then a * s * Φ y z else 0) := by
  simp only [mode_apply]
  exact ncoeff_currentField_mul_sub_mul Φ a _ (envelopingAction_mul_sub_mul Φ hΦ hΦs a) y z r s

/-- The commutator of a mode with the translation operator. -/
private theorem mode_mul_vacuumTranslation_sub (y : L) (r : ℤ) :
    mode (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) r y * vacuumTranslation Φ hΦ hΦs a -
      vacuumTranslation Φ hΦ hΦs a * mode r y = (r : R) • mode (r - 1) y := by
  simp only [mode_apply]
  have h := lie_vacuumTranslation_ncoeff_currentField (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) y r
  rw [Ring.lie_def] at h
  rw [← neg_sub, h, neg_neg]

/-- The entries of `T + E₋₁` in terms of `mode`. -/
private theorem translationCurrentMatrix_apply_eq_mode (i j : n) :
    𝓜 i j = (if i = j then vacuumTranslation Φ hΦ hΦs a else 0) + mode (-1) (φ (single i j 1)) := by
  rw [translationCurrentMatrix_apply, mode_apply]

/-- The modes of the currents satisfy the commutation relations of affine modes. -/
private theorem isAffineModes_mode :
    IsAffineModes Φ a φ (mode (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a))
      (vacuumTranslation Φ hΦ hΦs a) 𝓜 where
  mul_sub_mul := mode_mul_sub_mul
  mul_translation_sub := mode_mul_vacuumTranslation_sub
  matrix_apply := translationCurrentMatrix_apply_eq_mode φ

/-- **The matrix `T + E₋₁` is a Manin matrix**, at every level. -/
theorem isManin_translationCurrentMatrix : IsManin 𝓜 :=
  isManin_of_modes (isAffineModes_mode φ)

/-- **The zeroth modes of the image of `φ` kill the trace states**, at every level. -/
theorem ncoeff_zero_currentField_traceSugawaraVacuum_eq_zero (m : ℕ) (X : Matrix n n R) :
    ((J (φ X))[[0]]) (traceSugawaraVacuum Φ hΦ hΦs a φ m) = 0 := by
  have h₀ := mode_zero_mul_apply_sub (isAffineModes_mode (hΦ := hΦ) (hΦs := hΦs) (a := a) φ)
  have hv (i j : n) : mode (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) 0 (φ (single i j 1)) •
      vacuum Φ hΦ hΦs a = 0 := by
    rw [Module.End.smul_def, mode_apply, ncoeff_currentField_vacuum_eq_zero _ le_rfl]
  have h := mode_smul_eq_zero_of_single (smul_trace_pow_smul_eq_zero ⟨h₀, hv⟩ m) X
  rwa [Module.End.smul_def, Module.End.smul_def, mode_apply, ← traceSugawaraVacuum_def] at h

variable {φ}

/-- **The trace states are singular at the critical level**: if the vacuum module is torsion-free
(for instance over a `ℚ`-algebra) and `a Φ(φ X, φ Y) = n tr (X Y) - tr X tr Y`, then the nonnegative
modes of the image of `φ` kill the states `Sₘ`. -/
theorem ncoeff_currentField_traceSugawaraVacuum_eq_zero [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]
    (hlevel : ∀ X Y, a * Φ (φ X) (φ Y) = Fintype.card n * trace (X * Y) - trace X * trace Y)
    (m : ℕ) (X : Matrix n n R) {r : ℤ} (hr : 0 ≤ r) :
    ((J (φ X))[[r]]) (traceSugawaraVacuum Φ hΦ hΦs a φ m) = 0 := by
  lift r to ℕ using hr
  have h := mode_smul_trace_pow_smul_eq_zero hlevel (isAffineModes_mode φ)
    (v := vacuum Φ hΦ hΦs a) (fun y s hs ↦ by
      rw [Module.End.smul_def, mode_apply, ncoeff_currentField_vacuum_eq_zero _ hs]) m r X
  rwa [Module.End.smul_def, Module.End.smul_def, mode_apply, ← traceSugawaraVacuum_def] at h

/-- **Higher Segal--Sugawara states**: if the vacuum module is torsion-free (for instance over a
`ℚ`-algebra), `φ : gl n → L` is surjective and `a Φ(φ X, φ Y) = n tr (X Y) - tr X tr Y`, then the
states `Sₘ` lie in the center of the affine vertex algebra of `L`. -/
theorem traceSugawaraVacuum_mem_center [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]
    (hφ : Function.Surjective φ)
    (hlevel : ∀ X Y, a * Φ (φ X) (φ Y) = Fintype.card n * trace (X * Y) - trace X * trace Y)
    (m : ℕ) :
    traceSugawaraVacuum Φ hΦ hΦs a φ m ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center := by
  rw [mem_center_vacuumFormalVertexAxioms_iff_forall_ncoeff_currentField_apply_eq_zero]
  intro y r hr
  obtain ⟨X, rfl⟩ := hφ y
  exact ncoeff_currentField_traceSugawaraVacuum_eq_zero hlevel m X hr

variable (φ)

/-- The state `S₀` is `n |0⟩`. -/
@[simp]
theorem traceSugawaraVacuum_zero :
    traceSugawaraVacuum Φ hΦ hΦs a φ 0 = (Fintype.card n : R) • vacuum Φ hΦ hΦs a := by
  rw [traceSugawaraVacuum_def, pow_zero, trace_one, natCast_apply_eq_smul,
    Nat.cast_smul_eq_nsmul]

/-- The entries of `T + E₋₁` act on the vacuum by the currents, because `T |0⟩ = 0`. -/
@[simp]
theorem translationCurrentMatrix_apply_vacuum (i j : n) :
    𝓜 i j (vacuum Φ hΦ hΦs a) = ((J (φ (single i j 1)))[[-1]]) (vacuum Φ hΦ hΦs a) := by
  rw [translationCurrentMatrix_apply, LinearMap.add_apply]
  split_ifs <;> simp

/-- The state `S₁` is the generating state `φ(1)₋₁ |0⟩` of the identity matrix. -/
theorem traceSugawaraVacuum_one :
    traceSugawaraVacuum Φ hΦ hΦs a φ 1 = ((J (φ 1))[[-1]]) (vacuum Φ hΦ hΦs a) := by
  have h1 : (1 : Matrix n n R) = ∑ i, single i i 1 := by
    simp [← diagonal_one, sum_single_eq_diagonal]
  rw [traceSugawaraVacuum_def, pow_one, ← mode_apply, h1]
  simp only [trace, map_sum, LinearMap.sum_apply, diag_apply, translationCurrentMatrix_apply_vacuum,
    mode_apply]

/-- The state `S₂` is `φ(1)₋₂ |0⟩ + ∑ᵢⱼ φ(Eᵢⱼ)₋₁ φ(Eⱼᵢ)₋₁ |0⟩`. -/
theorem traceSugawaraVacuum_two :
    traceSugawaraVacuum Φ hΦ hΦs a φ 2 = ((J (φ 1))[[-2]]) (vacuum Φ hΦ hΦs a) +
      ∑ i, ∑ j, ((J (φ (single i j 1)))[[-1]])
        (((J (φ (single j i 1)))[[-1]]) (vacuum Φ hΦ hΦs a)) := by
  have hT : ((J (φ 1))[[-2]]) (vacuum Φ hΦ hΦs a) =
      ∑ i, vacuumTranslation Φ hΦ hΦs a (((J (φ (single i i 1)))[[-1]]) (vacuum Φ hΦ hΦs a)) := by
    have h := pow_vacuumTranslation_ncoeff_currentField_vacuum (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs)
      (a := a) (φ 1) 1
    rw [show (-((1 : ℕ) : ℤ) - 1) = -2 by norm_num, pow_one, Nat.factorial_one, Nat.cast_one,
      one_smul] at h
    rw [← h, ← map_sum, ← traceSugawaraVacuum_one, traceSugawaraVacuum_def, pow_one]
    simp only [trace, LinearMap.sum_apply, diag_apply, translationCurrentMatrix_apply_vacuum]
  simp only [traceSugawaraVacuum_def, sq, trace, diag_apply, Matrix.mul_apply, LinearMap.sum_apply,
    mul_apply_eq_comp, translationCurrentMatrix_apply_vacuum, hT, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [translationCurrentMatrix_apply, LinearMap.add_apply, sum_add_distrib,
    DFunLike.ite_apply, LinearMap.zero_apply, sum_ite_eq, mem_univ, ↓reduceIte]

/-- A family of submodules `S d` contains the states `Sₘ ∈ S m` if it contains the vacuum in `S 0`,
and the translation and the current modes of index `-1` map `S d` to `S (d + 1)`. -/
private theorem traceSugawaraVacuum_mem_of_forall_mem
    (S : ℕ → Submodule R (VacuumModule Φ hΦ hΦs a)) (h₀ : vacuum Φ hΦ hΦs a ∈ S 0)
    (hT : ∀ d, ∀ v ∈ S d, vacuumTranslation Φ hΦ hΦs a v ∈ S (d + 1))
    (hJ : ∀ x d, ∀ v ∈ S d, ((J x)[[-1]]) v ∈ S (d + 1)) (m : ℕ) :
    traceSugawaraVacuum Φ hΦ hΦs a φ m ∈ S m := by
  suffices h : ∀ i j, (𝓜 ^ m) i j (vacuum Φ hΦ hΦs a) ∈ S m by
    rw [traceSugawaraVacuum_def, trace, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ ↦ h i i
  induction m with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact h₀
    · exact Submodule.zero_mem _
  | succ m ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [translationCurrentMatrix_apply, mul_apply_eq_comp, LinearMap.add_apply]
    refine Submodule.add_mem _ ?_ (hJ _ _ _ (ih k j))
    split_ifs
    · exact hT _ _ (ih k j)
    · exact Submodule.zero_mem _

/-- **The state `Sₘ` has conformal weight `m`**, at every level. -/
theorem traceSugawaraVacuum_mem_eigenspace_vacuumDegreeOperator (m : ℕ) :
    traceSugawaraVacuum Φ hΦ hΦs a φ m ∈
      (vacuumDegreeOperator Φ hΦ hΦs a).eigenspace (m : R) := by
  refine traceSugawaraVacuum_mem_of_forall_mem φ
    (fun d ↦ (vacuumDegreeOperator Φ hΦ hΦs a).eigenspace (d : R)) ?_ (fun d v hv ↦ ?_)
    (fun x d v hv ↦ ?_) m
  · simpa only [Nat.cast_zero] using vacuum_mem_eigenspace_vacuumDegreeOperator
  · simpa only [Nat.cast_succ] using vacuumTranslation_mem_eigenspace_vacuumDegreeOperator hv
  · simpa [-ncoeff_currentField] using
      ncoeff_currentField_apply_mem_eigenspace_vacuumDegreeOperator x (-1) hv

end Affine

/-! ### Symbols of the trace states -/

section Symbol

open HasseSchmidtAlgebra

variable {K L n : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype n] [DecidableEq n]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}
  (φ : Matrix n n K →ₗ⁅K⁆ L)

/-- **The state `Sₘ` lies in the degree `m` piece of the vacuum module**, at every level and in
every characteristic. -/
theorem traceSugawaraVacuum_mem_vacuumDegreePiece (m : ℕ) :
    traceSugawaraVacuum Φ hΦ hΦs a φ m ∈ vacuumDegreePiece Φ hΦ hΦs a m := by
  refine traceSugawaraVacuum_mem_of_forall_mem φ (vacuumDegreePiece Φ hΦ hΦs a) ?_
    (fun _ _ hv ↦ vacuumTranslation_mem_vacuumDegreePiece Φ hΦ hΦs a hv) (fun x d v hv ↦ ?_) m
  · rw [vacuumDegreePiece_zero_eq_span]
    exact Submodule.mem_span_singleton_self _
  · simpa [add_comm] using envelopingι_single_smul_mem_vacuumDegreePiece Φ hΦ hΦs a 0 d x hv

/-- **Symbols of the powers of `T + E₋₁`.** The entries of `(T + E₋₁) ^ m`, applied to the vacuum,
have as symbols in degree `m` the entries of the `m`-th power of the matrix of the `φ(Eᵢⱼ)` over
`S(L)`, evaluated at the origin of the arcs of `L*`. The translation operator does not contribute,
since it preserves the filtration degree. -/
theorem hasVacuumSymbol_translationCurrentMatrix_pow_apply_vacuum (m : ℕ) (i j : n) :
    HasVacuumSymbol Φ hΦ hΦs a m
      ((translationCurrentMatrix Φ hΦ hΦs a φ ^ m) i j (vacuum Φ hΦ hΦs a))
      (jetCoord K ⊤ ((of (fun k l ↦ SymmetricAlgebra.ι K L (φ (single k l 1))) ^ m) i j) 0) := by
  induction m generalizing i with
  | zero =>
    obtain rfl | hij := eq_or_ne i j
    · simpa using HasVacuumSymbol.vacuum Φ hΦ hΦs a
    · simp [hij]
  | succ m ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, LinearMap.sum_apply,
      ← universalDerivation_apply, map_sum]
    refine .sum _ fun k _ ↦ ?_
    have hT : HasVacuumSymbol Φ hΦ hΦs a (m + 1)
        ((if i = k then vacuumTranslation Φ hΦ hΦs a else 0)
          ((translationCurrentMatrix Φ hΦ hΦs a φ ^ m) k j (vacuum Φ hΦ hΦs a))) 0 := by
      split_ifs
      · exact (ih k).translation.of_lt m.lt_succ_self
      · exact .zero Φ hΦ hΦs a _
    have hJ := (ih k).envelopingι_smul (φ (single i k 1)) (m := -1) (by norm_num)
    rw [add_comm] at hJ
    convert hT.add hJ using 1
    · simp [translationCurrentMatrix_apply, envelopingAction_apply]
    · simp

/-- **The symbol of the trace state `Sₘ`** in degree `m` is the trace of the `m`-th power of the
matrix of the `φ(Eᵢⱼ)` over `S(L)`, evaluated at the origin of the arcs of `L*`, at every level. -/
theorem hasVacuumSymbol_traceSugawaraVacuum (m : ℕ) :
    HasVacuumSymbol Φ hΦ hΦs a m (traceSugawaraVacuum Φ hΦ hΦs a φ m)
      (jetCoord K ⊤ (of (fun k l ↦ SymmetricAlgebra.ι K L (φ (single k l 1))) ^ m).trace 0) := by
  rw [traceSugawaraVacuum_def, trace, trace, LinearMap.sum_apply, ← universalDerivation_apply,
    map_sum]
  simp only [diag_apply, universalDerivation_apply]
  exact .sum _ fun i _ ↦ hasVacuumSymbol_translationCurrentMatrix_pow_apply_vacuum φ m i i

end Symbol

end TauCeti.CurrentAlgebra
