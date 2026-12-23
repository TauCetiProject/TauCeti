/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Wronskian

/-!
# The cofactor operator of a modular Wronskian

Let `F = (f₁, …, f_s)` be a family of holomorphic functions on `ℍ` and `k` an integral weight.
Appending a test function `y` as the **last** row of the modular Wronskian matrix gives the
`(s + 1)`-square determinant

`L_F y = det (∂_k^[j] g_i)_{i, j ≤ s}`,  where `g = (f₁, …, f_s, y)`,

whose columns are the changing-weight Serre iterates `∂_k^[j]` of `TauCeti.serreIter`. Expanding
along the last row writes `L_F` as a linear differential operator in the Serre iterates of `y`,

`L_F y = ∑_{l ≤ s} h_l · ∂_k^[l] y`,

where `h_l` is the signed minor obtained by deleting the last row and column `l`. Its leading
coefficient `h_s` is the modular Wronskian `W` of `F`, and `L_F` annihilates every `f_i`, since
the matrix then has two equal rows. If `F` is a vector-valued modular form of weight `k` with
multiplier matrices `A`, i.e. `f_i ∣[k] γ = ∑ₗ A i l • f_l`, the coefficient `h_l` is holomorphic
and transforms with weight `s (k + s + 1) - 2l` and multiplier `det A`: its columns are the
iterates of orders `{0, …, s} \ {l}`, of total weight `∑_{j ≠ l} (k + 2j)`. At `l = s` this is
the Wronskian weight `s (k + s - 1)`.

These are the ingredients of the monic modular linear differential equation of `F`: off the
zeros of `W`, dividing `L_F y = 0` by `W` gives a monic equation in the Serre iterates of `y`
that every component of `F` satisfies. That division is not carried out in this file.

## Conventions

The test function occupies the last row. Gannon writes the same determinant with `y` in the
first row; moving that row to the bottom is a cyclic permutation of `s + 1` rows, so his
operator is `(-1)ˢ L_F`. With the last-row convention the leading coefficient is exactly `W`.

## Main definitions

* `TauCeti.cofactorOperator k F y`: the determinant `L_F y` with `y` in the last row.
* `TauCeti.cofactorCoeff k F l`: the coefficient `h_l` of `∂_k^[l] y` in `L_F y`.

## Main results

* `TauCeti.cofactorOperator_eq_sum`: `L_F y = ∑_{l ≤ s} h_l · ∂_k^[l] y`.
* `TauCeti.cofactorCoeff_last`: the leading coefficient `h_s` is the modular Wronskian of `F`.
* `TauCeti.cofactorOperator_component`: `L_F f_i = 0` for every component `f_i`.
* `TauCeti.cofactorCoeff_slash`: `h_l` has weight `s (k + s + 1) - 2l` and multiplier `det A`.
* `TauCeti.mdifferentiable_cofactorCoeff`: `h_l` is holomorphic.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458, Lemma 2.2(b), pp. 7–8, equation (16).
-/

public noncomputable section

open UpperHalfPlane Matrix
open scoped MatrixGroups Manifold ModularForm

namespace TauCeti

variable {s : ℕ} {k : ℤ}

/-- The modular differential operator attached to `F : Fin s → ℍ → ℂ` in weight `k`: the
modular Wronskian of the family `(F 0, …, F (s - 1), y)` obtained by appending the test
function `y` as the last row. -/
def cofactorOperator (k : ℤ) (F : Fin s → ℍ → ℂ) (y : ℍ → ℂ) : ℍ → ℂ :=
  modularWronskian k (Fin.snoc (α := fun _ ↦ ℍ → ℂ) F y)

theorem cofactorOperator_def (k : ℤ) (F : Fin s → ℍ → ℂ) (y : ℍ → ℂ) :
    cofactorOperator k F y = modularWronskian k (Fin.snoc (α := fun _ ↦ ℍ → ℂ) F y) :=
  (rfl)

/-- The coefficient of the iterate `∂_k^[l] y` in `cofactorOperator k F y`: the cofactor of the
entry in the last row and column `l`. It is the determinant of the iterates of `F` of the orders
`{0, …, s} \ {l}`, with the sign `(-1) ^ (s + l)`, and does not depend on `y`. -/
def cofactorCoeff (k : ℤ) (F : Fin s → ℍ → ℂ) (l : Fin (s + 1)) : ℍ → ℂ :=
  fun τ ↦ (-1) ^ (s + l : ℕ) * (of fun i t : Fin s ↦ serreIter k (l.succAbove t) (F i) τ).det

theorem cofactorCoeff_apply (k : ℤ) (F : Fin s → ℍ → ℂ) (l : Fin (s + 1)) (τ : ℍ) :
    cofactorCoeff k F l τ =
      (-1) ^ (s + l : ℕ) * (of fun i t : Fin s ↦ serreIter k (l.succAbove t) (F i) τ).det :=
  (rfl)

/-- Expansion of `cofactorOperator k F y` along its last row: it is the linear differential
operator `∑_{l ≤ s} h_l · ∂_k^[l] y` with the coefficients `h_l = cofactorCoeff k F l`. -/
theorem cofactorOperator_eq_sum (k : ℤ) (F : Fin s → ℍ → ℂ) (y : ℍ → ℂ) :
    cofactorOperator k F y = ∑ l : Fin (s + 1), cofactorCoeff k F l * serreIter k l y := by
  ext τ
  rw [cofactorOperator_def, modularWronskian_apply, det_succ_row _ (Fin.last s)]
  simp only [Finset.sum_apply, Pi.mul_apply, cofactorCoeff_apply, of_apply, Fin.snoc_last,
    Fin.val_last, Fin.succAbove_last, submatrix, Fin.snoc_castSucc]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- The leading coefficient of `cofactorOperator k F y`, that of `∂_k^[s] y`, is the modular
Wronskian of `F`. -/
@[simp]
theorem cofactorCoeff_last (k : ℤ) (F : Fin s → ℍ → ℂ) :
    cofactorCoeff k F (Fin.last s) = modularWronskian k F := by
  ext τ
  simp [cofactorCoeff_apply, modularWronskian_apply, ← two_mul]

/-- The operator attached to `F` annihilates each component of `F`: the determinant then has
two equal rows. -/
@[simp]
theorem cofactorOperator_component (k : ℤ) (F : Fin s → ℍ → ℂ) (i : Fin s) :
    cofactorOperator k F (F i) = 0 := by
  ext τ
  rw [cofactorOperator_def, modularWronskian_apply, Pi.zero_apply]
  refine det_zero_of_row_eq (Fin.castSucc_lt_last i).ne ?_
  ext j
  simp

/-- The operator attached to the empty family is the identity. -/
@[simp]
theorem cofactorOperator_fin_zero (k : ℤ) (F : Fin 0 → ℍ → ℂ) (y : ℍ → ℂ) :
    cofactorOperator k F y = y := by
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  rw [cofactorOperator_eq_sum, Fin.sum_univ_one, h0, cofactorCoeff_last, modularWronskian_fin_zero]
  simp

/-- The operator attached to a single function `f` is `y ↦ f · ∂_k y - (∂_k f) · y`. -/
@[simp]
theorem cofactorOperator_fin_one (k : ℤ) (F : Fin 1 → ℍ → ℂ) (y : ℍ → ℂ) :
    cofactorOperator k F y =
      F 0 * Derivative.serreDerivative k y - Derivative.serreDerivative k (F 0) * y := by
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  rw [cofactorOperator_eq_sum, Fin.sum_univ_two, h1, cofactorCoeff_last, modularWronskian_fin_one]
  ext τ
  simp [cofactorCoeff_apply]
  ring

/-- The coefficients of the operator attached to a holomorphic family are holomorphic. -/
theorem mdifferentiable_cofactorCoeff {F : Fin s → ℍ → ℂ} (hF : ∀ i, MDiff (F i)) (k : ℤ)
    (l : Fin (s + 1)) : MDiff (cofactorCoeff k F l) :=
  mdifferentiable_const.mul (mdifferentiable_det_serreIter hF k fun t ↦ (l.succAbove t : ℕ))

/-- The operator attached to a holomorphic family maps holomorphic functions to holomorphic
functions. -/
theorem mdifferentiable_cofactorOperator {F : Fin s → ℍ → ℂ} (hF : ∀ i, MDiff (F i))
    {y : ℍ → ℂ} (hy : MDiff y) (k : ℤ) : MDiff (cofactorOperator k F y) := by
  refine mdifferentiable_modularWronskian (fun i ↦ ?_) k
  induction i using Fin.lastCases with
  | last => simpa using hy
  | cast i => simpa using hF i

/-- A constant change of the holomorphic family `F` by the matrix `P` multiplies every
coefficient of the attached operator by `det P`. -/
theorem cofactorCoeff_sum_smul {F : Fin s → ℍ → ℂ} (hF : ∀ i, MDiff (F i))
    (P : Matrix (Fin s) (Fin s) ℂ) (k : ℤ) (l : Fin (s + 1)) :
    cofactorCoeff k (fun i ↦ ∑ j, P i j • F j) l = P.det • cofactorCoeff k F l := by
  ext τ
  rw [cofactorCoeff_apply, det_serreIter_sum_smul hF P, Pi.smul_apply, smul_eq_mul,
    cofactorCoeff_apply]
  ring

/-- A constant change of the holomorphic family `F` by the matrix `P` multiplies the attached
operator by `det P`. In particular, up to a nonzero constant the operator attached to the
coordinates of a vector-valued function does not depend on the chosen basis. -/
theorem cofactorOperator_sum_smul {F : Fin s → ℍ → ℂ} (hF : ∀ i, MDiff (F i))
    (P : Matrix (Fin s) (Fin s) ℂ) (k : ℤ) (y : ℍ → ℂ) :
    cofactorOperator k (fun i ↦ ∑ j, P i j • F j) y = P.det • cofactorOperator k F y := by
  simp_rw [cofactorOperator_eq_sum, cofactorCoeff_sum_smul hF, Finset.smul_sum, smul_mul_assoc]

/-- The operator attached to `F` is additive on holomorphic functions. -/
theorem cofactorOperator_add (k : ℤ) (F : Fin s → ℍ → ℂ) {y z : ℍ → ℂ} (hy : MDiff y)
    (hz : MDiff z) :
    cofactorOperator k F (y + z) = cofactorOperator k F y + cofactorOperator k F z := by
  simp_rw [cofactorOperator_eq_sum, serreIter_add hy hz, mul_add, Finset.sum_add_distrib]

/-- The operator attached to `F` commutes with multiplication by constants. -/
@[simp]
theorem cofactorOperator_smul (k : ℤ) (F : Fin s → ℍ → ℂ) (c : ℂ) (y : ℍ → ℂ) :
    cofactorOperator k F (c • y) = c • cofactorOperator k F y := by
  simp_rw [cofactorOperator_eq_sum, serreIter_smul, mul_smul_comm, Finset.smul_sum]

/-- The transformation law of the coefficients of the operator attached to `F`. If the
weight-`k` slashes of the holomorphic family `F = (f₁, …, f_s)` by `γ` are the linear
combinations `f_i ∣[k] γ = ∑ₗ A i l • f_l`, then the coefficient `h_l` of `∂_k^[l] y` has weight
`s (k + s + 1) - 2l` and multiplier `det A`. For a vector-valued modular form with
representation `ρ`, take `A = ρ γ`. -/
theorem cofactorCoeff_slash {F : Fin s → ℍ → ℂ} (hF : ∀ i, MDiff (F i)) {γ : SL(2, ℤ)}
    {A : Matrix (Fin s) (Fin s) ℂ} (hA : ∀ i, F i ∣[k] γ = ∑ l, A i l • F l) (l : Fin (s + 1)) :
    cofactorCoeff k F l ∣[s * (k + s + 1) - 2 * l] γ = fun τ ↦ A.det * cofactorCoeff k F l τ := by
  -- The retained columns have orders `{0, …, s} \ {l}`, of total weight `s (k + s + 1) - 2l`.
  have hw : ∑ t : Fin s, (k + 2 * ((l.succAbove t : ℕ) : ℤ)) = s * (k + s + 1) - 2 * l := by
    have hgauss : ((∑ i ∈ Finset.range (s + 1), i : ℕ) : ℤ) * 2 = (s + 1) * s := by
      exact_mod_cast Finset.sum_range_id_mul_two (s + 1)
    have hall := Fin.sum_univ_succAbove (fun j : Fin (s + 1) ↦ k + 2 * ((j : ℕ) : ℤ)) l
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℤ)),
      ← Nat.cast_sum] at hall
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hall
    push_cast at hall hgauss ⊢
    linarith
  have h := det_serreIter_slash hF hA fun t ↦ (l.succAbove t : ℕ)
  rw [hw] at h
  ext τ
  have hτ := congrFun h τ
  rw [ModularForm.SL_slash_apply] at hτ ⊢
  rw [cofactorCoeff_apply, cofactorCoeff_apply, mul_assoc, hτ]
  ring

end TauCeti
