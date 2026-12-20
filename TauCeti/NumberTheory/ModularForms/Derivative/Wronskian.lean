/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.SerreIterate
public import TauCeti.NumberTheory.ModularForms.Derivative.NormalizedWronskian
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The modular Wronskian

For a family `F = (f₁, …, f_s)` of holomorphic functions on `ℍ` and an integral weight `k`, the
modular Wronskian is the determinant

`W(τ) = det (∂_k^[j] f_i (τ))_{i, j < s}`

whose rows are indexed by the functions and whose columns are their iterated Serre derivatives
`∂_k^[j]` of `TauCeti.serreIter`, with changing weights `k + 2j`. If the `f_i` are the components
of a vector-valued modular form of weight `k` for a representation `ρ`, i.e.
`f_i ∣[k] γ = ∑ₗ ρ(γ)_{il} f_l`, then column `j` transforms with weight `k + 2j` and the
determinant picks up the factor `det ρ(γ)` once, so `W` transforms like a scalar modular form of
weight `∑_{j < s} (k + 2j) = s (k + s - 1)` with multiplier `det ρ`: it satisfies the
corresponding slash law and is holomorphic on `ℍ`. Its behaviour at the cusp is not treated here.

Since each Serre iterate `∂_k^[j] f` is `D^[j] f` plus lower iterates of the normalized
derivative `D` with coefficients independent of `f`, the modular Wronskian equals the determinant
`det (D^[j] f_i)` of a unit triangular change of columns. By the Wronskian criterion on `ℍ`, it is
therefore not identically zero exactly when `f₁, …, f_s` are linearly independent over `ℂ`;
it may still vanish at individual points.

The same argument applies to any square determinant of Serre iterates, with an arbitrary choice
of iterate in each column; its weight is the sum of the column weights. This also gives the
transformation law of the cofactors of the modular linear differential operator attached to `F`,
whose columns are all iterates up to order `s` with one omitted.

## Main definitions

* `TauCeti.modularWronskian k F`: the modular Wronskian of `F : Fin s → ℍ → ℂ` in weight `k`.

## Main results

* `TauCeti.det_serreIter_slash`: the slash law of `det (∂_k^[c t] f_i)` with weight
  `∑ₜ (k + 2 c t)` and multiplier `det A`.
* `TauCeti.modularWronskian_sum_smul`: a constant change of the family by `P` multiplies the
  modular Wronskian by `det P`.
* `TauCeti.mdifferentiable_modularWronskian`: the modular Wronskian is holomorphic.
* `TauCeti.modularWronskian_slash`: the modular Wronskian has weight `s (k + s - 1)` and
  multiplier `det A`, where `A` is the matrix of the slash action on `F`.
* `TauCeti.modularWronskian_eq_det_iterate_normalizedDerivOfComplex`: the modular Wronskian of
  a holomorphic family is `det (D^[j] f_i)`.
* `TauCeti.linearIndependent_iff_modularWronskian_ne_zero`, `TauCeti.modularWronskian_ne_zero`:
  the modular Wronskian of a holomorphic family is not identically zero if and only if the
  family is linearly independent.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458, Lemma 2.2, pp. 7–8.
-/

public noncomputable section

open UpperHalfPlane Matrix
open scoped MatrixGroups Manifold ModularForm Derivative

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℤ}

/-- The slash law of a square determinant of iterated Serre derivatives. Let `F i ∣[k] γ` be the
linear combination `∑ₗ A i l • F l` of the holomorphic family `F`, and put the `c t`-th iterate
`∂_k^[c t] (F i)` in row `i` and column `t`. Then the determinant transforms under `γ` with the
total weight `∑ₜ (k + 2 c t)` of its columns and the multiplier `det A`. -/
theorem det_serreIter_slash {F : ι → ℍ → ℂ} (hF : ∀ i, MDiff (F i)) {γ : SL(2, ℤ)}
    {A : Matrix ι ι ℂ} (hA : ∀ i, F i ∣[k] γ = ∑ l, A i l • F l) (c : ι → ℕ) :
    (fun τ ↦ (of fun i t ↦ serreIter k (c t) (F i) τ).det) ∣[∑ t, (k + 2 * c t)] γ =
      fun τ ↦ A.det * (of fun i t ↦ serreIter k (c t) (F i) τ).det := by
  ext τ
  have hd : denom γ τ ≠ 0 := denom_ne_zero γ τ
  set M : Matrix ι ι ℂ := of fun i t ↦ serreIter k (c t) (F i) τ with hM
  -- Column `t` of the matrix at `γ • τ` is `denom γ τ ^ (k + 2 c t)` times column `t` of `A * M`.
  have hcol : (of fun i t ↦ serreIter k (c t) (F i) (γ • τ)) =
      of fun i t ↦ denom γ τ ^ (k + 2 * c t) * (A * M) i t := by
    ext i t
    have h := congrFun (serreIter_slash_eq_sum hF hA (c t) i) τ
    rw [ModularForm.SL_slash_apply, _root_.zpow_neg] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [of_apply, Matrix.mul_apply, hM]
    rw [← h]
    field_simp
  have hprod : ∀ s : Finset ι,
      ∏ t ∈ s, denom γ τ ^ (k + 2 * c t) = denom γ τ ^ ∑ t ∈ s, (k + 2 * c t) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, ← zpow_add₀ hd]
  rw [ModularForm.SL_slash_apply, hcol, det_mul_row, det_mul, hprod, _root_.zpow_neg]
  field_simp

/-- The modular Wronskian of `F : Fin s → ℍ → ℂ` in weight `k`: the determinant of the matrix
whose entry in row `i` and column `j` is the iterated Serre derivative `∂_k^[j] (F i)`. -/
def modularWronskian {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ) : ℍ → ℂ :=
  fun τ ↦ (of fun i j : Fin s ↦ serreIter k j (F i) τ).det

theorem modularWronskian_apply {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ) (τ : ℍ) :
    modularWronskian k F τ = (of fun i j : Fin s ↦ serreIter k j (F i) τ).det :=
  (rfl)

/-- The modular Wronskian of the empty family is the constant `1`. -/
@[simp]
theorem modularWronskian_fin_zero (k : ℤ) (F : Fin 0 → ℍ → ℂ) : modularWronskian k F = 1 := by
  ext τ
  simp [modularWronskian_apply]

/-- The modular Wronskian of a single function is the function itself. -/
@[simp]
theorem modularWronskian_fin_one (k : ℤ) (F : Fin 1 → ℍ → ℂ) : modularWronskian k F = F 0 := by
  ext τ
  simp [modularWronskian_apply]

/-- A constant change of the holomorphic family `F` by the matrix `P` multiplies its modular
Wronskian by `det P`. In particular, up to a nonzero constant the modular Wronskian of the
coordinates of a vector-valued function does not depend on the chosen basis. -/
theorem modularWronskian_sum_smul {s : ℕ} {F : Fin s → ℍ → ℂ} (hF : ∀ i, MDiff (F i))
    (P : Matrix (Fin s) (Fin s) ℂ) (k : ℤ) :
    modularWronskian k (fun i ↦ ∑ l, P i l • F l) = P.det • modularWronskian k F := by
  ext τ
  have h : (of fun i j : Fin s ↦ serreIter k j (∑ l, P i l • F l) τ) =
      P * of fun i j : Fin s ↦ serreIter k j (F i) τ := by
    ext i j
    simp [serreIter_sum_smul (fun l _ ↦ hF l), Matrix.mul_apply, Finset.sum_apply]
  rw [modularWronskian_apply, h, det_mul, Pi.smul_apply, smul_eq_mul, modularWronskian_apply]

/-- The modular Wronskian of a holomorphic family is holomorphic. -/
theorem mdifferentiable_modularWronskian {s : ℕ} {F : Fin s → ℍ → ℂ} (hF : ∀ i, MDiff (F i))
    (k : ℤ) : MDiff (modularWronskian k F) := by
  have h : modularWronskian k F = ∑ σ : Equiv.Perm (Fin s),
      (fun _ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ)) * ∏ i : Fin s, serreIter k i (F (σ i)) := by
    ext τ
    simp [modularWronskian_apply, det_apply, Finset.sum_apply, Finset.prod_apply, Units.smul_def]
  rw [h]
  exact MDifferentiable.sum fun σ _ ↦ mdifferentiable_const.mul
    (MDifferentiable.prod fun i _ ↦ mdifferentiable_serreIter (hF _) k (i : ℕ))

/-- The transformation law of the modular Wronskian. If the weight-`k` slashes of the holomorphic
family `F = (f₁, …, f_s)` by `γ` are the linear combinations `f_i ∣[k] γ = ∑ₗ A i l • f_l`, then
its modular Wronskian has weight `s (k + s - 1)` and multiplier `det A`. For a vector-valued
modular form with representation `ρ`, take `A = ρ γ`. -/
theorem modularWronskian_slash {s : ℕ} {F : Fin s → ℍ → ℂ} (hF : ∀ i, MDiff (F i))
    {γ : SL(2, ℤ)} {A : Matrix (Fin s) (Fin s) ℂ} (hA : ∀ i, F i ∣[k] γ = ∑ l, A i l • F l) :
    modularWronskian k F ∣[s * (k + s - 1)] γ = fun τ ↦ A.det * modularWronskian k F τ := by
  have hw : ∀ n : ℕ, ∑ j : Fin n, (k + 2 * ((j : ℕ) : ℤ)) = n * (k + n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      push_cast
      ring
  have hW : modularWronskian k F = fun τ ↦ (of fun i j : Fin s ↦ serreIter k j (F i) τ).det :=
    funext (modularWronskian_apply k F)
  rw [hW, ← hw s]
  exact det_serreIter_slash hF hA (fun j : Fin s ↦ (j : ℕ))

/-- **The modular Wronskian is the normalized-derivative Wronskian.** For a holomorphic family
`F`, the modular Wronskian `det (∂_k^[j] F_i)` equals `det (D^[j] F_i)` at every point: by
`TauCeti.serreIter_eq_sum`, its columns are obtained from those of `(D^[j] F_i)` by a unit upper
triangular change of columns. In particular it does not depend on the weight `k`. -/
theorem modularWronskian_eq_det_iterate_normalizedDerivOfComplex {s : ℕ} {F : Fin s → ℍ → ℂ}
    (hF : ∀ i, MDiff (F i)) (k : ℤ) (τ : ℍ) :
    modularWronskian k F τ = (of fun i j : Fin s ↦ D^[j] (F i) τ).det := by
  set U : Matrix (Fin s) (Fin s) ℂ := of fun t j : Fin s ↦ serreIterCoeff k j t τ with hU
  have hmul : (of fun i j : Fin s ↦ serreIter k j (F i) τ) =
      (of fun i j : Fin s ↦ D^[j] (F i) τ) * U := by
    ext i j
    rw [of_apply, serreIter_eq_sum (hF i), Matrix.mul_apply]
    simp only [of_apply, hU, Finset.sum_apply, Pi.mul_apply]
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ D^[t] (F i) τ * serreIterCoeff k j t τ)]
    -- The terms with `j < t < s` vanish.
    refine Finset.sum_subset (by simp [j.isLt]) (fun t _ ht ↦ ?_) |>.trans
      (Finset.sum_congr rfl fun t _ ↦ mul_comm _ _)
    rw [serreIterCoeff_eq_zero_of_lt k (by simpa using ht), Pi.zero_apply, zero_mul]
  have hU1 : U.det = 1 := by
    rw [det_of_isUpperTriangular fun t j (h : j < t) ↦ by
      simp [hU, serreIterCoeff_eq_zero_of_lt k (Fin.lt_def.mp h)]]
    simp [hU]
  rw [modularWronskian_apply, hmul, det_mul, hU1, mul_one]

/-- **Wronskian criterion for the modular Wronskian.** A finite family of holomorphic functions
on `ℍ` is linearly independent over `ℂ` if and only if its modular Wronskian, in any weight `k`,
is not identically zero. -/
theorem linearIndependent_iff_modularWronskian_ne_zero {s : ℕ} {F : Fin s → ℍ → ℂ}
    (hF : ∀ i, MDiff (F i)) (k : ℤ) :
    LinearIndependent ℂ F ↔ modularWronskian k F ≠ 0 := by
  rw [linearIndependent_iff_det_iterate_normalizedDerivOfComplex_ne_zero hF,
    funext (modularWronskian_eq_det_iterate_normalizedDerivOfComplex hF k)]

/-- The modular Wronskian of a linearly independent holomorphic family is not identically zero.
It may still vanish at individual points of `ℍ`. -/
theorem modularWronskian_ne_zero {s : ℕ} {F : Fin s → ℍ → ℂ} (hF : ∀ i, MDiff (F i))
    (hli : LinearIndependent ℂ F) (k : ℤ) : modularWronskian k F ≠ 0 :=
  (linearIndependent_iff_modularWronskian_ne_zero hF k).mp hli

end TauCeti
