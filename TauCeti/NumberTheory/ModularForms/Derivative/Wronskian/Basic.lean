/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.NumberTheory.ModularForms.VectorValued.Slash
import TauCeti.Geometry.Manifold.MFDeriv.Det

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

The same argument applies to any square determinant of Serre iterates, with an arbitrary choice
of iterate in each column; its weight is the sum of the column weights. This also gives the
transformation law of the cofactors of the modular linear differential operator attached to `F`,
whose columns are all iterates up to order `s` with one omitted.

## Main definitions

* `TauCeti.modularWronskian k F`: the modular Wronskian of `F : Fin s → ℍ → ℂ` in weight `k`.

## Main results

* `TauCeti.det_serreIter_slash_eq_det_serreIter`: the slash at the sum of the column weights
  is the determinant of the Serre iterates of the slashed components.
* `TauCeti.det_serreIter_slash`: the slash law of `det (∂_k^[c t] f_i)` with weight
  `∑ₜ (k + 2 c t)` and multiplier `det A`.
* `TauCeti.det_serreIter_sum_smul`, `TauCeti.mdifferentiable_det_serreIter`: such a determinant
  is multiplied by `det P` under a constant change `P` of the family, and is holomorphic.
* `TauCeti.modularWronskian_sum_smul`: a constant change of the family by `P` multiplies the
  modular Wronskian by `det P`.
* `TauCeti.mdifferentiable_modularWronskian`: the modular Wronskian is holomorphic.
* `TauCeti.modularWronskian_slash`: the slash at weight `s (k + s - 1)` agrees with the
  Wronskian of the slashed components.
* `TauCeti.modularWronskian_slash_eq_det_mul`: the modular Wronskian has weight `s (k + s - 1)` and
  multiplier `det A`, where `A` is the matrix of the slash action on `F`.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458, Lemma 2.2, pp. 7–8.
-/

public noncomputable section

open UpperHalfPlane Matrix
open scoped MatrixGroups Manifold ModularForm

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℤ}

/-- The determinant of any square array of Serre iterates, slashed at the sum of the column weights,
is the determinant with the same iterates applied to the slashed functions. -/
theorem det_serreIter_slash_eq_det_serreIter {F : ι → ℍ → ℂ} (hF : ∀ i, MDiff (F i))
    (γ : SL(2, ℤ)) (c : ι → ℕ) :
    (fun τ ↦ (of fun i t ↦ serreIter k (c t) (F i) τ).det) ∣[∑ t, (k + 2 * c t)] γ =
      fun τ ↦ (of fun i t ↦ serreIter k (c t) (F i ∣[k] γ) τ).det := by
  have hframe (J : ι → ℍ → ι → ℂ) (z : ℍ) :
      frameMatrix J z = of (fun i t ↦ J t z i) := by
    ext i t
    simp only [frameMatrix_apply, of_apply]
  simpa only [hframe, serreIter_slash (hF _)] using
    det_frameMatrix_slash (fun t z i ↦ serreIter k (c t) (F i) z) (fun t ↦ k + 2 * c t) γ

/-- A constant change of the holomorphic family `F` by the matrix `P` multiplies every square
determinant of its iterated Serre derivatives by `det P`, whatever iterate `c t` sits in
column `t`. -/
theorem det_serreIter_sum_smul {F : ι → ℍ → ℂ} (hF : ∀ i, MDiff (F i)) (P : Matrix ι ι ℂ)
    (c : ι → ℕ) (τ : ℍ) :
    (of fun i t ↦ serreIter k (c t) (∑ l, P i l • F l) τ).det =
      P.det * (of fun i t ↦ serreIter k (c t) (F i) τ).det := by
  have h : (of fun i t ↦ serreIter k (c t) (∑ l, P i l • F l) τ) =
      P * of fun i t ↦ serreIter k (c t) (F i) τ := by
    ext i t
    simp [serreIter_sum_smul (fun l _ ↦ hF l), Matrix.mul_apply, Finset.sum_apply]
  rw [h, det_mul]

/-- The slash law of a square determinant of iterated Serre derivatives. Let `F i ∣[k] γ` be the
linear combination `∑ₗ A i l • F l` of the holomorphic family `F`, and put the `c t`-th iterate
`∂_k^[c t] (F i)` in row `i` and column `t`. Then the determinant transforms under `γ` with the
total weight `∑ₜ (k + 2 c t)` of its columns and the multiplier `det A`. -/
theorem det_serreIter_slash {F : ι → ℍ → ℂ} (hF : ∀ i, MDiff (F i)) {γ : SL(2, ℤ)}
    {A : Matrix ι ι ℂ} (hA : ∀ i, F i ∣[k] γ = ∑ l, A i l • F l) (c : ι → ℕ) :
    (fun τ ↦ (of fun i t ↦ serreIter k (c t) (F i) τ).det) ∣[∑ t, (k + 2 * c t)] γ =
      fun τ ↦ A.det * (of fun i t ↦ serreIter k (c t) (F i) τ).det := by
  rw [det_serreIter_slash_eq_det_serreIter hF γ c]
  simp only [hA]
  exact funext (det_serreIter_sum_smul hF A c)

/-- A square determinant of iterated Serre derivatives of a holomorphic family is holomorphic,
whatever iterate `c t` sits in column `t`. -/
theorem mdifferentiable_det_serreIter {F : ι → ℍ → ℂ} (hF : ∀ i, MDiff (F i)) (k : ℤ)
    (c : ι → ℕ) : MDiff fun τ ↦ (of fun i t ↦ serreIter k (c t) (F i) τ).det :=
  MDifferentiable.matrix_det fun i t ↦ mdifferentiable_serreIter (hF i) k (c t)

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

/-- The total weight `∑_{j < n} (k + 2j)` of the columns `∂_k^[j]`, `j < n`, of the modular
Wronskian of `n` functions is `n (k + n - 1)`. -/
theorem sum_fin_add_two_mul_val (k : ℤ) (n : ℕ) :
    ∑ j : Fin n, (k + 2 * ((j : ℕ) : ℤ)) = n * (k + n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    push_cast
    ring

/-- A constant change of the holomorphic family `F` by the matrix `P` multiplies its modular
Wronskian by `det P`. In particular, up to a nonzero constant the modular Wronskian of the
coordinates of a vector-valued function does not depend on the chosen basis. -/
theorem modularWronskian_sum_smul {s : ℕ} {F : Fin s → ℍ → ℂ} (hF : ∀ i, MDiff (F i))
    (P : Matrix (Fin s) (Fin s) ℂ) (k : ℤ) :
    modularWronskian k (fun i ↦ ∑ l, P i l • F l) = P.det • modularWronskian k F := by
  ext τ
  rw [modularWronskian_apply, det_serreIter_sum_smul hF P (fun j : Fin s ↦ (j : ℕ)) τ,
    Pi.smul_apply, smul_eq_mul, modularWronskian_apply]

/-- The modular Wronskian of a holomorphic family is holomorphic. -/
theorem mdifferentiable_modularWronskian {s : ℕ} {F : Fin s → ℍ → ℂ} (hF : ∀ i, MDiff (F i))
    (k : ℤ) : MDiff (modularWronskian k F) :=
  mdifferentiable_det_serreIter hF k fun j : Fin s ↦ (j : ℕ)

/-- The weight-`s (k + s - 1)` slash of a modular Wronskian is the Wronskian of the
weight-`k` slashes of its holomorphic components. -/
theorem modularWronskian_slash {s : ℕ} {F : Fin s → ℍ → ℂ} (hF : ∀ i, MDiff (F i))
    (k : ℤ) (γ : SL(2, ℤ)) :
    modularWronskian k F ∣[s * (k + s - 1)] γ =
      modularWronskian k (fun i ↦ F i ∣[k] γ) := by
  have hW (G : Fin s → ℍ → ℂ) :
      modularWronskian k G = fun τ ↦ (of fun i j : Fin s ↦ serreIter k j (G i) τ).det :=
    funext (modularWronskian_apply k G)
  rw [hW, hW, ← sum_fin_add_two_mul_val k s]
  exact det_serreIter_slash_eq_det_serreIter hF γ (fun j : Fin s ↦ (j : ℕ))

/-- The transformation law of the modular Wronskian. If the weight-`k` slashes of the holomorphic
family `F = (f₁, …, f_s)` by `γ` are the linear combinations `f_i ∣[k] γ = ∑ₗ A i l • f_l`, then
its modular Wronskian has weight `s (k + s - 1)` and multiplier `det A`. For a vector-valued
modular form with representation `ρ`, take `A = ρ γ`. -/
theorem modularWronskian_slash_eq_det_mul {s : ℕ} {F : Fin s → ℍ → ℂ}
    (hF : ∀ i, MDiff (F i)) {γ : SL(2, ℤ)} {A : Matrix (Fin s) (Fin s) ℂ}
    (hA : ∀ i, F i ∣[k] γ = ∑ l, A i l • F l) :
    modularWronskian k F ∣[s * (k + s - 1)] γ = fun τ ↦ A.det * modularWronskian k F τ := by
  rw [modularWronskian_slash hF k γ, funext hA, modularWronskian_sum_smul hF A k]
  funext τ
  simp only [Pi.smul_apply, smul_eq_mul]

end TauCeti
