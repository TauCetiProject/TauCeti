/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Analysis.Complex.UpperHalfPlane.Growth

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
corresponding slash law and is holomorphic on `ℍ`. A common exponential cusp bound for the
components gives an exponential bound for the determinant.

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

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458, Lemma 2.2, pp. 7–8.
-/

public noncomputable section

open UpperHalfPlane Matrix
open scoped MatrixGroups Manifold ModularForm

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
  rw [ModularForm.SL_slash_apply, hcol, det_mul_row, det_mul,
    Finset.prod_zpow_eq_zpow_sum_of_isUnit _ hd.isUnit _, _root_.zpow_neg]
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

/-- A common exponential rate `C` for a holomorphic family `f : Fin s → ℍ → ℂ` gives the rate
`s C` for its modular Wronskian. -/
theorem modularWronskian_isBigO_exp {s : ℕ} {f : Fin s → ℍ → ℂ}
    (hf : ∀ i, MDiff (f i)) {C : ℝ}
    (hgrowth : ∀ i, f i =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) (k : ℤ) :
    modularWronskian k f =O[atImInfty] fun τ ↦ Real.exp (((s : ℝ) * C) * τ.im) := by
  classical
  -- Bound each summand of the determinant by the product of the column bounds.
  rw [funext (TauCeti.modularWronskian_apply k f)]
  simp_rw [Matrix.det_apply', Matrix.of_apply]
  have hσ : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin s))),
      (fun τ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin s, serreIter k i (f (σ i)) τ)
        =O[atImInfty] fun τ ↦ Real.exp (((s : ℝ) * C) * τ.im) := by
    intro σ _
    refine Asymptotics.IsBigO.const_mul_left ?_ _
    have hprod := Asymptotics.IsBigO.finsetProd (s := Finset.univ)
      (f := fun (i : Fin s) τ ↦ serreIter k i (f (σ i)) τ)
      (g := fun _ τ ↦ Real.exp (C * τ.im)) fun i _ ↦
        serreIter_isBigO_exp (hf (σ i)) (hgrowth (σ i)) k i
    refine hprod.trans (Asymptotics.isBigO_of_le _ fun τ ↦ le_of_eq ?_)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_natCast_mul]
    ring_nf
  convert Asymptotics.IsBigO.sum hσ using 1
  funext τ
  simp only [Finset.sum_apply]

/-- An exponential cusp bound for each member of a holomorphic family gives one for its modular
Wronskian. -/
theorem exists_modularWronskian_isBigO_exp {s : ℕ} {f : Fin s → ℍ → ℂ}
    (hf : ∀ i, MDiff (f i))
    (hgrowth : ∀ i, ∃ C : ℝ, f i =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) (k : ℤ) :
    ∃ C : ℝ, modularWronskian k f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  choose C hC using hgrowth
  let C₀ : ℝ := ∑ i, |C i|
  have hle (i : Fin s) : C i ≤ C₀ := (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j)) (Finset.mem_univ i))
  exact ⟨_, modularWronskian_isBigO_exp hf
    (fun i ↦ TauCeti.UpperHalfPlane.isBigO_exp_mul_im_of_le (hle i) (hC i)) k⟩


end TauCeti
