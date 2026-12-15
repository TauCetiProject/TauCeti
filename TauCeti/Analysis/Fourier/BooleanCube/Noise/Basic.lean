/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Norm
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Data.ZMod.Two

/-!
# The noise operator on the Boolean cube

For a real number `ρ`, the noise operator `noise ρ` is the linear map that sends a real function
`f` on the cube `ι → ZMod 2` to the weighted sum `x ↦ ∑ y, noiseKernel ρ x y * f y`. The kernel
`noiseKernel ρ x y` is the product over the coordinates of `(1 + ρ) / 2` where `x` and `y` agree
and of `(1 - ρ) / 2` where they differ. For `|ρ| ≤ 1` the kernel is a probability on `y`:
`noise ρ f x` is the mean of `f y` when each coordinate of `y` equals that of `x` with
probability `(1 + ρ) / 2`, independently. For every real `ρ` the operator multiplies the Walsh
coefficient at `S` by `ρ ^ #S`, so the operators compose by the product of the parameters and
are self-adjoint. For `|ρ| ≤ 1` they contract every `L^p` norm with `1 ≤ p`.

## Main definitions

* `TauCeti.noiseKernel ρ x y`: the kernel `∏ i, (1 + ρ * (-1) ^ (x i + y i).val) / 2`.
* `TauCeti.noise ρ`: the noise operator, the linear map `f ↦ (x ↦ ∑ y, noiseKernel ρ x y * f y)`,
  that is, the product of the matrix `Matrix.of (noiseKernel ρ)` with `f`.

## Main results

* `TauCeti.noiseKernel_comm`, `TauCeti.sum_noiseKernel`, `TauCeti.noiseKernel_nonneg`: the
  kernel is symmetric, its rows sum to `1`, and it is nonnegative for `|ρ| ≤ 1`.
* `TauCeti.noiseKernel_eq_sum_walsh`: the Walsh expansion of the kernel.
* `TauCeti.noiseKernel_neg_left`: `noiseKernel (-ρ) x y = noiseKernel ρ (x + 1) y`.
* `TauCeti.noise_eq_sum_walshCoeff`, `TauCeti.walshCoeff_noise`: the Walsh expansion of
  `noise ρ f`, and `walshCoeff (noise ρ f) S = ρ ^ #S * walshCoeff f S`.
* `TauCeti.noise_walsh`, `TauCeti.noise_const`: `noise ρ (walsh S) = ρ ^ #S • walsh S`, and
  `noise ρ` fixes the constant functions.
* `TauCeti.noise_noise`: `noise ρ (noise σ f) = noise (ρ * σ) f`.
* `TauCeti.noise_one_left`, `TauCeti.noise_zero_left`, `TauCeti.noise_neg_one_left`: `noise 1` is
  the identity, `noise 0 f` is the constant mean of `f`, and `noise (-1) f x = f (x + 1)`.
* `TauCeti.noise_neg_left`: `noise (-ρ) f x = noise ρ f (x + 1)`.
* `TauCeti.noise_of_isEmpty`: on the cube of dimension `0`, `noise ρ` is the identity.
* `TauCeti.noise_comp_equiv`: coordinate reindexing commutes with `noise ρ`.
* `TauCeti.noise_finSucc`, `TauCeti.expect_mul_noise_finSucc`: coordinate factorization of `noise ρ`
  and its inner product on `Fin (n + 1) → ZMod 2`.
* `TauCeti.expect_mul_noise_comm`: `noise ρ` is self-adjoint for the uniform measure.
* `TauCeti.cubeNorm_noise_le_of_abs_le_one`: for `|ρ| ≤ 1` and `1 ≤ p`, `noise ρ` does not
  increase the `L^p` norm.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Chapter 2: Definitions 2.40 and 2.46, Proposition 2.47,
  Exercises 2.32 and 2.33.
-/

public section

open Finset Real
open scoped BigOperators Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### The kernel -/

/-- The **noise kernel** on the cube: the product over the coordinates of `(1 + ρ) / 2` where
`x` and `y` agree and of `(1 - ρ) / 2` where they differ. -/
noncomputable def noiseKernel (ρ : ℝ) (x y : ι → ZMod 2) : ℝ :=
  ∏ i, (1 + ρ * (-1) ^ (x i + y i).val) / 2

/-- The defining formula of the noise kernel. -/
lemma noiseKernel_def (ρ : ℝ) (x y : ι → ZMod 2) :
    noiseKernel ρ x y = ∏ i, (1 + ρ * (-1) ^ (x i + y i).val) / 2 := (rfl)

/-- The factor of the noise kernel at a coordinate is `(1 + ρ) / 2` where `x` and `y` agree and
`(1 - ρ) / 2` where they differ. -/
lemma noiseKernel_eq_prod_ite (ρ : ℝ) (x y : ι → ZMod 2) :
    noiseKernel ρ x y = ∏ i, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2 := by
  rw [noiseKernel_def]
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [ZMod.val_eq_ite_mod_two, ne_eq, CharTwo.add_eq_zero]
  split_ifs <;> ring

/-- The noise kernel is symmetric. -/
lemma noiseKernel_comm (ρ : ℝ) (x y : ι → ZMod 2) : noiseKernel ρ x y = noiseKernel ρ y x := by
  simp_rw [noiseKernel_def, add_comm (x _)]

/-- For `|ρ| ≤ 1` the noise kernel is nonnegative. -/
lemma noiseKernel_nonneg {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : ι → ZMod 2) : 0 ≤ noiseKernel ρ x y := by
  rw [noiseKernel_eq_prod_ite]
  rw [abs_le] at hρ
  refine prod_nonneg fun i _ ↦ ?_
  split_ifs <;> linarith

/-- The Walsh expansion of the noise kernel:
`noiseKernel ρ x y = (∑ S, ρ ^ #S * walsh S (x + y)) / 2 ^ n`, where `n` is the number of
coordinates. -/
lemma noiseKernel_eq_sum_walsh (ρ : ℝ) (x y : ι → ZMod 2) :
    noiseKernel ρ x y = (∑ S, ρ ^ #S * walsh S (x + y)) / 2 ^ Fintype.card ι := by
  rw [noiseKernel_def, prod_div_distrib, prod_const, card_univ, prod_one_add, powerset_univ]
  congr 1
  refine sum_congr rfl fun S _ ↦ ?_
  rw [prod_mul_distrib, prod_const, walsh_def]
  simp only [Pi.add_apply]

/-- Changing the sign of `ρ` translates the first argument of the noise kernel by the all-ones
vector. -/
lemma noiseKernel_neg_left (ρ : ℝ) (x y : ι → ZMod 2) :
    noiseKernel (-ρ) x y = noiseKernel ρ (x + 1) y := by
  rw [noiseKernel_eq_prod_ite, noiseKernel_eq_prod_ite]
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Pi.one_apply, ZMod.add_one_eq_iff_ne, ne_eq, ite_not]
  split_ifs <;> ring

/-- At `ρ = 1` the noise kernel is the indicator of `x = y`. -/
@[simp] lemma noiseKernel_one_left (x y : ι → ZMod 2) :
    noiseKernel 1 x y = if x = y then 1 else 0 := by
  rw [noiseKernel_eq_prod_ite]
  calc ∏ i, (if x i = y i then (1 + 1 : ℝ) / 2 else (1 - 1) / 2)
      = ∏ i, if x i = y i then (1 : ℝ) else 0 := prod_congr rfl fun i _ ↦ by split_ifs <;> norm_num
    _ = if x = y then 1 else 0 := by simp only [Fintype.prod_boole, funext_iff]

/-- At `ρ = -1` the noise kernel is the indicator of `y = x + 1`. -/
@[simp] lemma noiseKernel_neg_one_left (x y : ι → ZMod 2) :
    noiseKernel (-1) x y = if y = x + 1 then 1 else 0 := by
  rw [noiseKernel_neg_left, noiseKernel_one_left]
  exact if_congr eq_comm rfl rfl

/-! ### The operator -/

variable [DecidableEq ι]

/-- The **noise operator** `T_ρ` on real functions on the cube: `noise ρ f x` is the sum of
`f y` weighted by the noise kernel `noiseKernel ρ x y`, so `noise ρ` is the product with the
matrix `Matrix.of (noiseKernel ρ)`. For `|ρ| ≤ 1` the weights are a probability, and
`noise ρ f x` is the mean of `f y` when each coordinate of `y` equals that of `x` with
probability `(1 + ρ) / 2`, independently. -/
noncomputable def noise (ρ : ℝ) : ((ι → ZMod 2) → ℝ) →ₗ[ℝ] (ι → ZMod 2) → ℝ :=
  Matrix.mulVecLin (Matrix.of (noiseKernel ρ))

/-- The noise operator is the product with the matrix of the noise kernel. -/
lemma noise_eq_mulVec (ρ : ℝ) (f : (ι → ZMod 2) → ℝ) :
    noise ρ f = Matrix.of (noiseKernel ρ) *ᵥ f := by
  rw [noise, Matrix.mulVecLin_apply]

/-- The defining formula of the noise operator. -/
lemma noise_def (ρ : ℝ) (f : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    noise ρ f x = ∑ y, noiseKernel ρ x y * f y := by
  rw [noise_eq_mulVec, Matrix.mulVec_apply_eq_sum]
  simp only [Matrix.of_apply]

/-- The Walsh expansion of `noise ρ f`: the coefficient at `S` is `ρ ^ #S * walshCoeff f S`. -/
theorem noise_eq_sum_walshCoeff (ρ : ℝ) (f : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    noise ρ f x = ∑ S, ρ ^ #S * walshCoeff f S * walsh S x := by
  have hcard : (Fintype.card (ι → ZMod 2) : ℝ) = 2 ^ Fintype.card ι := by
    simp [ZMod.card]
  simp_rw [noise_def, noiseKernel_eq_sum_walsh, walshCoeff_eq_expect_mul_walsh,
    Fintype.expect_eq_sum_div_card,
    hcard]
  simp only [sum_div, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [walsh_add]
  ring

/-- **The noise operator on the Walsh expansion.** For every real `ρ`, the noise operator
multiplies the Walsh coefficient at `S` by `ρ ^ #S`. -/
@[simp] theorem walshCoeff_noise (ρ : ℝ) (f : (ι → ZMod 2) → ℝ) (S : Finset ι) :
    walshCoeff (noise ρ f) S = ρ ^ #S * walshCoeff f S := by
  refine (eq_walshCoeff_of_forall_eq_sum (c := fun S ↦ ρ ^ #S * walshCoeff f S) ?_ S).symm
  intro x
  simpa only [smul_eq_mul, mul_comm (walsh _ x)] using noise_eq_sum_walshCoeff ρ f x

/-- The noise operator multiplies the Walsh character `walsh S` by `ρ ^ #S`. -/
@[simp] lemma noise_walsh (ρ : ℝ) (S : Finset ι) : noise ρ (walsh S) = ρ ^ #S • walsh S := by
  refine walshCoeff_injective (funext fun T ↦ ?_)
  simp only [walshCoeff_noise, walshCoeff_walsh, walshCoeff_smul, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · simp

/-- The noise operator fixes the constant functions. -/
@[simp] lemma noise_const (ρ c : ℝ) : noise ρ (fun _ : ι → ZMod 2 ↦ c) = fun _ ↦ c := by
  refine walshCoeff_injective (funext fun S ↦ ?_)
  simp only [walshCoeff_noise, walshCoeff_const]
  split_ifs with h <;> simp [h]

/-- The rows of the noise kernel sum to `1`, for every real `ρ`. -/
@[simp] lemma sum_noiseKernel (ρ : ℝ) (x : ι → ZMod 2) : ∑ y, noiseKernel ρ x y = 1 := by
  simpa [noise_def] using congrFun (noise_const ρ 1) x

/-- The columns of the noise kernel sum to `1`, for every real `ρ`. -/
@[simp] lemma sum_noiseKernel_left (ρ : ℝ) (y : ι → ZMod 2) : ∑ x, noiseKernel ρ x y = 1 := by
  simp_rw [noiseKernel_comm ρ _ y, sum_noiseKernel]

/-- **The semigroup law.** Applying the noise operators for `σ` and then `ρ` is applying the
noise operator for `ρ * σ`. In particular two noise operators commute. -/
@[simp] theorem noise_noise (ρ σ : ℝ) (f : (ι → ZMod 2) → ℝ) :
    noise ρ (noise σ f) = noise (ρ * σ) f := by
  refine walshCoeff_injective (funext fun S ↦ ?_)
  simp only [walshCoeff_noise, mul_pow]
  ring

/-- The noise operator for `ρ = 1` is the identity. -/
@[simp] theorem noise_one_left (f : (ι → ZMod 2) → ℝ) : noise 1 f = f := by
  refine walshCoeff_injective (funext fun S ↦ ?_)
  simp

/-- The noise operator for `ρ = 0` sends a function to the constant function with value its
mean. -/
@[simp] theorem noise_zero_left (f : (ι → ZMod 2) → ℝ) : noise 0 f = fun _ ↦ 𝔼 x, f x := by
  refine walshCoeff_injective (funext fun S ↦ ?_)
  simp only [walshCoeff_noise, walshCoeff_const]
  split_ifs with h <;> simp [h]

/-- Changing the sign of `ρ` composes the noise operator with the translation by the all-ones
vector. -/
theorem noise_neg_left (ρ : ℝ) (f : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    noise (-ρ) f x = noise ρ f (x + 1) := by
  simp only [noise_def, noiseKernel_neg_left]

/-- The noise operator for `ρ = -1` is the translation by the all-ones vector. -/
@[simp] theorem noise_neg_one_left (f : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    noise (-1) f x = f (x + 1) := by
  rw [noise_neg_left, noise_one_left]

/-- On the cube of dimension `0` every noise operator is the identity. -/
theorem noise_of_isEmpty [IsEmpty ι] (ρ : ℝ) (f : (ι → ZMod 2) → ℝ) : noise ρ f = f := by
  refine walshCoeff_injective (funext fun S ↦ ?_)
  rw [walshCoeff_noise, S.eq_empty_of_isEmpty]
  simp

/-- Transporting the noise operator along a bijection of coordinate sets. -/
lemma noise_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (ρ : ℝ) (e : ι ≃ κ)
    (g : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    noise ρ (fun y : κ → ZMod 2 ↦ g (y ∘ e)) (x ∘ e.symm) = noise ρ g x := by
  let eC : (ι → ZMod 2) ≃ (κ → ZMod 2) := e.arrowCongr (Equiv.refl (ZMod 2))
  rw [noise_def, noise_def, ← Equiv.sum_comp eC]
  refine sum_congr rfl fun y _ ↦ ?_
  have hk : noiseKernel ρ (x ∘ e.symm) (eC y) = noiseKernel ρ x y := by
    rw [noiseKernel_def, noiseKernel_def]
    exact (Fintype.prod_equiv e _ _ fun i ↦ by simp [eC]).symm
  rw [hk]
  congr 1
  exact congrArg g (funext fun i ↦ by simp [eC])

omit [Fintype ι] [DecidableEq ι] in
/-- Factoring the noise operator on `Fin (n + 1) → ZMod 2` along the first coordinate. -/
lemma noise_finSucc (n : ℕ) (ρ : ℝ) (g : (Fin (n + 1) → ZMod 2) → ℝ)
    (b : ZMod 2) (y : Fin n → ZMod 2) :
    noise ρ g (Fin.cons b y) =
      ((1 + ρ * (-1) ^ b.val) / 2) * noise ρ (fun z ↦ g (Fin.cons 0 z)) y +
      ((1 + ρ * (-1) ^ (b + 1).val) / 2) * noise ρ (fun z ↦ g (Fin.cons 1 z)) y := by
  rw [noise_def, ← Equiv.sum_comp (Fin.consEquiv fun _ ↦ ZMod 2), Fintype.sum_prod_type,
    ZMod.sum_univ_two]
  congr 1 <;>
  · simp only [Fin.consEquiv_apply, noise_def, mul_sum, noiseKernel_def, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, add_zero]
    refine sum_congr rfl fun z _ ↦ by ring

omit [Fintype ι] [DecidableEq ι] in
/-- Expanding `𝔼 x, f x * noise ρ g x` on `Fin (n + 1) → ZMod 2` along the first coordinate. -/
lemma expect_mul_noise_finSucc (n : ℕ) (ρ : ℝ) (f g : (Fin (n + 1) → ZMod 2) → ℝ) :
    𝔼 x, f x * noise ρ g x =
      ((1 + ρ) / 2 * (𝔼 y, f (Fin.cons 0 y) * noise ρ (fun z ↦ g (Fin.cons 0 z)) y) +
        (1 - ρ) / 2 * (𝔼 y, f (Fin.cons 0 y) * noise ρ (fun z ↦ g (Fin.cons 1 z)) y) +
        (1 - ρ) / 2 * (𝔼 y, f (Fin.cons 1 y) * noise ρ (fun z ↦ g (Fin.cons 0 z)) y) +
        (1 + ρ) / 2 * (𝔼 y, f (Fin.cons 1 y) * noise ρ (fun z ↦ g (Fin.cons 1 z)) y)) / 2 := by
  rw [expect_finSucc]
  simp only [noise_finSucc, ZMod.val_zero, zero_add, ZMod.val_one, CharTwo.add_self_eq_zero,
    pow_zero, pow_one, mul_one, mul_neg_one, ← sub_eq_add_neg, mul_add (f _),
    mul_left_comm (f _) ((1 + ρ) / 2), mul_left_comm (f _) ((1 - ρ) / 2),
    expect_add_distrib, ← mul_expect]
  ring

/-- **Self-adjointness.** The noise operator is self-adjoint for the uniform probability measure
on the cube. -/
theorem expect_mul_noise_comm (ρ : ℝ) (f g : (ι → ZMod 2) → ℝ) :
    𝔼 x, g x * noise ρ f x = 𝔼 x, f x * noise ρ g x := by
  -- The matrix of the kernel is symmetric.
  have hM : (Matrix.of (noiseKernel (ι := ι) ρ))ᵀ = Matrix.of (noiseKernel ρ) := by
    ext x y
    simpa only [Matrix.transpose_apply, Matrix.of_apply] using noiseKernel_comm ρ y x
  have h := Matrix.dotProduct_transpose_mulVec (Matrix.of (noiseKernel ρ)) g f
  rw [hM] at h
  simp only [Fintype.expect_eq_sum_div_card, noise_eq_mulVec]
  -- Unfolding `dotProduct` turns `h` into the equality of the two sums over the cube.
  simpa only [dotProduct] using congrArg (· / (Fintype.card (ι → ZMod 2) : ℝ)) h

/-- **Contraction.** For `|ρ| ≤ 1` and `1 ≤ p`, the noise operator does not increase the `L^p`
norm. -/
theorem cubeNorm_noise_le_of_abs_le_one {ρ p : ℝ} (hρ : |ρ| ≤ 1) (hp : 1 ≤ p)
    (f : (ι → ZMod 2) → ℝ) :
    cubeNorm p (noise ρ f) ≤ cubeNorm p f := by
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  -- Jensen's inequality for the probability `noiseKernel ρ x` on `y`.
  have hx (x : ι → ZMod 2) : |noise ρ f x| ^ p ≤ ∑ y, noiseKernel ρ x y * |f y| ^ p := by
    rw [noise_def]
    calc |∑ y, noiseKernel ρ x y * f y| ^ p ≤ (∑ y, noiseKernel ρ x y * |f y|) ^ p := by
          refine rpow_le_rpow (abs_nonneg _) ?_ hp₀
          refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun y _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (noiseKernel_nonneg hρ x y)]
      _ ≤ ∑ y, noiseKernel ρ x y * |f y| ^ p :=
          rpow_arith_mean_le_arith_mean_rpow _ _ _ (fun y _ ↦ noiseKernel_nonneg hρ x y)
            (sum_noiseKernel ρ x) (fun y _ ↦ abs_nonneg _) hp
  -- The matrix of the kernel is doubly stochastic, so it preserves the sum of `|f| ^ p`.
  have hM : Matrix.of (noiseKernel (ι := ι) ρ) ∈ doublyStochastic ℝ (ι → ZMod 2) := by
    simp only [mem_doublyStochastic_iff_sum, Matrix.of_apply]
    exact ⟨noiseKernel_nonneg hρ, sum_noiseKernel ρ, sum_noiseKernel_left ρ⟩
  have havg : 𝔼 x, ∑ y, noiseKernel ρ x y * |f y| ^ p = 𝔼 y, |f y| ^ p := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    congr 1
    simpa only [Matrix.mulVec_apply_eq_sum, Matrix.of_apply] using
      sum_mulVec_of_mem_doublyStochastic (x := fun y ↦ |f y| ^ p) hM
  rw [cubeNorm_def, cubeNorm_def]
  refine rpow_le_rpow (expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) ?_ (inv_nonneg.2 hp₀)
  exact (expect_le_expect fun x _ ↦ hx x).trans_eq havg

end TauCeti
