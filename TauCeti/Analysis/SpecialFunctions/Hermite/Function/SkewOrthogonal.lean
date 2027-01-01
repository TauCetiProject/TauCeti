/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Dilation
public import TauCeti.MeasureTheory.Integral.Kernel.Pfaffian
public import TauCeti.MeasureTheory.Integral.MeanPrimitive
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Sign
import TauCeti.LinearAlgebra.SymplecticGroup
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Skew-orthogonal Hermite functions

For `c > 0` let `φₖ` be the Hermite functions dilated by `c`, an orthonormal family in `L²(ℝ)`, and
let `ε` be the mean primitive, `(ε f)(x) = ½ ∫ sign(x - y) f(y) dy`. The functions
`φ'₀, φ'₂, …, φ'₂ₘ₋₂` and `φ₀, φ₂, …, φ₂ₘ₋₂` form a canonical basis for the skew form
`(f, g) ↦ ∫ f · ε g`:

`∫ φ'₂ⱼ ε φ'₂ₖ = 0`,  `∫ φ₂ⱼ ε φ₂ₖ = 0`,  `∫ φ₂ⱼ ε φ'₂ₖ = -∫ φ'₂ₖ ε φ₂ⱼ = δⱼₖ`,

by the parity of the Hermite functions, `ε φ' = φ` and orthonormality. The matrix kernel attached
to this family is a Pfaffian projection kernel of rank `2m`. Since `φ'₂ₖ` is a combination of
`φ₂ₖ₋₁` and `φ₂ₖ₊₁`, its Pfaffian at `2m` points is a multiple of `det [φᵢ(xⱼ)]` times
`pf [sign(xⱼ - xᵢ)]`, and its entries telescope to those of the orthogonal projection onto
`φ₀, …, φ₂ₘ₋₁` plus a term of rank one: the upper right entry is

`∑_{k < 2m} φₖ(x) φₖ(y) + c √m φ₂ₘ₋₁(x) (ε φ₂ₘ)(y)`.

## Main definitions

* `TauCeti.skewHermiteFunction c m`: the skew-orthogonal functions `φ'₂ₖ` and `φ₂ₖ`, `k < m`.
* `TauCeti.skewHermiteKernel c m`: their matrix kernel.

## Main results

* `TauCeti.integral_skewHermiteFunction_mul_meanPrimitive`: skew-orthogonality.
* `TauCeti.integral_dilatedHermiteFunction_mul_meanPrimitive_eq_zero`: `ε φ₂ₘ` is orthogonal to
  `φ₀, …, φ₂ₘ₋₁`.
* `TauCeti.integral_dilatedHermiteFunction_mul_setIntegral_Iic`:
  `∫ φᵢ(x) ∫_{-∞}^x φ₂ₘ(y) dy dx = ½ ∫ φᵢ ∫ φ₂ₘ` for `0 < c` and `i < 2m`.
* `TauCeti.isPfaffianProjectionKernel_skewHermiteKernel`: the kernel is a Pfaffian projection
  kernel.
* `TauCeti.skewHermiteKernel_apply_zero_one` and its companions: the entries of the kernel.
* `TauCeti.skewHermiteKernel_apply_one_one_eq_integral`: the lower right entry is a primitive of the
  upper right one, minus `sign(x - y) / 2`.
* `TauCeti.hasDerivAt_skewHermiteKernel_zero_one`: the upper left entry is the derivative of the
  upper right one in the second variable.
* `TauCeti.exists_kernelPfaffian_skewHermiteKernel_eq_det_skewHermiteFunction`,
  `TauCeti.exists_kernelPfaffian_skewHermiteKernel_eq`: its Pfaffian at `2m` points, in terms of the
  skew-orthogonal functions and of the first `2m` Hermite functions.

## References

* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier (2004),
  Chapter 7.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.9.
-/

public section

noncomputable section

open MeasureTheory Matrix Finset

namespace TauCeti

variable {c : ℝ} {m : ℕ}

/-! ### The skew-orthogonal family -/

/-- The mean primitive of the derivative of a dilated Hermite function is the function itself. -/
@[simp]
theorem meanPrimitive_deriv_dilatedHermiteFunction (c : ℝ) (k : ℕ) :
    meanPrimitive (deriv (dilatedHermiteFunction c k)) = dilatedHermiteFunction c k :=
  meanPrimitive_eq_of_hasDerivAt
    (fun x ↦ (hasDerivAt_dilatedHermiteFunction c k x).differentiableAt.hasDerivAt)
    (integrable_deriv_dilatedHermiteFunction c k) (integrable_dilatedHermiteFunction c k)

/-- The **skew-orthogonal Hermite functions** at the scale `c`: the derivatives `φ'₂ₖ`, `k < m`, of
the even dilated Hermite functions, followed by the functions `φ₂ₖ` themselves. -/
def skewHermiteFunction (c : ℝ) (m : ℕ) : Fin m ⊕ Fin m → ℝ → ℝ :=
  Sum.elim (fun k ↦ deriv (dilatedHermiteFunction c (2 * k)))
    fun k ↦ dilatedHermiteFunction c (2 * k)

/-- The first `m` skew-orthogonal Hermite functions are the derivatives `φ'₂ₖ`. -/
@[simp]
theorem skewHermiteFunction_inl (c : ℝ) (k : Fin m) :
    skewHermiteFunction c m (.inl k) = deriv (dilatedHermiteFunction c (2 * k)) := (rfl)

/-- The last `m` skew-orthogonal Hermite functions are the functions `φ₂ₖ`. -/
@[simp]
theorem skewHermiteFunction_inr (c : ℝ) (k : Fin m) :
    skewHermiteFunction c m (.inr k) = dilatedHermiteFunction c (2 * k) := (rfl)

/-- The skew-orthogonal Hermite functions are integrable. -/
theorem integrable_skewHermiteFunction (c : ℝ) (i : Fin m ⊕ Fin m) :
    Integrable (skewHermiteFunction c m i) := by
  rcases i with k | k
  · exact integrable_deriv_dilatedHermiteFunction c _
  · exact integrable_dilatedHermiteFunction c _

/-- The skew-orthogonal Hermite functions are continuous. -/
theorem continuous_skewHermiteFunction (c : ℝ) (i : Fin m ⊕ Fin m) :
    Continuous (skewHermiteFunction c m i) := by
  rcases i with k | k
  · exact continuous_deriv_dilatedHermiteFunction c _
  · exact continuous_dilatedHermiteFunction c _

private theorem dilatedHermiteFunction_two_mul_neg (c : ℝ) (k : ℕ) (x : ℝ) :
    dilatedHermiteFunction c (2 * k) (-x) = dilatedHermiteFunction c (2 * k) x := by
  rw [dilatedHermiteFunction_neg, (even_two_mul k).neg_one_pow, one_mul]

/-- **Skew-orthogonality.** In the functions `φ'₂ₖ`, `φ₂ₖ`, the skew form `(f, g) ↦ ∫ f · ε g` has
the canonical matrix `Matrix.J`. -/
theorem integral_skewHermiteFunction_mul_meanPrimitive (hc : 0 < c) (i j : Fin m ⊕ Fin m) :
    ∫ x, skewHermiteFunction c m i x * meanPrimitive (skewHermiteFunction c m j) x =
      Matrix.J (Fin m) ℝ i j := by
  have horth (i j : Fin m) :
      ∫ x, dilatedHermiteFunction c (2 * i) x * dilatedHermiteFunction c (2 * j) x =
        (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
    rw [integral_dilatedHermiteFunction_mul_dilatedHermiteFunction hc, Matrix.one_apply]
    exact if_congr (by omega) rfl rfl
  rcases i with i | i <;> rcases j with j | j
  · -- The derivative of an even function is odd.
    simp only [skewHermiteFunction_inl, meanPrimitive_deriv_dilatedHermiteFunction, Matrix.J,
      fromBlocks_apply₁₁, Matrix.zero_apply]
    refine MeasureTheory.integral_eq_zero_of_odd (.of_forall fun x ↦ ?_)
    rw [dilatedHermiteFunction_two_mul_neg, deriv_neg_eq_neg_of_eventually_even
      (.of_forall (dilatedHermiteFunction_two_mul_neg c i)), neg_mul]
  · rw [integral_mul_meanPrimitive (integrable_skewHermiteFunction c _)
      (integrable_skewHermiteFunction c _)]
    simp only [skewHermiteFunction_inl, skewHermiteFunction_inr,
      meanPrimitive_deriv_dilatedHermiteFunction, Matrix.J, fromBlocks_apply₁₂, Matrix.neg_apply]
    rw [horth, Matrix.one_apply, Matrix.one_apply]
    simp only [eq_comm]
  · simp only [skewHermiteFunction_inl, skewHermiteFunction_inr,
      meanPrimitive_deriv_dilatedHermiteFunction, Matrix.J, fromBlocks_apply₂₁]
    exact horth i j
  · -- The mean primitive of an even function is odd.
    simp only [skewHermiteFunction_inr, Matrix.J, fromBlocks_apply₂₂, Matrix.zero_apply]
    refine MeasureTheory.integral_eq_zero_of_odd (.of_forall fun x ↦ ?_)
    rw [dilatedHermiteFunction_two_mul_neg, meanPrimitive_apply_neg (c := 1) fun y ↦ by
      rw [dilatedHermiteFunction_two_mul_neg, one_mul]]
    ring

/-- For `0 < c` and even `n` the mean primitive of `φₙ` is orthogonal to `φ₀, …, φₙ₋₁`. For `φ₀`
this is a case of the skew-orthogonality, and the ladder relation and `ε φ' = φ` propagate it. -/
theorem integral_dilatedHermiteFunction_mul_meanPrimitive_eq_zero (hc : 0 < c) {i : ℕ}
    (hi : i < 2 * m) :
    ∫ x, dilatedHermiteFunction c i x * meanPrimitive (dilatedHermiteFunction c (2 * m)) x = 0 := by
  have hint (j : ℕ) : Integrable fun x ↦ dilatedHermiteFunction c j x *
      meanPrimitive (dilatedHermiteFunction c (2 * m)) x :=
    (integrable_dilatedHermiteFunction c j).mul_bdd
      (continuous_meanPrimitive (integrable_dilatedHermiteFunction c _)).aestronglyMeasurable
      (.of_forall fun x ↦ abs_meanPrimitive_le (integrable_dilatedHermiteFunction c _) x)
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | i
    · simpa [Matrix.J] using integral_skewHermiteFunction_mul_meanPrimitive (m := m + 1) hc
        (.inr 0) (.inr (Fin.last m))
    · have h := integral_mul_meanPrimitive (integrable_deriv_dilatedHermiteFunction c i)
        (integrable_dilatedHermiteFunction c (2 * m))
      rw [meanPrimitive_deriv_dilatedHermiteFunction,
        integral_dilatedHermiteFunction_mul_dilatedHermiteFunction hc, ite_eq_right (by omega),
        neg_zero] at h
      simp only [deriv_dilatedHermiteFunction, sub_mul, mul_assoc] at h
      simp only [← mul_assoc c] at h
      rw [integral_sub ((hint _).const_mul _) ((hint _).const_mul _), integral_const_mul,
        integral_const_mul] at h
      have h0 : c * √((i : ℝ) / 2) * ∫ x, dilatedHermiteFunction c (i - 1) x *
          meanPrimitive (dilatedHermiteFunction c (2 * m)) x = 0 := by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · simp
        · rw [ih (i - 1) (by omega) (by omega), mul_zero]
      rw [h0, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.1 h).resolve_left (by positivity)

/-- `∫ φᵢ(x) ∫_{y ≤ x} φₙ(y) dy dx = ½ ∫ φᵢ ∫ φₙ` for `0 < c`, even `n` and `i < n`. -/
theorem integral_dilatedHermiteFunction_mul_setIntegral_Iic (hc : 0 < c) {i : ℕ} (hi : i < 2 * m) :
    ∫ x, dilatedHermiteFunction c i x * ∫ y in Set.Iic x, dilatedHermiteFunction c (2 * m) y =
      (∫ x, dilatedHermiteFunction c i x) * (∫ x, dilatedHermiteFunction c (2 * m) x) / 2 := by
  have hint := integrable_dilatedHermiteFunction c
  have h := integral_dilatedHermiteFunction_mul_meanPrimitive_eq_zero hc hi
  simp only [(hint _).meanPrimitive_eq_setIntegral_Iic, mul_sub] at h
  rw [integral_sub ((hint _).mul_setIntegral_Iic (hint _)) ((hint _).mul_const _),
    integral_mul_const, sub_eq_zero] at h
  rw [h]
  ring

/-! ### The matrix kernel -/

/-- The **matrix kernel of the skew-orthogonal Hermite functions** `f = (φ'₂ₖ, φ₂ₖ)`, `k < m`: the
corrected pair kernel `(G x)ᵀ * J * G y - !![0, 0; 0, sign(x - y) / 2]`, where `G x` has the columns
`f x` and `(ε f) x`. -/
def skewHermiteKernel (c : ℝ) (m : ℕ) : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  correctedPairKernel (Matrix.J (Fin m) ℝ)
    (fun x ↦ of fun i ↦ ![skewHermiteFunction c m i x, meanPrimitive (skewHermiteFunction c m i) x])
    fun x y ↦ (SignType.sign (x - y) : ℝ) / 2

/-- The defining formula of `TauCeti.skewHermiteKernel`. -/
theorem skewHermiteKernel_def (c : ℝ) (m : ℕ) : skewHermiteKernel c m =
    correctedPairKernel (Matrix.J (Fin m) ℝ)
      (fun x ↦ of fun i ↦
        ![skewHermiteFunction c m i x, meanPrimitive (skewHermiteFunction c m i) x])
      fun x y ↦ (SignType.sign (x - y) : ℝ) / 2 :=
  (rfl)

/-- The kernel of the skew-orthogonal Hermite functions is skew: `K(y, x)ᵀ = -K(x, y)`. -/
theorem skewHermiteKernel_transpose (c : ℝ) (m : ℕ) (x y : ℝ) :
    (skewHermiteKernel c m y x)ᵀ = -skewHermiteKernel c m x y := by
  rw [skewHermiteKernel_def]
  exact correctedPairKernel_transpose (Matrix.J_transpose (Fin m) ℝ) sign_sub_div_two_swap _ x y

/-- **The kernel of the skew-orthogonal Hermite functions is a Pfaffian projection kernel**, of
rank `2m`. -/
theorem isPfaffianProjectionKernel_skewHermiteKernel (hc : 0 < c) (m : ℕ) :
    IsPfaffianProjectionKernel (skewHermiteKernel c m) volume (2 * m) := by
  have hcard : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by simp [two_mul]
  rw [skewHermiteKernel_def, ← hcard]
  refine isPfaffianProjectionKernel_correctedPairKernel sign_sub_div_two_swap
    (Matrix.J_transpose _ _)
    (fun i x ↦ integrable_sign_sub_div_two_mul (integrable_skewHermiteFunction c i) x)
    (fun i x ↦ (meanPrimitive_def _ x).symm) (fun i j ↦ ?_) ?_
  · exact (integrable_skewHermiteFunction c i).mul_bdd
      (c := 1 / 2 * ∫ y, |skewHermiteFunction c m j y|)
      (continuous_meanPrimitive (integrable_skewHermiteFunction c j)).aestronglyMeasurable
      (.of_forall fun x ↦ abs_meanPrimitive_le (integrable_skewHermiteFunction c j) x)
  · have h : (of fun i j ↦ ∫ x, skewHermiteFunction c m i x *
        meanPrimitive (skewHermiteFunction c m j) x) = Matrix.J (Fin m) ℝ := by
      ext i j
      exact integral_skewHermiteFunction_mul_meanPrimitive hc i j
    rw [h, Matrix.J_squared]

/-- The entries of the kernel of the skew-orthogonal Hermite functions are measurable. -/
theorem measurable_skewHermiteKernel (c : ℝ) (m : ℕ) (σ τ : Fin 2) :
    Measurable fun p : ℝ × ℝ ↦ skewHermiteKernel c m p.1 p.2 σ τ := by
  rw [skewHermiteKernel_def]
  refine measurable_correctedPairKernel (fun i σ ↦ ?_) measurable_sign_sub_div_two σ τ
  fin_cases σ
  · exact (continuous_skewHermiteFunction c i).measurable
  · exact (continuous_meanPrimitive (integrable_skewHermiteFunction c i)).measurable

/-- The kernel of the `2m` skew-orthogonal Hermite functions has vanishing Pfaffians at more than
`2m` points. -/
theorem kernelPfaffian_skewHermiteKernel_eq_zero_of_card_lt (c : ℝ) {κ : Type*} [Fintype κ]
    [LinearOrder κ] (hκ : 2 * m < Fintype.card κ) (x : κ → ℝ) :
    kernelPfaffian (skewHermiteKernel c m) x = 0 := by
  rw [skewHermiteKernel_def]
  exact kernelPfaffian_correctedPairKernel_eq_zero_of_card_lt (Matrix.J_transpose _ _)
    (Matrix.J_apply_self _ _) _ _ (by simpa [two_mul] using hκ) x

/-- **The Pfaffian of the skew-orthogonal Hermite kernel at `2m` points, in terms of the
skew-orthogonal functions** `fᵢ`, numbered by the points through `e`, is a multiple of
`det [fᵢ(xⱼ)]` times `pf [sign(xᵢ - xⱼ) / 2]`. -/
theorem exists_kernelPfaffian_skewHermiteKernel_eq_det_skewHermiteFunction (c : ℝ) {κ : Type*}
    [Fintype κ] [LinearOrder κ] (e : κ ≃ Fin m ⊕ Fin m) :
    ∃ a : ℝ, ∀ x : κ → ℝ, kernelPfaffian (skewHermiteKernel c m) x =
      a * det (of fun i j ↦ skewHermiteFunction c m (e i) (x j)) *
        pfaffian (of fun i j ↦ (SignType.sign (x i - x j) : ℝ) / 2) := by
  obtain ⟨a, ha⟩ := exists_kernelPfaffian_correctedPairKernel_eq
    (Matrix.J_transpose (Fin m) ℝ) (Matrix.J_apply_self _ _)
    (fun x ↦ of fun i ↦
      ![skewHermiteFunction c m i x, meanPrimitive (skewHermiteFunction c m i) x])
    (fun x y ↦ (SignType.sign (x - y) : ℝ) / 2) e
  exact ⟨a, fun x ↦ by simpa only [skewHermiteKernel_def, of_apply, cons_val_zero] using ha x⟩

/-- **The Pfaffian of the skew-orthogonal Hermite kernel at `2m` points** is a multiple of
`det [φᵢ(xⱼ)]`, for the first `2m` dilated Hermite functions `φᵢ`, times `pf [sign(xⱼ - xᵢ)]`. -/
theorem exists_kernelPfaffian_skewHermiteKernel_eq (c : ℝ) (m : ℕ) :
    ∃ a : ℝ, ∀ x : Fin (2 * m) → ℝ, kernelPfaffian (skewHermiteKernel c m) x =
      a * det (of fun i j : Fin (2 * m) ↦ dilatedHermiteFunction c i (x j)) *
        pfaffian (of fun i j ↦ (SignType.sign (x j - x i) : ℝ)) := by
  let e : Fin (2 * m) ≃ Fin m ⊕ Fin m := (finCongr (two_mul m)).trans finSumFinEquiv.symm
  obtain ⟨a, ha⟩ := exists_kernelPfaffian_skewHermiteKernel_eq_det_skewHermiteFunction c e
  -- The skew-orthogonal functions are combinations of the first `2m` Hermite functions.
  have hsingle (j : Fin (2 * m)) (x : ℝ) : dilatedHermiteFunction c j x =
      ∑ i : Fin (2 * m), (Pi.single j 1 : Fin (2 * m) → ℝ) i * dilatedHermiteFunction c i x := by
    simp [Pi.single_apply]
  have hcomb (i : Fin m ⊕ Fin m) : ∃ v : Fin (2 * m) → ℝ, ∀ x,
      skewHermiteFunction c m i x = ∑ j, v j * dilatedHermiteFunction c j x := by
    rcases i with k | k
    · refine ⟨(c * √((2 * (k : ℕ) : ℕ) / 2)) • Pi.single ⟨2 * k - 1, by omega⟩ 1 -
        (c * √(((2 * (k : ℕ) : ℕ) + 1) / 2)) • Pi.single ⟨2 * k + 1, by omega⟩ 1, fun x ↦ ?_⟩
      rw [skewHermiteFunction_inl, deriv_dilatedHermiteFunction,
        hsingle ⟨2 * k - 1, by omega⟩, hsingle ⟨2 * k + 1, by omega⟩]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    · exact ⟨Pi.single ⟨2 * k, by omega⟩ 1, fun x ↦ hsingle ⟨2 * k, by omega⟩ x⟩
  choose V hV using hcomb
  refine ⟨a * det (of fun i j ↦ V (e i) j) * (-1 / 2) ^ m, fun x ↦ ?_⟩
  have hdet : det (of fun i j ↦ skewHermiteFunction c m (e i) (x j)) =
      det (of fun i j ↦ V (e i) j) *
        det (of fun i j : Fin (2 * m) ↦ dilatedHermiteFunction c i (x j)) := by
    rw [← det_mul]
    congr 1
    ext i j
    simp only [of_apply, Matrix.mul_apply, hV]
  rw [ha, hdet, pfaffian_of_sign_sub_swap_div_two,
    Fintype.card_fin, Nat.mul_div_cancel_left _ two_pos]
  ring

/-! ### The entries of the kernel -/

/-- Telescoping of `∑ (p₂ₖ g₂ₖ - q₂ₖ h₂ₖ)` when `q₂ₖ` and `g₂ₖ₊₁` are given by ladder relations. -/
private theorem sum_mul_sub_mul_eq {p q g h α : ℕ → ℝ}
    (h0 : α 0 = 0)
    (hq : ∀ k, q (2 * k) = α (2 * k) * p (2 * k - 1) - α (2 * k + 1) * p (2 * k + 1))
    (hg : ∀ k, g (2 * k + 1) = α (2 * k + 1) * h (2 * k) - α (2 * k + 2) * h (2 * k + 2)) (m : ℕ) :
    ∑ k ∈ range m, (p (2 * k) * g (2 * k) - q (2 * k) * h (2 * k)) =
      ∑ k ∈ range (2 * m), p k * g k + α (2 * m) * p (2 * m - 1) * h (2 * m) := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, hq m, hg m, Nat.add_sub_cancel]
    ring

private theorem skewHermiteKernel_apply (c : ℝ) (m : ℕ) (x y : ℝ) (σ τ : Fin 2) :
    skewHermiteKernel c m x y σ τ = ∑ k ∈ range m,
      (![dilatedHermiteFunction c (2 * k) x, meanPrimitive (dilatedHermiteFunction c (2 * k)) x] σ *
        ![deriv (dilatedHermiteFunction c (2 * k)) y, dilatedHermiteFunction c (2 * k) y] τ -
      ![deriv (dilatedHermiteFunction c (2 * k)) x, dilatedHermiteFunction c (2 * k) x] σ *
        ![dilatedHermiteFunction c (2 * k) y, meanPrimitive (dilatedHermiteFunction c (2 * k)) y] τ)
      - !![0, 0; 0, (SignType.sign (x - y) : ℝ) / 2] σ τ := by
  rw [skewHermiteKernel_def, correctedPairKernel_def, Matrix.sub_apply, Matrix.mul_assoc,
    Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range (fun k ↦ _ - _)]
  congr 1
  simp only [transpose_apply, of_apply, Fintype.sum_sum_type, Matrix.mul_apply, Matrix.J,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.neg_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
    skewHermiteFunction_inl, skewHermiteFunction_inr, meanPrimitive_deriv_dilatedHermiteFunction,
    Matrix.one_apply, neg_mul, ite_mul, one_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, mul_neg]
  rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]

/-- The ladder relations of the dilated Hermite functions and of their mean primitives. -/
private theorem dilatedHermiteFunction_eq_meanPrimitive (c : ℝ) (k : ℕ) (x : ℝ) :
    dilatedHermiteFunction c k x =
      c * √(k / 2) * meanPrimitive (dilatedHermiteFunction c (k - 1)) x -
        c * √((k + 1) / 2) * meanPrimitive (dilatedHermiteFunction c (k + 1)) x := by
  have hd : deriv (dilatedHermiteFunction c k) =
      (c * √(k / 2)) • dilatedHermiteFunction c (k - 1) -
        (c * √((k + 1) / 2)) • dilatedHermiteFunction c (k + 1) :=
    funext (deriv_dilatedHermiteFunction c k)
  have h := congrFun (congrArg meanPrimitive hd) x
  rwa [meanPrimitive_deriv_dilatedHermiteFunction,
    meanPrimitive_sub ((integrable_dilatedHermiteFunction c _).smul _)
      ((integrable_dilatedHermiteFunction c _).smul _), meanPrimitive_const_smul,
    meanPrimitive_const_smul] at h

/-- **The upper right entry of the skew-orthogonal Hermite kernel** is the kernel of the orthogonal
projection onto the first `2m` dilated Hermite functions `φₖ`, plus the rank-one term
`c √m φ₂ₘ₋₁(x) (ε φ₂ₘ)(y)`. -/
theorem skewHermiteKernel_apply_zero_one (c : ℝ) (m : ℕ) (x y : ℝ) :
    skewHermiteKernel c m x y 0 1 =
      ∑ k ∈ range (2 * m), dilatedHermiteFunction c k x * dilatedHermiteFunction c k y +
        c * √m * dilatedHermiteFunction c (2 * m - 1) x *
          meanPrimitive (dilatedHermiteFunction c (2 * m)) y := by
  have h := sum_mul_sub_mul_eq (α := fun k ↦ c * √(k / 2)) (by simp)
    (p := fun k ↦ dilatedHermiteFunction c k x) (q := fun k ↦ deriv (dilatedHermiteFunction c k) x)
    (g := fun k ↦ dilatedHermiteFunction c k y)
    (h := fun k ↦ meanPrimitive (dilatedHermiteFunction c k) y)
    (fun k ↦ by simp)
    (fun k ↦ by simpa [add_assoc, one_add_one_eq_two] using
      dilatedHermiteFunction_eq_meanPrimitive c (2 * k + 1) y) m
  rw [skewHermiteKernel_apply]
  simpa using h

/-- **The upper left entry of the skew-orthogonal Hermite kernel** is
`∑_{k < 2m} φₖ(x) φ'ₖ(y) + c √m φ₂ₘ₋₁(x) φ₂ₘ(y)`, for the dilated Hermite functions `φₖ`. -/
theorem skewHermiteKernel_apply_zero_zero (c : ℝ) (m : ℕ) (x y : ℝ) :
    skewHermiteKernel c m x y 0 0 =
      ∑ k ∈ range (2 * m), dilatedHermiteFunction c k x * deriv (dilatedHermiteFunction c k) y +
        c * √m * dilatedHermiteFunction c (2 * m - 1) x * dilatedHermiteFunction c (2 * m) y := by
  have h := sum_mul_sub_mul_eq (α := fun k ↦ c * √(k / 2)) (by simp)
    (p := fun k ↦ dilatedHermiteFunction c k x) (q := fun k ↦ deriv (dilatedHermiteFunction c k) x)
    (g := fun k ↦ deriv (dilatedHermiteFunction c k) y) (h := fun k ↦ dilatedHermiteFunction c k y)
    (fun k ↦ by simp)
    (fun k ↦ by simp [add_assoc, one_add_one_eq_two]) m
  rw [skewHermiteKernel_apply]
  simpa using h

/-- **The lower right entry of the skew-orthogonal Hermite kernel** is
`∑_{k < 2m} (ε φₖ)(x) φₖ(y) + c √m (ε φ₂ₘ₋₁)(x) (ε φ₂ₘ)(y) - sign(x - y) / 2`, for the dilated
Hermite functions `φₖ` and the mean primitive `ε`. -/
theorem skewHermiteKernel_apply_one_one (c : ℝ) (m : ℕ) (x y : ℝ) :
    skewHermiteKernel c m x y 1 1 =
      ∑ k ∈ range (2 * m), meanPrimitive (dilatedHermiteFunction c k) x *
          dilatedHermiteFunction c k y +
        c * √m * meanPrimitive (dilatedHermiteFunction c (2 * m - 1)) x *
          meanPrimitive (dilatedHermiteFunction c (2 * m)) y -
        (SignType.sign (x - y) : ℝ) / 2 := by
  have h := sum_mul_sub_mul_eq (α := fun k ↦ c * √(k / 2)) (by simp)
    (p := fun k ↦ meanPrimitive (dilatedHermiteFunction c k) x)
    (q := fun k ↦ dilatedHermiteFunction c k x) (g := fun k ↦ dilatedHermiteFunction c k y)
    (h := fun k ↦ meanPrimitive (dilatedHermiteFunction c k) y)
    (fun k ↦ by simpa using dilatedHermiteFunction_eq_meanPrimitive c (2 * k) x)
    (fun k ↦ by simpa [add_assoc, one_add_one_eq_two] using
      dilatedHermiteFunction_eq_meanPrimitive c (2 * k + 1) y) m
  rw [skewHermiteKernel_apply]
  simpa using h

/-- **The lower left entry of the skew-orthogonal Hermite kernel** is the negative of the upper
right one with the variables exchanged. -/
theorem skewHermiteKernel_apply_one_zero (c : ℝ) (m : ℕ) (x y : ℝ) :
    skewHermiteKernel c m x y 1 0 = -skewHermiteKernel c m y x 0 1 := by
  exact congrFun₂ (skewHermiteKernel_transpose c m y x) 0 1

/-- **The lower right entry of the skew-orthogonal Hermite kernel is a primitive of the upper right
one**, apart from its jump on the diagonal: `K(x, y)₁₁ = ∫_y^x K(t, y)₀₁ dt - sign(x - y) / 2`. -/
theorem skewHermiteKernel_apply_one_one_eq_integral (c : ℝ) (m : ℕ) (x y : ℝ) :
    skewHermiteKernel c m x y 1 1 =
      (∫ t in y..x, skewHermiteKernel c m t y 0 1) - (SignType.sign (x - y) : ℝ) / 2 := by
  -- on the diagonal the entry vanishes, by skewness
  have h0 : skewHermiteKernel c m y y 1 1 = 0 :=
    self_eq_neg.1 (congrFun₂ (skewHermiteKernel_transpose c m y y) 1 1)
  have hincr (k : ℕ) (a : ℝ) : ∫ t in y..x, dilatedHermiteFunction c k t * a =
      meanPrimitive (dilatedHermiteFunction c k) x * a -
        meanPrimitive (dilatedHermiteFunction c k) y * a := by
    rw [intervalIntegral.integral_mul_const,
      ← (integrable_dilatedHermiteFunction c k).meanPrimitive_sub_meanPrimitive, sub_mul]
  rw [skewHermiteKernel_apply_one_one, sub_self, sign_zero, SignType.coe_zero, zero_div,
    sub_zero] at h0
  have h01 (t : ℝ) : skewHermiteKernel c m t y 0 1 =
      ∑ k ∈ range (2 * m), dilatedHermiteFunction c k t * dilatedHermiteFunction c k y +
        dilatedHermiteFunction c (2 * m - 1) t *
          (c * √m * meanPrimitive (dilatedHermiteFunction c (2 * m)) y) := by
    rw [skewHermiteKernel_apply_zero_one]
    ring
  simp only [h01]
  rw [skewHermiteKernel_apply_one_one, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_finsetSum fun k _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  simp only [hincr, sum_sub_distrib]
  linear_combination h0

/-- **The upper left entry of the skew-orthogonal Hermite kernel is the derivative of the upper
right one** in the second variable. -/
theorem hasDerivAt_skewHermiteKernel_zero_one (c : ℝ) (m : ℕ) (x y : ℝ) :
    HasDerivAt (fun y ↦ skewHermiteKernel c m x y 0 1) (skewHermiteKernel c m x y 0 0) y := by
  have hφ (k : ℕ) : HasDerivAt (dilatedHermiteFunction c k)
      (deriv (dilatedHermiteFunction c k) y) y :=
    (hasDerivAt_dilatedHermiteFunction c k y).differentiableAt.hasDerivAt
  simp only [skewHermiteKernel_apply_zero_one, skewHermiteKernel_apply_zero_zero]
  exact (HasDerivAt.fun_sum fun k _ ↦ (hφ k).const_mul _).add
    (((integrable_dilatedHermiteFunction c _).hasDerivAt_meanPrimitive
      (hφ _).continuousAt).const_mul _)

/-- The upper right entry of the skew-orthogonal Hermite kernel is continuous. -/
theorem continuous_skewHermiteKernel_zero_one (c : ℝ) (m : ℕ) :
    Continuous fun p : ℝ × ℝ ↦ skewHermiteKernel c m p.1 p.2 0 1 := by
  have hc := continuous_meanPrimitive (integrable_dilatedHermiteFunction c (2 * m))
  simp only [skewHermiteKernel_apply_zero_one]
  fun_prop

/-- The upper left entry of the skew-orthogonal Hermite kernel is continuous. -/
theorem continuous_skewHermiteKernel_zero_zero (c : ℝ) (m : ℕ) :
    Continuous fun p : ℝ × ℝ ↦ skewHermiteKernel c m p.1 p.2 0 0 := by
  have hc (k : ℕ) := continuous_deriv_dilatedHermiteFunction c k
  simp only [skewHermiteKernel_apply_zero_zero]
  fun_prop

end TauCeti
