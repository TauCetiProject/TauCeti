/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.NumberTheory.EulerProduct.Logarithm
import TauCeti.NumberTheory.LSeries.Landau.Basic

/-!
# Absolute convergence of Euler products with positive logarithm

Let `N i` be positive integers and `α i j` complex numbers, `j` in a finite type, and consider the
Euler product `L(s) = ∏ᵢ ∏ⱼ (1 - α i j N i ^ (-s))⁻¹`. Suppose that all coefficients of its
logarithm are nonnegative, that the logarithm converges absolutely at some point, and that `L`
continues holomorphically to `Re s > σ₁`. Then the Euler product converges absolutely on
`Re s > σ₁`, it is the continuation there, and in particular the continuation has no zeros on that
half-plane. This is an application of Landau's theorem to the logarithm of `L`.

The coefficients of the logarithm are nonnegative for a family of roots paired with its conjugate,
that is for `∏ᵢ ∏_{j, l} (1 - α i j conj (α i l) N i ^ (-s))⁻¹`, since they are
`|∑ j, α i j ^ k| ^ 2 / k`. This is how Jacquet and Shalika prove that the Euler product of
`L(s, π × π^∨)` converges absolutely on `Re s > 1` for a unitary cuspidal representation `π` of
`GLₙ`. By the inequality between the arithmetic and geometric means, the Euler product of two
families `α` and `β` converges absolutely wherever those of `α` and of `β` with their conjugates
do. The same holds for the Euler product of `α` alone, where `∑ᵢ N i ^ (-s)` converges absolutely.

## Main results

* `TauCeti.EulerProduct.summable_logCoeff_of_differentiableOn`: absolute convergence on the
  half-plane of holomorphy.
* `TauCeti.EulerProduct.hasProd_of_differentiableOn`: the product there is the continuation.
* `TauCeti.EulerProduct.summable_logCoeff_pair`: absolute convergence for a pair of families.
* `TauCeti.EulerProduct.summable_logCoeff_of_pair_conj`: absolute convergence for one family.

## References

* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. **103** (1981), Lemma (5.2) and Theorem (5.3).
* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*,
  Lecture 9.
-/

public section

open Complex
open scoped ComplexConjugate ComplexOrder

namespace TauCeti.EulerProduct

variable {I ι κ : Type*} [Fintype ι] [Fintype κ] {N : I → ℕ} {α : I → ι → ℂ}

/-! ### Half-planes of convergence -/

/-- If the logarithm of `∏ᵢ ∏ⱼ (1 - α i j N i ^ (-s))⁻¹` converges absolutely at `s₀`, then it does
so at every `s` with `Re s₀ ≤ Re s`. -/
theorem summable_logCoeff_of_re_le (hN : ∀ i, N i ≠ 0) {s₀ s : ℂ} (hs : s₀.re ≤ s.re)
    (h : Summable (logCoeff fun i j ↦ α i j * (N i : ℂ) ^ (-s₀))) :
    Summable (logCoeff fun i j ↦ α i j * (N i : ℂ) ^ (-s)) := by
  refine h.norm.of_norm_bounded fun p ↦ ?_
  have hN0 : 0 < N p.1 := Nat.pos_of_ne_zero (hN p.1)
  rw [logCoeff_mul_right α fun i ↦ (N i : ℂ) ^ (-s),
    logCoeff_mul_right α fun i ↦ (N i : ℂ) ^ (-s₀), norm_mul, norm_mul, norm_pow, norm_pow,
    norm_natCast_cpow_of_pos hN0, norm_natCast_cpow_of_pos hN0]
  have h1 : (1 : ℝ) ≤ N p.1 := by exact_mod_cast hN0
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow_of_exponent_le h1 (by simpa using hs)) _) (norm_nonneg _)

/-- The abscissa of absolute convergence of the logarithm of an Euler product is at most the real
part of any point at which the logarithm converges absolutely. -/
theorem abscissaOfAbsConv_normFiberSum_logCoeff_le {s : ℂ}
    (h : Summable (logCoeff fun i j ↦ α i j * (N i : ℂ) ^ (-s))) :
    LSeries.abscissaOfAbsConv (normFiberSum N (logCoeff α)) ≤ s.re :=
  (LSeriesSummable_normFiberSum_logCoeff h).abscissaOfAbsConv_le

/-- If the logarithm of an Euler product converges absolutely on `Re s > σ`, then the product is
holomorphic there. -/
theorem differentiableOn_tprod (hN : ∀ i, N i ≠ 0) {σ : ℝ}
    (h : ∀ s : ℂ, σ < s.re → Summable (logCoeff fun i j ↦ α i j * (N i : ℂ) ^ (-s))) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∏' i, (∏ j, (1 - α i j * (N i : ℂ) ^ (-s)))⁻¹)
      {s | σ < s.re} := by
  refine DifferentiableOn.congr (f := fun s ↦ exp (LSeries (normFiberSum N (logCoeff α)) s)) ?_
    fun s hs ↦ (hasProd_exp_LSeries_normFiberSum hN (h s hs)).tprod_eq
  have hsub : {s : ℂ | σ < s.re} ⊆
      {s | LSeries.abscissaOfAbsConv (normFiberSum N (logCoeff α)) < s.re} := by
    intro s hs
    obtain ⟨y, hσy, hys⟩ := exists_between (Set.mem_ofPred.1 hs)
    exact (abscissaOfAbsConv_normFiberSum_logCoeff_le (h y (by simpa using hσy))).trans_lt
      (by simpa using hys)
  exact ((LSeries_differentiableOn _).mono hsub).cexp

/-! ### Euler products with nonnegative logarithmic coefficients -/

section Nonneg

variable (hN : ∀ i, N i ≠ 0) (hα : 0 ≤ logCoeff α) {s₀ : ℂ}
  (h₀ : Summable (logCoeff fun i j ↦ α i j * (N i : ℂ) ^ (-s₀)))
  {σ₁ x : ℝ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s : ℂ | σ₁ < s.re})
  (hFeq : ∀ s : ℂ, x < s.re →
    HasProd (fun i ↦ (∏ j, (1 - α i j * (N i : ℂ) ^ (-s)))⁻¹) (F s))
include hN hα h₀ hF hFeq

/-- **Absolute convergence from holomorphic continuation.** Let the logarithm of
`∏ᵢ ∏ⱼ (1 - α i j N i ^ (-s))⁻¹` have nonnegative coefficients and converge absolutely at some
point. If the product continues holomorphically to `Re s > σ₁`, then its logarithm converges
absolutely there. The continuation is not assumed to be free of zeros. -/
theorem summable_logCoeff_of_differentiableOn {s : ℂ} (hs : σ₁ < s.re) :
    Summable (logCoeff fun i j ↦ α i j * (N i : ℂ) ^ (-s)) := by
  have habs := abscissaOfAbsConv_normFiberSum_logCoeff_le h₀
  have hle : LSeries.abscissaOfAbsConv (normFiberSum N (logCoeff α)) ≤ σ₁ := by
    refine LSeries.abscissaOfAbsConv_le_of_differentiableOn_exp (x := max x s₀.re)
      (normFiberSum_nonneg hα) (habs.trans_lt (EReal.coe_lt_top _)).ne hF fun s hs ↦ ?_
    exact (hFeq s ((le_max_left _ _).trans_lt hs)).unique (hasProd_exp_LSeries_normFiberSum hN
      (summable_logCoeff_of_re_le hN ((le_max_right _ _).trans hs.le) h₀))
  refine (summable_of_LSeriesSummable_normFiberSum hN hα (s₀ := s₀) ?_
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re (hle.trans_lt (by exact_mod_cast hs)))).congr
    fun p ↦ (logCoeff_mul_right α (fun i ↦ (N i : ℂ) ^ (-s)) p).symm
  exact h₀.congr fun p ↦ logCoeff_mul_right α (fun i ↦ (N i : ℂ) ^ (-s₀)) p

/-- Under the hypotheses of `summable_logCoeff_of_differentiableOn`, the Euler product converges to
the continuation on all of `Re s > σ₁`. -/
theorem hasProd_of_differentiableOn {s : ℂ} (hs : σ₁ < s.re) :
    HasProd (fun i ↦ (∏ j, (1 - α i j * (N i : ℂ) ^ (-s)))⁻¹) (F s) := by
  have hsum {s : ℂ} (hs : σ₁ < s.re) := summable_logCoeff_of_differentiableOn hN hα h₀ hF hFeq hs
  have habs : LSeries.abscissaOfAbsConv (normFiberSum N (logCoeff α)) ≤ σ₁ :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      LSeriesSummable_normFiberSum_logCoeff (hsum (s := y) (by simpa using hy))
  have heq := LSeries.eqOn_exp_LSeries (x := max x σ₁) habs hF fun s hs ↦
    (hFeq s ((le_max_left _ _).trans_lt hs)).unique
      (hasProd_exp_LSeries_normFiberSum hN (hsum ((le_max_right _ _).trans_lt hs)))
  rw [heq hs]
  exact hasProd_exp_LSeries_normFiberSum hN (hsum hs)

end Nonneg

/-! ### Pairs of families -/

variable {β : I → κ → ℂ} {x : I → ℂ}

/-- The absolute values of the terms of the logarithm for a family of roots paired with its
conjugate. -/
private theorem norm_logCoeff_pair_conj (α : I → ι → ℂ) (x : I → ℂ) (p : I × ℕ) :
    ‖logCoeff (fun i (j : ι × ι) ↦ α i j.1 * conj (α i j.2) * x i) p‖ =
      (p.2 + 1 : ℕ) * ‖logCoeff α p‖ ^ 2 * ‖x p.1‖ ^ (p.2 + 1) := by
  rw [logCoeff_mul_right (fun i (j : ι × ι) ↦ α i j.1 * conj (α i j.2)) x p, logCoeff_mul_conj,
    norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (by positivity)]

/-- The logarithm of the Euler product of a pair `α`, `β` converges absolutely wherever those of
`α` and of `β` with their conjugates do. -/
theorem summable_logCoeff_pair
    (hα : Summable (logCoeff fun i (j : ι × ι) ↦ α i j.1 * conj (α i j.2) * x i))
    (hβ : Summable (logCoeff fun i (j : κ × κ) ↦ β i j.1 * conj (β i j.2) * x i)) :
    Summable (logCoeff fun i (j : ι × κ) ↦ α i j.1 * β i j.2 * x i) := by
  refine ((hα.norm.add hβ.norm).mul_left (1 / 2)).of_norm_bounded fun p ↦ ?_
  have h := mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖logCoeff α p‖ ‖logCoeff β p‖)
    (show 0 ≤ ((p.2 + 1 : ℕ) : ℝ) * ‖x p.1‖ ^ (p.2 + 1) by positivity)
  rw [logCoeff_mul_right (fun i (j : ι × κ) ↦ α i j.1 * β i j.2) x p, logCoeff_mul α β p,
    norm_logCoeff_pair_conj α x p, norm_logCoeff_pair_conj β x p, norm_mul, norm_mul, norm_mul,
    norm_pow, Complex.norm_natCast]
  linarith

/-- The logarithm of the Euler product of a family `α` converges absolutely wherever that of `α`
with its conjugate does, if the numbers `x i` are summable and lie in the open unit disc. -/
theorem summable_logCoeff_of_pair_conj
    (hα : Summable (logCoeff fun i (j : ι × ι) ↦ α i j.1 * conj (α i j.2) * x i))
    (hx : Summable fun i ↦ ‖x i‖) (hx1 : ∀ i, ‖x i‖ < 1) :
    Summable (logCoeff fun i j ↦ α i j * x i) := by
  have hone : Summable (logCoeff fun i (_ : Unit × Unit) ↦ 1 * conj (1 : ℂ) * x i) := by
    simp only [map_one, one_mul]
    exact summable_logCoeff (by simpa only [pi_norm_const] using hx)
      (by simpa only [pi_norm_const] using hx1)
  refine (summable_logCoeff_pair (β := fun _ (_ : Unit) ↦ (1 : ℂ)) hα hone).congr fun p ↦ ?_
  simp only [logCoeff_def, Fintype.sum_prod_type, mul_one, Finset.univ_unique,
    Finset.sum_singleton]

end TauCeti.EulerProduct
