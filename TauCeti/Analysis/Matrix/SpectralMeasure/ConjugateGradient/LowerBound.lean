/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.Matrix.SpectralMeasure.ConjugateGradient
public import TauCeti.Analysis.Polynomial.LebesgueConstant
import TauCeti.Analysis.Matrix.SpectralMeasure.Vector.Diagonal
import TauCeti.Analysis.Polynomial.LebesgueConstant.ExtremalNodes
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ShiftedResidual
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.MeasureTheory.Integral.Bochner.Dirac

/-!
# A lower bound for Krylov methods, and the sharpness of the Chebyshev bound

Let `A` be positive definite and `x₀` a starting vector for `A x = b`, with initial error
`e₀ = x₀ − A⁻¹ b`. A Krylov method takes its `k`-th iterate in `x₀ + K_k(A, b − A x₀)`. This file
gives initial errors for which no such method is good: if the spectral measure of `A` at `e₀` is
carried by `k + 1` positive points `t_l`, with mass proportional to
`∏_{j ≠ l} |t_l − t_j|⁻¹ / t_l²` at `t_l`, then every point `y` of `x₀ + K_k(A, b − A x₀)` has
`‖y − A⁻¹ b‖_A ≥ V ‖e₀‖_A`, where

`V = (∑_l ∏_{j ≠ l} t_j / |t_j − t_l|)⁻¹`,

and conjugate gradients attains this bound. The number `V⁻¹` is the value at `0` of the Lebesgue
function `TauCeti.lebesgueFunction` of the points (`TauCeti.lebesgueFunction_zero`).

The error of `y` is `p(A) e₀` for a polynomial `p` of degree at most `k` with `p(0) = 1`, and the
masses are chosen so that `‖p(A) e₀‖_A²` is a multiple of `∑_l |ℓ_l(0)| |p(t_l)|²`, where `ℓ_l` are
the Lagrange basis polynomials of the points. The lower bound is then the Cauchy–Schwarz inequality
for `p(0) = ∑_l ℓ_l(0) p(t_l)`, and equality holds for the `p` with values `V · sign ℓ_l(0)`.

At the Chebyshev extremal points of `[α, β]`, `0 < α < β`, the number `V` is
`1 / T_k((β + α)/(β − α))`, the factor by which Chebyshev iteration on `[α, β]` reduces every error.
This lies between `q^k` and `2 q^k`, for `q = (√κ − 1)/(√κ + 1)` and `κ = β/α`. So the bound
`‖e_k‖_A ≤ 2 q^k ‖e₀‖_A` for conjugate gradients (`Matrix.IsCGIterate.energyNorm_sub_le`) is sharp
up to the factor `2` at every step `k`. The same instances bound every method whose `k`-th iterate
lies in `x₀ + K_k(A, b − A x₀)`, such as gradient descent with any step sizes or the heavy-ball
method: none of them has a `k`-th energy error below `‖e₀‖_A / T_k((β + α)/(β − α))` on all of them.

## Main results

* `Matrix.PosDef.inv_lebesgueFunction_mul_energyNorm_le_of_sub_mem_krylov`: the lower bound for
  every point of the affine Krylov space.
* `Matrix.IsCGIterate.energyNorm_sub_eq_inv_lebesgueFunction_mul`: conjugate gradients attains it.
* `Matrix.exists_posDef_forall_isCGIterate_energyNorm_eq`: the Chebyshev case, a system of size
  `k + 1` with spectrum in `[α, β]` on which the Chebyshev bound is attained at step `k`.

## References

* G. Meurant, Z. Strakoš, *The Lanczos and conjugate gradient algorithms in finite precision
  arithmetic*, Acta Numerica 15 (2006), 471–542, (3.7)–(3.8), p. 492.
* J. Liesen, P. Tichý, *Convergence analysis of Krylov subspace methods*, GAMM-Mitteilungen
  27 (2004), 153–173, §2, (14) and the remarks after it.
-/

public section

open Finset MeasureTheory Polynomial TauCeti
open scoped ComplexOrder

namespace Matrix

section General

variable {ι κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] [RCLike 𝕜]
  {A : Matrix ι ι 𝕜} {b x₀ x y : ι → 𝕜} {k : ℕ} {s : Finset κ} {t : κ → ℝ} {r : ℝ}

/-- If the scalar spectral measure of `A` at `e` has the masses `r |c_l| / t_l²` at the points
`t_l`, with `c_l = ∏_{j ≠ l} (t_l - t_j)⁻¹`, then `‖p(A) e‖_A²` is a fixed nonnegative multiple of
`∑ l, |ℓ_l(0)| |p(t_l)|²`, where `ℓ_l` are the Lagrange basis polynomials of the points. -/
private theorem exists_energyNorm_aeval_mulVec_sq_eq (hA : A.PosDef) (ht₀ : ∀ l ∈ s, 0 < t l)
    {e : ι → 𝕜} (hμ : hA.isHermitian.vectorSpectralMeasure e =
      ∑ l ∈ s, ENNReal.ofReal (r * |Lagrange.nodalWeight s t l| / t l ^ 2) •
        Measure.dirac (t l)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : 𝕜[X], energyNorm A (aeval A p *ᵥ e) ^ 2 =
      C * ∑ l ∈ s, |(Lagrange.basis s t l).eval 0| * ‖p.eval (t l : 𝕜)‖ ^ 2 := by
  have hT : 0 < ∏ j ∈ s, t j := prod_pos ht₀
  refine ⟨max r 0 / ∏ j ∈ s, t j, by positivity, fun p ↦ ?_⟩
  have hint : ∫ u, u * ‖aeval (u : 𝕜) p‖ ^ 2 ∂(∑ l ∈ s,
      ENNReal.ofReal (r * |Lagrange.nodalWeight s t l| / t l ^ 2) • Measure.dirac (t l)) =
      ∑ l ∈ s, (r * |Lagrange.nodalWeight s t l| / t l ^ 2).toNNReal •
        (t l * ‖aeval (t l : 𝕜) p‖ ^ 2) :=
    (Continuous.stronglyMeasurable
      (by simp only [coe_aeval_eq_eval]; fun_prop)).integral_finsetSum_smul_dirac _ _ _
  rw [hA.posSemidef.energyNorm_aeval_mulVec_sq, hμ, hint, mul_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  have htl := ht₀ l hl
  -- `|ℓ_l(0)| t_l = |c_l| ∏ j, t_j`
  have hℓ : |(Lagrange.basis s t l).eval 0| * t l =
      |Lagrange.nodalWeight s t l| * ∏ j ∈ s, t j := by
    rw [Lagrange.eval_basis, prod_div_distrib, Lagrange.nodalWeight, prod_inv_distrib, abs_div,
      abs_inv, abs_prod, ← mul_prod_erase s t hl, prod_congr rfl fun j hj ↦ by
        rw [zero_sub, abs_neg, abs_of_pos (ht₀ j (mem_of_mem_erase hj))]]
    ring
  have hℓ' : |(Lagrange.basis s t l).eval 0| =
      |Lagrange.nodalWeight s t l| * (∏ j ∈ s, t j) / t l := by
    rw [← hℓ, mul_div_cancel_right₀ _ htl.ne']
  have hr : max (r * |Lagrange.nodalWeight s t l| / t l ^ 2) 0 =
      max r 0 * |Lagrange.nodalWeight s t l| / t l ^ 2 := by
    rw [max_mul_of_nonneg _ _ (abs_nonneg _), zero_mul, ← max_div_div_right (sq_nonneg _), zero_div]
  rw [NNReal.smul_def, Real.coe_toNNReal', hr, smul_eq_mul, coe_aeval_eq_eval, hℓ']
  field_simp

/-- **A lower bound for all Krylov methods.** Let `A` be positive definite and let the scalar
spectral measure of `A` at the initial error `e₀ = x₀ - A⁻¹ b` have the masses `r |c_l| / t_l²` at
more than `k` distinct positive points `t_l`, `l ∈ s`, where `c_l = ∏_{j ≠ l} (t_l - t_j)⁻¹`. Then
every point `y` of the affine Krylov space `x₀ + K_k(A, b - A x₀)` has an error of energy norm at
least `V ‖e₀‖_A`. Here `V⁻¹ = ∑ l, ∏_{j ≠ l} t_j / |t_j - t_l|` is the value at `0` of the Lebesgue
function of the points (`TauCeti.lebesgueFunction_zero`). -/
theorem PosDef.inv_lebesgueFunction_mul_energyNorm_le_of_sub_mem_krylov (hA : A.PosDef)
    (ht : Set.InjOn t s) (ht₀ : ∀ l ∈ s, 0 < t l) (hk : k < #s)
    (hμ : hA.isHermitian.vectorSpectralMeasure (x₀ - A⁻¹ *ᵥ b) =
      ∑ l ∈ s, ENNReal.ofReal (r * |Lagrange.nodalWeight s t l| / t l ^ 2) • Measure.dirac (t l))
    (hy : y - x₀ ∈ krylov A (b - A *ᵥ x₀) k) :
    (lebesgueFunction s t 0)⁻¹ * energyNorm A (x₀ - A⁻¹ *ᵥ b) ≤ energyNorm A (y - A⁻¹ *ᵥ b) := by
  obtain ⟨C, hC, henergy⟩ := exists_energyNorm_aeval_mulVec_sq_eq hA ht₀ hμ
  obtain ⟨p, hp, hp0, hpy⟩ := exists_sub_inv_mulVec_eq_aeval_mulVec hA.isUnit hy
  have hL : 0 < lebesgueFunction s t 0 := one_pos.trans_le
    (one_le_lebesgueFunction ht (card_pos.1 (k.zero_le.trans_lt hk)) 0)
  have h₀ : energyNorm A (x₀ - A⁻¹ *ᵥ b) ^ 2 = C * lebesgueFunction s t 0 := by
    simpa [lebesgueFunction_def] using henergy 1
  have hdeg : p.degree < #s := (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast hk)
  have h := norm_eval_sq_le_lebesgueFunction_mul_sum ht hdeg 0
  rw [RCLike.ofReal_zero, hp0, norm_one, one_pow] at h
  refine le_of_sq_le_sq ?_ (energyNorm_nonneg _ _)
  rw [hpy, henergy, mul_pow, h₀]
  calc (lebesgueFunction s t 0)⁻¹ ^ 2 * (C * lebesgueFunction s t 0)
      = C * (lebesgueFunction s t 0)⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀' hL).2 h) hC

/-- **Conjugate gradients attains the lower bound for Krylov methods.** Let `A` be positive definite
and let the scalar spectral measure of `A` at the initial error `e₀ = x₀ - A⁻¹ b` have the masses
`r |c_l| / t_l²` at `k + 1` distinct positive points `t_l`, `l ∈ s`, where
`c_l = ∏_{j ≠ l} (t_l - t_j)⁻¹`. Then the `k`-th conjugate gradient iterate has an error of energy
norm exactly `V ‖e₀‖_A`, with `V⁻¹ = ∑ l, ∏_{j ≠ l} t_j / |t_j - t_l|` as in
`Matrix.PosDef.inv_lebesgueFunction_mul_energyNorm_le_of_sub_mem_krylov`. -/
theorem IsCGIterate.energyNorm_sub_eq_inv_lebesgueFunction_mul (hA : A.PosDef)
    (hx : IsCGIterate A b x₀ k x) (ht : Set.InjOn t s) (ht₀ : ∀ l ∈ s, 0 < t l) (hk : #s = k + 1)
    (hμ : hA.isHermitian.vectorSpectralMeasure (x₀ - A⁻¹ *ᵥ b) =
      ∑ l ∈ s, ENNReal.ofReal (r * |Lagrange.nodalWeight s t l| / t l ^ 2) •
        Measure.dirac (t l)) :
    energyNorm A (x - A⁻¹ *ᵥ b) = (lebesgueFunction s t 0)⁻¹ * energyNorm A (x₀ - A⁻¹ *ᵥ b) := by
  refine le_antisymm ?_ (hA.inv_lebesgueFunction_mul_energyNorm_le_of_sub_mem_krylov ht ht₀
    (by omega) hμ hx.sub_mem_krylov)
  obtain ⟨C, hC, henergy⟩ := exists_energyNorm_aeval_mulVec_sq_eq hA ht₀ hμ
  obtain ⟨p, hp, hp0, hpt⟩ := exists_degree_lt_eval_eq_one_abs_eval_le_inv ht
    (card_pos.1 (by omega)) 0
  have h₀ : energyNorm A (x₀ - A⁻¹ *ᵥ b) ^ 2 = C * lebesgueFunction s t 0 := by
    simpa [lebesgueFunction_def] using henergy 1
  have hdeg : (p.map (algebraMap ℝ 𝕜)).natDegree ≤ k := natDegree_map_le.trans <|
    natDegree_le_iff_degree_le.2 <| Order.le_of_lt_succ <| by rw [hk] at hp; exact_mod_cast hp
  refine (hx.energyNorm_le_energyNorm_aeval_mulVec hA.isUnit hdeg
    (by rw [eval_zero_map, hp0, map_one])).trans ?_
  have hV : 0 ≤ (lebesgueFunction s t 0)⁻¹ := inv_nonneg.2 (lebesgueFunction_nonneg 0)
  refine le_of_sq_le_sq ?_ (mul_nonneg hV (energyNorm_nonneg _ _))
  rw [henergy, mul_pow, h₀, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hC
  conv_rhs => rw [lebesgueFunction_def s t 0, mul_sum, ← lebesgueFunction_def]
  refine sum_le_sum fun l hl ↦ ?_
  rw [mul_comm, ← RCLike.algebraMap_eq_ofReal, eval_map_apply, RCLike.algebraMap_eq_ofReal,
    RCLike.norm_ofReal]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hpt l hl) 2) (abs_nonneg _)

end General

/-- **The Chebyshev bound is attained.** For `0 < α < β` and every `k` there are a positive definite
real matrix `A` of size `k + 1` with spectrum in `[α, β]` and a nonzero right-hand side `b` for
which, from the starting vector `0`,
* every point of the Krylov space `K_k(A, b)` has an error of energy norm at least
  `1 / T_k((β + α)/(β - α))` times that of the initial error, and
* the `k`-th conjugate gradient iterate has exactly this error.

Moreover this factor is at least `((√κ - 1)/(√κ + 1))^k` for `κ = β/α`, half of the factor in the
convergence bound `Matrix.IsCGIterate.energyNorm_sub_le`. -/
theorem exists_posDef_forall_isCGIterate_energyNorm_eq {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (k : ℕ) :
    ∃ (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hA : A.PosDef) (b : Fin (k + 1) → ℝ),
      (∀ i, hA.isHermitian.eigenvalues i ∈ Set.Icc α β) ∧ b ≠ 0 ∧
      (∀ y ∈ krylov A b k, ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ *
        energyNorm A (A⁻¹ *ᵥ b) ≤ energyNorm A (y - A⁻¹ *ᵥ b)) ∧
      (∀ x, IsCGIterate A b 0 k x → energyNorm A (x - A⁻¹ *ᵥ b) =
        ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ * energyNorm A (A⁻¹ *ᵥ b)) ∧
      ((√(β / α) - 1) / (√(β / α) + 1)) ^ k ≤
        ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ := by
  -- the Chebyshev extremal points of `[α, β]`
  set t : ℕ → ℝ := fun j ↦ ((β + α) - (β - α) * Chebyshev.node k j) / 2 with ht_def
  have hβα : 0 < β - α := sub_pos.2 hαβ
  have htmem (j : ℕ) : t j ∈ Set.Icc α β := by
    have h := Chebyshev.node_mem_Icc (n := k) (i := j)
    constructor <;> simp only [ht_def] <;> nlinarith [h.1, h.2]
  have htpos (j : ℕ) : 0 < t j := hα.trans_le (htmem j).1
  have htinj : Set.InjOn t (range (k + 1)) := fun i hi j hj h ↦
    (Chebyshev.strictAntiOn_node k).injOn hi hj <| mul_left_cancel₀ hβα.ne' <| by
      simp only [ht_def] at h
      linarith
  set A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := diagonal fun i ↦ t i
  have hA : A.PosDef := posDef_diagonal_iff.2 fun i ↦ htpos i
  -- the initial error with the masses of the lower bound
  set w : ℕ → ℝ := fun j ↦ |Lagrange.nodalWeight (range (k + 1)) t j|
  set e : Fin (k + 1) → ℝ := fun i ↦ √(w i) / t i
  have he₀ : (0 : Fin (k + 1) → ℝ) - A⁻¹ *ᵥ (-(A *ᵥ e)) = e := by
    rw [mulVec_neg, nonsing_inv_mulVec_mulVec ((isUnit_iff_isUnit_det A).1 hA.isUnit),
      sub_neg_eq_add, zero_add]
  have he : energyNorm A (A⁻¹ *ᵥ (-(A *ᵥ e))) = energyNorm A e := by
    rw [← energyNorm_neg, ← zero_sub, he₀]
  have hμ : hA.isHermitian.vectorSpectralMeasure (0 - A⁻¹ *ᵥ (-(A *ᵥ e))) =
      ∑ j ∈ range (k + 1), ENNReal.ofReal
        (1 * |Lagrange.nodalWeight (range (k + 1)) t j| / t j ^ 2) • Measure.dirac (t j) := by
    rw [he₀, sum_range]
    refine (vectorSpectralMeasure_diagonal (𝕜 := ℝ) (fun i : Fin (k + 1) ↦ t i) e).trans
      (sum_congr rfl fun i _ ↦ ?_)
    rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (abs_nonneg _), one_mul]
  have hL := lebesgueFunction_range_node_Icc_zero hα.le hαβ k
  refine ⟨A, hA, -(A *ᵥ e), fun i ↦ ?_, fun h ↦ ?_, fun y hy ↦ ?_, fun x hx ↦ ?_,
    pow_le_inv_eval_T hα hαβ k⟩
  · have h := hA.isHermitian.eigenvalues_mem_spectrum_real i
    rw [spectrum_diagonal] at h
    obtain ⟨j, hj⟩ := h
    exact hj ▸ htmem j
  · have h₀ := congrFun h 0
    have hw : 0 < w 0 := abs_pos.2 (Lagrange.nodalWeight_ne_zero htinj (by simp))
    simp [A, e, mulVec_diagonal, (htpos 0).ne', (Real.sqrt_pos.2 hw).ne'] at h₀
  · have h := hA.inv_lebesgueFunction_mul_energyNorm_le_of_sub_mem_krylov (y := y) (k := k) htinj
      (fun j _ ↦ htpos j) (by simp) hμ (by simpa using hy)
    rwa [hL, he₀, ← he] at h
  · have h := hx.energyNorm_sub_eq_inv_lebesgueFunction_mul hA htinj (fun j _ ↦ htpos j)
      (by simp) hμ
    rwa [hL, he₀, ← he] at h

end Matrix
