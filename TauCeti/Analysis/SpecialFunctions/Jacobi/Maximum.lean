/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Equilibrium
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Order.Compact
import TauCeti.RingTheory.Polynomial.Jacobi.Discriminant
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# The maximum value of the Stieltjes energy

At a maximum of the weighted product on the cube, the pairwise distances contribute
the square root of the discriminant of the *monic* Jacobi polynomial. The two endpoint
products are its values at `1` and `-1`, with a sign correction at `-1`. Together these
give a formula for the maximum that requires no knowledge of the individual zeros.

The characterization `Polynomial.isMaxOn_stieltjesEnergy_iff` and the discriminant formula
`Polynomial.discr_jacobi_real` correspond to Szegő, *Orthogonal Polynomials*, §6.7,
Theorem 6.7.1 and (6.71.5).
-/

public section

open Finset

namespace Polynomial

/-- The product of pairwise distances at a maximum of the Stieltjes energy, in terms of
the discriminant and leading coefficient of the classical Jacobi polynomial. -/
theorem prod_abs_sub_of_isMaxOn_stieltjesEnergy {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1)
    (hmax : IsMaxOn (stieltjesEnergy ((α + 1) / 2) ((β + 1) / 2))
      (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) x) :
    ∏ i, ∏ j ∈ Ioi i, |x i - x j| =
      √(jacobi α β n).discr / |(jacobi α β n).leadingCoeff| ^ (n - 1) := by
  have h : -2 < α + β := by linarith
  have hd := discr_prod_X_sub_C_eq_sq x
  rw [(isMaxOn_stieltjesEnergy_iff hα hβ hx).mp hmax,
    discr_C_mul _ (inv_ne_zero (leadingCoeff_jacobi_ne_zero_real h n)),
    natDegree_eq_of_degree_eq_some (degree_jacobi_real h n)] at hd
  -- Scaling to a monic polynomial contributes the square of the inverse leading
  -- coefficient to the power `n - 1`, including for the empty configuration.
  rw [show 2 * n - 2 = (n - 1) * 2 by omega, pow_mul] at hd
  have hs := congrArg Real.sqrt hd.symm
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at hs
  simpa only [abs_prod, abs_pow, abs_inv, inv_pow, inv_mul_eq_div] using hs

/-- The greatest value of the Stieltjes energy on the cube, expressed using rising
factorials and Szegő's product. Here `d` is the leading coefficient of `Pₙ^{(α,β)}`.
The first two factors come from the fixed charges at `1` and `-1`, respectively. -/
theorem isGreatest_stieltjesEnergy_image {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    let d := (ascPochhammer ℝ n).eval (n + α + β + 1) / (2 ^ n * n.factorial)
    IsGreatest (stieltjesEnergy ((α + 1) / 2) ((β + 1) / 2) ''
      (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1))
      (((ascPochhammer ℝ n).eval (α + 1) / n.factorial / d) ^ ((α + 1) / 2) *
        ((ascPochhammer ℝ n).eval (β + 1) / n.factorial / d) ^ ((β + 1) / 2) *
        (Real.sqrt ((2 : ℝ) ^ (-(n * (n - 1) : ℤ)) *
          ∏ ν ∈ Icc 1 n, ((ν : ℝ) ^ ((ν : ℤ) - 2 * n + 2) * (ν + α) ^ (ν - 1) *
            (ν + β) ^ (ν - 1) * (n + ν + α + β) ^ (n - ν))) / d ^ (n - 1))) := by
  intro d
  have h : -2 < α + β := by linarith
  have hd : (jacobi α β n).leadingCoeff = d := by
    rw [leadingCoeff_jacobi _ _ _ (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add h n),
      Rat.smul_def, ← eval_eq_smeval]
    push_cast
    exact one_div_mul_eq_div _ _
  have hd₀ : 0 ≤ d := by
    have ha : 0 < (ascPochhammer ℝ n).eval (n + α + β + 1) := by
      cases n with
      | zero => simp
      | succ n => exact ascPochhammer_pos _ _ (by push_cast; linarith)
    positivity
  obtain ⟨x, hx, hmax⟩ :=
    (isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨fun _ ↦ 0, Set.mem_univ_pi.mpr fun _ ↦ by norm_num⟩
      (continuous_stieltjesEnergy (p := (α + 1) / 2) (q := (β + 1) / 2)
        (by linarith) (by linarith)).continuousOn
  have hprod := (isMaxOn_stieltjesEnergy_iff hα hβ hx).mp hmax
  have hp := congrArg (eval 1) hprod
  have hq := congrArg (eval (-1)) hprod
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_mul, hd, eval_one_jacobi,
    eval_neg_one_jacobi, Rat.smul_def, ← eval_eq_smeval] at hp hq
  push_cast at hp hq
  simp only [one_div_mul_eq_div] at hp hq
  rw [inv_mul_eq_div] at hp
  -- At the left endpoint each factor contributes a minus sign.
  simp only [← neg_add', prod_neg, card_univ, Fintype.card_fin] at hq
  rw [mul_left_comm d⁻¹, inv_mul_eq_div] at hq
  replace hq := mul_left_cancel₀ (by simp : (-1 : ℝ) ^ n ≠ 0) hq
  have hx' := Set.mem_univ_pi.mp hx
  have hgreatest : IsGreatest (stieltjesEnergy ((α + 1) / 2) ((β + 1) / 2) '' _) _ :=
    ⟨Set.mem_image_of_mem _ hx, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  rw [stieltjesEnergy_def, prod_mul_distrib,
    Real.finsetProd_rpow _ _ (fun i _ ↦ sub_nonneg.mpr (hx' i).2),
    Real.finsetProd_rpow _ _ (fun i _ ↦ by linarith [(hx' i).1])] at hgreatest
  simpa only [hp, hq, prod_abs_sub_of_isMaxOn_stieltjesEnergy hα hβ hx hmax, hd,
    abs_of_nonneg hd₀, discr_jacobi_real h n] using hgreatest

end Polynomial
