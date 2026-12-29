/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Equilibrium
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.Polynomial.Discriminant.Norm
import TauCeti.RingTheory.Polynomial.Jacobi.Discriminant
import TauCeti.RingTheory.Polynomial.Roots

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
      √(jacobi α β n).discr / (jacobi α β n).leadingCoeff ^ (n - 1) := by
  have h : -2 < α + β := by linarith
  have hlc := leadingCoeff_jacobi_pos_real h n
  have hr : IsRootEnumeration (jacobi α β n) x := by
    rw [isRootEnumeration_iff, Algebra.algebraMap_self, map_id]
    simpa only [roots_prod_X_sub_C_map, roots_C_mul _ (inv_ne_zero hlc.ne')] using
      congrArg roots ((isMaxOn_stieltjesEnergy_iff hα hβ hx).mp hmax).symm
  have hdeg := natDegree_eq_of_degree_eq_some (degree_jacobi_real h n)
  rw [prod_abs_roots_sub_eq_sqrt_discr_div hr (by simp [hdeg]), hdeg, abs_of_pos hlc]

/-- At a Stieltjes maximum, the product of distances to `1` is the value of the
monic Jacobi polynomial at `1`. -/
theorem prod_one_sub_of_isMaxOn_stieltjesEnergy {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1)
    (hmax : IsMaxOn (stieltjesEnergy ((α + 1) / 2) ((β + 1) / 2))
      (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) x) :
    ∏ i, (1 - x i) =
      (ascPochhammer ℝ n).eval (α + 1) / n.factorial / (jacobi α β n).leadingCoeff := by
  simpa only [eval_prod, eval_sub, eval_X, eval_C, eval_mul, eval_one_jacobi_real,
    inv_mul_eq_div] using congrArg (eval 1) ((isMaxOn_stieltjesEnergy_iff hα hβ hx).mp hmax)

/-- At a Stieltjes maximum, the product of distances to `-1` is `(-1)ⁿ` times the
value of the monic Jacobi polynomial at `-1`. -/
theorem prod_one_add_of_isMaxOn_stieltjesEnergy {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1)
    (hmax : IsMaxOn (stieltjesEnergy ((α + 1) / 2) ((β + 1) / 2))
      (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) x) :
    ∏ i, (1 + x i) =
      (ascPochhammer ℝ n).eval (β + 1) / n.factorial / (jacobi α β n).leadingCoeff := by
  apply mul_left_cancel₀ (by simp : (-1 : ℝ) ^ n ≠ 0)
  simpa only [eval_prod, eval_sub, eval_X, eval_C, eval_mul, eval_neg_one_jacobi_real,
    ← neg_add', prod_neg, card_univ, Fintype.card_fin, inv_mul_eq_div, mul_div_assoc] using
    congrArg (eval (-1)) ((isMaxOn_stieltjesEnergy_iff hα hβ hx).mp hmax)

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
  have hd : (jacobi α β n).leadingCoeff = d := leadingCoeff_jacobi_real h n
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_stieltjesEnergy (n := n)
    (p := (α + 1) / 2) (q := (β + 1) / 2) (by linarith) (by linarith)
  have hx' := Set.mem_univ_pi.mp hx
  have hgreatest : IsGreatest (stieltjesEnergy ((α + 1) / 2) ((β + 1) / 2) '' _) _ :=
    ⟨Set.mem_image_of_mem _ hx, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  rw [stieltjesEnergy_def, prod_mul_distrib,
    Real.finsetProd_rpow _ _ (fun i _ ↦ sub_nonneg.mpr (hx' i).2),
    Real.finsetProd_rpow _ _ (fun i _ ↦ by linarith [(hx' i).1])] at hgreatest
  simpa only [prod_one_sub_of_isMaxOn_stieltjesEnergy hα hβ hx hmax,
    prod_one_add_of_isMaxOn_stieltjesEnergy hα hβ hx hmax,
    prod_abs_sub_of_isMaxOn_stieltjesEnergy hα hβ hx hmax, hd,
    discr_jacobi_real h n] using hgreatest

end Polynomial
