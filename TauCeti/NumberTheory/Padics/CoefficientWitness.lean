/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.CoefficientWitness
public import TauCeti.NumberTheory.Padics.DerivativeGrowth
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# A p-adic rate for products of rescaled copies

Suppose the parameter `y` has an integral addition law. Let `g` be integral and suppose the
rescaling of `g(y)` by `ϖ` has coefficient norm at least `‖ϖ‖` in the Frobenius degrees.
For `‖ϖ‖ = p ^ (-ρ)` put `γ = 1 / (p - 1) - ρ`. The product of coefficient norms in
`n + 1` copies is at least `p ^ (-γ * |d|) / ‖d!‖` when one of the linear forms has unit
coefficients and the scaled product admits an integral inverse in `y`.

This combines the derivative argument of `New.CMLattice.katz_divisibility_limit` in
[OneCurve][curve] and the pullback step of `New.CMLattice.leastValLE_of_unit_coefficients` in
[LeastValuation][least], both from lsernau/grh-lean.

[curve]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Derivatives/Sharpness/OneCurve.lean
[least]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Derivatives/Sharpness/LeastValuation.lean
-/

public section

open scoped Nat

namespace PowerSeries

variable {K J σ : Type*} [NormedField K] [IsUltrametricDist K]

/-- A Frobenius coefficient bound in an integral coordinate gives the derivative rate for
products of pullbacks of `θ`. The distinguished form only needs coefficients of norm at least
one on the support of the requested multidegree. -/
theorem hasCoeffNormProductGE_of_padic_rescale_coeff (θ y : PowerSeries K)
    (hy : HasSubst y) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (G : MvPowerSeries (Fin 2) (Subring.unitClosedBall K))
    (hadd : y.subst (MvPowerSeries.X (R := K) (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2)) =
      (G.map (Subring.unitClosedBall K).subtype).subst
        (fun i ↦ y.subst (MvPowerSeries.X (R := K) i)))
    (g : PowerSeries (Subring.unitClosedBall K)) (ϖ : K) {f : ℕ} (hf : 0 < f)
    (hcoeff : ∀ j : ℕ, ‖ϖ‖ ≤ ‖coeff (p ^ (f * j)) (rescale ϖ (g.subst y))‖)
    (u : PowerSeries (Subring.unitClosedBall K)) {n : ℕ} (δ : Fin n → Subring.unitClosedBall K)
    (hu : substAlgHom hy u * (θ * ∏ i, θ.rescale (δ i : K)) = 1)
    [Fintype J] [Fintype σ] (a : J → σ → K) (m : J → ℕ) (j₀ : J) (d : σ →₀ ℕ)
    (ha : ∀ x ∈ d.support, 1 ≤ ‖a j₀ x‖) :
    let μ := fun j ↦ ∑ x, a j x • (MvPowerSeries.X x : MvPowerSeries σ K)
    (∏ j, (θ.subst (μ j)) ^ m j).HasCoeffNormProductGE
      (Set.range fun H : MvPowerSeries J (Subring.unitClosedBall K) ↦
        MvPowerSeries.subst (fun j ↦ y.subst (μ j)) H)
      (n + 1) d (((p : ℝ) ^ (-1 / ((p : ℝ) - 1)) / ‖ϖ‖) ^ d.degree /
        ‖d.prod fun _ k ↦ (k ! : K)‖).toNNReal := by
  intro _
  have hy₀ : y.constantCoeff = 0 := ((hasSubst_iff.mp hy).const_coeff ()).eq_zero
  have hG : ∀ e, ‖MvPowerSeries.coeff e (G.map (Subring.unitClosedBall K).subtype)‖ ≤ 1 := by
    intro e
    rw [MvPowerSeries.coeff_map]
    exact Subring.mem_unitClosedBall.mp (MvPowerSeries.coeff e G).property
  have hsub : Submultiplicative y.maxDerivNorm := y.maxDerivNorm_add_le hy₀ _ hG hadd
  have hderiv (l : ℕ) : ‖(l ! : K) * coeff l (g.subst y)‖ ≤ y.maxDerivNorm l := by
    rw [← subst_map_algebraMap hy]
    refine y.norm_factorial_mul_coeff_subst_le_maxDerivNorm hy₀ _ _ fun k _ ↦ ?_
    rw [coeff_map]
    exact Subring.mem_unitClosedBall.mp (coeff k g).property
  have hr (l : ℕ) : ((p : ℝ) ^ (-1 / ((p : ℝ) - 1)) / ‖ϖ‖) ^ l ≤ y.maxDerivNorm l := by
    by_cases hϖ : ϖ = 0
    · cases l <;> simp [hϖ, maxDerivNorm_nonneg]
    exact hsub.pow_le_of_padic_rescale_coeff p (g.subst y) hϖ hf hcoeff (fun _ ↦ hderiv _) l
  have hprod : 1 ≤ ‖d.prod (fun x k ↦ a j₀ x ^ k)‖ := by
    rw [Finsupp.prod, norm_prod]
    refine Finset.one_le_prod₀ fun x hx ↦ ?_
    rw [norm_pow]
    exact one_le_pow₀ (ha x hx)
  refine (θ.hasCoeffNormProductGE_maxDerivNorm y hy u δ hu a m j₀ d).mono ?_
  exact Real.toNNReal_mono (div_le_div_of_nonneg_right
    ((hr _).trans (le_mul_of_one_le_right (y.maxDerivNorm_nonneg _) hprod)) (norm_nonneg _))

end PowerSeries
