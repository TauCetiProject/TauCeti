/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.DiscontinuousCoefficient
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.DiscontinuousCoefficient
import TauCeti.Analysis.Sobolev.Wkp.NormRpow

/-!
# Cordes' threshold is sharp for the radial coefficient

For `n ≥ 3` and `b > -1` let `a = TauCeti.PDE.radialCoefficient 1 b` be the coefficient field on
`ℝⁿ`

`a(x) = I + b x̂ x̂ᵀ`, where `x̂ = x / ‖x‖`,

which is bounded, measurable, symmetric and uniformly elliptic. At every `x ≠ 0` its value
satisfies Cordes' condition `(tr a)² ≥ (n - 1 + ε) |a|²` for some `ε > 0` exactly when
`b < n / (n - 2)` (`TauCeti.PDE.exists_isCordes_radialCoefficient_iff`). Talenti's theorem makes
the Dirichlet problem for `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` uniquely solvable in `H² ∩ H¹₀` of a bounded convex
domain under Cordes' condition. This file shows that the threshold cannot be relaxed for this
field: for every `b > n / (n - 2)` and every ball `B(0, R)`, the homogeneous problem

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = 0` almost everywhere in `B(0, R)`, `u ∈ H²(B(0, R)) ∩ H¹₀(B(0, R))`

has a nonzero solution
(`TauCeti.PDE.exists_radialCoefficient_ne_zero_firstOrder_mem_w1p0Submodule_of_div_lt`).

The solutions are radial. Away from the origin
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ ‖x‖ ^ α = α (n + α - 2 + b (α - 1)) ‖x‖ ^ (α - 2)`, which vanishes for
`α = (2 + b - n) / (1 + b)`. For `b > n / (n - 2)` this exponent lies in `(2 - n / 2, 1)`, and
`α > 2 - n / 2` is the condition for `‖x‖ ^ α` to lie in `H²` near the origin. So for `α ≠ 0`,
that is `b ≠ n - 2`, the solution is `‖x‖ ^ α - R ^ α`
(`TauCeti.PDE.exists_radialCoefficient_ne_zero_value_ae_eq_norm_rpow_sub_rpow_of_div_lt`). For
`n / (n - 2) < b < n - 2`, a range that is nonempty only for `n ≥ 5`, the exponent is negative
and the solution is unbounded. For `b = n - 2`, which exceeds `n / (n - 2)` exactly when `n ≥ 5`,
the solution is `log ‖x‖ - log R`
(`TauCeti.PDE.exists_radialCoefficient_ne_zero_value_ae_eq_log_norm_sub_log`): there
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ log ‖x‖ = (n - 2 - b) ‖x‖ ^ (-2)`, and `log ‖x‖` lies in `H²` near the origin for
`n ≥ 5`. In each case the solution vanishes on the sphere, which puts it in `H¹₀` although it may
be unbounded at the centre (`TauCeti.W1p.mem_w1p0Submodule_ball_of_tendsto`).

At `b = n / (n - 2)` itself, `α = 2 - n / 2` and `‖x‖ ^ α` just fails to lie in `H²`; this file
says nothing about that value.

## References

* G. Talenti, *Sopra una classe di equazioni ellittiche a coefficienti misurabili*, Ann. Mat. Pura
  Appl. (4) 69 (1965), 285-304.
* A. Maugeri, D. K. Palagachev, L. G. Softova, *Elliptic and Parabolic Equations with
  Discontinuous Coefficients*, Mathematical Research 109, Wiley-VCH, 2000, on Cordes' condition.
* D. Gilbarg and J. Serrin, *On isolated singularities of solutions of second order elliptic
  differential equations*, J. Analyse Math. 4 (1955/56), 309–340, for the coefficient field
  `δᵢⱼ + b xᵢ xⱼ / ‖x‖²` and its power solutions.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace Module
open scoped InnerProductSpace ENNReal Topology

namespace TauCeti

namespace PDE

variable {n : ℕ} {b : ℝ}

/-- **Beyond Cordes' threshold the Dirichlet problem is not unique: power solutions.** Let `n ≥ 3`,
`b > n / (n - 2)` with `b ≠ n - 2`, and `α = (2 + b - n) / (1 + b)`, a nonzero exponent with
`2 - n / 2 < α < 1`. For the coefficient field `a = TauCeti.PDE.radialCoefficient 1 b` and every
ball `B(0, R)`, `R > 0`, the function `‖x‖ ^ α - R ^ α` represents a nonzero
`u ∈ H²(B(0, R))` with `u ∈ H¹₀(B(0, R))` that solves `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = 0` almost everywhere on
`B(0, R)` with its weak Hessian. -/
theorem exists_radialCoefficient_ne_zero_value_ae_eq_norm_rpow_sub_rpow_of_div_lt (hn : 3 ≤ n)
    (hb : (n : ℝ) / ((n : ℝ) - 2) < b) (hbn : b ≠ n - 2) {R : ℝ} (hR : 0 < R) :
    ∃ u : Wkp volume (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))) 2 2,
      u ≠ 0 ∧
      Wkp.value 2 u =ᵐ[volume.restrict (ball 0 R)]
        (fun x => ‖x‖ ^ ((2 + b - n) / (1 + b)) - R ^ ((2 + b - n) / (1 + b))) ∧
      Wkp.firstOrder 1 u ∈ w1p0Submodule volume ⟨ball 0 R, isOpen_ball⟩ 2 ∧
      ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R),
        ∑ i, ∑ j, radialCoefficient 1 b x i j * ⟪Wkp.iteratedGradient 1 u x
          (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hb' : (n : ℝ) < b * (n - 2) := (div_lt_iff₀ (by linarith)).1 hb
  have hb0 : 0 < b := by nlinarith
  set α := (2 + b - n) / (1 + b) with hα
  have hα1 : α < 1 := by rw [hα, div_lt_one (by linarith)]; linarith
  have hαn : 2 - (n : ℝ) / 2 < α := by
    rw [hα, lt_div_iff₀ (by linarith)]
    nlinarith
  have hα0 : α ≠ 0 := div_ne_zero (fun h => hbn (by linarith)) (by linarith)
  -- The field is the one whose power solution has exponent `α`: `b = (n + α - 2) / (1 - α)`.
  have hbα : ((n : ℝ) + α - 2) / (1 - α) = b := by
    have : (1 : ℝ) + b ≠ 0 := by linarith
    rw [div_eq_iff (by linarith), hα]
    field_simp
    ring
  obtain ⟨W, hW⟩ := exists_wkp_two_value_ae_eq_norm_rpow (μ := volume)
    (E := EuclideanSpace ℝ (Fin n)) (Ω := ⟨ball 0 R, isOpen_ball⟩) (s := α) (p := 2)
    isBounded_ball ENNReal.ofNat_ne_top
    (by rw [finrank_euclideanSpace_fin, ENNReal.toReal_ofNat]; linarith)
  -- `t ^ α ≠ R ^ α` for `0 < t < R`, since `α ≠ 0`.
  obtain ⟨u, hu0, hval, hu, hD⟩ := exists_ne_zero_sub_const_firstOrder_mem_w1p0Submodule
    (by omega) ENNReal.ofNat_ne_top hR (f := fun t => t ^ α)
    ((Real.continuousAt_rpow_const R α (Or.inl hR.ne')).tendsto.mono_left nhdsWithin_le_nhds)
    (fun t ht htR h => htR.ne (Real.rpow_left_injOn hα0 ht.le hR.le h)) W hW
  refine ⟨u, hu0, hval, hu, ?_⟩
  rw [hD, ← hbα]
  exact ae_sum_radialCoefficient_mul_inner_iteratedGradient_eq_zero hα1 (by linarith) W hW

/-- **Beyond Cordes' threshold the Dirichlet problem is not unique: the logarithmic solution.** Let
`n ≥ 5`, so that `b = n - 2` exceeds `n / (n - 2)`. For the coefficient field
`a = TauCeti.PDE.radialCoefficient 1 (n - 2)` and every ball `B(0, R)`, `R > 0`, the function
`log ‖x‖ - log R` represents a nonzero `u ∈ H²(B(0, R))` with `u ∈ H¹₀(B(0, R))` that solves
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = 0` almost everywhere on `B(0, R)` with its weak Hessian. -/
theorem exists_radialCoefficient_ne_zero_value_ae_eq_log_norm_sub_log (hn : 5 ≤ n) {R : ℝ}
    (hR : 0 < R) :
    ∃ u : Wkp volume (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))) 2 2,
      u ≠ 0 ∧
      Wkp.value 2 u =ᵐ[volume.restrict (ball 0 R)] (fun x => Real.log ‖x‖ - Real.log R) ∧
      Wkp.firstOrder 1 u ∈ w1p0Submodule volume ⟨ball 0 R, isOpen_ball⟩ 2 ∧
      ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R),
        ∑ i, ∑ j, radialCoefficient 1 ((n : ℝ) - 2) x i j * ⟪Wkp.iteratedGradient 1 u x
          (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0 := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨W, hW⟩ := exists_wkp_two_value_ae_eq_log_norm (μ := volume)
    (E := EuclideanSpace ℝ (Fin n)) (Ω := ⟨ball 0 R, isOpen_ball⟩) (p := 2) isBounded_ball
    ENNReal.ofNat_ne_top
    (by rw [finrank_euclideanSpace_fin, ENNReal.toReal_ofNat]; linarith)
  obtain ⟨u, hu0, hval, hu, hD⟩ := exists_ne_zero_sub_const_firstOrder_mem_w1p0Submodule
    (by omega) ENNReal.ofNat_ne_top hR (f := Real.log)
    ((Real.continuousAt_log hR.ne').tendsto.mono_left nhdsWithin_le_nhds)
    (fun t ht htR => (Real.log_lt_log ht htR).ne) W hW
  refine ⟨u, hu0, hval, hu, ?_⟩
  rw [hD]
  filter_upwards [ae_sum_radialCoefficient_mul_inner_iteratedGradient_eq_of_log_norm
    (b := (n : ℝ) - 2) (by omega) W hW] with x hx
  rw [hx, sub_self, zero_mul]

/-- **Cordes' threshold is sharp: beyond it the Dirichlet problem is not unique.** Let `n ≥ 3` and
`b > n / (n - 2)`, so that the coefficient field `a = TauCeti.PDE.radialCoefficient 1 b`,
uniformly elliptic with constants `1` and `1 + b`
(`TauCeti.PDE.uniformlyEllipticOn_radialCoefficient`), satisfies Cordes' condition at no point
other than the origin (`TauCeti.PDE.exists_isCordes_radialCoefficient_iff`). For every ball
`B(0, R)`, `R > 0`, there is a nonzero `u ∈ H²(B(0, R))` with `u ∈ H¹₀(B(0, R))` that solves
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = 0` almost everywhere on `B(0, R)` with its weak Hessian. -/
theorem exists_radialCoefficient_ne_zero_firstOrder_mem_w1p0Submodule_of_div_lt (hn : 3 ≤ n)
    (hb : (n : ℝ) / ((n : ℝ) - 2) < b) {R : ℝ} (hR : 0 < R) :
    ∃ u : Wkp volume (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))) 2 2,
      u ≠ 0 ∧ Wkp.firstOrder 1 u ∈ w1p0Submodule volume ⟨ball 0 R, isOpen_ball⟩ 2 ∧
      ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R),
        ∑ i, ∑ j, radialCoefficient 1 b x i j * ⟪Wkp.iteratedGradient 1 u x
          (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0 := by
  rcases eq_or_ne b (n - 2) with rfl | hbn
  · -- `n - 2 > n / (n - 2)` forces `n ≥ 5`.
    have h5 : 5 ≤ n := by
      by_contra! h
      interval_cases n <;> norm_num at hb
    obtain ⟨u, hu0, -, hu, heq⟩ :=
      exists_radialCoefficient_ne_zero_value_ae_eq_log_norm_sub_log h5 hR
    exact ⟨u, hu0, hu, heq⟩
  · obtain ⟨u, hu0, -, hu, heq⟩ :=
      exists_radialCoefficient_ne_zero_value_ae_eq_norm_rpow_sub_rpow_of_div_lt hn hb hbn hR
    exact ⟨u, hu0, hu, heq⟩

end PDE

end TauCeti
