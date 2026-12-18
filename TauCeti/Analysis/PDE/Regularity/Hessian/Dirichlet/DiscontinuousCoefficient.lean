/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.DiscontinuousCoefficient
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Matrix.Contraction
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Kernel
import TauCeti.Analysis.Sobolev.Wkp.NormRpow

/-!
# The `W^{2,p}` Dirichlet problem is not unique for a discontinuous coefficient

Let `n ≥ 2` and `1 ≤ p < n`. For the radial coefficient field
`a = TauCeti.PDE.radialCoefficient 1 b` on `ℝⁿ`,

`a(x) = I + b x̂ x̂ᵀ`, where `x̂ = x / ‖x‖`,

which is bounded, measurable, symmetric and uniformly elliptic with constants `1` and `1 + b`
(`TauCeti.PDE.uniformlyEllipticOn_radialCoefficient`) but not in VMO
(`TauCeti.PDE.not_memVMO_radialCoefficient_apply_self`), the homogeneous Dirichlet problem

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = 0` almost everywhere in `B(0, R)`, `u ∈ W^{2,p}(B(0, R)) ∩ W^{1,p}_0(B(0, R))`

has a nonzero solution, for a suitable `b > 0` depending only on `n` and `p` and for every radius
`R > 0` (`TauCeti.PDE.exists_radialCoefficient_ne_zero_firstOrder_mem_w1p0Submodule`). The solution
is `u(x) = ‖x‖ ^ γ - R ^ γ` with `0 < γ < 1` chosen so that `p < n / (2 - γ)`, and
`b = (n + γ - 2) / (1 - γ)`: on a bounded set `‖x‖ ^ γ` is a `W^{2,p}` strong solution of the
homogeneous equation exactly for `p < n / (2 - γ)`
(`TauCeti.PDE.exists_wkp_two_value_ae_eq_norm_rpow_and_sum_radialCoefficient_eq_zero_iff`),
subtracting the constant `R ^ γ` does not change its Hessian, and the difference is continuous on
the closed ball and vanishes on the sphere, so it lies in `W^{1,p}_0`
(`TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure`).

So below the dimension, uniqueness for the `W^{2,p}` Dirichlet problem, and with it every a priori
estimate `‖u‖_{W^{2,p}} ≤ C ‖∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu‖_{Lᵖ}` on `W^{2,p} ∩ W^{1,p}_0`, needs a regularity
hypothesis on the coefficients. With coefficients of vanishing mean oscillation it holds for every
`1 < p < ∞` by the theorem of Chiarenza, Frasca and Longo
(in the `TauCeti.PDE` namespace,
`existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq_of_memVMO`),
and for `p` at least the dimension it holds for measurable coefficients by the
Aleksandrov–Bakelman–Pucci maximum principle
(in the `TauCeti` namespace,
`eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_uniformlyElliptic`).
Both theorems are stated for the operator `tr (A ∘ D²u)`, which for the endomorphism `A(x)` with
matrix `a(x)` is the sum above (`Matrix.contraction_apply_eq_traceCLM`). In that form the example
shows that the threshold `p ≥ n` of the second cannot be lowered
(`TauCeti.PDE.exists_ne_zero_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_eq_zero`).

## References

* D. Gilbarg and J. Serrin, *On isolated singularities of solutions of second order elliptic
  differential equations*, J. Analyse Math. 4 (1955/56), 309–340, for the coefficient field
  `δᵢⱼ + b xᵢ xⱼ / ‖x‖²` and its power solutions.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Chapter 9, for uniqueness of `W^{2,n}` strong solutions.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace Module
open scoped InnerProductSpace ENNReal

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- **The `W^{2,p}` Dirichlet problem is not unique for a discontinuous coefficient.** Let
`1 ≤ p < n`, so that `n ≥ 2`. There are `b > 0` and `0 < γ < 1` such that, for the coefficient field
`a = TauCeti.PDE.radialCoefficient 1 b`, uniformly elliptic with constants `1` and `1 + b`
(`TauCeti.PDE.uniformlyEllipticOn_radialCoefficient`) and not in VMO
(`TauCeti.PDE.not_memVMO_radialCoefficient_apply_self`), and for every ball `B(0, R)`, `R > 0`,
the function `‖x‖ ^ γ - R ^ γ` represents a nonzero `u ∈ W^{2,p}(B(0, R))` with
`u ∈ W^{1,p}_0(B(0, R))` that solves `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = 0` almost everywhere on `B(0, R)` with
its weak Hessian. -/
theorem exists_radialCoefficient_ne_zero_firstOrder_mem_w1p0Submodule {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpn : p < n) :
    ∃ b γ : ℝ, 0 < b ∧ 0 < γ ∧ γ < 1 ∧ ∀ {R : ℝ}, 0 < R →
      ∃ u : Wkp volume (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))) p 2,
        u ≠ 0 ∧
        Wkp.value 2 u =ᵐ[volume.restrict (ball 0 R)] (fun x => ‖x‖ ^ γ - R ^ γ) ∧
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume ⟨ball 0 R, isOpen_ball⟩ p ∧
        ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R),
          ∑ i, ∑ j, radialCoefficient 1 b x i j * ⟪Wkp.iteratedGradient 1 u x
            (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0 := by
  -- Since `1 ≤ p < n`, the dimension is at least two.
  have hn : 2 ≤ n := Nat.one_lt_cast.1 ((Fact.out : (1 : ℝ≥0∞) ≤ p).trans_lt hpn)
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨γ, hγ0, hγ1, hγp, -⟩ := exists_exponent_lt_of_lt hn (ENNReal.natCast_ne_top n) hpn
    (ENNReal.half_lt_self (by exact_mod_cast (by omega : n ≠ 0)) (ENNReal.natCast_ne_top n)) hpn
  refine ⟨(n + γ - 2) / (1 - γ), γ, div_pos (by linarith) (by linarith), hγ0, hγ1,
    fun {R} hR => ?_⟩
  set Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 R, isOpen_ball⟩
  -- `u = W₁ - W₀`, where `W₁` represents `‖x‖ ^ γ` and `W₀` the constant `R ^ γ`.
  obtain ⟨W₁, hW₁⟩ := exists_wkp_two_value_ae_eq_norm_rpow (μ := volume) (Ω := Ω) (s := γ)
    isBounded_ball hpn.ne_top (by rwa [finrank_euclideanSpace_fin])
  obtain ⟨W₀, hW₀⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Ω) (p := p) 2 isOpen_univ (contDiffOn_const (c := R ^ γ))
    (isCompact_closedBall 0 R) ball_subset_closedBall (subset_univ _)
  have hval : Wkp.value 2 (W₁ - W₀) =ᵐ[volume.restrict (ball 0 R)]
      fun x => ‖x‖ ^ γ - R ^ γ := by
    rw [Wkp.value_sub]
    filter_upwards [Lp.coeFn_sub (Wkp.value 2 W₁) (Wkp.value 2 W₀), hW₁, hW₀] with x hx h₁ h₀
    rw [hx, Pi.sub_apply, h₁, h₀]
  -- The constant has zero Hessian, so `u` has the Hessian of `‖x‖ ^ γ`.
  have hD : Wkp.iteratedGradient 1 (W₁ - W₀) = Wkp.iteratedGradient 1 W₁ := by
    rw [Wkp.iteratedGradient_sub,
      Wkp.iteratedGradient_eq_zero_of_ae_eq_mem_polynomialsDegLE (Nat.zero_le 1)
        (const_mem_polynomialsDegLE (Fin n) 0 (R ^ γ)) hW₀, sub_zero]
  refine ⟨W₁ - W₀, fun h0 => ?_, hval, ?_, ?_⟩
  · -- `‖x‖ ^ γ - R ^ γ` is negative on the ball, which has positive measure.
    rw [h0, ← Wkp.valueL_apply, map_zero] at hval
    have hfalse : ∀ᵐ _ ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R), False := by
      filter_upwards [hval, Lp.coeFn_zero ℝ p (volume.restrict (ball 0 R)),
        ae_restrict_mem measurableSet_ball] with x hx hx0 hxb
      rw [hx0, Pi.zero_apply] at hx
      linarith [Real.rpow_lt_rpow (norm_nonneg x) (mem_ball_zero_iff.1 hxb) hγ0]
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) hR).ne'
      (Measure.restrict_eq_zero.1 (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 hfalse)))
  · refine W1p.mem_w1p0Submodule_of_continuousOn_closure hpn.ne_top isBounded_ball
      (((continuous_norm.rpow_const fun _ => Or.inr hγ0.le).sub continuous_const).continuousOn)
      (fun x hx => ?_) (by rw [Wkp.value_firstOrder]; exact hval)
    -- The frontier of `Ω` is the sphere `‖x‖ = R`.
    have hxs : x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) R) := hx
    rw [frontier_ball 0 hR.ne', mem_sphere_zero_iff_norm] at hxs
    rw [Pi.sub_apply, hxs, sub_self]
  · rw [hD]
    exact ae_sum_radialCoefficient_mul_inner_iteratedGradient_eq_zero hγ1 (by linarith) W₁ hW₁

/-- **The dimension threshold of uniqueness for measurable coefficients is sharp.** Let
`1 ≤ p < n`. There is `b > 0` such that the field `A(x)` of endomorphisms of `ℝⁿ` with matrix
`TauCeti.PDE.radialCoefficient 1 b x`, which satisfies `‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫` (and is bounded by
`1 + b` and measurable, `TauCeti.PDE.uniformlyEllipticOn_radialCoefficient`,
`TauCeti.PDE.stronglyMeasurable_radialCoefficient`), admits on every ball `B(0, R)`, `R > 0`, a
nonzero `u ∈ W^{2,p}(B(0, R)) ∩ W^{1,p}_0(B(0, R))` with `tr (A ∘ D²u) = 0` almost everywhere.
So the hypothesis that `p` is at least the dimension in the uniqueness theorem
`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_uniformlyElliptic`
cannot be weakened to any `p < n`. -/
theorem exists_ne_zero_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_eq_zero {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hpn : p < n) :
    ∃ b : ℝ, 0 < b ∧ (∀ x ξ : EuclideanSpace ℝ (Fin n),
        ‖ξ‖ ^ 2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (radialCoefficient 1 b x) ξ, ξ⟫_ℝ) ∧
      ∀ {R : ℝ}, 0 < R →
        ∃ u : Wkp volume (⟨ball 0 R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))) p 2,
          u ≠ 0 ∧ Wkp.firstOrder 1 u ∈ w1p0Submodule volume ⟨ball 0 R, isOpen_ball⟩ p ∧
          ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R),
            traceCLM ℝ (EuclideanSpace ℝ (Fin n))
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (radialCoefficient 1 b x) ∘L
                Wkp.iteratedGradient 1 u x) = 0 := by
  obtain ⟨b, γ, hb, -, -, h⟩ := exists_radialCoefficient_ne_zero_firstOrder_mem_w1p0Submodule hpn
  refine ⟨b, hb, fun x ξ => ?_, fun {R} hR => ?_⟩
  · have hell := ((uniformlyEllipticOn_iff.1
      (uniformlyEllipticOn_radialCoefficient one_pos hb.le univ)).2.2 (mem_univ x)).1 ξ
    rwa [one_mul, Matrix.toQuadraticForm'_apply, ← Matrix.inner_toEuclideanCLM,
      real_inner_comm] at hell
  obtain ⟨u, hu, -, hu0, heq⟩ := h hR
  refine ⟨u, hu, hu0, ?_⟩
  -- In coordinates, `tr (A ∘ H) = ∑ᵢ ∑ⱼ Aᵢⱼ ⟪H eᵢ, eⱼ⟫`.
  filter_upwards [heq] with x hx
  rw [← Matrix.contraction_apply_eq_traceCLM, Matrix.contraction_apply, hx]

end PDE

end TauCeti
