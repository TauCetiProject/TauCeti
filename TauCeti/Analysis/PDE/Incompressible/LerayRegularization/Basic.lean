/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.Functional
public import TauCeti.MeasureTheory.Function.Lp.Young
import TauCeti.Analysis.PDE.Incompressible.Convolution
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# The convective term of Leray's regularized equations

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, for
example Lebesgue measure. Leray constructs weak solutions of the Navier–Stokes equations as limits
of solutions of the regularized equations

`∂ₜu + ℙ ((ρ ⋆ u) · ∇) u = ν Δu + ℙf`, `div u = 0`,

in which the velocity that transports `u` is the mollification `ρ ⋆ u` of `u` by a scalar kernel
`ρ`. For `ρ ∈ L²` and `u ∈ L²`, the field `ρ ⋆ u` is bounded. So the regularized convective term
is defined for every `u ∈ L²_σ(E)`, as a functional on `H¹_σ(E)`, with no derivative or higher
integrability of `u`. This file constructs it and proves the two properties on which the existence
theory of the regularized equations rests: as a function of `u` it is Lipschitz on bounded sets,
and it vanishes when tested against `u` itself, so it drops out of the energy equality.

The regularized convective term is the convective functional
`TauCeti.SolenoidalW1p.convectiveL μ (ρ ⋆ u) w` of the bounded field `ρ ⋆ u`, the weak form
`v ↦ -∫ ⟪w, ((ρ ⋆ u) · ∇) v⟫` of `div (w ⊗ (ρ ⋆ u))`, where `(b ⊗ a)ⱼₖ = bⱼ aₖ`. So the
regularized equations are the linear Stokes system of `TauCeti.IsLinearStokesSolution` with the
matrix force `F = -(u ⊗ (ρ ⋆ u))`.

## Main declarations

* `TauCeti.lerayVelocityL`: the mollified velocity `u ↦ ρ ⋆ u`, a continuous linear map
  `L²(E; E) → L^∞(E; E)` that maps `L²_σ(E)` into `L^∞_σ(E)`
  (`TauCeti.lerayVelocityL_mem_solenoidalLp`).
* `TauCeti.SolenoidalW1p.lerayConvectiveL`: Leray's regularized convective term
  `(u, w) ↦ ℙ ((ρ ⋆ u) · ∇) w` for a scalar kernel `ρ ∈ L²`, as a continuous bilinear map from
  `L²_σ(E)` to the dual of `H¹_σ(E)`, with
  `‖ℙ ((ρ ⋆ u) · ∇) w‖ ≤ ‖ρ‖₂ ‖u‖₂ ‖w‖₂`
  (`TauCeti.SolenoidalW1p.norm_lerayConvectiveL_apply_apply_le`).
* `TauCeti.SolenoidalW1p.lipschitzOnWith_lerayConvectiveL_apply_self`: the nonlinearity
  `u ↦ ℙ ((ρ ⋆ u) · ∇) u` is Lipschitz with constant `2 r ‖ρ‖₂` on the ball of radius `r`.
* `TauCeti.SolenoidalW1p.lerayConvectiveL_apply_toLpL_apply_self`: the energy cancellation
  `⟪((ρ ⋆ u) · ∇) v, v⟫ = 0` for `v ∈ H¹_σ(E)`.

The velocity `ρ ⋆ u` is solenoidal by `TauCeti.isSolenoidalOn_convolution_of_memLp`.
`TauCeti.SolenoidalW1p.lerayConvectiveL_apply_apply` identifies the regularized convective term
with the convective functional of `ρ ⋆ u`, so the cancellation is that of the convective
functional of a bounded solenoidal field,
`TauCeti.SolenoidalW1p.convectiveL_apply_toLpL_apply_self`.

## References

* J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. 63 (1934),
  193–248 (the regularized equations).
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  Theorem 4.2 and Lemma 4.3.
* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001,
  Chapter II, §1 (the trilinear form and its antisymmetry).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### Leray's mollified velocity -/

/-- **Leray's mollified velocity.** Convolution with a kernel `ρ ∈ L²(E; ℝ)`, as a continuous
linear map `L²(E; E) → L^∞(E; E)` that sends the class of `u` to the class of `ρ ⋆ u`,
`(ρ ⋆ u)(x) = ∫ ρ(y) u(x - y) dy` (`TauCeti.coeFn_lerayVelocityL`). -/
def lerayVelocityL (ρ : Lp ℝ 2 μ) : Lp E 2 μ →L[ℝ] Lp E ∞ μ :=
  haveI : μ.IsNegInvariant := Measure.isNegInvariant_of_isAddRightInvariant μ
  (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).convolutionLpL μ
    (by rw [ENNReal.inv_top, add_zero, ENNReal.inv_two_add_inv_two]) ρ

/-- Leray's mollified velocity is represented almost everywhere by the pointwise convolution
`ρ ⋆ u`. -/
theorem coeFn_lerayVelocityL (ρ : Lp ℝ 2 μ) (u : Lp E 2 μ) :
    lerayVelocityL ρ u =ᵐ[μ] (ρ : E → ℝ) ⋆[lsmul ℝ ℝ, μ] (u : E → E) :=
  haveI : μ.IsNegInvariant := Measure.isNegInvariant_of_isAddRightInvariant μ
  (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).coeFn_convolutionLpL _ ρ u

/-- **Young's inequality** for Leray's mollified velocity: `‖ρ ⋆ u‖_∞ ≤ ‖ρ‖₂ ‖u‖₂`. -/
theorem norm_lerayVelocityL_apply_le (ρ : Lp ℝ 2 μ) (u : Lp E 2 μ) :
    ‖lerayVelocityL ρ u‖ ≤ ‖ρ‖ * ‖u‖ := by
  have : μ.IsNegInvariant := Measure.isNegInvariant_of_isAddRightInvariant μ
  refine ((lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).norm_convolutionLpL_apply_apply_le _ ρ u).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left (by positivity) opNorm_lsmul_le

/-- The mollification `ρ ⋆ u` of `u ∈ L²_σ(E)` is a bounded solenoidal field. -/
theorem lerayVelocityL_mem_solenoidalLp (ρ : Lp ℝ 2 μ) {u : Lp E 2 μ}
    (hu : u ∈ solenoidalLp E 2 μ) : lerayVelocityL ρ u ∈ solenoidalLp E ∞ μ :=
  mem_solenoidalLp_iff.2 <| (isSolenoidalOn_convolution_of_memLp ENNReal.ofNat_ne_top
    ENNReal.ofNat_ne_top (Lp.memLp ρ) hu).congr_ae
    (ae_restrict_of_ae (coeFn_lerayVelocityL ρ u).symm)

namespace SolenoidalW1p

/-- **Leray's regularized convective term.** For a scalar kernel `ρ ∈ L²(E; ℝ)`, the continuous
bilinear map that sends `u, w ∈ L²_σ(E)` to the convective functional of the bounded solenoidal
field `ρ ⋆ u` on `w`, the weak form of `ℙ ((ρ ⋆ u) · ∇) w`
(`TauCeti.SolenoidalW1p.lerayConvectiveL_apply_apply_apply`). The nonlinearity of Leray's
regularized equations is `u ↦ lerayConvectiveL ρ u u`. -/
def lerayConvectiveL (ρ : Lp ℝ 2 μ) :
    (solenoidalLp E 2 μ).toSubmodule →L[ℝ] (solenoidalLp E 2 μ).toSubmodule →L[ℝ]
      StrongDual ℝ (SolenoidalW1p E 2 μ) :=
  (convectiveL μ).bilinearComp ((lerayVelocityL ρ).comp (Submodule.subtypeL _))
    (Submodule.subtypeL _)

/-- Leray's regularized convective term is the convective functional of the mollified velocity
`ρ ⋆ u`, so it is the divergence of the matrix field `w ⊗ (ρ ⋆ u)`
(`TauCeti.SolenoidalW1p.convectiveL_apply_apply`). -/
theorem lerayConvectiveL_apply_apply (ρ : Lp ℝ 2 μ)
    (u w : (solenoidalLp E 2 μ).toSubmodule) :
    lerayConvectiveL ρ u w = convectiveL μ (lerayVelocityL ρ u) w :=
  (rfl)

/-- Leray's regularized convective term sends `v ∈ H¹_σ(E)` to `-∫ ⟪w, ((ρ ⋆ u) · ∇) v⟫`, where
`(ρ ⋆ u)(x) = ∫ ρ(y) u(x - y) dy`. -/
theorem lerayConvectiveL_apply_apply_apply (ρ : Lp ℝ 2 μ) (u w : (solenoidalLp E 2 μ).toSubmodule)
    (v : SolenoidalW1p E 2 μ) :
    lerayConvectiveL ρ u w v = -∫ x, ⟪(w : Lp E 2 μ) x,
      weakFDerivL E 2 μ v x (((ρ : E → ℝ) ⋆[lsmul ℝ ℝ, μ] ((u : Lp E 2 μ) : E → E)) x)⟫_ℝ ∂μ := by
  rw [lerayConvectiveL_apply_apply, convectiveL_apply_apply_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lerayVelocityL ρ (u : Lp E 2 μ)] with x hx
  rw [hx]

/-- **Leray's regularized convective term is bounded:**
`‖ℙ ((ρ ⋆ u) · ∇) w‖ ≤ ‖ρ‖₂ ‖u‖₂ ‖w‖₂` in the dual of `H¹_σ(E)`. -/
theorem norm_lerayConvectiveL_apply_apply_le (ρ : Lp ℝ 2 μ)
    (u w : (solenoidalLp E 2 μ).toSubmodule) :
    ‖lerayConvectiveL ρ u w‖ ≤ ‖ρ‖ * ‖u‖ * ‖w‖ := by
  rw [lerayConvectiveL_apply_apply]
  refine (norm_convectiveL_apply_le _ _).trans ?_
  rw [← Submodule.norm_coe w, ← Submodule.norm_coe u]
  gcongr
  exact norm_lerayVelocityL_apply_le ρ u

/-- For the kernel `ρ = 0` the mollified velocity vanishes, and with it the regularized convective
term. -/
@[simp]
theorem lerayConvectiveL_zero : lerayConvectiveL (E := E) (0 : Lp ℝ 2 μ) = 0 := by
  ext u w : 2
  rw [zero_apply, zero_apply, ← norm_le_zero_iff]
  exact (norm_lerayConvectiveL_apply_apply_le 0 u w).trans_eq (by simp)

/-- **Leray's regularized nonlinearity is Lipschitz on bounded sets:** on the ball of radius `r` in
`L²_σ(E)`, `u ↦ ℙ ((ρ ⋆ u) · ∇) u` is Lipschitz with constant `2 r ‖ρ‖₂`. -/
theorem lipschitzOnWith_lerayConvectiveL_apply_self (ρ : Lp ℝ 2 μ) (r : ℝ≥0) :
    LipschitzOnWith (2 * r * ‖ρ‖₊) (fun u ↦ lerayConvectiveL ρ u u) (Metric.closedBall 0 r) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [mem_closedBall_zero_iff] at hx hy
  have hsplit : lerayConvectiveL ρ x x - lerayConvectiveL ρ y y =
      lerayConvectiveL ρ x (x - y) + lerayConvectiveL ρ (x - y) y := by
    simp only [map_sub, sub_apply]
    abel
  rw [dist_eq_norm, dist_eq_norm, hsplit]
  calc _ ≤ ‖ρ‖ * ‖x‖ * ‖x - y‖ + ‖ρ‖ * ‖x - y‖ * ‖y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_lerayConvectiveL_apply_apply_le ρ _ _)
          (norm_lerayConvectiveL_apply_apply_le ρ _ _))
    _ ≤ ‖ρ‖ * r * ‖x - y‖ + ‖ρ‖ * ‖x - y‖ * r := by gcongr
    _ = (2 * r * ‖ρ‖₊ : ℝ≥0) * ‖x - y‖ := by push_cast; ring

/-- **The energy cancellation in Leray's regularized equations.** For every `u ∈ L²_σ(E)` and
`v ∈ H¹_σ(E)`, `⟪((ρ ⋆ u) · ∇) v, v⟫ = 0`. -/
theorem lerayConvectiveL_apply_toLpL_apply_self (ρ : Lp ℝ 2 μ)
    (u : (solenoidalLp E 2 μ).toSubmodule) (v : SolenoidalW1p E 2 μ) :
    lerayConvectiveL ρ u (toLpL E 2 μ v) v = 0 := by
  rw [lerayConvectiveL_apply_apply]
  exact convectiveL_apply_toLpL_apply_self (lerayVelocityL_mem_solenoidalLp ρ u.property) v

end SolenoidalW1p

end TauCeti
