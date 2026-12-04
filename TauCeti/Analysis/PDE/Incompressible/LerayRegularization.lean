/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.Functional
public import TauCeti.Analysis.Sobolev.Ladyzhenskaya.Embedding
public import TauCeti.MeasureTheory.Function.Lp.Young
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.PDE.Incompressible.Convolution
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Holder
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

The Lipschitz constant grows with `‖ρ‖₂`, which tends to infinity along a mollifier `ρ_ε` as
`ε → 0`. Passing to the limit needs bounds that depend on the kernel only through `‖ρ‖₁`, which is
`1` for every mollifier. In dimension `d ∈ {2, 3, 4}`, Young's inequality `‖ρ ⋆ u‖₄ ≤ ‖ρ‖₁ ‖u‖₄`
and Ladyzhenskaya's inequality give such a bound for `u ∈ H¹_σ(E)`,

`‖ℙ ((ρ ⋆ u) · ∇) u‖ ≤ ‖ρ‖₁ C² ‖u‖₂ ^ (2 - d / 2) ‖∇u‖₂ ^ (d / 2)`,

and, for a family `u(t)` in the energy class `L^∞(L²) ∩ L²(H¹_σ)`, a bound on
`ℙ ((ρ ⋆ u) · ∇) u` in `L^{4/d}((H¹_σ)*)` by the energy norms. This is the bound on the time
derivatives of the regularized solutions, uniform in the mollifier, that the compactness argument
needs.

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
* `TauCeti.SolenoidalW1p.norm_lerayConvectiveL_apply_apply_le_of_memLp`: the bound
  `‖ℙ ((ρ ⋆ u) · ∇) w‖ ≤ ‖ρ‖₁ ‖u‖₄ ‖w‖₄`, from Young's inequality
  `TauCeti.eLpNorm_lerayVelocityL_apply_le`.
* `TauCeti.SolenoidalW1p.norm_lerayConvectiveL_toLpL_apply_toLpL_self_le`: the bound on `H¹_σ(E)`
  by `‖ρ‖₁` and the `L²` norms of `u` and `∇u`, in dimension `d ∈ {2, 3, 4}`.
* `TauCeti.SolenoidalW1p.eLpNorm_lerayConvectiveL_comp_le`,
  `TauCeti.SolenoidalW1p.memLp_lerayConvectiveL_comp`: the regularized nonlinearity of a family in
  the energy class lies in `L^{4/d}((H¹_σ)*)` in time, with a bound by `‖ρ‖₁` and the energy norms.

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
  Chapter II, §1 (the trilinear form and its antisymmetry) and Chapter III, §3 (the bound on the
  time derivative in `L^{4/d}`).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set TopologicalSpace ContinuousLinearMap InnerProductSpace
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

/-- **Young's inequality in `Lᵖ`** for Leray's mollified velocity: `‖ρ ⋆ u‖_p ≤ ‖ρ‖₁ ‖u‖_p` for
`1 ≤ p`. Both sides may be infinite. -/
theorem eLpNorm_lerayVelocityL_apply_le (ρ : Lp ℝ 2 μ) (u : Lp E 2 μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (lerayVelocityL ρ u) p μ ≤ eLpNorm ρ 1 μ * eLpNorm u p μ := by
  have : μ.IsNegInvariant := Measure.isNegInvariant_of_isAddRightInvariant μ
  have hL : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 opNorm_lsmul_le
  rw [eLpNorm_congr_ae (coeFn_lerayVelocityL ρ u)]
  refine (eLpNorm_convolution_le_of_inv_add_inv_eq _ le_rfl hp (by rw [inv_one])
    (Lp.aestronglyMeasurable ρ) (Lp.aestronglyMeasurable u)).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left' hL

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

/-- **Leray's regularized convective term in `L⁴`.** If `ρ ∈ L¹` and `u, w ∈ L⁴`, then
`‖ℙ ((ρ ⋆ u) · ∇) w‖ ≤ ‖ρ‖₁ ‖u‖₄ ‖w‖₄` in the dual of `H¹_σ(E)`. Unlike
`TauCeti.SolenoidalW1p.norm_lerayConvectiveL_apply_apply_le`, the bound depends on the kernel only
through `‖ρ‖₁`, which is `1` for every mollifier. -/
theorem norm_lerayConvectiveL_apply_apply_le_of_memLp {ρ : Lp ℝ 2 μ} (hρ : MemLp ρ 1 μ)
    {u w : (solenoidalLp E 2 μ).toSubmodule} (hu : MemLp (u : Lp E 2 μ) 4 μ)
    (hw : MemLp (w : Lp E 2 μ) 4 μ) :
    ‖lerayConvectiveL ρ u w‖ ≤ (eLpNorm ρ 1 μ).toReal * (eLpNorm (u : Lp E 2 μ) 4 μ).toReal *
      (eLpNorm (w : Lp E 2 μ) 4 μ).toReal := by
  have h := eLpNorm_lerayVelocityL_apply_le ρ (u : Lp E 2 μ) (p := 4) (by norm_num)
  have hne : eLpNorm ρ 1 μ * eLpNorm (u : Lp E 2 μ) 4 μ ≠ ∞ :=
    ENNReal.mul_ne_top hρ.eLpNorm_ne_top hu.eLpNorm_ne_top
  rw [lerayConvectiveL_apply_apply]
  refine (norm_convectiveL_apply_le_of_memLp (memLp_iff.2 (h.trans_lt hne.lt_top)) hw).trans ?_
  gcongr ?_ * _
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hne h

/-! ### Bounds on `H¹_σ` that are uniform in the kernel -/

section Uniform

variable (hd : finrank ℝ E ∈ Icc 2 4) {ρ : Lp ℝ 2 (volume : Measure E)}
include hd

/-- A field of `H¹_σ(E)` is represented almost everywhere by its class in `L⁴`. -/
private theorem coeFn_toLpL_ae_eq_toLpFourL (v : SolenoidalW1p E 2 volume) :
    ⇑(toLpL E 2 volume v : Lp E 2 volume) =ᵐ[volume]
      ⇑(WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume v)) := by
  rw [coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL, ContinuousLinearMap.id_apply]
  exact (WeakDerivStep.coeFn_toLpFourL hd _).symm

omit hd in
/-- The `L²` norm of a field of `H¹_σ(E)`, read in `H¹(E, E)`. -/
private theorem norm_prev_subtypeₗᵢ (v : SolenoidalW1p E 2 volume) :
    ‖WeakDerivStep.prev _ (subtypeₗᵢ E 2 volume v)‖ = ‖toLpL E 2 volume v‖ := by
  rw [← Submodule.norm_coe, coe_toLpL_apply, WeakDerivStep.norm_topBaseL,
    ContinuousLinearMap.id_apply]

omit hd in
/-- The `L²` norm of the weak derivative of a field of `H¹_σ(E)`, read in `H¹(E, E)`. -/
private theorem norm_weakFDeriv_subtypeₗᵢ (v : SolenoidalW1p E 2 volume) :
    ‖WeakDerivStep.weakFDeriv _ (subtypeₗᵢ E 2 volume v)‖ = ‖weakFDerivL E 2 volume v‖ := by
  rw [weakFDerivL_apply, WeakDerivStep.norm_topWeakFDerivL]

/-- **Leray's regularized convective term on `H¹_σ`**, in dimension `d ∈ {2, 3, 4}`: for `ρ ∈ L¹`
and `u, w ∈ H¹_σ(E)`, `‖ℙ ((ρ ⋆ u) · ∇) w‖ ≤ ‖ρ‖₁ ‖u‖₄ ‖w‖₄`, where `‖·‖₄` is the norm of the
embedding `TauCeti.WeakDerivStep.toLpFourL` of `H¹` into `L⁴`. -/
theorem norm_lerayConvectiveL_toLpL_apply_toLpL_le (hρ : MemLp ρ 1 volume)
    (u w : SolenoidalW1p E 2 volume) :
    ‖lerayConvectiveL ρ (toLpL E 2 volume u) (toLpL E 2 volume w)‖ ≤ (eLpNorm ρ 1 volume).toReal *
      ‖WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume u)‖ *
      ‖WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume w)‖ := by
  have hu := coeFn_toLpL_ae_eq_toLpFourL hd u
  have hw := coeFn_toLpL_ae_eq_toLpFourL hd w
  refine (norm_lerayConvectiveL_apply_apply_le_of_memLp hρ ((Lp.memLp _).ae_eq hu.symm)
    ((Lp.memLp _).ae_eq hw.symm)).trans_eq ?_
  rw [eLpNorm_congr_ae hu, eLpNorm_congr_ae hw, ← Lp.norm_def, ← Lp.norm_def]

/-- **Leray's regularized nonlinearity on `H¹_σ`, uniformly in the kernel**, in dimension
`d ∈ {2, 3, 4}`: for `ρ ∈ L¹` and `u ∈ H¹_σ(E)`,
`‖ℙ ((ρ ⋆ u) · ∇) u‖ ≤ ‖ρ‖₁ C² ‖u‖₂ ^ (2 - d / 2) ‖∇u‖₂ ^ (d / 2)` in the dual of `H¹_σ(E)`, with
`C = TauCeti.ladyzhenskayaConst d`. The bound is `‖ρ‖₁ ‖u‖₂ ‖∇u‖₂` for `d = 2`, and
`‖ρ‖₁ C² ‖u‖₂ ^ (1 / 2) ‖∇u‖₂ ^ (3 / 2)` for `d = 3`. -/
theorem norm_lerayConvectiveL_toLpL_apply_toLpL_self_le (hρ : MemLp ρ 1 volume)
    (u : SolenoidalW1p E 2 volume) :
    ‖lerayConvectiveL ρ (toLpL E 2 volume u) (toLpL E 2 volume u)‖ ≤
      (eLpNorm ρ 1 volume).toReal * ladyzhenskayaConst (finrank ℝ E) ^ 2 *
        ‖toLpL E 2 volume u‖ ^ (2 - finrank ℝ E / 2 : ℝ) *
        ‖weakFDerivL E 2 volume u‖ ^ (finrank ℝ E / 2 : ℝ) := by
  have hsq {x : ℝ} (hx : 0 ≤ x) (e : ℝ) : (x ^ e) ^ 2 = x ^ (2 * e) := by
    rw [mul_comm, Real.rpow_mul hx, Real.rpow_two]
  have hL := WeakDerivStep.norm_toLpFourL_apply_le hd (subtypeₗᵢ E 2 volume u)
  rw [norm_prev_subtypeₗᵢ, norm_weakFDeriv_subtypeₗᵢ] at hL
  refine (norm_lerayConvectiveL_toLpL_apply_toLpL_le hd hρ u u).trans ?_
  rw [mul_assoc, ← sq]
  grw [hL]
  rw [mul_pow, mul_pow, hsq (norm_nonneg _), hsq (norm_nonneg _)]
  exact le_of_eq (by ring_nf)

/-! ### Time-dependent fields -/

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {u : α → SolenoidalW1p E 2 volume}

/-- **Leray's regularized nonlinearity in time, uniformly in the kernel**, in dimension
`d ∈ {2, 3, 4}`: for `ρ ∈ L¹` and an almost everywhere strongly measurable family `u(t)` in
`H¹_σ(E)`, the norm of `ℙ ((ρ ⋆ u) · ∇) u` in `L^{4/d}((H¹_σ)*)` is at most
`‖ρ‖₁ C² ‖u‖_{L^∞(L²)} ^ (2 - d / 2) ‖∇u‖_{L²(L²)} ^ (d / 2)`, with
`C = TauCeti.ladyzhenskayaConst d`. The exponent `4 / d` is `2` for `d = 2` and `4 / 3` for
`d = 3`. -/
theorem eLpNorm_lerayConvectiveL_comp_le (hρ : MemLp ρ 1 volume) (hu : AEStronglyMeasurable u ν) :
    eLpNorm (fun t ↦ lerayConvectiveL ρ (toLpL E 2 volume (u t)) (toLpL E 2 volume (u t)))
        (4 / finrank ℝ E) ν ≤
      eLpNorm ρ 1 volume * (ladyzhenskayaConst (finrank ℝ E) : ℝ≥0∞) ^ 2 *
        eLpNorm (fun t ↦ toLpL E 2 volume (u t)) ∞ ν ^ (2 - finrank ℝ E / 2 : ℝ) *
        eLpNorm (fun t ↦ weakFDerivL E 2 volume (u t)) 2 ν ^ (finrank ℝ E / 2 : ℝ) := by
  have : ENNReal.HolderTriple (8 / finrank ℝ E) (8 / finrank ℝ E) (4 / finrank ℝ E) := ⟨by
    rw [ENNReal.inv_eight_div_natCast, ENNReal.inv_four_div_natCast, ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]⟩
  -- Instance search for the normed structure of this dual space times out, so it is given here.
  let _ : NormedAddCommGroup (StrongDual ℝ (SolenoidalW1p E 2 (volume : Measure E))) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (StrongDual ℝ (SolenoidalW1p E 2 (volume : Measure E))) :=
    ContinuousLinearMap.toNormedSpace
  have hU : AEStronglyMeasurable (fun t ↦ subtypeₗᵢ E 2 volume (u t)) ν :=
    (subtypeₗᵢ E 2 volume).continuous.comp_aestronglyMeasurable hu
  have hv : AEStronglyMeasurable (fun t ↦ toLpL E 2 volume (u t)) ν :=
    (toLpL E 2 volume).continuous.comp_aestronglyMeasurable hu
  have hm : AEStronglyMeasurable
      (fun t ↦ lerayConvectiveL ρ (toLpL E 2 volume (u t)) (toLpL E 2 volume (u t))) ν :=
    ContinuousLinearMap.aestronglyMeasurable_comp₂ (𝕜 := ℝ) (lerayConvectiveL ρ) hv hv
  -- Hölder's inequality in time, `L^{8/d} × L^{8/d} → L^{4/d}`.
  have h₁ := hm.eLpNorm_le_mul_eLpNorm_mul_eLpNorm_of_ae_eNorm_le
    (c := eLpNorm ρ 1 volume) (p := 8 / finrank ℝ E) (q := 8 / finrank ℝ E)
    (r := 4 / finrank ℝ E)
    (f := fun t ↦ WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume (u t)))
    (g := fun t ↦ WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume (u t)))
    (ae_of_all _ fun t ↦ ?_)
  -- Parabolic interpolation bounds each factor by the energy norms.
  · have h₂ := WeakDerivStep.eLpNorm_toLpFourL_comp_le hd hU
    have hA : eLpNorm (fun t ↦ WeakDerivStep.prev _ (subtypeₗᵢ E 2 volume (u t))) ∞ ν =
        eLpNorm (fun t ↦ toLpL E 2 volume (u t)) ∞ ν :=
      eLpNorm_congr_norm_ae (by simpa only [WeakDerivStep.prevL_apply] using
        (WeakDerivStep.prevL _).continuous.comp_aestronglyMeasurable hU) hv
        (ae_of_all _ fun t ↦ norm_prev_subtypeₗᵢ (u t))
    have hD : eLpNorm (fun t ↦ WeakDerivStep.weakFDeriv _ (subtypeₗᵢ E 2 volume (u t))) 2 ν =
        eLpNorm (fun t ↦ weakFDerivL E 2 volume (u t)) 2 ν :=
      eLpNorm_congr_norm_ae (by simpa only [WeakDerivStep.weakFDerivL_apply] using
        (WeakDerivStep.weakFDerivL _).continuous.comp_aestronglyMeasurable hU)
        ((weakFDerivL E 2 volume).continuous.comp_aestronglyMeasurable hu)
        (ae_of_all _ fun t ↦ norm_weakFDeriv_subtypeₗᵢ (u t))
    rw [hA, hD] at h₂
    refine h₁.trans ?_
    rw [mul_assoc, ← sq]
    grw [h₂]
    have hsq (x : ℝ≥0∞) (e : ℝ) : (x ^ e) ^ 2 = x ^ (2 * e) := by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, mul_comm]
    rw [mul_pow, mul_pow, hsq, hsq]
    exact le_of_eq (by ring_nf)
  · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_toReal hρ.eLpNorm_ne_top,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (norm_lerayConvectiveL_toLpL_apply_toLpL_le hd hρ _ _)

/-- **Leray's regularized nonlinearity of a field in the energy class**, in dimension
`d ∈ {2, 3, 4}`: for `ρ ∈ L¹` and an almost everywhere strongly measurable family `u(t)` in
`H¹_σ(E)` that lies in `L^∞(L²)` with gradient in `L²(L²)`, the family
`ℙ ((ρ ⋆ u(t)) · ∇) u(t)` lies in `L^{4/d}((H¹_σ)*)`. Its norm there is bounded uniformly in `ρ`
by `TauCeti.SolenoidalW1p.eLpNorm_lerayConvectiveL_comp_le`. -/
theorem memLp_lerayConvectiveL_comp (hρ : MemLp ρ 1 volume) (hu : AEStronglyMeasurable u ν)
    (hu2 : MemLp (fun t ↦ toLpL E 2 volume (u t)) ∞ ν)
    (hU : MemLp (fun t ↦ weakFDerivL E 2 volume (u t)) 2 ν) :
    MemLp (fun t ↦ lerayConvectiveL ρ (toLpL E 2 volume (u t)) (toLpL E 2 volume (u t)))
      (4 / finrank ℝ E) ν := by
  have hd4 : (finrank ℝ E / 2 : ℝ) ≤ 2 := by
    rw [div_le_iff₀ two_pos]
    have := hd.2
    exact_mod_cast (by omega : finrank ℝ E ≤ 2 * 2)
  refine memLp_iff.2 ((eLpNorm_lerayConvectiveL_comp_le hd hρ hu).trans_lt ?_)
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hρ.eLpNorm_lt_top
    (ENNReal.pow_lt_top ENNReal.coe_lt_top)) ?_) ?_
  · exact ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hd4) hu2.eLpNorm_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hU.eLpNorm_ne_top

end Uniform

end SolenoidalW1p

end TauCeti
