/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LinearStokes
public import TauCeti.MeasureTheory.Function.Lp.Young
import TauCeti.Analysis.PDE.Incompressible.Convective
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

For a bounded field `a` and `b ∈ L²(E; E)`, the functional `TauCeti.SolenoidalW1p.convectiveL μ a b`
on `H¹_σ(E)` is the weak form `v ↦ -∫ ⟪b, (a · ∇) v⟫` of `div (b ⊗ a)`, where `(b ⊗ a)ⱼₖ = bⱼ aₖ`.
If `a` is solenoidal and `b ∈ H¹_σ(E)`, then it is `v ↦ ∫ ⟪(a · ∇) b, v⟫`, the weak form of
`ℙ (a · ∇) b`. It is `TauCeti.SolenoidalW1p.divergenceL` applied to the matrix field `b ⊗ a`, so the
regularized equations are the linear Stokes system of `TauCeti.IsLinearStokesSolution` with the
matrix force `F = -(u ⊗ (ρ ⋆ u))`.

## Main declarations

* `TauCeti.SolenoidalW1p.convectiveL`: the functional `div (b ⊗ a)` on `H¹_σ(E)`, bilinear in
  `a ∈ L^∞` and `b ∈ L²`, with norm at most `‖a‖_∞ ‖b‖₂`
  (`TauCeti.SolenoidalW1p.norm_convectiveL_apply_le`).
* `TauCeti.SolenoidalW1p.convectiveL_apply_toLpL_apply`: for solenoidal `a` and `b ∈ H¹_σ(E)` it is
  the weak form of `(a · ∇) b`, and `TauCeti.SolenoidalW1p.convectiveL_apply_toLpL_apply_self` is
  the cancellation `∫ ⟪(a · ∇) v, v⟫ = 0`.
* `TauCeti.SolenoidalW1p.lerayConvectiveL`: Leray's regularized convective term
  `(u, w) ↦ ℙ ((ρ ⋆ u) · ∇) w` for a scalar kernel `ρ ∈ L²`, as a continuous bilinear map from
  `L²_σ(E)` to the dual of `H¹_σ(E)`, with
  `‖ℙ ((ρ ⋆ u) · ∇) w‖ ≤ ‖ρ‖₂ ‖u‖₂ ‖w‖₂`
  (`TauCeti.SolenoidalW1p.norm_lerayConvectiveL_apply_apply_le`).
* `TauCeti.SolenoidalW1p.lipschitzOnWith_lerayConvectiveL_apply_self`: the nonlinearity
  `u ↦ ℙ ((ρ ⋆ u) · ∇) u` is Lipschitz with constant `2 r ‖ρ‖₂` on the ball of radius `r`.
* `TauCeti.SolenoidalW1p.lerayConvectiveL_apply_toLpL_apply_self`: the energy cancellation
  `⟪((ρ ⋆ u) · ∇) v, v⟫ = 0` for `v ∈ H¹_σ(E)`.

The velocity `ρ ⋆ u` is solenoidal by `TauCeti.isSolenoidalOn_convolution_of_memLp`, and the
cancellation is the antisymmetry of the convective form for a bounded velocity,
`TauCeti.IsSolenoidalOn.integral_inner_apply_self_eq_zero_of_memLp_top`.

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

namespace SolenoidalW1p

variable (μ) in
/-- The **convective functional** of a bounded field `a` acting on `b ∈ L²(E; E)`: the functional
`v ↦ -∫ ⟪b, (a · ∇) v⟫` on `H¹_σ(E)` (`TauCeti.SolenoidalW1p.convectiveL_apply_apply_apply`). It is
the weak form of `div (b ⊗ a)`, where `(b ⊗ a)ⱼₖ = bⱼ aₖ`
(`TauCeti.SolenoidalW1p.convectiveL_apply_apply`). If `a` is solenoidal and `b ∈ H¹_σ(E)`, it is
the weak form of the convective term `(a · ∇) b`
(`TauCeti.SolenoidalW1p.convectiveL_apply_toLpL_apply`). -/
def convectiveL : Lp E ∞ μ →L[ℝ] Lp E 2 μ →L[ℝ] StrongDual ℝ (SolenoidalW1p E 2 μ) :=
  compL ℝ (Lp E 2 μ) (Lp (E →L[ℝ] E) 2 μ) (StrongDual ℝ (SolenoidalW1p E 2 μ)) (divergenceL μ) ∘L
    ((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holderL μ 2 ∞ 2).flip

/-- The convective functional of `a` on `b` is the divergence of the matrix field `b ⊗ a`, with
`(b ⊗ a)(x) = rankOne ℝ (b x) (a x)`. -/
theorem convectiveL_apply_apply (a : Lp E ∞ μ) (b : Lp E 2 μ) :
    convectiveL μ a b =
      divergenceL μ ((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holderL μ 2 ∞ 2 b a) :=
  (rfl)

/-- The convective functional of `a` on `b` sends `v` to `-∫ ⟪b, (a · ∇) v⟫`. -/
theorem convectiveL_apply_apply_apply (a : Lp E ∞ μ) (b : Lp E 2 μ) (v : SolenoidalW1p E 2 μ) :
    convectiveL μ a b v = -∫ x, ⟪b x, weakFDerivL E 2 μ v x (a x)⟫_ℝ ∂μ := by
  rw [convectiveL_apply_apply, divergenceL_apply_apply]
  have hT : ((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holderL μ 2 ∞ 2 b a : E → E →L[ℝ] E)
      =ᵐ[μ] fun x ↦ rankOne ℝ (b x) (a x) :=
    (rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).coeFn_holder b a
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hT] with x hx
  rw [hx, hilbertSchmidtInner_rankOne_left]

/-- The convective functional of `a` on `b` has norm at most `‖a‖_∞ ‖b‖₂`. -/
theorem norm_convectiveL_apply_le (a : Lp E ∞ μ) (b : Lp E 2 μ) :
    ‖convectiveL μ a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  -- The field `(a · ∇) v` lies in `L²`, with norm at most `‖∇v‖₂ ‖a‖_∞ ≤ ‖v‖ ‖a‖_∞`.
  set G := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).holderL μ 2 ∞ 2 (weakFDerivL E 2 μ v) a
  have hG : ‖G‖ ≤ ‖v‖ * ‖a‖ := by
    refine ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).norm_holder_apply_apply_le _ _).trans ?_
    have hv : ‖weakFDerivL E 2 μ v‖ ≤ ‖v‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [norm_sq_eq_norm_toLpL_sq_add_norm_weakFDerivL_sq v]
      exact le_add_of_nonneg_left (sq_nonneg _)
    calc _ ≤ 1 * ‖weakFDerivL E 2 μ v‖ * ‖a‖ := by gcongr; exact norm_id_le
      _ ≤ ‖v‖ * ‖a‖ := by rw [one_mul]; gcongr
  have hform : convectiveL μ a b v = -⟪b, G⟫_ℝ := by
    rw [convectiveL_apply_apply_apply, L2.inner_def]
    have hG : (G : E → E) =ᵐ[μ] fun x ↦ weakFDerivL E 2 μ v x (a x) :=
      (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).coeFn_holder _ a
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hG] with x hx
    rw [hx]
  rw [hform, norm_neg]
  calc ‖⟪b, G⟫_ℝ‖ ≤ ‖b‖ * ‖G‖ := norm_inner_le_norm _ _
    _ ≤ ‖b‖ * (‖v‖ * ‖a‖) := by gcongr
    _ = ‖a‖ * ‖b‖ * ‖v‖ := by ring

/-- **The convective functional is the convective term.** If `a ∈ L^∞` is solenoidal and
`w ∈ H¹_σ(E)`, then the convective functional of `a` on `w` sends `v` to `∫ ⟪(a · ∇) w, v⟫`. -/
theorem convectiveL_apply_toLpL_apply {a : Lp E ∞ μ} (ha : a ∈ solenoidalLp E ∞ μ)
    (w v : SolenoidalW1p E 2 μ) :
    convectiveL μ a (toLpL E 2 μ w) v =
      ∫ x, ⟪weakFDerivL E 2 μ w x (a x), (toLpL E 2 μ v : Lp E 2 μ) x⟫_ℝ ∂μ := by
  rw [convectiveL_apply_apply_apply,
    (mem_solenoidalLp_iff.1 ha).integral_inner_apply_eq_neg_integral_inner_apply_of_memLp_top
      (hasWeakFDerivOn w) (hasWeakFDerivOn v) (Lp.memLp a) (Lp.memLp _) (Lp.memLp _)
      (Lp.memLp _) (Lp.memLp _)]

/-- **Cancellation of the convective term.** If `a ∈ L^∞` is solenoidal, then
`∫ ⟪(a · ∇) v, v⟫ = 0` for every `v ∈ H¹_σ(E)`. -/
theorem convectiveL_apply_toLpL_apply_self {a : Lp E ∞ μ} (ha : a ∈ solenoidalLp E ∞ μ)
    (v : SolenoidalW1p E 2 μ) : convectiveL μ a (toLpL E 2 μ v) v = 0 := by
  rw [convectiveL_apply_toLpL_apply ha]
  exact (mem_solenoidalLp_iff.1 ha).integral_inner_apply_self_eq_zero_of_memLp_top
    (hasWeakFDerivOn v) (Lp.memLp a) (Lp.memLp _) (Lp.memLp _)

end SolenoidalW1p

/-! ### Leray's mollified velocity -/

/-- Convolution with a kernel `ρ ∈ L²(E; ℝ)`, as a continuous linear map `L²(E; E) → L^∞(E; E)`
that sends the class of `u` to the class of `ρ ⋆ u`, `(ρ ⋆ u)(x) = ∫ ρ(y) u(x - y) dy`. -/
private def convolutionL (ρ : Lp ℝ 2 μ) : Lp E 2 μ →L[ℝ] Lp E ∞ μ :=
  haveI : μ.IsNegInvariant := Measure.isNegInvariant_of_isAddRightInvariant μ
  (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).convolutionLpL μ
    (by rw [ENNReal.inv_top, add_zero, ENNReal.inv_two_add_inv_two]) ρ

private theorem coeFn_convolutionL (ρ : Lp ℝ 2 μ) (u : Lp E 2 μ) :
    convolutionL ρ u =ᵐ[μ] (ρ : E → ℝ) ⋆[lsmul ℝ ℝ, μ] (u : E → E) :=
  haveI : μ.IsNegInvariant := Measure.isNegInvariant_of_isAddRightInvariant μ
  (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).coeFn_convolutionLpL _ ρ u

private theorem norm_convolutionL_apply_le (ρ : Lp ℝ 2 μ) (u : Lp E 2 μ) :
    ‖convolutionL ρ u‖ ≤ ‖ρ‖ * ‖u‖ := by
  have : μ.IsNegInvariant := Measure.isNegInvariant_of_isAddRightInvariant μ
  refine ((lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).norm_convolutionLpL_apply_apply_le _ ρ u).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left (by positivity) opNorm_lsmul_le

/-- The mollification `ρ ⋆ u` of `u ∈ L²_σ(E)` is a bounded solenoidal field. -/
private theorem convolutionL_mem_solenoidalLp (ρ : Lp ℝ 2 μ) {u : Lp E 2 μ}
    (hu : u ∈ solenoidalLp E 2 μ) : convolutionL ρ u ∈ solenoidalLp E ∞ μ :=
  mem_solenoidalLp_iff.2 <| (isSolenoidalOn_convolution_of_memLp ENNReal.ofNat_ne_top
    ENNReal.ofNat_ne_top (Lp.memLp ρ) hu).congr_ae
    (ae_restrict_of_ae (coeFn_convolutionL ρ u).symm)

namespace SolenoidalW1p

/-- **Leray's regularized convective term.** For a scalar kernel `ρ ∈ L²(E; ℝ)`, the continuous
bilinear map that sends `u, w ∈ L²_σ(E)` to the convective functional of the bounded solenoidal
field `ρ ⋆ u` on `w`, the weak form of `ℙ ((ρ ⋆ u) · ∇) w`
(`TauCeti.SolenoidalW1p.lerayConvectiveL_apply_apply_apply`). The nonlinearity of Leray's
regularized equations is `u ↦ lerayConvectiveL ρ u u`. -/
def lerayConvectiveL (ρ : Lp ℝ 2 μ) :
    (solenoidalLp E 2 μ).toSubmodule →L[ℝ] (solenoidalLp E 2 μ).toSubmodule →L[ℝ]
      StrongDual ℝ (SolenoidalW1p E 2 μ) :=
  (convectiveL μ).bilinearComp ((convolutionL ρ).comp (Submodule.subtypeL _))
    (Submodule.subtypeL _)

private theorem lerayConvectiveL_apply_apply (ρ : Lp ℝ 2 μ)
    (u w : (solenoidalLp E 2 μ).toSubmodule) :
    lerayConvectiveL ρ u w = convectiveL μ (convolutionL ρ u) w :=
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
  filter_upwards [coeFn_convolutionL ρ (u : Lp E 2 μ)] with x hx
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
  exact norm_convolutionL_apply_le ρ u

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
  exact convectiveL_apply_toLpL_apply_self (convolutionL_mem_solenoidalLp ρ u.property) v

end SolenoidalW1p

end TauCeti
