/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Variation
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# The action of a Lagrangian on a manifold and Hamilton's principle

Let `M` be a smooth manifold without boundary, the configuration space of a mechanical system, and
let `L : ℝ → TM → ℝ` be a possibly time-dependent Lagrangian on its tangent bundle. The **action**
of a curve `γ : ℝ → M` between the times `a` and `b` is

`S(γ) = ∫_a^b L(t, γ'(t)) dt` (`TauCeti.Manifold.lagrangianAction`),

the integral of `L` along the velocity lift `t ↦ γ'(t) ∈ T_{γ t} M`. A curve is a **stationary
point of the action** among `C^n` variations (`TauCeti.Manifold.IsActionStationary`) when it is
`C^n` on `[a, b]` and the action of every `C^n` variation of `γ` with fixed endpoints
(`TauCeti.Manifold.IsFixedEndpointVariation`) has derivative zero at `s = 0`. This is the manifold
version of the stationarity of `TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction`, where
the configuration space is a normed space.

The Euler–Lagrange equations of `L` are read in charts. For a point `w₀` of `TM`, let `ψ` be the
extended chart of `M` at `w₀.proj` and `Φ` the chart of `TM` at `w₀`, which reads a tangent vector
`v ∈ T_x M` as `(ψ x, Dψ_x v)`. The **local Lagrangian** is `ℓ(t, y, u) = L(t, Φ⁻¹(y, u))`, and a
curve `γ` is read as the chart curve `q = ψ ∘ γ`, whose velocity lift reads as `(q, q')`
(`TauCeti.Manifold.extChartAt_tangent_curveVelocityLift`). So, along a curve which stays in the
source of `ψ`, the action of `γ` is the action of `q` for `ℓ`
(`TauCeti.Manifold.lagrangianAction_eq_lagrangianAction_extChartAt`). The Euler–Lagrange equations
of `γ` in the chart are those of `q` for `ℓ`,

`d/dt ∂_u ℓ(t, q, q') = ∂_y ℓ(t, q, q')`,

in the form of `TauCeti.IsRegularLagrangian.eulerLagrange_extChartAt_of_isMIntegralCurveAt`, which
proves them for the integral curves of the Lagrangian vector field of an autonomous Lagrangian.

**Hamilton's principle.** For `2 ≤ n ≤ ∞`:

* for a Lagrangian `L` jointly `C²` along the velocity of the curve, a stationary point of the
  action solves the Euler–Lagrange equations at every time strictly between `a` and `b`, in every
  chart whose source contains the curve at that time
  (`TauCeti.Manifold.IsActionStationary.eulerLagrange_extChartAt`). The proof tests stationarity
  against the chart variations `TauCeti.Manifold.chartVariation`, which push `γ` in a coordinate
  direction `e` with a bump profile `φ` supported in a small parameter ball. Over that ball their
  actions are the actions of the chart curves `q + s φ e`, and outside it they are the action of
  `γ`, so the normed first variation formula
  `TauCeti.Manifold.IsFixedEndpointVariation.hasDerivAt_lagrangianAction_modelSpace` and the
  fundamental lemma
  `TauCeti.eulerLagrange_of_forall_integral_smul_eq_zero` give the equations on the ball;
* conversely, for `L` jointly `C²` along the velocity of the curve, a `C^n` curve which stays in
  the source of one chart and solves the Euler–Lagrange equations of that chart strictly between
  `a` and `b` is a stationary point of the action
  (`TauCeti.Manifold.isActionStationary_of_eulerLagrange_extChartAt`), since every
  fixed-endpoint variation stays in the chart for `s` near `0` and reads there as a fixed-endpoint
  variation of `q`. Together, for such curves, stationarity is equivalent to the Euler–Lagrange
  equations in the chart (`TauCeti.Manifold.isActionStationary_iff_eulerLagrange_extChartAt`).

The equations are local, and the necessary condition holds for every curve, however many charts
it crosses. The sufficiency proved here is for curves inside one chart; a curve crossing several
charts additionally needs the first variation along a subdivision of `[a, b]`, whose endpoint
terms `∂_u ℓ(t, q, q')(η)` agree between charts and telescope.

## Main definitions

* `TauCeti.Manifold.lagrangianAction I L γ a b`: the action `∫_a^b L(t, γ'(t)) dt`.
* `TauCeti.Manifold.IsActionStationary I n L γ a b`: `γ` is a stationary point of the action
  among `C^n` variations with fixed endpoints.

## Main results

* `TauCeti.Manifold.lagrangianAction_eq_lagrangianAction_extChartAt`: the action of a curve in
  one chart is the action of its chart curve for the local Lagrangian.
* `TauCeti.Manifold.IsActionStationary.eulerLagrange_extChartAt`: stationary points of the action
  solve the Euler–Lagrange equations in every chart.
* `TauCeti.Manifold.isActionStationary_of_eulerLagrange_extChartAt`,
  `TauCeti.Manifold.isActionStationary_iff_eulerLagrange_extChartAt`: Hamilton's principle for
  curves in one chart.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Sections 12 and 19.
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 7.1 and 8.1.
-/

public section

open Bundle Filter Function Metric MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The action -/

variable (I) in
/-- The **action** of a time-dependent Lagrangian `L : ℝ → TM → ℝ` along a curve `γ` in `M` between
the times `a` and `b`: the integral `∫_a^b L(t, γ'(t)) dt` of `L` along the velocity lift
`t ↦ γ'(t) ∈ T_{γ t} M` (`TauCeti.Manifold.curveVelocityLift`). -/
def lagrangianAction (L : ℝ → TangentBundle I M → ℝ) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, L t (curveVelocityLift I γ t)

theorem lagrangianAction_def (L : ℝ → TangentBundle I M → ℝ) (γ : ℝ → M) (a b : ℝ) :
    lagrangianAction I L γ a b = ∫ t in a..b, L t (curveVelocityLift I γ t) :=
  (rfl)

@[simp]
theorem lagrangianAction_same (L : ℝ → TangentBundle I M → ℝ) (γ : ℝ → M) (a : ℝ) :
    lagrangianAction I L γ a a = 0 :=
  intervalIntegral.integral_same

theorem lagrangianAction_symm (L : ℝ → TangentBundle I M → ℝ) (γ : ℝ → M) (a b : ℝ) :
    lagrangianAction I L γ b a = -lagrangianAction I L γ a b :=
  intervalIntegral.integral_symm a b

/-- The action is additive over consecutive time intervals. -/
theorem lagrangianAction_add_lagrangianAction {L : ℝ → TangentBundle I M → ℝ} {γ : ℝ → M}
    {a b c : ℝ} (hab : IntervalIntegrable (fun t ↦ L t (curveVelocityLift I γ t)) volume a b)
    (hbc : IntervalIntegrable (fun t ↦ L t (curveVelocityLift I γ t)) volume b c) :
    lagrangianAction I L γ a b + lagrangianAction I L γ b c = lagrangianAction I L γ a c :=
  intervalIntegral.integral_add_adjacent_intervals hab hbc

/-! ### Reading the action in a chart -/

/-- **The action in a chart.** If a curve `c` is differentiable at every time of `[a, b]` and
stays in the source of the extended chart `ψ` at `w₀.proj`, then its action is the action
(`TauCeti.lagrangianAction`) of the chart curve `ψ ∘ c` for the local Lagrangian
`ℓ(t, y, u) = L(t, Φ⁻¹(y, u))`, where `Φ` is the tangent-bundle chart at `w₀`. -/
theorem lagrangianAction_eq_lagrangianAction_extChartAt [IsManifold I 1 M]
    {L : ℝ → TangentBundle I M → ℝ} {c : ℝ → M} {a b : ℝ}
    (hc : ∀ t ∈ uIcc a b, MDifferentiableAt 𝓘(ℝ, ℝ) I c t) (w₀ : TangentBundle I M)
    (hsrc : ∀ t ∈ uIcc a b, c t ∈ (extChartAt I w₀.proj).source) :
    lagrangianAction I L c a b =
      _root_.TauCeti.lagrangianAction (fun t (y : E × E) ↦ L t ((extChartAt I.tangent w₀).symm y))
        (extChartAt I w₀.proj ∘ c) a b := by
  rw [lagrangianAction_def, _root_.TauCeti.lagrangianAction_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Function.comp_apply, ← extChartAt_tangent_curveVelocityLift (hc t ht) w₀ (hsrc t ht),
    (extChartAt I.tangent w₀).left_inv (by simpa [extChartAt_source] using hsrc t ht)]

/-! ### Stationary points of the action -/

variable (I) in
/-- A curve `γ` in `M` is a **stationary point of the action** of `L` among `C^n` variations
between the times `a` and `b` when it is `C^n` at every point of `[a, b]` and every `C^n` variation
of `γ` with fixed endpoints (`TauCeti.Manifold.IsFixedEndpointVariation`) leaves the action
stationary to first order: the action of `F s` has derivative `0` at `s = 0`. This is the manifold
version of `TauCeti.IsActionStationary`. -/
structure IsActionStationary (n : WithTop ℕ∞) (L : ℝ → TangentBundle I M → ℝ) (γ : ℝ → M)
    (a b : ℝ) : Prop where
  /-- A stationary point of the action among `C^n` variations is `C^n` on `[a, b]`. -/
  contMDiffAt : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t
  /-- The action of a `C^n` fixed-endpoint variation of a stationary point has derivative `0` at
  `s = 0`. -/
  hasDerivAt : ∀ {F : ℝ → ℝ → M}, F 0 = γ → IsFixedEndpointVariation I n F a b →
    HasDerivAt (fun s ↦ lagrangianAction I L (F s) a b) 0 0

/-- Stationarity of the action does not depend on the order of the endpoints. -/
theorem IsActionStationary.symm {n : WithTop ℕ∞} {L : ℝ → TangentBundle I M → ℝ} {γ : ℝ → M}
    {a b : ℝ} (h : IsActionStationary I n L γ a b) : IsActionStationary I n L γ b a := by
  refine ⟨fun t ht ↦ h.contMDiffAt t (uIcc_comm b a ▸ ht), fun {F} hF0 hF ↦ ?_⟩
  have hF' : IsFixedEndpointVariation I n F a b :=
    ⟨fun t ht ↦ hF.contMDiffAt t (uIcc_comm a b ▸ ht), hF.eventually_apply_right,
      hF.eventually_apply_left⟩
  have hfun : (fun s ↦ lagrangianAction I L (F s) b a) = -fun s ↦ lagrangianAction I L (F s) a b :=
    funext fun s ↦ lagrangianAction_symm L (F s) a b
  simpa [hfun] using (h.hasDerivAt hF0 hF').neg

/-! ### Hamilton's principle in a chart -/

section Boundaryless

variable [I.Boundaryless] [IsManifold I ∞ M] {L : ℝ → TangentBundle I M → ℝ}

/-- A Lagrangian on `ℝ × TM`, read in a tangent-bundle chart, is `C²` at every point of the chart
target at which it is jointly `C²`. -/
theorem contDiffAt_uncurry_comp_extChartAt_tangent_symm (w₀ : TangentBundle I M) {t : ℝ}
    {y : E × E} (hy : y ∈ (extChartAt I.tangent w₀).target)
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, (extChartAt I.tangent w₀).symm y)) :
    ContDiffAt ℝ 2 (uncurry fun t (y : E × E) ↦ L t ((extChartAt I.tangent w₀).symm y)) (t, y) := by
  refine (hL.contDiffAt_comp_extChartAt_symm_of_mem_target (x := (t, w₀)) (w := (t, y))
    (by rw [extChartAt_prod, PartialEquiv.prod_target]; exact ⟨by simp, hy⟩)).congr_of_eventuallyEq
    (.of_forall fun z ↦ ?_)
  rw [Function.comp_apply, extChartAt_prod, PartialEquiv.prod_coe_symm,
    extChartAt_model_space_eq_id]
  rfl

/-- Along a curve differentiable at `t` and passing through the source of the extended chart at
`w₀.proj` at time `t`, a Lagrangian jointly `C²` at the velocity, read in the tangent-bundle chart
at `w₀`, is `C²` at the coordinates of the velocity. -/
private theorem contDiffAt_uncurry_comp_extChartAt_tangent_symm_of_mdifferentiableAt
    (w₀ : TangentBundle I M) {c : ℝ → M} {t : ℝ} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c t)
    (hsrc : c t ∈ (extChartAt I w₀.proj).source)
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I c t)) :
    ContDiffAt ℝ 2 (uncurry fun t (y : E × E) ↦ L t ((extChartAt I.tangent w₀).symm y))
      (t, ((extChartAt I w₀.proj ∘ c) t, deriv (extChartAt I w₀.proj ∘ c) t)) := by
  have hsrc' : curveVelocityLift I c t ∈ (extChartAt I.tangent w₀).source := by
    simpa [extChartAt_source] using hsrc
  have hmem := (extChartAt I.tangent w₀).map_source hsrc'
  rw [extChartAt_tangent_curveVelocityLift hc w₀ hsrc] at hmem
  refine contDiffAt_uncurry_comp_extChartAt_tangent_symm w₀ hmem ?_
  rwa [Function.comp_apply, ← extChartAt_tangent_curveVelocityLift hc w₀ hsrc,
    (extChartAt I.tangent w₀).left_inv hsrc']

/-- **Hamilton's principle in a chart: sufficiency.** For `2 ≤ n ≤ ∞`, let `γ` be `C^n` at every
point of `[a, b]`, staying in the source of the extended chart `ψ` at `w₀.proj`, and let `L` be
jointly `C²` at `(t, γ'(t))` for every `t ∈ [a, b]`. If the chart curve `q = ψ ∘ γ` solves the
Euler–Lagrange equations of the local Lagrangian `ℓ(t, y, u) = L(t, Φ⁻¹(y, u))`, for the
tangent-bundle chart `Φ` at `w₀`, at every time strictly between `a` and `b`, then `γ` is a
stationary point of the action among `C^n` variations with fixed endpoints. -/
theorem isActionStationary_of_eulerLagrange_extChartAt {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (hn' : n ≤ ∞) {γ : ℝ → M} {a b : ℝ}
    (hL : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I γ t))
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (w₀ : TangentBundle I M) (hsrc : ∀ t ∈ uIcc a b, γ t ∈ (extChartAt I w₀.proj).source)
    (hEL : ∀ t ∈ uIoo a b, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s ((extChartAt I.tangent w₀).symm
        (extChartAt I w₀.proj (γ s), u))) (deriv (extChartAt I w₀.proj ∘ γ) s))
      (fderiv ℝ (fun y ↦ L t ((extChartAt I.tangent w₀).symm
        (y, deriv (extChartAt I w₀.proj ∘ γ) t))) (extChartAt I w₀.proj (γ t))) t) :
    IsActionStationary I n L γ a b := by
  have h1n : (1 : WithTop ℕ∞) ≤ n := one_le_two.trans hn
  have : IsManifold I n M := IsManifold.of_le hn'
  have hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ n (extChartAt I w₀.proj ∘ γ) t := fun t ht ↦
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (by simpa using hsrc t ht)).comp t (hγ t ht))
  have hL' := fun t ht ↦ contDiffAt_uncurry_comp_extChartAt_tangent_symm_of_mdifferentiableAt w₀
    (((hγ t ht).of_le h1n).mdifferentiableAt one_ne_zero) (hsrc t ht) (hL t ht)
  have hstat := (_root_.TauCeti.isActionStationary_iff_eulerLagrange hn hn' hq hL').2 hEL
  refine ⟨hγ, fun {F} hF0 hF ↦ ?_⟩
  -- Read the variation in the chart: `Q s t = ψ (F s t)` is a fixed-endpoint variation of `q`.
  set Q : ℝ → ℝ → E := fun s t ↦ extChartAt I w₀.proj (F s t) with hQdef
  have hQ0 : Q 0 = extChartAt I w₀.proj ∘ γ := by
    rw [← hF0]
    rfl
  have hQ : Manifold.IsFixedEndpointVariation 𝓘(ℝ, E) n Q a b :=
    ⟨fun t ht ↦ (contMDiffAt_extChartAt' (by simpa [hF0] using hsrc t ht)).comp (0, t)
        (hF.contMDiffAt t ht),
      hF.eventually_apply_left.mono fun s hs ↦ by simp only [hQdef, hs],
      hF.eventually_apply_right.mono fun s hs ↦ by simp only [hQdef, hs]⟩
  -- For `s` near `0`, every curve `F s` is differentiable on `[a, b]` and stays in the chart, so
  -- its action is the action of `Q s` for the local Lagrangian.
  have hP : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ uIcc a b,
      F s t ∈ (extChartAt I w₀.proj).source ∧ MDifferentiableAt 𝓘(ℝ, ℝ) I (F s) t := by
    refine isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht ↦ ?_
    have hc1 := (hF.contMDiffAt t ht).of_le h1n
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hc1,
      hc1.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (I := I) w₀.proj).mem_nhds
        (by simpa [hF0] using hsrc t ht))] with z hz hz'
    have hslice : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ ↦ (z.1, t)) z.2 :=
      (contDiff_prodMk_right z.1).contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero
    exact ⟨hz', MDifferentiableAt.comp (g := fun z : ℝ × ℝ ↦ F z.1 z.2) z.2
      (hz.mdifferentiableAt one_ne_zero) hslice⟩
  have hev : (fun s ↦ lagrangianAction I L (F s) a b) =ᶠ[𝓝 0]
      fun s ↦ _root_.TauCeti.lagrangianAction
        (fun t (y : E × E) ↦ L t ((extChartAt I.tangent w₀).symm y)) (Q s) a b :=
    hP.mono fun s hs ↦ lagrangianAction_eq_lagrangianAction_extChartAt (fun t ht ↦ (hs t ht).2) w₀
      fun t ht ↦ (hs t ht).1
  exact (hstat.hasDerivAt hQ0 hQ).congr_of_eventuallyEq hev

/-! ### Chart variations and the action -/

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- Let `a ≤ b` and let the closed ball of radius `δ > 0` about `t₀` lie in `(a, b)`. If a curve
`c` has the velocity of a curve `γ`, `C¹` on `[a, b]`, at every time of `[a, b]` outside the open
ball, `L` is continuous at the velocity of `γ` along `[a, b]`, and the action density of `c` agrees
on the closed ball with a function `g` continuous there, then the action of `c` between `a` and `b`
is the action of `γ` outside the ball plus the integral of `g` over the ball. -/
private theorem lagrangianAction_eq_add_add_of_eqOn [IsManifold I 1 M] {c γ : ℝ → M}
    {a b t₀ δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hsub : closedBall t₀ δ ⊆ uIoo a b)
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t)
    (hL : ∀ t ∈ uIcc a b, ContinuousAt (uncurry L) (t, curveVelocityLift I γ t))
    (hout : ∀ t ∈ uIcc a b, δ ≤ |t - t₀| → curveVelocityLift I c t = curveVelocityLift I γ t)
    {g : ℝ → ℝ} (hmid : EqOn (fun t ↦ L t (curveVelocityLift I c t)) g (uIcc (t₀ - δ) (t₀ + δ)))
    (hgc : ContinuousOn g (uIcc (t₀ - δ) (t₀ + δ))) :
    lagrangianAction I L c a b = lagrangianAction I L γ a (t₀ - δ) +
      (∫ t in (t₀ - δ)..(t₀ + δ), g t) + lagrangianAction I L γ (t₀ + δ) b := by
  have hmem : ∀ t ∈ closedBall t₀ δ, a < t ∧ t < b := fun t ht ↦ by
    have := hsub ht
    rwa [uIoo_of_le hab] at this
  have hlo := (hmem (t₀ - δ) (by rw [Real.closedBall_eq_Icc]; constructor <;> linarith)).1
  have hhi := (hmem (t₀ + δ) (by rw [Real.closedBall_eq_Icc]; constructor <;> linarith)).2
  have hlo' : t₀ - δ ∈ uIcc a b := by rw [uIcc_of_le hab]; constructor <;> linarith
  have hhi' : t₀ + δ ∈ uIcc a b := by rw [uIcc_of_le hab]; constructor <;> linarith
  -- Outside the ball the action density of `c` is the density of `γ`, which is continuous.
  have hf₀c : ContinuousOn (fun t ↦ L t (curveVelocityLift I γ t)) (uIcc a b) := fun t ht ↦
    (ContinuousAt.comp (f := fun r ↦ (r, curveVelocityLift I γ r)) (x := t) (hL t ht)
      (continuousAt_id.prodMk
      ((hγ t ht).contMDiffAt_curveVelocityLift (m := 0) (by simp)).continuousAt)
      ).continuousWithinAt
  have hleft : EqOn (fun t ↦ L t (curveVelocityLift I c t))
      (fun t ↦ L t (curveVelocityLift I γ t)) (uIcc a (t₀ - δ)) := fun t ht ↦ by
    rw [uIcc_of_le hlo.le] at ht
    simp only [hout t (uIcc_subset_uIcc left_mem_uIcc hlo' (by rwa [uIcc_of_le hlo.le]))
      (le_abs.2 (Or.inr (by linarith [ht.2])))]
  have hright : EqOn (fun t ↦ L t (curveVelocityLift I c t))
      (fun t ↦ L t (curveVelocityLift I γ t)) (uIcc (t₀ + δ) b) := fun t ht ↦ by
    rw [uIcc_of_le hhi.le] at ht
    simp only [hout t (uIcc_subset_uIcc hhi' right_mem_uIcc (by rwa [uIcc_of_le hhi.le]))
      (le_abs.2 (Or.inl (by linarith [ht.1])))]
  -- Split the action at the ends of the ball.
  have hi₁ : IntervalIntegrable (fun t ↦ L t (curveVelocityLift I c t)) volume a (t₀ - δ) :=
    ((hf₀c.mono (uIcc_subset_uIcc left_mem_uIcc hlo')).congr hleft).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun t ↦ L t (curveVelocityLift I c t)) volume (t₀ - δ)
      (t₀ + δ) := (hgc.congr hmid).intervalIntegrable
  have hi₃ : IntervalIntegrable (fun t ↦ L t (curveVelocityLift I c t)) volume (t₀ + δ) b :=
    ((hf₀c.mono (uIcc_subset_uIcc hhi' right_mem_uIcc)).congr hright).intervalIntegrable
  rw [← lagrangianAction_add_lagrangianAction (hi₁.trans hi₂) hi₃,
    ← lagrangianAction_add_lagrangianAction hi₁ hi₂]
  simp only [lagrangianAction_def]
  rw [intervalIntegral.integral_congr hleft, intervalIntegral.integral_congr hmid,
    intervalIntegral.integral_congr hright]

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- If `ℓ` is jointly `C²` at `(t, q t, q' t)` for every `t` in a compact set `K` along which `q`
is `C¹`, then for a `C¹` profile `φ`, a direction `e` and `s` near `0`, the action density
`t ↦ ℓ(t, Q t, Q' t)` of the displaced curve `Q = q + (s φ) • e` is continuous on `K`. -/
private theorem eventually_continuousOn_lagrangian_add_smul {ℓ : ℝ → E × E → ℝ} {q : ℝ → E}
    {K : Set ℝ} (hK : IsCompact K) (hq : ∀ t ∈ K, ContDiffAt ℝ 1 q t)
    (hℓ : ∀ t ∈ K, ContDiffAt ℝ 2 (uncurry ℓ) (t, (q t, deriv q t))) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (e : E) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousOn
      (fun t ↦ ℓ t (q t + (s * φ t) • e, deriv (fun r ↦ q r + (s * φ r) • e) t)) K := by
  -- For `s` near `0`, `ℓ` is `C²` at the displaced velocities along `K`, by compactness.
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K, ContDiffAt ℝ 2 (uncurry ℓ)
      (t, (q t + (s * φ t) • e, deriv q t + (s * deriv φ t) • e)) :=
    hK.eventually_forall_of_forall_eventually fun t ht ↦ by
      have hd : ContinuousAt (deriv q) t := by
        simpa only [fderiv_apply_one_eq_deriv] using
          ((hq t ht).continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := (1 : ℝ)))
      have hcont : ContinuousAt (fun z : ℝ × ℝ ↦ (z.2, (q z.2 + (z.1 * φ z.2) • e,
          deriv q z.2 + (z.1 * deriv φ z.2) • e))) (0, t) :=
        continuousAt_snd.prodMk ((((hq t ht).continuousAt.comp continuousAt_snd).add
          ((continuousAt_fst.mul (hφ.continuous.continuousAt.comp continuousAt_snd)).smul
            continuousAt_const)).prodMk
          ((ContinuousAt.comp (x := ((0 : ℝ), t)) hd continuousAt_snd).add
          ((continuousAt_fst.mul ((hφ.continuous_deriv le_rfl).continuousAt.comp
            continuousAt_snd)).smul continuousAt_const)))
      exact hcont.eventually (p := fun p ↦ ContDiffAt ℝ 2 (uncurry ℓ) p)
        (by simpa using (hℓ t ht).eventually (by simp))
  filter_upwards [hev] with s hs t ht
  set Q : ℝ → E := fun r ↦ q r + (s * φ r) • e
  have hQs : ContDiffAt ℝ 1 Q t :=
    (hq t ht).add ((contDiffAt_const.mul hφ.contDiffAt).smul contDiffAt_const)
  have hdQ : ContinuousAt (deriv Q) t := by
    simpa only [fderiv_apply_one_eq_deriv] using
      (hQs.continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := (1 : ℝ)))
  have hQd : deriv Q t = deriv q t + (s * deriv φ t) • e :=
    (((hq t ht).differentiableAt one_ne_zero).hasDerivAt.add
      (((hφ.differentiable one_ne_zero t).hasDerivAt.const_mul s).smul_const e)).deriv
  have hℓt := (hs t ht).continuousAt
  rw [← hQd] at hℓt
  exact (ContinuousAt.comp (f := fun r ↦ (r, (Q r, deriv Q r))) (x := t) hℓt
    (continuousAt_id.prodMk (hQs.continuousAt.prodMk hdQ))).continuousWithinAt

/-- **The action of a chart variation.** Let `a ≤ b`, let `γ` be `C¹` on `[a, b]` and let the
closed ball of radius `δ > 0` about `t₀` lie in `(a, b)`, with `γ` in the source of the extended
chart `ψ` at `w₀.proj` along it, and let `L` be jointly `C²` at the velocity of `γ` along `[a, b]`.
For a `C¹` profile `φ` supported in the open ball, the action of the chart variation `F s` of `γ`
with profile `φ` in the direction `e` is, for `s` near `0`, the action of `γ` outside the ball plus
the action of the displaced chart curve `r ↦ ψ (γ r) + (s φ(r)) • e` over the ball for the local
Lagrangian `ℓ(t, y, u) = L(t, Φ⁻¹(y, u))`, where `Φ` is the tangent-bundle chart at `w₀`. -/
private theorem lagrangianAction_chartVariation_eventuallyEq {γ : ℝ → M}
    {a b t₀ δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (w₀ : TangentBundle I M)
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t)
    (hL : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I γ t))
    (hsub : closedBall t₀ δ ⊆ uIoo a b ∩ γ ⁻¹' (extChartAt I w₀.proj).source)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφU : tsupport φ ⊆ ball t₀ δ) (e : E) :
    (fun s ↦ lagrangianAction I L (chartVariation I γ w₀.proj (ball t₀ δ) φ e s) a b) =ᶠ[𝓝 0]
      fun s ↦ lagrangianAction I L γ a (t₀ - δ) +
        _root_.TauCeti.lagrangianAction (fun t (y : E × E) ↦ L t ((extChartAt I.tangent w₀).symm y))
          (fun t ↦ extChartAt I w₀.proj (γ t) + (s * φ t) • e) (t₀ - δ) (t₀ + δ) +
        lagrangianAction I L γ (t₀ + δ) b := by
  set ψ := extChartAt I w₀.proj
  have hball : ∀ t ∈ closedBall t₀ δ, t ∈ uIcc a b ∧ γ t ∈ ψ.source := fun t ht ↦
    ⟨uIoo_subset_uIcc_self (hsub ht).1, (hsub ht).2⟩
  have hJ : ∀ t ∈ ball t₀ δ, γ t ∈ ψ.source := fun t ht ↦ (hball t (ball_subset_closedBall ht)).2
  have hcc : uIcc (t₀ - δ) (t₀ + δ) = closedBall t₀ δ := by
    rw [uIcc_of_le (by linarith), Real.closedBall_eq_Icc]
  -- The chart curve `q = ψ ∘ γ` is `C¹` along the ball.
  have hq : ∀ t ∈ closedBall t₀ δ, ContDiffAt ℝ 1 (ψ ∘ γ) t := fun t ht ↦
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' (by
      rw [← extChartAt_source I]; exact (hball t ht).2)).comp t (hγ t (hball t ht).1))
  -- For `s` near `0`, the displaced points stay in the chart target along the ball, and the action
  -- density of the displaced chart curve is continuous there.
  have hT := eventually_forall_add_smul_mem_extChartAt_target (isCompact_closedBall t₀ δ)
    (fun t ht ↦ (hq t ht).continuousAt) (fun t ht ↦ (hball t ht).2) hφ.continuous e
  have hℓ := eventually_continuousOn_lagrangian_add_smul (isCompact_closedBall t₀ δ) hq
    (fun t ht ↦ contDiffAt_uncurry_comp_extChartAt_tangent_symm_of_mdifferentiableAt w₀
      ((hγ t (hball t ht).1).mdifferentiableAt one_ne_zero) (hball t ht).2 (hL t (hball t ht).1))
    hφ e
  filter_upwards [hT, hℓ] with s hs hsℓ
  set F := chartVariation I γ w₀.proj (ball t₀ δ) φ e s with hF
  set Q : ℝ → E := fun t ↦ ψ (γ t) + (s * φ t) • e
  -- Along the ball, the action density of `F s` is the density of `Q` for the local Lagrangian.
  have hin : ∀ t ∈ closedBall t₀ δ,
      extChartAt I.tangent w₀ (curveVelocityLift I F t) = (Q t, deriv Q t) := fun t ht ↦
    extChartAt_tangent_curveVelocityLift_chartVariation isOpen_ball hJ hφ hφU
      (((hγ t (hball t ht).1)).mdifferentiableAt one_ne_zero) (hball t ht).2 (hs t ht)
  have hmem : ∀ t ∈ closedBall t₀ δ, curveVelocityLift I F t ∈ (extChartAt I.tangent w₀).source :=
    fun t ht ↦ by
      rw [extChartAt_source, TangentBundle.mem_chart_source_iff, curveVelocityLift_proj, hF,
        ← extChartAt_source I]
      by_cases htJ : t ∈ ball t₀ δ
      · rw [chartVariation_of_mem htJ]
        exact ψ.map_target (hs t ht)
      · rw [chartVariation_of_notMem htJ]
        exact (hball t ht).2
  have hmid : EqOn (fun t ↦ L t (curveVelocityLift I F t))
      (fun t ↦ L t ((extChartAt I.tangent w₀).symm (Q t, deriv Q t))) (uIcc (t₀ - δ) (t₀ + δ)) :=
    fun t ht ↦ by
      rw [hcc] at ht
      simp only [← hin t ht, (extChartAt I.tangent w₀).left_inv (hmem t ht)]
  have hgc : ContinuousOn (fun t ↦ L t ((extChartAt I.tangent w₀).symm (Q t, deriv Q t)))
      (uIcc (t₀ - δ) (t₀ + δ)) := by
    rw [hcc]
    exact hsℓ
  rw [_root_.TauCeti.lagrangianAction_def]
  exact lagrangianAction_eq_add_add_of_eqOn hab hδ (fun t ht ↦ (hsub ht).1) hγ
    (fun t ht ↦ (hL t ht).continuousAt)
    (fun t _ ht ↦ curveVelocityLift_chartVariation_of_notMem_tsupport hJ fun h' ↦ by
      have := hφU h'
      rw [mem_ball, Real.dist_eq] at this
      linarith) hmid hgc

/-! ### Hamilton's principle -/

/-- **Hamilton's principle: stationary curves solve the Euler–Lagrange equations in every
chart.** For `2 ≤ n ≤ ∞`, let `γ` be a stationary point of the action of `L` among `C^n`
variations with fixed endpoints between `a` and `b`, and let `L` be jointly `C²` at `(t, γ'(t))`
for every `t ∈ [a, b]`. Then at every time `t₀` strictly between `a` and `b`, and in every
tangent-bundle chart `Φ` at a point `w₀` such that `γ t₀` lies in the source of the extended chart
`ψ` at `w₀.proj`, the chart curve `q = ψ ∘ γ` solves the Euler–Lagrange equations
`d/dt ∂_u ℓ(t, q, q') = ∂_y ℓ(t, q, q')` at `t₀` for the local Lagrangian
`ℓ(t, y, u) = L(t, Φ⁻¹(y, u))`. -/
theorem IsActionStationary.eulerLagrange_extChartAt {n : WithTop ℕ∞} {γ : ℝ → M} {a b : ℝ}
    (h : IsActionStationary I n L γ a b) (hn : 2 ≤ n) (hn' : n ≤ ∞)
    (hL : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I γ t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ uIoo a b) (w₀ : TangentBundle I M)
    (hsrc : γ t₀ ∈ (extChartAt I w₀.proj).source) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s ((extChartAt I.tangent w₀).symm
        (extChartAt I w₀.proj (γ s), u))) (deriv (extChartAt I w₀.proj ∘ γ) s))
      (fderiv ℝ (fun y ↦ L t₀ ((extChartAt I.tangent w₀).symm
        (y, deriv (extChartAt I w₀.proj ∘ γ) t₀))) (extChartAt I w₀.proj (γ t₀))) t₀ := by
  wlog hab : a ≤ b generalizing a b with H
  · exact H h.symm (fun t ht ↦ hL t (uIcc_comm b a ▸ ht)) (by rwa [uIoo_comm])
      (le_of_not_ge hab)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ∞, (m : WithTop ℕ∞) = n :=
    WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hn')
  set ψ := extChartAt I w₀.proj
  set ℓ : ℝ → E × E → ℝ := fun t y ↦ L t ((extChartAt I.tangent w₀).symm y)
  set q : ℝ → E := ψ ∘ γ
  have hγ := h.contMDiffAt
  have hγ₁ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t := fun t ht ↦
    (hγ t ht).of_le (one_le_two.trans hn)
  -- A closed parameter ball around `t₀` inside `(a, b)` along which `γ` stays in the chart.
  obtain ⟨δ, hδ, hsub⟩ := exists_closedBall_subset_uIoo_inter_preimage_extChartAt_source (I := I)
    ht₀ (hγ t₀ (uIoo_subset_uIcc_self ht₀)).continuousAt hsrc
  have hcc : uIcc (t₀ - δ) (t₀ + δ) = closedBall t₀ δ := by
    rw [uIcc_of_le (by linarith), Real.closedBall_eq_Icc]
  have hoo : uIoo (t₀ - δ) (t₀ + δ) = ball t₀ δ := by
    rw [uIoo_of_le (by linarith), Real.ball_eq_Ioo]
  have hball : ∀ t ∈ closedBall t₀ δ, t ∈ uIcc a b ∧ γ t ∈ ψ.source := fun t ht ↦
    ⟨uIoo_subset_uIcc_self (hsub ht).1, (hsub ht).2⟩
  have hq₂ : ∀ t ∈ uIcc (t₀ - δ) (t₀ + δ), ContDiffAt ℝ 2 q t := fun t ht ↦ by
    rw [hcc] at ht
    exact contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' (by
      rw [← extChartAt_source I]; exact (hball t ht).2)).comp t (((hγ t (hball t ht).1).of_le hn)))
  have hL' : ∀ t ∈ uIcc (t₀ - δ) (t₀ + δ), ContDiffAt ℝ 2 (uncurry ℓ) (t, (q t, deriv q t)) :=
    fun t ht ↦ by
      rw [hcc] at ht
      exact contDiffAt_uncurry_comp_extChartAt_tangent_symm_of_mdifferentiableAt w₀
        ((hγ₁ t (hball t ht).1).mdifferentiableAt one_ne_zero) (hball t ht).2
        (hL t (hball t ht).1)
  -- By the fundamental lemma, it suffices to test the Euler–Lagrange expression of `q` on the ball
  -- against `φ e`, for smooth `φ` supported in the ball.
  refine _root_.TauCeti.eulerLagrange_of_forall_integral_smul_eq_zero hq₂ hL' ?_ t₀
    (by rw [hoo]; exact mem_ball_self hδ)
  intro φ hφ hφU e
  rw [hoo] at hφU
  have hJ : ∀ t ∈ ball t₀ δ, γ t ∈ ψ.source := fun t ht ↦ (hball t (ball_subset_closedBall ht)).2
  -- The chart variation of `γ` with profile `φ` in the direction `e` has stationary action.
  have hvar : IsFixedEndpointVariation I m (chartVariation I γ w₀.proj (ball t₀ δ) φ e) a b :=
    isFixedEndpointVariation_chartVariation isOpen_ball (fun t ht ↦
      (hsub (ball_subset_closedBall ht)).1) hJ (hφ.of_le (by exact_mod_cast le_top)) hφU hγ
  have hd0 := h.hasDerivAt (chartVariation_zero hJ) hvar
  -- Over the ball its action is the action of the curves `q + s φ e`, whose first variation is
  -- the tested integral.
  have hφ0 : ∀ c ∉ ball t₀ δ, φ c = 0 := fun c hc ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hc (hφU h)
  exact ((((_root_.TauCeti.hasDerivAt_lagrangianAction_add_smul hq₂ hL' (hφ.of_le (by simp))
    (hφ0 _ (by simp [abs_of_pos hδ])) (hφ0 _ (by simp [abs_of_pos hδ])) e).const_add
      (lagrangianAction I L γ a (t₀ - δ))).add_const (lagrangianAction I L γ (t₀ + δ) b)
      ).congr_of_eventuallyEq (lagrangianAction_chartVariation_eventuallyEq hab hδ w₀ hγ₁ hL hsub
        (hφ.of_le (by simp)) hφU e)).unique hd0

/-- **Hamilton's principle in a chart.** For `2 ≤ n ≤ ∞`, let `γ` be `C^n` at every point of
`[a, b]`, staying in the source of the extended chart `ψ` at `w₀.proj`, and let `L` be jointly `C²`
at `(t, γ'(t))` for every `t ∈ [a, b]`. Then `γ` is a stationary point of the action of `L` among
`C^n` variations with fixed endpoints between `a` and `b` exactly when the chart curve `q = ψ ∘ γ`
solves the Euler–Lagrange equations of the local Lagrangian `ℓ(t, y, u) = L(t, Φ⁻¹(y, u))`, for
the tangent-bundle chart `Φ` at `w₀`, at every time strictly between `a` and `b`. -/
theorem isActionStationary_iff_eulerLagrange_extChartAt {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (hn' : n ≤ ∞) {γ : ℝ → M} {a b : ℝ}
    (hL : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I γ t))
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (w₀ : TangentBundle I M) (hsrc : ∀ t ∈ uIcc a b, γ t ∈ (extChartAt I w₀.proj).source) :
    IsActionStationary I n L γ a b ↔ ∀ t ∈ uIoo a b,
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s ((extChartAt I.tangent w₀).symm
          (extChartAt I w₀.proj (γ s), u))) (deriv (extChartAt I w₀.proj ∘ γ) s))
        (fderiv ℝ (fun y ↦ L t ((extChartAt I.tangent w₀).symm
          (y, deriv (extChartAt I w₀.proj ∘ γ) t))) (extChartAt I w₀.proj (γ t))) t :=
  ⟨fun h _ ht ↦ h.eulerLagrange_extChartAt hn hn' hL ht w₀ (hsrc _ (uIoo_subset_uIcc_self ht)),
    isActionStationary_of_eulerLagrange_extChartAt hn hn' hL hγ w₀ hsrc⟩

end Boundaryless

end TauCeti.Manifold
