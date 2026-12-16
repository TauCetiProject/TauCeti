/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction.FirstVariation
import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange.Covariance
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# The Euler–Lagrange covector in an arbitrary chart

Let `M` be a smooth manifold without boundary, `L : ℝ → TM → ℝ` a possibly time-dependent
Lagrangian and `γ : ℝ → M` a curve. The Euler–Lagrange covector of `γ` at time `t`
(`TauCeti.Manifold.eulerLagrangeCovector`) is defined in the charts of `M` and `TM` at the point
`γ t` itself. This file reads it in any other chart.

For a point `w₀` of `TM`, let `ψ₀` be the extended chart of `M` at `w₀.proj` and `Φ₀` the
tangent-bundle chart at `w₀`, so that `γ` reads as the chart curve `q = ψ₀ ∘ γ` and `L` as the
local Lagrangian `ℓ(r, y, u) = L(r, Φ₀⁻¹(y, u))`. The **Euler–Lagrange expression of `γ` in the
chart at `w₀`** is the covector on the model space

`EL_{w₀}(t) = ∂_y ℓ(t, q(t), q'(t)) - d/dr ∂_u ℓ(r, q(r), q'(r))|_{r = t}`

(`TauCeti.Manifold.chartEulerLagrangeCovector`). The Euler–Lagrange covector of `γ` at `t` is its
value in the chart at the zero vector at `γ t`
(`TauCeti.Manifold.eulerLagrangeCovector_eq_chartEulerLagrangeCovector`).

**The change of chart formula.** Let `γ` be `C²` at `t` and `L` jointly `C²` at `(t, γ'(t))`. If
`γ t` lies in the sources of the extended charts at `w₀.proj` and `w₁.proj`, with change of charts
`φ = ψ₁ ∘ ψ₀⁻¹`, then the expressions in the two charts are related by the derivative of `φ`,

`EL_{w₀}(t) = EL_{w₁}(t) ∘ Dφ_{q(t)}`

(`TauCeti.Manifold.chartEulerLagrangeCovector_eq_comp`). This is the covariance of the
Euler–Lagrange expression under changes of coordinates (`TauCeti.hasDerivAt_momentum_of_comp`),
applied to the change of charts, whose tangent map relates the two local Lagrangians. Both sides
take the time derivative of a momentum; the regularity hypotheses make both momenta
differentiable at `t`, which the formula needs. For the Euler–Lagrange covector this says

`EL(t)(v) = EL_{w₁}(t)(v₁)`

for every tangent vector `v` at `γ t`, where `v₁` is the fibre coordinate of `v` in the chart at
`w₁` (`TauCeti.Manifold.eulerLagrangeCovector_apply_eq_chartEulerLagrangeCovector`).

Consequently the expression vanishes in one chart exactly when it vanishes in another
(`TauCeti.Manifold.chartEulerLagrangeCovector_eq_zero_iff`). Its vanishing in the chart at `w₀`
is the Euler–Lagrange equation `d/dt ∂_u ℓ = ∂_y ℓ` of the chart curve there
(`TauCeti.Manifold.chartEulerLagrangeCovector_eq_zero_iff_hasDerivAt`), so the Euler–Lagrange
covector of `γ` vanishes at `t` exactly when `γ` solves the Euler–Lagrange equations at `t` in any
one chart around `γ t`
(`TauCeti.Manifold.eulerLagrangeCovector_eq_zero_iff_hasDerivAt`). With Hamilton's principle
(`TauCeti.Manifold.isActionStationary_iff_eulerLagrangeCovector_eq_zero`), a `C²` curve is a
stationary point of the action exactly when, at each time, it solves the Euler–Lagrange equations
in one chart of our choice around its position
(`TauCeti.Manifold.isActionStationary_iff_eulerLagrange_extChartAt_of_forall_mem`).

## Main definitions

* `TauCeti.Manifold.chartEulerLagrangeCovector I L γ w₀ t`: the Euler–Lagrange expression of `γ`
  at `t` in the chart at `w₀`.

## Main results

* `TauCeti.Manifold.chartEulerLagrangeCovector_eq_comp`: the change of chart formula.
* `TauCeti.Manifold.eulerLagrangeCovector_eq_comp`,
  `TauCeti.Manifold.eulerLagrangeCovector_apply_eq_chartEulerLagrangeCovector`: the
  Euler–Lagrange covector read in an arbitrary chart.
* `TauCeti.Manifold.eulerLagrangeCovector_eq_zero_iff_hasDerivAt`: the Euler–Lagrange covector
  vanishes exactly when the Euler–Lagrange equations hold in a chart.
* `TauCeti.Manifold.isActionStationary_iff_eulerLagrange_extChartAt_of_forall_mem`: Hamilton's
  principle with the Euler–Lagrange equations checked in one chart at each time.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 12.
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 7.1 and 8.1.
-/

public section

noncomputable section

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The Euler–Lagrange expression in a chart -/

variable (I) in
/-- The **Euler–Lagrange expression** of a curve `γ` at time `t` in the chart at `w₀ ∈ TM`, for
a time-dependent Lagrangian `L : ℝ → TM → ℝ`: the covector

`∂_y ℓ(t, q(t), q'(t)) - d/dr ∂_u ℓ(r, q(r), q'(r))|_{r = t}`

on the model space, for the chart curve `q = ψ ∘ γ` and the local Lagrangian
`ℓ(r, y, u) = L(r, Φ⁻¹(y, u))`, where `ψ` is the extended chart of `M` at `w₀.proj` and `Φ` the
tangent-bundle chart at `w₀`. In the chart at the zero vector at `γ t` it is the Euler–Lagrange
covector `TauCeti.Manifold.eulerLagrangeCovector`. -/
def chartEulerLagrangeCovector [IsManifold I 1 M] (L : ℝ → TangentBundle I M → ℝ) (γ : ℝ → M)
    (w₀ : TangentBundle I M) (t : ℝ) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun y ↦ L t ((extChartAt I.tangent w₀).symm
      (y, deriv (extChartAt I w₀.proj ∘ γ) t))) (extChartAt I w₀.proj (γ t)) -
    deriv (fun r ↦ fderiv ℝ (fun u ↦ L r ((extChartAt I.tangent w₀).symm
      (extChartAt I w₀.proj (γ r), u))) (deriv (extChartAt I w₀.proj ∘ γ) r)) t

/-- The defining formula of the Euler–Lagrange expression in the chart at `w₀`. -/
theorem chartEulerLagrangeCovector_def [IsManifold I 1 M] (L : ℝ → TangentBundle I M → ℝ)
    (γ : ℝ → M) (w₀ : TangentBundle I M) (t : ℝ) :
    chartEulerLagrangeCovector I L γ w₀ t =
      fderiv ℝ (fun y ↦ L t ((extChartAt I.tangent w₀).symm
          (y, deriv (extChartAt I w₀.proj ∘ γ) t))) (extChartAt I w₀.proj (γ t)) -
        deriv (fun r ↦ fderiv ℝ (fun u ↦ L r ((extChartAt I.tangent w₀).symm
          (extChartAt I w₀.proj (γ r), u))) (deriv (extChartAt I w₀.proj ∘ γ) r)) t :=
  (rfl)

/-- The Euler–Lagrange covector of `γ` at `t` is its Euler–Lagrange expression in the chart at the
zero vector at `γ t`. -/
theorem eulerLagrangeCovector_eq_chartEulerLagrangeCovector [IsManifold I 1 M]
    (L : ℝ → TangentBundle I M → ℝ) (γ : ℝ → M) (t : ℝ) :
    eulerLagrangeCovector I L γ t = chartEulerLagrangeCovector I L γ ⟨γ t, 0⟩ t := by
  rw [eulerLagrangeCovector_def, chartEulerLagrangeCovector_def]

/-! ### The change of chart formula -/

section Boundaryless

variable [I.Boundaryless] [IsManifold I ∞ M] {L : ℝ → TangentBundle I M → ℝ} {γ : ℝ → M} {t : ℝ}

/-- Near `t`, the local Lagrangian `ℓ(s, y) = L(s, Φ⁻¹ y)` of the tangent-bundle chart `Φ` at `w₀`
is differentiable in `y` at the reading `(q(s), q'(s))` of the velocity of `γ`, for the chart curve
`q = ψ ∘ γ` in the extended chart `ψ` at `w₀.proj`. -/
private theorem eventually_differentiableAt_localLagrangian (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, curveVelocityLift I γ t))
    {w₀ : TangentBundle I M} (h₀ : γ t ∈ (extChartAt I w₀.proj).source) :
    ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun y ↦ L s ((extChartAt I.tangent w₀).symm y))
      ((extChartAt I w₀.proj ∘ γ) s, deriv (extChartAt I w₀.proj ∘ γ) s) := by
  have hq : ContDiffAt ℝ 2 (extChartAt I w₀.proj ∘ γ) t := hγ.contDiffAt_extChartAt_comp h₀
  have hℓ := contDiffAt_uncurry_comp_extChartAt_tangent_symm_of_mdifferentiableAt w₀
    (hγ.mdifferentiableAt two_ne_zero) h₀ hL
  have hcont : ContinuousAt (fun s ↦ (s, ((extChartAt I w₀.proj ∘ γ) s,
      deriv (extChartAt I w₀.proj ∘ γ) s))) t :=
    continuousAt_id.prodMk (hq.continuousAt.prodMk
      (hq.derivWithin (m := 0) (by norm_num)).continuousAt)
  filter_upwards [hcont.eventually (hℓ.eventually (by simp))] with s hs
  exact (hs.differentiableAt two_ne_zero).comp _
    ((differentiableAt_const s).prodMk differentiableAt_id)

omit [IsManifold I ∞ M] in
/-- Near `t`, a curve `γ`, `C¹` at `t` with `γ t` in the sources of the extended charts `ψ₀` at
`w₀.proj` and `ψ₁` at `w₁.proj`, stays in both sources. Its velocity lift reads as `(q, q')` in the
tangent-bundle chart at `w₀`, for `q = ψ₀ ∘ γ`, and its chart curve `ψ₁ ∘ γ` and velocity there are
`φ ∘ q` and `Dφ_q q'`, for the change of charts `φ = ψ₁ ∘ ψ₀⁻¹`. -/
private theorem eventually_extChartAt_tangent_curveVelocityLift [IsManifold I 1 M]
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t) {w₀ w₁ : TangentBundle I M}
    (h₀ : γ t ∈ (extChartAt I w₀.proj).source) (h₁ : γ t ∈ (extChartAt I w₁.proj).source) :
    ∀ᶠ s in 𝓝 t, γ s ∈ (extChartAt I w₀.proj).source ∧ γ s ∈ (extChartAt I w₁.proj).source ∧
      extChartAt I.tangent w₀ (curveVelocityLift I γ s) =
        ((extChartAt I w₀.proj ∘ γ) s, deriv (extChartAt I w₀.proj ∘ γ) s) ∧
      ((extChartAt I w₁.proj ∘ γ) s, deriv (extChartAt I w₁.proj ∘ γ) s) =
        ((extChartAt I w₁.proj ∘ (extChartAt I w₀.proj).symm) ((extChartAt I w₀.proj ∘ γ) s),
          fderiv ℝ (extChartAt I w₁.proj ∘ (extChartAt I w₀.proj).symm)
            ((extChartAt I w₀.proj ∘ γ) s) (deriv (extChartAt I w₀.proj ∘ γ) s)) := by
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hγ,
    hγ.continuousAt.eventually (extChartAt_source_mem_nhds' h₀),
    hγ.continuousAt.eventually (extChartAt_source_mem_nhds' h₁)] with s hs hs₀ hs₁
  have hd := hs.mdifferentiableAt one_ne_zero
  have hΦ₀ := extChartAt_tangent_curveVelocityLift hd w₀ hs₀
  -- The tangent-bundle charts at `w₀` and `w₁` differ by the tangent map of `φ`.
  have hT := extChartAt_tangent_eq_fderiv (curveVelocityLift_mem_extChartAt_tangent_source w₀ hs₀)
    (curveVelocityLift_mem_extChartAt_tangent_source w₁ hs₁)
  rw [hΦ₀] at hT
  exact ⟨hs₀, hs₁, hΦ₀, (extChartAt_tangent_curveVelocityLift hd w₁ hs₁).symm.trans hT⟩

/-- **The change of chart formula for the Euler–Lagrange expression.** Let `γ` be `C²` at `t` and
`L` jointly `C²` at `(t, γ'(t))`, and let `γ t` lie in the sources of the extended charts `ψ₀` at
`w₀.proj` and `ψ₁` at `w₁.proj`. Then the Euler–Lagrange expressions of `γ` at `t` in the charts
at `w₀` and `w₁` are related by the derivative of the change of charts `φ = ψ₁ ∘ ψ₀⁻¹`:

`EL_{w₀}(t) = EL_{w₁}(t) ∘ Dφ_{ψ₀(γ t)}`. -/
theorem chartEulerLagrangeCovector_eq_comp (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, curveVelocityLift I γ t))
    {w₀ w₁ : TangentBundle I M} (h₀ : γ t ∈ (extChartAt I w₀.proj).source)
    (h₁ : γ t ∈ (extChartAt I w₁.proj).source) :
    chartEulerLagrangeCovector I L γ w₀ t =
      (chartEulerLagrangeCovector I L γ w₁ t).comp
        (fderiv ℝ (extChartAt I w₁.proj ∘ (extChartAt I w₀.proj).symm)
          (extChartAt I w₀.proj (γ t))) := by
  have hrel := eventually_extChartAt_tangent_curveVelocityLift (hγ.of_le one_le_two) h₀ h₁
  have hdiff := eventually_differentiableAt_localLagrangian hγ hL h₁
  have hp := contDiffAt_momentum (hγ.contDiffAt_extChartAt_comp h₁)
    (contDiffAt_uncurry_comp_extChartAt_tangent_symm_of_mdifferentiableAt w₁
      (hγ.mdifferentiableAt two_ne_zero) h₁ hL)
  rw [chartEulerLagrangeCovector_def, chartEulerLagrangeCovector_def]
  set ψ₀ := extChartAt I w₀.proj
  set ψ₁ := extChartAt I w₁.proj
  set Φ₀ := extChartAt I.tangent w₀
  set Φ₁ := extChartAt I.tangent w₁
  set φ := ψ₁ ∘ ψ₀.symm
  set q : ℝ → E := ψ₀ ∘ γ
  set q₁ : ℝ → E := ψ₁ ∘ γ
  set ℓ₀ : ℝ → E × E → ℝ := fun s y ↦ L s (Φ₀.symm y)
  set ℓ₁ : ℝ → E × E → ℝ := fun s y ↦ L s (Φ₁.symm y)
  -- The momentum of `ℓ₁` along the chart curve `q₁ = φ ∘ q` is differentiable at `t`.
  have hp' : HasDerivAt
      (fun s ↦ fderiv ℝ (fun u ↦ ℓ₁ s (φ (q s), u)) (fderiv ℝ φ (q s) (deriv q s)))
      (deriv (fun r ↦ fderiv ℝ (fun u ↦ ℓ₁ r (q₁ r, u)) (deriv q₁ r)) t) t := by
    refine (hp.differentiableAt one_ne_zero).hasDerivAt.congr_of_eventuallyEq
      (hrel.mono fun s ⟨_, _, _, hs⟩ ↦ ?_)
    obtain ⟨h1, h2⟩ := Prod.mk.inj hs
    beta_reduce
    rw [h1, h2]
  -- The Euler–Lagrange expression transforms by `Dφ_q`, since `ℓ₀(s, y, u) = ℓ₁(s, φ y, Dφ_y u)`.
  have key := hasDerivAt_momentum_of_comp (L := ℓ₀) (L' := ℓ₁) (φ := φ) (q := q) (v := deriv q)
    ((hγ.contDiffAt_extChartAt_comp h₀).differentiableAt two_ne_zero).hasDerivAt
    (contDiffAt_ext_coord_change_extChartAt (by rwa [← extChartAt_source (I := I)])
      (by rwa [← extChartAt_source (I := I)]))
    (by
      filter_upwards [hrel] with s ⟨hs₀, hs₁, hΦ₀, _⟩
      rw [← hΦ₀]
      exact (extChartAt_tangent_symm_eventuallyEq
        (curveVelocityLift_mem_extChartAt_tangent_source w₀ hs₀)
        (curveVelocityLift_mem_extChartAt_tangent_source w₁ hs₁)).fun_comp (L s))
    (by
      filter_upwards [hdiff, hrel] with s hs ⟨_, _, _, h⟩
      rwa [← h])
    hp'
  obtain ⟨h0₁, h0₂⟩ := Prod.mk.inj (hrel.self_of_nhds.2.2.2)
  simp only [ℓ₀, ℓ₁, q, q₁, Function.comp_apply] at key h0₁ h0₂ ⊢
  rw [key.deriv, h0₁, h0₂]
  simp only [ContinuousLinearMap.sub_comp]
  abel

/-- **The Euler–Lagrange covector in an arbitrary chart.** Let `γ` be `C²` at `t` and `L` jointly
`C²` at `(t, γ'(t))`, and let `γ t` lie in the source of the extended chart `ψ₁` at `w₁.proj`. Then
the Euler–Lagrange covector of `γ` at `t` is the Euler–Lagrange expression of `γ` in the chart at
`w₁` composed with the derivative of the change of charts `ψ₁ ∘ ψ⁻¹` from the extended chart `ψ`
at `γ t`. -/
theorem eulerLagrangeCovector_eq_comp (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, curveVelocityLift I γ t))
    {w₁ : TangentBundle I M} (h₁ : γ t ∈ (extChartAt I w₁.proj).source) :
    eulerLagrangeCovector I L γ t =
      (chartEulerLagrangeCovector I L γ w₁ t).comp
        (fderiv ℝ (extChartAt I w₁.proj ∘ (extChartAt I (γ t)).symm)
          (extChartAt I (γ t) (γ t))) := by
  rw [eulerLagrangeCovector_eq_chartEulerLagrangeCovector]
  exact chartEulerLagrangeCovector_eq_comp hγ hL (w₀ := ⟨γ t, 0⟩) (mem_extChartAt_source (γ t)) h₁

/-- **The Euler–Lagrange covector evaluated in an arbitrary chart.** Let `γ` be `C²` at `t` and `L`
jointly `C²` at `(t, γ'(t))`, and let `γ t` lie in the source of the extended chart at `w₁.proj`.
Then the Euler–Lagrange covector of `γ` at `t` takes the value `EL_{w₁}(t)(v₁)` on a tangent
vector `v` at `γ t`, where `EL_{w₁}` is the Euler–Lagrange expression of `γ` in the chart at `w₁`
and `v₁` is the fibre coordinate of `v` in the tangent-bundle chart at `w₁`. -/
theorem eulerLagrangeCovector_apply_eq_chartEulerLagrangeCovector
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, curveVelocityLift I γ t))
    {w₁ : TangentBundle I M} (h₁ : γ t ∈ (extChartAt I w₁.proj).source)
    (v : TangentSpace I (γ t)) :
    eulerLagrangeCovector I L γ t v =
      chartEulerLagrangeCovector I L γ w₁ t (extChartAt I.tangent w₁ ⟨γ t, v⟩).2 := by
  have hv₀ : ⟨γ t, v⟩ ∈ (extChartAt I.tangent (⟨γ t, 0⟩ : TangentBundle I M)).source := by
    simp
  have hv₁ : ⟨γ t, v⟩ ∈ (extChartAt I.tangent w₁).source := by
    simpa [extChartAt_source] using h₁
  -- The tangent-bundle chart at the zero vector at `γ t`, which is the chart at `v`, reads `v` as
  -- itself.
  have hself : (extChartAt I.tangent (⟨γ t, 0⟩ : TangentBundle I M) ⟨γ t, v⟩).2 = v :=
    extChartAt_tangent_self_snd (⟨γ t, v⟩ : TangentBundle I M)
  have hfst : (extChartAt I.tangent (⟨γ t, 0⟩ : TangentBundle I M) ⟨γ t, v⟩).1 =
      extChartAt I (γ t) (γ t) := by
    simp
  rw [eulerLagrangeCovector_eq_comp hγ hL h₁]
  refine (ContinuousLinearMap.comp_apply _ _ v).trans (congrArg _ ?_)
  rw [extChartAt_tangent_eq_fderiv hv₀ hv₁, hfst, hself]
  -- The right side is the second component of a pair, whose base point `⟨γ t, 0⟩.proj` is `γ t`.
  rfl

/-- **The Euler–Lagrange expression vanishes in every chart or in none.** Let `γ` be `C²` at `t`
and `L` jointly `C²` at `(t, γ'(t))`. If `γ t` lies in the sources of the extended charts at
`w₀.proj` and `w₁.proj`, the Euler–Lagrange expression of `γ` at `t` vanishes in the chart at `w₀`
exactly when it vanishes in the chart at `w₁`. -/
theorem chartEulerLagrangeCovector_eq_zero_iff (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, curveVelocityLift I γ t))
    {w₀ w₁ : TangentBundle I M} (h₀ : γ t ∈ (extChartAt I w₀.proj).source)
    (h₁ : γ t ∈ (extChartAt I w₁.proj).source) :
    chartEulerLagrangeCovector I L γ w₀ t = 0 ↔ chartEulerLagrangeCovector I L γ w₁ t = 0 := by
  constructor <;> intro h
  · rw [chartEulerLagrangeCovector_eq_comp hγ hL h₁ h₀, h, ContinuousLinearMap.zero_comp]
  · rw [chartEulerLagrangeCovector_eq_comp hγ hL h₀ h₁, h, ContinuousLinearMap.zero_comp]

/-- **The Euler–Lagrange expression vanishes exactly on solutions.** Let `γ` be `C²` at `t` and `L`
jointly `C²` at `(t, γ'(t))`, and let `γ t` lie in the source of the extended chart `ψ` at
`w₀.proj`. Then the Euler–Lagrange expression of `γ` at `t` in the chart at `w₀` vanishes exactly
when the chart curve `q = ψ ∘ γ` solves the Euler–Lagrange equation
`d/dt ∂_u ℓ(t, q, q') = ∂_y ℓ(t, q, q')` at `t`, for the local Lagrangian
`ℓ(t, y, u) = L(t, Φ⁻¹(y, u))` of the tangent-bundle chart `Φ` at `w₀`. -/
theorem chartEulerLagrangeCovector_eq_zero_iff_hasDerivAt (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, curveVelocityLift I γ t))
    {w₀ : TangentBundle I M} (h₀ : γ t ∈ (extChartAt I w₀.proj).source) :
    chartEulerLagrangeCovector I L γ w₀ t = 0 ↔
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s ((extChartAt I.tangent w₀).symm
          (extChartAt I w₀.proj (γ s), u))) (deriv (extChartAt I w₀.proj ∘ γ) s))
        (fderiv ℝ (fun y ↦ L t ((extChartAt I.tangent w₀).symm
          (y, deriv (extChartAt I w₀.proj ∘ γ) t))) (extChartAt I w₀.proj (γ t))) t := by
  -- The momentum of the chart curve is `C¹` at `t`.
  have hd : DifferentiableAt ℝ (fun s ↦ fderiv ℝ (fun u ↦ L s ((extChartAt I.tangent w₀).symm
      (extChartAt I w₀.proj (γ s), u))) (deriv (extChartAt I w₀.proj ∘ γ) s)) t :=
    (contDiffAt_momentum (hγ.contDiffAt_extChartAt_comp h₀)
      (contDiffAt_uncurry_comp_extChartAt_tangent_symm_of_mdifferentiableAt w₀
        (hγ.mdifferentiableAt two_ne_zero) h₀ hL)).differentiableAt one_ne_zero
  rw [chartEulerLagrangeCovector_def, sub_eq_zero, eq_comm]
  exact ⟨fun h ↦ h ▸ hd.hasDerivAt, HasDerivAt.deriv⟩

/-- **The Euler–Lagrange covector vanishes exactly on solutions, in any chart.** Let `γ` be `C²` at
`t` and `L` jointly `C²` at `(t, γ'(t))`, and let `γ t` lie in the source of the extended chart `ψ`
at `w₀.proj`. Then the Euler–Lagrange covector of `γ` vanishes at `t` exactly when the chart curve
`q = ψ ∘ γ` solves the Euler–Lagrange equation `d/dt ∂_u ℓ(t, q, q') = ∂_y ℓ(t, q, q')` at `t`,
for the local Lagrangian `ℓ(t, y, u) = L(t, Φ⁻¹(y, u))` of the tangent-bundle chart `Φ` at
`w₀`. -/
theorem eulerLagrangeCovector_eq_zero_iff_hasDerivAt (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, curveVelocityLift I γ t))
    {w₀ : TangentBundle I M} (h₀ : γ t ∈ (extChartAt I w₀.proj).source) :
    eulerLagrangeCovector I L γ t = 0 ↔
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s ((extChartAt I.tangent w₀).symm
          (extChartAt I w₀.proj (γ s), u))) (deriv (extChartAt I w₀.proj ∘ γ) s))
        (fderiv ℝ (fun y ↦ L t ((extChartAt I.tangent w₀).symm
          (y, deriv (extChartAt I w₀.proj ∘ γ) t))) (extChartAt I w₀.proj (γ t))) t := by
  rw [eulerLagrangeCovector_eq_chartEulerLagrangeCovector]
  exact (chartEulerLagrangeCovector_eq_zero_iff hγ hL (w₀ := ⟨γ t, 0⟩)
    (mem_extChartAt_source (γ t)) h₀).trans
      (chartEulerLagrangeCovector_eq_zero_iff_hasDerivAt hγ hL h₀)

/-- **Hamilton's principle, one chart at each time.** For `2 ≤ n ≤ ∞`, let `γ` be `C^n` at every
point of `[a, b]` and let `L` be jointly `C²` at `(t, γ'(t))` for every `t ∈ [a, b]`. Choose, for
every time `t` strictly between `a` and `b`, a point `w t` of `TM` such that `γ t` lies in the
source of the extended chart at `(w t).proj`. Then `γ` is a stationary point of the action of `L`
among `C^n` variations with fixed endpoints between `a` and `b` exactly when, at every such `t`, it
solves the Euler–Lagrange equations in the chart at `w t`. -/
theorem isActionStationary_iff_eulerLagrange_extChartAt_of_forall_mem {n : WithTop ℕ∞}
    (hn : 2 ≤ n) (hn' : n ≤ ∞) {a b : ℝ}
    (hL : ∀ t ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L) (t, curveVelocityLift I γ t))
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) {w : ℝ → TangentBundle I M}
    (hw : ∀ t ∈ uIoo a b, γ t ∈ (extChartAt I (w t).proj).source) :
    IsActionStationary I n L γ a b ↔
      ∀ t ∈ uIoo a b,
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s ((extChartAt I.tangent (w t)).symm
            (extChartAt I (w t).proj (γ s), u))) (deriv (extChartAt I (w t).proj ∘ γ) s))
          (fderiv ℝ (fun y ↦ L t ((extChartAt I.tangent (w t)).symm
            (y, deriv (extChartAt I (w t).proj ∘ γ) t))) (extChartAt I (w t).proj (γ t))) t := by
  rw [isActionStationary_iff_eulerLagrangeCovector_eq_zero hn hn' hL hγ]
  refine forall₂_congr fun t ht ↦ ?_
  have ht' := uIoo_subset_uIcc_self ht
  exact eulerLagrangeCovector_eq_zero_iff_hasDerivAt ((hγ t ht').of_le hn) (hL t ht') (hw t ht)

end Boundaryless

end TauCeti.Manifold
