/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.VectorField
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.UniformTime
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Graph
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.ContinuousOn.NhdsWithin
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Horizontal lifts of paths along an Ehresmann connection

Let `D` be an Ehresmann connection on a map `f : P → B` (`TauCeti.IsEhresmannConnection`). A curve
`c : 𝕜 → P` is a **horizontal lift** of a path `γ : 𝕜 → B` on a set `s` of times
(`TauCeti.IsHorizontalLiftOn`) when at every time of `s` it is differentiable, lies over `γ` and
has horizontal velocity. At every time of which `s` is a neighbourhood, its velocity is then the
horizontal lift of the velocity of `γ` (`TauCeti.IsHorizontalLiftOn.curveVelocity_eq`), so on the
interior of `s` a horizontal lift solves the differential equation `c' t = h_(c t) (γ' t)`, where
`h` is the horizontal lift of tangent vectors.

For real times, this file proves local existence and uniqueness of horizontal lifts of `C¹`
paths, for a `C¹` connection on a map which is `C²` at the relevant interior points of a source
modelled on a complete space.

* **Existence** (`TauCeti.IsEhresmannConnection.exists_isHorizontalLiftOn`): through every
  interior point `x₀` over `γ t₀` there is a horizontal lift of `γ` on an open interval around
  `t₀`. The interval can be chosen uniformly for all initial points near `x₀` and all initial
  times near `t₀` (`TauCeti.IsEhresmannConnection.exists_forall_exists_isHorizontalLiftOn`),
  which is what lets lifts be continued through an endpoint near which they accumulate.
* **Local uniqueness** (`TauCeti.IsEhresmannConnection.eventuallyEq_of_isHorizontalLiftOn`): two
  horizontal lifts of `γ` on a neighbourhood of `t₀` with the same interior value at `t₀` agree
  near `t₀`.
* **Uniqueness** (`TauCeti.IsEhresmannConnection.eqOn_of_isHorizontalLiftOn`): on a preconnected
  open set of times, and for a Hausdorff source, two horizontal lifts of `γ` with the same value at
  one time agree everywhere, provided one of them stays among interior points.

**The lift equation in charts.** Read `P` in the extended chart `φ` at a point `x₀` and `B` in the
extended chart `ψ` at `f x₀`, and identify tangent vectors with their coordinates through the
tangent coordinate changes. This defines, for every `p : E`, a continuous linear map
`G p : F →L[ℝ] E` (`TauCeti.IsEhresmannConnection.chartLift`). For `p` in the chart target with
`f (φ⁻¹ p)` in the chart at `f x₀`, it is the horizontal lift at `φ⁻¹ p` written in these
coordinates; at other `p` the coordinate changes, and hence `G p`, carry no geometric meaning.
For a connection of any regularity on `C¹` manifolds, at every time `t` of which `s` is a
neighbourhood, and at which `c t` lies in the chart at `x₀` and `γ t` in the chart at `f x₀`, the
reading `z = φ ∘ c` of a horizontal lift `c` of `γ` on `s` satisfies
(`TauCeti.IsHorizontalLiftOn.hasDerivAt_extChartAt_comp`)

`z' t = G (z t) ((ψ ∘ γ)' t)`.

When the connection is `C¹`, `f` is `C²` at `x₀` and `x₀` is an interior point, the horizontal
lifts of the coordinate vector fields of `ψ` are `C¹` at `x₀`
(`TauCeti.IsEhresmannConnection.contMDiffAt_horizontalLiftField`), so `G` is `C¹` at `φ x₀`, and
Lipschitz with a single constant on a neighbourhood of `φ x₀`
(`TauCeti.IsEhresmannConnection.exists_isOpen_lipschitzOnWith_chartLift`). The equation above is
the horizontal-lift equation `TauCeti.graphLiftField` of the graph connection of `(u, p) ↦ G p` on
`F × E` along `ψ ∘ γ`: the Picard theorem on a common time interval of
`TauCeti.Analysis.ODE.UniformTime` gives local solutions through all initial points near `x₀` at
all initial times near `t₀`, and uniqueness of its solutions
(`TauCeti.ODE_solution_unique_of_eventually_nhdsWithin`) gives local uniqueness of lifts.

Conversely (`TauCeti.IsEhresmannConnection.isHorizontalLiftOn_extChartAt_symm_comp`), let `z`
solve the equation on a preconnected open set of times containing `t₀`, with
`f (φ⁻¹ (z t₀)) = γ t₀`, taking values in a part of the chart target that `f ∘ φ⁻¹` maps into the
chart at `f x₀`, while `γ` stays in the chart at `f x₀`. Then the curve `φ⁻¹ ∘ z` has horizontal
velocity, and it lies over `γ` because `ψ ∘ f ∘ φ⁻¹ ∘ z` and `ψ ∘ γ` have the same derivative and
the same value at `t₀`.

Only continuity of the velocity of `γ` enters, never its differentiability. These local statements
are the ingredients from which maximal horizontal lifts are glued.

## Main definitions

* `TauCeti.IsHorizontalLiftOn`: horizontal lifts of a path on a set of times.
* `TauCeti.IsEhresmannConnection.chartLift`: the horizontal lift read in a pair of charts.

## Main results

* `TauCeti.IsHorizontalLiftOn.curveVelocity_eq`: at every interior time of its set of definition,
  the velocity of a horizontal lift is the horizontal lift of the velocity of the path.
* `TauCeti.IsEhresmannConnection.exists_isOpen_lipschitzOnWith_chartLift`: a uniform Lipschitz
  bound for the horizontal lift in charts near an interior point.
* `TauCeti.IsHorizontalLiftOn.hasDerivAt_extChartAt_comp` and
  `TauCeti.IsEhresmannConnection.isHorizontalLiftOn_extChartAt_symm_comp`: horizontal lifts are
  the solutions of the lift equation in charts.
* `TauCeti.IsHorizontalLiftOn.congr_of_eventuallyEq`, `TauCeti.IsHorizontalLiftOn.piecewise`,
  `TauCeti.IsHorizontalLiftOn.comp`, `TauCeti.IsHorizontalLiftOn.comp_neg` and
  `TauCeti.IsHorizontalLiftOn.comp_neg_Ioo`: being a horizontal lift is a local property,
  horizontal lifts agreeing on an overlap of open sets of times glue, and a differentiable
  reparametrization of time, in particular time reversal, takes horizontal lifts of a path to
  horizontal lifts of the reparametrized path.
* `TauCeti.IsEhresmannConnection.exists_forall_exists_isHorizontalLiftOn`: uniform local existence
  of horizontal lifts, through all points near a given one, on one common interval of times.
* `TauCeti.IsEhresmannConnection.exists_isHorizontalLiftOn`: local existence of horizontal lifts.
* `TauCeti.IsEhresmannConnection.eventuallyEq_of_isHorizontalLiftOn`: local uniqueness of
  horizontal lifts.
* `TauCeti.IsEhresmannConnection.eqOn_of_isHorizontalLiftOn`: uniqueness of horizontal lifts on
  a preconnected open set of times.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §9.3 (the local form `dy = A (x, y) dx` of a connection) and Theorem 9.8 (horizontal
  lifts of curves).
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society (2012), §2.2 (local existence and uniqueness for
  equations continuous in time and Lipschitz in the state).
-/

public section

open Set Filter Function Bundle
open scoped Manifold Topology ContDiff NNReal Pointwise

namespace TauCeti

section Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] {B : Type*}
  {f : P → B} {D : Π x : P, Submodule 𝕜 (TangentSpace I x)} {γ : 𝕜 → B} {c : 𝕜 → P}
  {s : Set 𝕜} {t : 𝕜}

/-- A curve `c : 𝕜 → P` is a **horizontal lift** of a path `γ : 𝕜 → B` on a set `s` of times, for a
distribution `D` on the source of `f : P → B`, when at every time `t ∈ s` the curve `c` is
differentiable, lies over `γ t`, and has velocity in the horizontal space `D (c t)`. -/
@[mk_iff]
structure IsHorizontalLiftOn (f : P → B) (D : Π x : P, Submodule 𝕜 (TangentSpace I x))
    (γ : 𝕜 → B) (c : 𝕜 → P) (s : Set 𝕜) : Prop where
  /-- A horizontal lift is differentiable at every time of `s`. -/
  mdifferentiableAt ⦃t : 𝕜⦄ : t ∈ s → MDifferentiableAt 𝓘(𝕜, 𝕜) I c t
  /-- A horizontal lift lies over the path. -/
  apply_eq ⦃t : 𝕜⦄ : t ∈ s → f (c t) = γ t
  /-- The velocity of a horizontal lift is horizontal. -/
  curveVelocity_mem ⦃t : 𝕜⦄ : t ∈ s → Manifold.curveVelocity I c t ∈ D (c t)

namespace IsHorizontalLiftOn

/-- A horizontal lift on `s` is a horizontal lift on every subset of `s`. -/
theorem mono (h : IsHorizontalLiftOn f D γ c s) {s' : Set 𝕜} (hs : s' ⊆ s) :
    IsHorizontalLiftOn f D γ c s' :=
  ⟨fun _ ht ↦ h.mdifferentiableAt (hs ht), fun _ ht ↦ h.apply_eq (hs ht),
    fun _ ht ↦ h.curveVelocity_mem (hs ht)⟩

/-- A horizontal lift is continuous at every time of its set of definition. -/
theorem continuousAt (h : IsHorizontalLiftOn f D γ c s) (ht : t ∈ s) : ContinuousAt c t :=
  (h.mdifferentiableAt ht).continuousAt

/-- Being a horizontal lift on `s` is a condition at each time of `s` separately. -/
theorem _root_.TauCeti.isHorizontalLiftOn_iff_forall_singleton :
    IsHorizontalLiftOn f D γ c s ↔ ∀ t ∈ s, IsHorizontalLiftOn f D γ c {t} :=
  ⟨fun h _ ht ↦ h.mono (singleton_subset_iff.2 ht), fun h ↦
    ⟨fun t ht ↦ (h t ht).mdifferentiableAt rfl, fun t ht ↦ (h t ht).apply_eq rfl,
      fun t ht ↦ (h t ht).curveVelocity_mem rfl⟩⟩

/-- **Being a horizontal lift is a local property.** A curve which agrees near every time of `s`
with a horizontal lift of `γ` on `s` is a horizontal lift of `γ` on `s`. -/
theorem congr_of_eventuallyEq {c' : 𝕜 → P} (h : IsHorizontalLiftOn f D γ c s)
    (hc : ∀ t ∈ s, c' =ᶠ[𝓝 t] c) : IsHorizontalLiftOn f D γ c' s := by
  refine ⟨fun t ht ↦ (h.mdifferentiableAt ht).congr_of_eventuallyEq (hc t ht), fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · rw [(hc t ht).eq_of_nhds, h.apply_eq ht]
  · rw [(hc t ht).curveVelocity_eq, (hc t ht).eq_of_nhds]
    exact h.curveVelocity_mem ht

/-- **Gluing horizontal lifts.** Two horizontal lifts of `γ` on open sets `s₁` and `s₂` of times
which agree on `s₁ ∩ s₂` glue to a horizontal lift of `γ` on `s₁ ∪ s₂`. -/
theorem piecewise {c₁ c₂ : 𝕜 → P} {s₁ s₂ : Set 𝕜} [∀ t, Decidable (t ∈ s₁)]
    (h₁ : IsHorizontalLiftOn f D γ c₁ s₁) (h₂ : IsHorizontalLiftOn f D γ c₂ s₂) (hs₁ : IsOpen s₁)
    (hs₂ : IsOpen s₂) (heq : EqOn c₁ c₂ (s₁ ∩ s₂)) :
    IsHorizontalLiftOn f D γ (s₁.piecewise c₁ c₂) (s₁ ∪ s₂) := by
  rw [isHorizontalLiftOn_iff_forall_singleton]
  rintro t (ht | ht)
  · refine (h₁.mono (singleton_subset_iff.2 ht)).congr_of_eventuallyEq fun _ hu ↦ ?_
    rw [mem_singleton_iff.1 hu]
    exact eventually_of_mem (hs₁.mem_nhds ht) fun r hr ↦ piecewise_eq_of_mem _ _ _ hr
  · -- On `s₂`, the glued curve is `c₂`, since `c₁` and `c₂` agree on `s₁ ∩ s₂`.
    refine (h₂.mono (singleton_subset_iff.2 ht)).congr_of_eventuallyEq fun _ hu ↦ ?_
    rw [mem_singleton_iff.1 hu]
    refine eventually_of_mem (hs₂.mem_nhds ht) fun r hr ↦ ?_
    by_cases hr₁ : r ∈ s₁
    · rw [piecewise_eq_of_mem _ _ _ hr₁, heq ⟨hr₁, hr⟩]
    · exact piecewise_eq_of_notMem _ _ _ hr₁

/-- **Reparametrizing a horizontal lift.** If `c` is a horizontal lift of `γ` on `s`, and `φ` maps
`s'` into `s` and is differentiable at every time of `s'`, then `c ∘ φ` is a horizontal lift of
`γ ∘ φ` on `s'`. -/
theorem comp (h : IsHorizontalLiftOn f D γ c s) {φ : 𝕜 → 𝕜} {s' : Set 𝕜}
    (hφ : ∀ t ∈ s', DifferentiableAt 𝕜 φ t) (hs : MapsTo φ s' s) :
    IsHorizontalLiftOn f D (γ ∘ φ) (c ∘ φ) s' := by
  refine ⟨fun t ht ↦ (h.mdifferentiableAt (hs ht)).comp t (hφ t ht).mdifferentiableAt,
    fun t ht ↦ h.apply_eq (hs ht), fun t ht ↦ ?_⟩
  rw [Manifold.curveVelocity_comp (hφ t ht).hasDerivAt (h.mdifferentiableAt (hs ht))]
  exact Submodule.smul_mem _ _ (h.curveVelocity_mem (hs ht))

/-- **Reversing a horizontal lift.** If `c` is a horizontal lift of `γ` on `s`, then
`t ↦ c (-t)` is a horizontal lift of `t ↦ γ (-t)` on `-s`. -/
theorem comp_neg (h : IsHorizontalLiftOn f D γ c s) :
    IsHorizontalLiftOn f D (fun t ↦ γ (-t)) (fun t ↦ c (-t)) (-s) :=
  h.comp (fun _ _ ↦ differentiableAt_id.neg) fun _ ht ↦ ht

end IsHorizontalLiftOn

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace B] [ChartedSpace G B]

/-- **The velocity of a horizontal lift.** At a time `t` of which `s` is a neighbourhood, the
velocity of a horizontal lift `c` of `γ` on `s` is the horizontal lift at `c t` of the velocity of
`γ` at `t`. -/
theorem IsHorizontalLiftOn.curveVelocity_eq [IsManifold I 1 P] {n : ℕ∞ω}
    (hD : IsEhresmannConnection I J n f D) (h : IsHorizontalLiftOn f D γ c s) (hs : s ∈ 𝓝 t) :
    Manifold.curveVelocity I c t = hD.horizontalLift (c t) (Manifold.curveVelocity J γ t) := by
  have ht := mem_of_mem_nhds hs
  have hfc : f ∘ c =ᶠ[𝓝 t] γ := eventually_of_mem hs fun _ hr ↦ h.apply_eq hr
  have hv := hD.horizontalLift_mfderiv (c t) ⟨_, h.curveVelocity_mem ht⟩
  rw [← Manifold.curveVelocity_map (hD.mdifferentiable (c t)) (h.mdifferentiableAt ht)] at hv
  rw [← hfc.curveVelocity_eq]
  exact (congrArg Subtype.val hv).symm

end Field

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B]
  {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)} {γ : ℝ → B} {c c₁ c₂ : ℝ → P}
  {s : Set ℝ} {t t₀ : ℝ}

omit [TopologicalSpace B] in
/-- **Reversing a horizontal lift on an open interval.** If `c` is a horizontal lift of `γ` on
`Ioo a b`, then `t ↦ c (-t)` is a horizontal lift of `t ↦ γ (-t)` on `Ioo (-b) (-a)`. -/
theorem IsHorizontalLiftOn.comp_neg_Ioo {a b : ℝ} (h : IsHorizontalLiftOn f D γ c (Ioo a b)) :
    IsHorizontalLiftOn f D (fun t ↦ γ (-t)) (fun t ↦ c (-t)) (Ioo (-b) (-a)) := by
  simpa only [neg_Ioo] using h.comp_neg

namespace IsEhresmannConnection

section Chart

/-! ### The lift equation in charts -/

variable [IsManifold I 1 P] [IsManifold J 1 B] {n : ℕ∞ω} (hD : IsEhresmannConnection I J n f D)

/-- **The horizontal lift in charts.** The horizontal lift at `(extChartAt I x₀).symm p`, read in
coordinates: tangent vectors of `B` are read in the chart at `f x₀` and tangent vectors of `P` in
the chart at `x₀`. For `p` in the chart target at `x₀` with `f ((extChartAt I x₀).symm p)` in the
chart at `f x₀`, these are the coordinates of the horizontal lift of tangent vectors; elsewhere the
coordinate changes, and hence this map, carry no geometric meaning. -/
noncomputable def chartLift (x₀ : P) (p : E) : F →L[ℝ] E :=
  haveI := hD.finiteDimensional_model x₀
  tangentCoordChange I ((extChartAt I x₀).symm p) x₀ ((extChartAt I x₀).symm p) ∘L
    LinearMap.toContinuousLinearMap
      ((D _).subtype ∘ₗ (hD.horizontalLift ((extChartAt I x₀).symm p)).toLinearMap :
        F →ₗ[ℝ] E) ∘L
    tangentCoordChange J (f x₀) (f ((extChartAt I x₀).symm p)) (f ((extChartAt I x₀).symm p))

/-- The horizontal lift in charts applied to a vector `w` of `F`. When `p` is in the chart target
at `x₀` and `f ((extChartAt I x₀).symm p)` in the chart at `f x₀`, `w` is the coordinate vector of
a tangent vector of `B` in the chart at `f x₀`. -/
theorem chartLift_apply (x₀ : P) (p : E) (w : F) :
    hD.chartLift x₀ p w =
      tangentCoordChange I ((extChartAt I x₀).symm p) x₀ ((extChartAt I x₀).symm p)
        (hD.horizontalLift ((extChartAt I x₀).symm p)
          (tangentCoordChange J (f x₀) (f ((extChartAt I x₀).symm p))
            (f ((extChartAt I x₀).symm p)) w) : TangentSpace I ((extChartAt I x₀).symm p)) :=
  (rfl)

variable {x₀ : P}

/-- **A horizontal lift solves the lift equation in charts.** At a time `t` of which `s` is a
neighbourhood, if `c t` lies in the chart at `x₀` and `γ t` in the chart at `f x₀`, the reading of
a horizontal lift `c` of `γ` in the chart at `x₀` has derivative `G (φ (c t)) ((ψ ∘ γ)' t)`. -/
theorem _root_.TauCeti.IsHorizontalLiftOn.hasDerivAt_extChartAt_comp
    (h : IsHorizontalLiftOn f D γ c s) (hs : s ∈ 𝓝 t)
    (hsrc : c t ∈ (extChartAt I x₀).source) (hb : γ t ∈ (extChartAt J (f x₀)).source) :
    HasDerivAt (fun r ↦ extChartAt I x₀ (c r))
      (hD.chartLift x₀ (extChartAt I x₀ (c t))
        (deriv (fun r ↦ extChartAt J (f x₀) (γ r)) t)) t := by
  have ht := mem_of_mem_nhds hs
  -- `γ` is differentiable at `t`, as it agrees near `t` with `f ∘ c`.
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) J γ t :=
    ((hD.mdifferentiable (c t)).comp t (h.mdifferentiableAt ht)).congr_of_eventuallyEq
      (eventually_of_mem hs fun _ hr ↦ (h.apply_eq hr).symm)
  have hγd : HasDerivAt (fun r ↦ extChartAt J (f x₀) (γ r)) _ t :=
    (Manifold.hasMFDerivAt_curveVelocity hγ).hasDerivAt_extChartAt_comp hb
  -- Reading the velocity of `γ` in the chart at `f x₀` and back recovers it.
  have hw : tangentCoordChange J (f x₀) (f (c t)) (f (c t))
      (deriv (fun r ↦ extChartAt J (f x₀) (γ r)) t) = Manifold.curveVelocity J γ t := by
    rw [hγd.deriv, h.apply_eq ht]
    exact tangentCoordChange_tangentCoordChange (mem_extChartAt_source _) hb _
  rw [chartLift_apply, (extChartAt I x₀).left_inv hsrc, hw, ← h.curveVelocity_eq hD hs]
  exact (Manifold.hasMFDerivAt_curveVelocity (h.mdifferentiableAt ht)).hasDerivAt_extChartAt_comp
    hsrc

/-- **The velocity of a solution of the lift equation in charts.** If `z` has derivative
`G (z t) w` at `t`, where `z t` is in the chart target at `x₀` and `z` stays in the range of the
model near `t`, then the curve `r ↦ (extChartAt I x₀).symm (z r)` is differentiable at `t`, with
velocity the horizontal lift of the tangent vector `tangentCoordChange J (f x₀) b b w` at
`b = f ((extChartAt I x₀).symm (z t))`; when `b` lies in the chart at `f x₀`, this is the tangent
vector of `B` with coordinates `w` in that chart. -/
private theorem curveVelocity_extChartAt_symm_comp {z : ℝ → E} {w : F}
    (hzd : HasDerivAt z (hD.chartLift x₀ (z t) w) t) (hzt : z t ∈ (extChartAt I x₀).target)
    (hrange : ∀ᶠ r in 𝓝 t, z r ∈ range I) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I (fun r ↦ (extChartAt I x₀).symm (z r)) t ∧
      Manifold.curveVelocity I (fun r ↦ (extChartAt I x₀).symm (z r)) t =
        hD.horizontalLift ((extChartAt I x₀).symm (z t))
          (tangentCoordChange J (f x₀) (f ((extChartAt I x₀).symm (z t)))
            (f ((extChartAt I x₀).symm (z t))) w) := by
  refine ⟨(hasMFDerivWithinAt_univ.1 (Manifold.hasMFDerivWithinAt_extChartAt_symm_comp hzt
    (by simpa only [nhdsWithin_univ] using hrange) hzd.hasDerivWithinAt)).mdifferentiableAt,
    (hzd.curveVelocity_extChartAt_symm_comp hzt hrange).trans ?_⟩
  -- The trivialization at `x₀` undoes the coordinate change into the chart at `x₀`.
  rw [chartLift_apply, ← TangentBundle.trivializationAt_snd_eq_tangentCoordChange (x := x₀)]
  exact Trivialization.symm_apply_apply_mk _
    (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hzt) _

/-- **A solution of the lift equation in charts is a horizontal lift.** Let `z` solve
`z' t = G (z t) ((ψ ∘ γ)' t)` on a preconnected open set `T` of times containing `t₀`, with values
in a subset `U` of the chart target at `x₀` which `f ∘ (extChartAt I x₀).symm` maps into the
chart at `f x₀`, and let `(extChartAt I x₀).symm (z t₀)` lie over `γ t₀`. If `γ` stays in the
chart at `f x₀` on `T`, where its reading is differentiable, then `t ↦ (extChartAt I x₀).symm (z t)`
is a horizontal lift of `γ` on `T`. -/
theorem isHorizontalLiftOn_extChartAt_symm_comp {U : Set E}
    (hUt : U ⊆ (extChartAt I x₀).target)
    (hUf : ∀ p ∈ U, f ((extChartAt I x₀).symm p) ∈ (extChartAt J (f x₀)).source)
    {T : Set ℝ} (hT : IsOpen T) (hT' : IsPreconnected T) (ht₀ : t₀ ∈ T)
    (hγT : ∀ t ∈ T, γ t ∈ (extChartAt J (f x₀)).source)
    (hγd : ∀ t ∈ T, DifferentiableAt ℝ (fun r ↦ extChartAt J (f x₀) (γ r)) t) {z : ℝ → E}
    (hz : ∀ t ∈ T, HasDerivAt z
      (hD.chartLift x₀ (z t) (deriv (fun r ↦ extChartAt J (f x₀) (γ r)) t)) t ∧ z t ∈ U)
    (h₀ : f ((extChartAt I x₀).symm (z t₀)) = γ t₀) :
    IsHorizontalLiftOn f D γ (fun t ↦ (extChartAt I x₀).symm (z t)) T := by
  set ψ := extChartAt J (f x₀)
  set w : ℝ → F := deriv (fun r ↦ ψ (γ r))
  -- At each time of `T`, the curve is differentiable and its velocity is the horizontal lift of
  -- the coordinate vector `w t` of the chart at `f x₀`.
  have key := fun t (ht : t ∈ T) ↦ curveVelocity_extChartAt_symm_comp hD (hz t ht).1
    (hUt (hz t ht).2) (eventually_of_mem (hT.mem_nhds ht) fun r hr ↦
      extChartAt_target_subset_range x₀ (hUt (hz r hr).2))
  refine ⟨fun t ht ↦ (key t ht).1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · -- `ψ ∘ f ∘ c` and `ψ ∘ γ` have the same derivative `w` on `T` and agree at `t₀`.
    have hderiv : ∀ r ∈ T,
        HasDerivAt (fun r ↦ ψ (f ((extChartAt I x₀).symm (z r)))) (w r) r := by
      intro r hr
      obtain ⟨hmd, hvel⟩ := key r hr
      have hb := hUf _ (hz r hr).2
      have h₁ := (Manifold.hasMFDerivAt_curveVelocity
        ((hD.mdifferentiable _).comp r hmd)).hasDerivAt_extChartAt_comp hb
      -- The velocity of `f ∘ c` is the coordinate vector `w r` of the chart at `f x₀`.
      have hvf : Manifold.curveVelocity J (f ∘ fun r ↦ (extChartAt I x₀).symm (z r)) r =
          tangentCoordChange J (f x₀) (f ((extChartAt I x₀).symm (z r)))
            (f ((extChartAt I x₀).symm (z r))) (w r) := by
        rw [Manifold.curveVelocity_map (hD.mdifferentiable _) hmd, hvel]
        exact hD.mfderiv_horizontalLift _ _
      rw [hvf] at h₁
      exact h₁.congr_deriv (tangentCoordChange_tangentCoordChange hb (mem_extChartAt_source _) _)
    have heq := hT.eqOn_of_deriv_eq hT'
      (fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hγd r hr).differentiableWithinAt) (fun r hr ↦ (hderiv r hr).deriv) ht₀
      (congrArg (extChartAt J (f x₀)) h₀) ht
    exact (extChartAt J (f x₀)).injOn (hUf _ (hz t ht).2) (hγT t ht) heq
  · rw [(key t ht).2]
    exact Submodule.coe_mem _

end Chart

variable [IsManifold I 2 P] [IsManifold J 2 B]

section Regularity

/-! ### Regularity of the lift equation in charts -/

variable (hD : IsEhresmannConnection I J 1 f D)

/-- The horizontal lift in charts is `C¹` at the centre of the chart at an interior point `x₀` at
which `f` is `C²`. -/
theorem contDiffAt_chartLift {x₀ : P} (hf : ContMDiffAt I J 2 f x₀)
    (hx₀ : I.IsInteriorPoint x₀) :
    ContDiffAt ℝ 1 (hD.chartLift x₀) (extChartAt I x₀ x₀) := by
  have := hD.finiteDimensional_model x₀
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro w
  rw [contDiffWithinAt_univ]
  -- The coordinate vector field `w` of the chart at `f x₀` is `C¹` at `f x₀`.
  obtain ⟨X, hXw⟩ : ∃ X : Π b : B, TangentSpace J b,
      ∀ b, X b = tangentCoordChange J (f x₀) b b w := ⟨_, fun _ ↦ rfl⟩
  have hX : CMDiffAt 1 (T% X) (f x₀) := by
    rw [contMDiffAt_section_iff]
    refine contMDiffAt_const (c := w).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := J) (f x₀)] with b hb
    rw [TangentBundle.trivializationAt_snd_eq_tangentCoordChange, hXw]
    exact tangentCoordChange_tangentCoordChange hb (mem_extChartAt_source b) w
  -- Its horizontal lift is `C¹` at `x₀`, and so is its reading in the chart at `x₀`.
  have hY := (contMDiffAt_section_iff x₀).1
    (hD.contMDiffAt_horizontalLiftField hf (by norm_num) hX)
  refine (hY.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx₀).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ ?_)
  simp only [comp_apply, TangentBundle.trivializationAt_snd_eq_tangentCoordChange,
    horizontalLiftField_apply, chartLift_apply, hXw]

/-- **A uniform Lipschitz bound for the horizontal lift in charts.** At an interior point `x₀` at
which `f` is `C²`, there is an open neighbourhood `U` of the centre of the chart at `x₀`, contained
in the chart target and mapped by `f ∘ (extChartAt I x₀).symm` into the chart at `f x₀`, on which
the horizontal lift in charts is Lipschitz with a single constant `K`. -/
theorem exists_isOpen_lipschitzOnWith_chartLift {x₀ : P} (hf : ContMDiffAt I J 2 f x₀)
    (hx₀ : I.IsInteriorPoint x₀) :
    ∃ U : Set E, IsOpen U ∧ extChartAt I x₀ x₀ ∈ U ∧ U ⊆ (extChartAt I x₀).target ∧
      (∀ p ∈ U, f ((extChartAt I x₀).symm p) ∈ (extChartAt J (f x₀)).source) ∧
      ∃ K, LipschitzOnWith K (hD.chartLift x₀) U := by
  obtain ⟨K, N, hN, hK⟩ := (hD.contDiffAt_chartLift hf hx₀).exists_lipschitzOnWith
  have htarget : (extChartAt I x₀).target ∈ 𝓝 (extChartAt I x₀ x₀) :=
    mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hx₀)
  have hcont : ContinuousAt (fun p ↦ f ((extChartAt I x₀).symm p)) (extChartAt I x₀ x₀) :=
    (hD.mdifferentiable x₀).continuousAt.comp_of_eq (continuousAt_extChartAt_symm x₀)
      (extChartAt_to_inv x₀)
  have hpre : {p | f ((extChartAt I x₀).symm p) ∈ (extChartAt J (f x₀)).source} ∈
      𝓝 (extChartAt I x₀ x₀) :=
    hcont.preimage_mem_nhds (by
      rw [extChartAt_to_inv]
      exact extChartAt_source_mem_nhds (f x₀))
  set U := interior (N ∩ (extChartAt I x₀).target ∩
    {p | f ((extChartAt I x₀).symm p) ∈ (extChartAt J (f x₀)).source})
  have hUN : U ⊆ N := interior_subset.trans (inter_subset_left.trans inter_subset_left)
  exact ⟨U, isOpen_interior, mem_interior_iff_mem_nhds.2 (inter_mem (inter_mem hN htarget) hpre),
    interior_subset.trans (inter_subset_left.trans inter_subset_right),
    fun p hp ↦ (interior_subset hp).2, K, hK.mono hUN⟩

end Regularity

/-- **Uniform local existence of horizontal lifts.** Let `D` be a `C¹` Ehresmann connection on a
map `f` which is `C²` at an interior point `x₀` of a source manifold modelled on a complete space.
Let `γ` be a `C¹` path on an open set `T` of times, and let `x₀` lie over `γ t₀` for some
`t₀ ∈ T`. Then there are an open interval `(t₀ - τ, t₀ + τ)` contained in `T` and a neighbourhood
`N` of `x₀` such that every point `y ∈ N` lying over `γ t₁`, for a time `t₁` of that interval, is
the value at `t₁` of a horizontal lift of `γ` on the whole interval. -/
theorem exists_forall_exists_isHorizontalLiftOn [CompleteSpace E]
    (hD : IsEhresmannConnection I J 1 f D) {x₀ : P} (hf : ContMDiffAt I J 2 f x₀)
    (hx₀I : I.IsInteriorPoint x₀) {T : Set ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) J 1 γ T) (hT : IsOpen T)
    (ht₀ : t₀ ∈ T) (hx₀ : f x₀ = γ t₀) :
    ∃ τ > 0, Ioo (t₀ - τ) (t₀ + τ) ⊆ T ∧ ∃ N ∈ 𝓝 x₀, ∀ t₁ ∈ Ioo (t₀ - τ) (t₀ + τ), ∀ y ∈ N,
      f y = γ t₁ → ∃ c : ℝ → P, c t₁ = y ∧ IsHorizontalLiftOn f D γ c (Ioo (t₀ - τ) (t₀ + τ)) := by
  obtain ⟨U, hU, hx₀U, hUt, hUf, K, hK⟩ := hD.exists_isOpen_lipschitzOnWith_chartLift hf hx₀I
  have hA : LocallyLipschitzOn (univ ×ˢ U) fun q : F × E ↦ hD.chartLift x₀ q.2 :=
    (hK.comp LipschitzWith.prod_snd.lipschitzOnWith mapsTo_snd_prod).locallyLipschitzOn
  -- The times of `T` at which `γ` lies in the chart at `f x₀`, where `ψ ∘ γ` is `C¹`.
  set φ := extChartAt I x₀
  set ψ := extChartAt J (f x₀)
  set T₀ := T ∩ γ ⁻¹' ψ.source
  have hT₀ : IsOpen T₀ := hγ.continuousOn.isOpen_inter_preimage hT (isOpen_extChartAt_source _)
  have hγ₀ : ContDiffOn ℝ 1 (fun r ↦ ψ (γ r)) T₀ :=
    (hγ.mono inter_subset_left).contDiffOn_extChartAt_comp fun _ hy ↦ hy.2
  -- The lift equation in the charts at `x₀` and `f x₀`, on its open domain `S`.
  set S := graphLiftDomain (univ ×ˢ U) (fun r ↦ ψ (γ r)) T₀
  set V := graphLiftField (fun q : F × E ↦ hD.chartLift x₀ q.2) (fun r ↦ ψ (γ r))
  have hS : IsOpen S := isOpen_graphLiftDomain (isOpen_univ.prod hU) hγ₀.continuousOn hT₀
  have hmem : (t₀, φ x₀) ∈ S :=
    mem_graphLiftDomain.2 ⟨⟨ht₀, mem_preimage.mpr (hx₀ ▸ mem_extChartAt_source (f x₀))⟩,
      mem_univ _, hx₀U⟩
  -- Solutions through all initial states near `φ x₀` at all initial times near `t₀` exist on one
  -- common interval, with graphs in `S`.
  obtain ⟨r, hr, τ, hτ, hloc⟩ :=
    exists_forall_mem_Ioo_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem
      ((continuousOn_graphLiftField hA.continuousOn hγ₀ hT₀).eventually_continuousAt
        (hS.mem_nhds hmem))
      (exists_lipschitzOnWith_graphLiftField (isOpen_univ.prod hU) hA hγ₀ hT₀ hmem)
      (hS.mem_nhds hmem)
  have hT₀τ : ∀ t ∈ Ioo (t₀ - τ) (t₀ + τ), t ∈ T₀ := fun t ht ↦ by
    obtain ⟨z, -, hz⟩ := hloc t₀ ⟨by linarith, by linarith⟩ _ (Metric.mem_closedBall_self hr.le)
    exact (mem_graphLiftDomain.1 (hz t ht).2).1
  refine ⟨τ, hτ, fun t ht ↦ (hT₀τ t ht).1, φ.source ∩ φ ⁻¹' Metric.closedBall (φ x₀) r,
    inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr)),
    fun t₁ ht₁ y hy hyt₁ ↦ ?_⟩
  obtain ⟨z, hz₁, hz⟩ := hloc t₁ ht₁ _ hy.2
  have hzy : φ.symm (z t₁) = y := by rw [hz₁, φ.left_inv hy.1]
  refine ⟨fun t ↦ φ.symm (z t), hzy, ?_⟩
  refine isHorizontalLiftOn_extChartAt_symm_comp hD hUt hUf isOpen_Ioo isPreconnected_Ioo ht₁
    (fun t ht ↦ (hT₀τ t ht).2)
    (fun t ht ↦ (hγ₀.differentiableOn one_ne_zero).differentiableAt (hT₀.mem_nhds (hT₀τ t ht)))
    (fun t ht ↦ ⟨?_, (mem_graphLiftDomain.1 (hz t ht).2).2.2⟩) (by rw [hzy, hyt₁])
  simpa only [V, graphLiftField_apply] using (hz t ht).1

/-- **Local existence of horizontal lifts.** Let `D` be a `C¹` Ehresmann connection on a map `f`
which is `C²` at an interior point `x₀` of a source manifold modelled on a complete space. Let `γ`
be a `C¹` path on an open set `T` of times, and let `x₀` lie over `γ t₀` for some `t₀ ∈ T`. Then on
some open interval around `t₀` there is a horizontal lift of `γ` through `x₀` at time `t₀`. -/
theorem exists_isHorizontalLiftOn [CompleteSpace E] (hD : IsEhresmannConnection I J 1 f D)
    {x₀ : P} (hf : ContMDiffAt I J 2 f x₀) (hx₀I : I.IsInteriorPoint x₀) {T : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) J 1 γ T) (hT : IsOpen T) (ht₀ : t₀ ∈ T) (hx₀ : f x₀ = γ t₀) :
    ∃ ε > 0, ∃ c : ℝ → P, c t₀ = x₀ ∧ IsHorizontalLiftOn f D γ c (Ioo (t₀ - ε) (t₀ + ε)) := by
  obtain ⟨τ, hτ, -, N, hN, h⟩ := hD.exists_forall_exists_isHorizontalLiftOn hf hx₀I hγ hT ht₀ hx₀
  exact ⟨τ, hτ, h t₀ ⟨by linarith, by linarith⟩ x₀ (mem_of_mem_nhds hN) hx₀⟩

/-- **Local uniqueness of horizontal lifts.** Let `D` be a `C¹` Ehresmann connection on a map `f`.
Let `γ` be a `C¹` path on a neighbourhood `s` of `t₀`, and let `c₁` and `c₂` be horizontal lifts of
`γ` on `s` with `c₁ t₀ = c₂ t₀`, an interior point at which `f` is `C²`. Then `c₁` and `c₂` agree
near `t₀`. -/
theorem eventuallyEq_of_isHorizontalLiftOn (hD : IsEhresmannConnection I J 1 f D)
    (hf : ContMDiffAt I J 2 f (c₁ t₀)) (hI : I.IsInteriorPoint (c₁ t₀))
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) J 1 γ s) (hs : s ∈ 𝓝 t₀)
    (h₁ : IsHorizontalLiftOn f D γ c₁ s) (h₂ : IsHorizontalLiftOn f D γ c₂ s)
    (h : c₁ t₀ = c₂ t₀) : c₁ =ᶠ[𝓝 t₀] c₂ := by
  set x₀ := c₁ t₀
  obtain ⟨U, hU, hx₀U, -, -, K, hK⟩ := hD.exists_isOpen_lipschitzOnWith_chartLift hf hI
  have hA : LocallyLipschitzOn (univ ×ˢ U) fun q : F × E ↦ hD.chartLift x₀ q.2 :=
    (hK.comp LipschitzWith.prod_snd.lipschitzOnWith mapsTo_snd_prod).locallyLipschitzOn
  -- Work at the interior times of `s` at which `γ` lies in the chart at `f x₀`.
  set ψ := extChartAt J (f x₀)
  set T₀ := interior s ∩ γ ⁻¹' ψ.source
  have hT₀ : IsOpen T₀ := (hγ.mono interior_subset).continuousOn.isOpen_inter_preimage
    isOpen_interior (isOpen_extChartAt_source _)
  have hγ₀ : ContDiffOn ℝ 1 (fun r ↦ ψ (γ r)) T₀ :=
    (hγ.mono (inter_subset_left.trans interior_subset)).contDiffOn_extChartAt_comp
      fun _ hy ↦ hy.2
  have hγt₀ : γ t₀ ∈ ψ.source := by
    rw [← h₁.apply_eq (mem_of_mem_nhds hs)]
    exact mem_extChartAt_source (f x₀)
  have hT₀t₀ : T₀ ∈ 𝓝 t₀ := hT₀.mem_nhds ⟨mem_interior_iff_mem_nhds.2 hs, hγt₀⟩
  set V := graphLiftField (fun q : F × E ↦ hD.chartLift x₀ q.2) (fun r ↦ ψ (γ r))
  -- The lift equation is Lipschitz in the state near the common initial phase.
  obtain ⟨L, N, hN, hL⟩ := exists_lipschitzOnWith_graphLiftField (isOpen_univ.prod hU) hA hγ₀
    hT₀ (p := (t₀, extChartAt I x₀ x₀)) (mem_graphLiftDomain.2 ⟨mem_of_mem_nhds hT₀t₀, mem_univ _,
      hx₀U⟩)
  -- Near `t₀`, each lift lies in the chart at `x₀`, and its reading there solves the lift equation.
  have hsol : ∀ {c : ℝ → P}, IsHorizontalLiftOn f D γ c s → c t₀ = x₀ → ∀ᶠ t in 𝓝 t₀,
      c t ∈ (extChartAt I x₀).source ∧
        HasDerivAt (fun r ↦ extChartAt I x₀ (c r)) (V (t, extChartAt I x₀ (c t))) t := by
    intro c hc hc₀
    have hsrc : ∀ᶠ t in 𝓝 t₀, c t ∈ (extChartAt I x₀).source :=
      (hc.continuousAt (mem_of_mem_nhds hs)).preimage_mem_nhds
        (hc₀ ▸ extChartAt_source_mem_nhds _)
    filter_upwards [hsrc, hT₀t₀] with t hts htT
    refine ⟨hts, ?_⟩
    simpa only [V, graphLiftField_apply] using hc.hasDerivAt_extChartAt_comp hD
      (mem_interior_iff_mem_nhds.1 htT.1) hts htT.2
  have hderiv : ∀ {c : ℝ → P}, IsHorizontalLiftOn f D γ c s → c t₀ = x₀ → ∀ᶠ t in 𝓝[univ] t₀,
      HasDerivWithinAt (fun r ↦ extChartAt I x₀ (c r)) (V (t, extChartAt I x₀ (c t))) univ t :=
    fun hc hc₀ ↦ by
      simpa only [nhdsWithin_univ, hasDerivWithinAt_univ] using (hsol hc hc₀).mono fun _ ht ↦ ht.2
  -- The two chart readings solve the same equation and agree at `t₀`.
  have heq := ODE_solution_unique_of_eventually_nhdsWithin hN hL ordConnected_univ (mem_univ t₀)
    (congrArg (extChartAt I x₀) h) (hderiv h₁ rfl) (hderiv h₂ h.symm)
  rw [nhdsWithin_univ] at heq
  filter_upwards [heq, hsol h₁ rfl, hsol h₂ h.symm] with t ht ht₁ ht₂
  exact (extChartAt I x₀).injOn ht₁.1 ht₂.1 ht

/-- **Uniqueness of horizontal lifts.** Let `D` be a `C¹` Ehresmann connection on a map `f`, on a
Hausdorff source manifold. Let `γ` be a `C¹` path on a preconnected open set `s` of times, and let
`c₁` and `c₂` be horizontal lifts of `γ` on `s`, with `c₁` passing only through interior points at
which `f` is `C²`. If `c₁ t₀ = c₂ t₀` for some `t₀ ∈ s`, then `c₁` and `c₂` agree on `s`. -/
theorem eqOn_of_isHorizontalLiftOn [T2Space P] (hD : IsEhresmannConnection I J 1 f D)
    (hf : ∀ t ∈ s, ContMDiffAt I J 2 f (c₁ t)) (hI : ∀ t ∈ s, I.IsInteriorPoint (c₁ t))
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) J 1 γ s) (hs : IsOpen s) (hs' : IsPreconnected s)
    (h₁ : IsHorizontalLiftOn f D γ c₁ s) (h₂ : IsHorizontalLiftOn f D γ c₂ s) (ht₀ : t₀ ∈ s)
    (h : c₁ t₀ = c₂ t₀) : EqOn c₁ c₂ s := by
  -- The lifts agree near every time of `s` at which they agree, and the diagonal is closed.
  have hloc : ∀ t ∈ s, c₁ t = c₂ t → c₁ =ᶠ[𝓝 t] c₂ := fun t hts hct ↦
    hD.eventuallyEq_of_isHorizontalLiftOn (hf t hts) (hI t hts) hγ (hs.mem_nhds hts) h₁ h₂ hct
  exact hs'.mapsTo_of_eventually_mem (f := fun t ↦ (c₁ t, c₂ t)) isClosed_diagonal
    (fun t ht ↦ (h₁.continuousAt ht).prodMk (h₂.continuousAt ht))
    (fun t ht hct ↦ Or.inl (hloc t ht hct)) ht₀ (hloc t₀ ht₀ h)

end IsEhresmannConnection

end Real

end TauCeti
