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
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Graph

/-!
# Horizontal lifts of paths along an Ehresmann connection

Let `D` be an Ehresmann connection on a map `f : P → B` (`TauCeti.IsEhresmannConnection`). A curve
`c : ℝ → P` is a **horizontal lift** of a path `γ : ℝ → B` on a set `s` of times
(`TauCeti.IsHorizontalLiftOn`) when at every time of `s` it is differentiable, lies over `γ` and
has horizontal velocity. Its velocity is then the horizontal lift of the velocity of `γ`
(`TauCeti.IsHorizontalLiftOn.curveVelocity_eq`), so a horizontal lift solves the differential
equation `c' t = h_(c t) (γ' t)`, where `h` is the horizontal lift of tangent vectors.

This file proves local existence and uniqueness of horizontal lifts of `C¹` paths, for a `C¹`
connection on a map which is `C²` at the relevant point, on a source manifold without boundary
modelled on a complete space, over a base modelled on a finite-dimensional space.

* **Existence** (`TauCeti.IsEhresmannConnection.exists_isHorizontalLiftOn`): through every point
  `x₀` over `γ t₀` there is a horizontal lift of `γ` on an open interval around `t₀`.
* **Local uniqueness** (`TauCeti.IsEhresmannConnection.eventuallyEq_of_isHorizontalLiftOn`): two
  horizontal lifts of `γ` with the same value at `t₀` agree near `t₀`.
* **Uniqueness** (`TauCeti.IsEhresmannConnection.eqOn_of_isHorizontalLiftOn`): on a preconnected
  open set of times, and for a Hausdorff source, two horizontal lifts of `γ` with the same value at
  one time agree everywhere.

**The lift equation in charts.** Read `P` in the extended chart `φ` at a point `x₀` and `B` in the
extended chart `ψ` at `f x₀`, and identify tangent vectors with their coordinates through the
tangent coordinate changes. For `p` in the chart target, the horizontal lift at `φ⁻¹ p` then
becomes a continuous linear map `G p : F →L[ℝ] E`, and a horizontal lift `c` of `γ` reads as a
solution `z = φ ∘ c` of the time-dependent equation

`z' t = G (z t) ((ψ ∘ γ)' t)`.

When the connection is `C¹` and `f` is `C²` at `x₀`, the horizontal lifts of the coordinate vector
fields of `ψ` are `C¹` at `x₀` (`TauCeti.IsEhresmannConnection.contMDiffAt_horizontalLiftField`),
so `G` is `C¹`, hence Lipschitz, near `φ x₀`. The equation above is the horizontal-lift equation
`TauCeti.graphLiftField` of the graph connection of `(u, p) ↦ G p` on `F × E` along `ψ ∘ γ`: the
maximal solutions of `TauCeti.Analysis.ODE.Maximal` give local solutions, and their uniqueness
gives local uniqueness of lifts. Conversely, a solution `z` with values in the chart target gives
the curve `φ⁻¹ ∘ z`, whose velocity is horizontal. It lies over `γ` because `ψ ∘ f ∘ φ⁻¹ ∘ z` and
`ψ ∘ γ` have the same derivative and the same value at the initial time.

Only continuity of the velocity of `γ` enters, never its differentiability. These local statements
are the ingredients from which maximal horizontal lifts are glued.

## Main definitions

* `TauCeti.IsHorizontalLiftOn`: horizontal lifts of a path on a set of times.

## Main results

* `TauCeti.IsHorizontalLiftOn.curveVelocity_eq`: the velocity of a horizontal lift is the
  horizontal lift of the velocity of the path.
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
open scoped Manifold Topology ContDiff NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] {B : Type*}
  {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)} {γ : ℝ → B} {c c₁ c₂ : ℝ → P}
  {s : Set ℝ} {t t₀ : ℝ}

/-- A curve `c : ℝ → P` is a **horizontal lift** of a path `γ : ℝ → B` on a set `s` of times, for a
distribution `D` on the source of `f : P → B`, when at every time `t ∈ s` the curve `c` is
differentiable, lies over `γ t`, and has velocity in the horizontal space `D (c t)`. -/
structure IsHorizontalLiftOn (f : P → B) (D : Π x : P, Submodule ℝ (TangentSpace I x))
    (γ : ℝ → B) (c : ℝ → P) (s : Set ℝ) : Prop where
  /-- A horizontal lift is differentiable at every time of `s`. -/
  mdifferentiableAt ⦃t : ℝ⦄ : t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I c t
  /-- A horizontal lift lies over the path. -/
  apply_eq ⦃t : ℝ⦄ : t ∈ s → f (c t) = γ t
  /-- The velocity of a horizontal lift is horizontal. -/
  curveVelocity_mem ⦃t : ℝ⦄ : t ∈ s → Manifold.curveVelocity I c t ∈ D (c t)

namespace IsHorizontalLiftOn

/-- A horizontal lift on `s` is a horizontal lift on every subset of `s`. -/
theorem mono (h : IsHorizontalLiftOn f D γ c s) {s' : Set ℝ} (hs : s' ⊆ s) :
    IsHorizontalLiftOn f D γ c s' :=
  ⟨fun _ ht ↦ h.mdifferentiableAt (hs ht), fun _ ht ↦ h.apply_eq (hs ht),
    fun _ ht ↦ h.curveVelocity_mem (hs ht)⟩

/-- A horizontal lift is continuous at every time of its set of definition. -/
theorem continuousAt (h : IsHorizontalLiftOn f D γ c s) (ht : t ∈ s) : ContinuousAt c t :=
  (h.mdifferentiableAt ht).continuousAt

end IsHorizontalLiftOn

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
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

namespace IsEhresmannConnection

variable [IsManifold I 2 P] [IsManifold J 2 B] [FiniteDimensional ℝ F]

section Chart

/-! ### The lift equation in charts -/

variable (hD : IsEhresmannConnection I J 1 f D)

/-- The horizontal lift at `(extChartAt I x₀).symm p`, read in coordinates: tangent vectors of `B`
are read in the chart at `f x₀` and tangent vectors of `P` in the chart at `x₀`. -/
private noncomputable def chartLift (x₀ : P) (p : E) : F →L[ℝ] E :=
  tangentCoordChange I ((extChartAt I x₀).symm p) x₀ ((extChartAt I x₀).symm p) ∘L
    LinearMap.toContinuousLinearMap
      ((D _).subtype ∘ₗ (hD.horizontalLift ((extChartAt I x₀).symm p)).toLinearMap :
        F →ₗ[ℝ] E) ∘L
    tangentCoordChange J (f x₀) (f ((extChartAt I x₀).symm p)) (f ((extChartAt I x₀).symm p))

private theorem chartLift_apply (x₀ : P) (p : E) (w : F) :
    chartLift hD x₀ p w =
      tangentCoordChange I ((extChartAt I x₀).symm p) x₀ ((extChartAt I x₀).symm p)
        (hD.horizontalLift ((extChartAt I x₀).symm p)
          (tangentCoordChange J (f x₀) (f ((extChartAt I x₀).symm p))
            (f ((extChartAt I x₀).symm p)) w) : TangentSpace I ((extChartAt I x₀).symm p)) :=
  (rfl)

/-- The coordinate form of the horizontal lift is `C¹` at the centre of the chart. -/
private theorem contDiffAt_chartLift [BoundarylessManifold I P] {x₀ : P}
    (hf : ContMDiffAt I J 2 f x₀) :
    ContDiffAt ℝ 1 (chartLift hD x₀) (extChartAt I x₀ x₀) := by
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
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I x₀).symm (extChartAt I x₀ x₀) :=
    contMDiffWithinAt_extChartAt_symm_range_self x₀ |>.contMDiffAt
      (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint)
  have hc := hY.comp_of_eq hsymm (extChartAt_to_inv x₀)
  refine contMDiffAt_iff_contDiffAt.1 (hc.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_))
  simp only [comp_apply, TangentBundle.trivializationAt_snd_eq_tangentCoordChange,
    horizontalLiftField_apply, chartLift_apply, hXw]

/-- Near the centre of the chart at `x₀` there is an open set `U` of the chart target, mapped by
`f ∘ (extChartAt I x₀).symm` into the chart at `f x₀`, on which the coordinate form of the
horizontal lift is Lipschitz. -/
private theorem exists_isOpen_lipschitzOnWith_chartLift [BoundarylessManifold I P] {x₀ : P}
    (hf : ContMDiffAt I J 2 f x₀) :
    ∃ U : Set E, IsOpen U ∧ extChartAt I x₀ x₀ ∈ U ∧ U ⊆ (extChartAt I x₀).target ∧
      (∀ p ∈ U, f ((extChartAt I x₀).symm p) ∈ (extChartAt J (f x₀)).source) ∧
      LocallyLipschitzOn (univ ×ˢ U) (fun q : F × E ↦ chartLift hD x₀ q.2) := by
  obtain ⟨K, N, hN, hK⟩ := (contDiffAt_chartLift hD hf).exists_lipschitzOnWith
  have htarget : (extChartAt I x₀).target ∈ 𝓝 (extChartAt I x₀ x₀) :=
    mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 BoundarylessManifold.isInteriorPoint)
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
  refine ⟨U, isOpen_interior, mem_interior_iff_mem_nhds.2 (inter_mem (inter_mem hN htarget) hpre),
    interior_subset.trans (inter_subset_left.trans inter_subset_right),
    fun p hp ↦ (interior_subset hp).2, fun _ _ ↦ ⟨K * 1, univ ×ˢ U, self_mem_nhdsWithin, ?_⟩⟩
  exact (hK.mono hUN).comp LipschitzWith.prod_snd.lipschitzOnWith fun q hq ↦ hq.2

variable {x₀ : P}

/-- **A horizontal lift solves the lift equation in charts.** At a time `t` of which `s` is a
neighbourhood, if `c t` lies in the chart at `x₀` and `γ t` in the chart at `f x₀`, the reading of
a horizontal lift `c` of `γ` in the chart at `x₀` has derivative `G (φ (c t)) ((ψ ∘ γ)' t)`. -/
private theorem hasDerivAt_extChartAt_comp (h : IsHorizontalLiftOn f D γ c s) (hs : s ∈ 𝓝 t)
    (hsrc : c t ∈ (extChartAt I x₀).source) (hb : γ t ∈ (extChartAt J (f x₀)).source) :
    HasDerivAt (fun r ↦ extChartAt I x₀ (c r))
      (chartLift hD x₀ (extChartAt I x₀ (c t))
        (deriv (fun r ↦ extChartAt J (f x₀) (γ r)) t)) t := by
  have ht := mem_of_mem_nhds hs
  -- `γ` is differentiable at `t`, as it agrees near `t` with `f ∘ c`.
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) J γ t :=
    ((hD.mdifferentiable (c t)).comp t (h.mdifferentiableAt ht)).congr_of_eventuallyEq
      (eventually_of_mem hs fun _ hr ↦ (h.apply_eq hr).symm)
  have hγd := (Manifold.hasMFDerivAt_curveVelocity hγ).hasDerivAt_extChartAt_comp hb
  -- Reading the velocity of `γ` in the chart at `f x₀` and back recovers it.
  have hw : tangentCoordChange J (f x₀) (f (c t)) (f (c t))
      (deriv (fun r ↦ extChartAt J (f x₀) (γ r)) t) = Manifold.curveVelocity J γ t := by
    rw [show (fun r ↦ extChartAt J (f x₀) (γ r)) = extChartAt J (f x₀) ∘ γ from rfl, hγd.deriv,
      h.apply_eq ht]
    exact tangentCoordChange_tangentCoordChange (mem_extChartAt_source _) hb _
  rw [chartLift_apply, (extChartAt I x₀).left_inv hsrc, hw, ← h.curveVelocity_eq hD hs]
  exact (Manifold.hasMFDerivAt_curveVelocity (h.mdifferentiableAt ht)).hasDerivAt_extChartAt_comp
    hsrc

/-- **The velocity of a solution of the lift equation in charts.** If `z` has derivative
`G (z t) w` at `t` and the chart target at `x₀` is a neighbourhood of `z t`, then the curve
`r ↦ (extChartAt I x₀).symm (z r)` is differentiable at `t`, with velocity the horizontal lift of
the tangent vector of `B` with coordinates `w` in the chart at `f x₀`. -/
private theorem curveVelocity_extChartAt_symm_comp {z : ℝ → E} {w : F}
    (hzd : HasDerivAt z (chartLift hD x₀ (z t) w) t) (hz : (extChartAt I x₀).target ∈ 𝓝 (z t)) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I (fun r ↦ (extChartAt I x₀).symm (z r)) t ∧
      Manifold.curveVelocity I (fun r ↦ (extChartAt I x₀).symm (z r)) t =
        hD.horizontalLift ((extChartAt I x₀).symm (z t))
          (tangentCoordChange J (f x₀) (f ((extChartAt I x₀).symm (z t)))
            (f ((extChartAt I x₀).symm (z t))) w) := by
  have hzt := mem_of_mem_nhds hz
  have hnhds : ∀ᶠ r in 𝓝 t, z r ∈ (extChartAt I x₀).target := hzd.continuousAt.preimage_mem_nhds hz
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun r ↦ (extChartAt I x₀).symm (z r)) t :=
    (hasMFDerivWithinAt_univ.1 (Manifold.hasMFDerivWithinAt_extChartAt_symm_comp hzt
      (by simpa only [nhdsWithin_univ] using
        hnhds.mono fun _ hr ↦ extChartAt_target_subset_range x₀ hr)
      hzd.hasDerivWithinAt)).mdifferentiableAt
  refine ⟨hmd, ?_⟩
  have hsrc := (extChartAt I x₀).map_target hzt
  -- Read in the chart at `x₀`, the curve is `z` again, whose derivative is prescribed.
  have h₁ := (Manifold.hasMFDerivAt_curveVelocity hmd).hasDerivAt_extChartAt_comp hsrc
  have h₂ : HasDerivAt (extChartAt I x₀ ∘ fun r ↦ (extChartAt I x₀).symm (z r))
      (chartLift hD x₀ (z t) w) t :=
    hzd.congr_of_eventuallyEq (hnhds.mono fun _ hr ↦ (extChartAt I x₀).right_inv hr)
  have hy := mem_extChartAt_source (I := I) ((extChartAt I x₀).symm (z t))
  refine (tangentCoordChange_tangentCoordChange hy hsrc _).symm.trans ?_
  rw [h₁.unique h₂, chartLift_apply]
  exact tangentCoordChange_tangentCoordChange hy hsrc _

/-- **A solution of the lift equation in charts is a horizontal lift.** Let `z` solve
`z' t = G (z t) ((ψ ∘ γ)' t)` on a preconnected open set `T` of times containing `t₀`, with values
in an open subset `U` of the chart target at `x₀` which `f ∘ (extChartAt I x₀).symm` maps into the
chart at `f x₀`, and let `z t₀` be the centre of the chart at `x₀`. If `γ` stays in the chart at
`f x₀` on `T`, where its reading is differentiable, and `f x₀ = γ t₀`, then
`t ↦ (extChartAt I x₀).symm (z t)` is a horizontal lift of `γ` on `T`. -/
private theorem isHorizontalLiftOn_extChartAt_symm_comp {U : Set E} (hU : IsOpen U)
    (hUt : U ⊆ (extChartAt I x₀).target)
    (hUf : ∀ p ∈ U, f ((extChartAt I x₀).symm p) ∈ (extChartAt J (f x₀)).source)
    {T : Set ℝ} (hT : IsOpen T) (hT' : IsPreconnected T) (ht₀ : t₀ ∈ T)
    (hγT : ∀ t ∈ T, γ t ∈ (extChartAt J (f x₀)).source)
    (hγd : ∀ t ∈ T, DifferentiableAt ℝ (fun r ↦ extChartAt J (f x₀) (γ r)) t) {z : ℝ → E}
    (hz : ∀ t ∈ T, HasDerivAt z
      (chartLift hD x₀ (z t) (deriv (fun r ↦ extChartAt J (f x₀) (γ r)) t)) t ∧ z t ∈ U)
    (hz₀ : z t₀ = extChartAt I x₀ x₀) (hx₀ : f x₀ = γ t₀) :
    IsHorizontalLiftOn f D γ (fun t ↦ (extChartAt I x₀).symm (z t)) T := by
  set ψ := extChartAt J (f x₀)
  set w : ℝ → F := deriv (fun r ↦ ψ (γ r))
  -- At each time of `T`, the curve is differentiable and its velocity is the horizontal lift of
  -- the coordinate vector `w t` of the chart at `f x₀`.
  have key := fun t (ht : t ∈ T) ↦ curveVelocity_extChartAt_symm_comp hD (hz t ht).1
    (mem_of_superset (hU.mem_nhds (hz t ht).2) hUt)
  refine ⟨fun t ht ↦ (key t ht).1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · -- `ψ ∘ f ∘ c` and `ψ ∘ γ` have the same derivative `w` on `T` and agree at `t₀`.
    have hderiv : ∀ r ∈ T, HasDerivAt
        (fun r ↦ ψ (f ((extChartAt I x₀).symm (z r))) - ψ (γ r)) 0 r := by
      intro r hr
      obtain ⟨hmd, hvel⟩ := key r hr
      have hfc := (hD.mdifferentiable _).comp r hmd
      have hb := hUf _ (hz r hr).2
      have h₁ := (Manifold.hasMFDerivAt_curveVelocity hfc).hasDerivAt_extChartAt_comp hb
      -- The velocity of `f ∘ c` is the coordinate vector `w r` of the chart at `f x₀`.
      have hvf : Manifold.curveVelocity J (f ∘ fun r ↦ (extChartAt I x₀).symm (z r)) r =
          tangentCoordChange J (f x₀) (f ((extChartAt I x₀).symm (z r)))
            (f ((extChartAt I x₀).symm (z r))) (w r) := by
        rw [Manifold.curveVelocity_map (hD.mdifferentiable _) hmd, hvel]
        exact hD.mfderiv_horizontalLift _ _
      rw [hvf] at h₁
      rw [show (fun r ↦ ψ (f ((extChartAt I x₀).symm (z r))) - ψ (γ r)) =
        (ψ ∘ f ∘ fun r ↦ (extChartAt I x₀).symm (z r)) - fun r ↦ ψ (γ r) from rfl,
        ← sub_self (w r)]
      refine h₁.sub (hγd r hr).hasDerivAt |>.congr_deriv ?_
      exact congrArg (· - w r)
        (tangentCoordChange_tangentCoordChange hb (mem_extChartAt_source _) _)
    have hconst := hT.is_const_of_deriv_eq_zero hT'
      (fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hderiv r hr).deriv) ht ht₀
    simp only [hz₀, extChartAt_to_inv, hx₀, sub_self, sub_eq_zero] at hconst
    exact (extChartAt J (f x₀)).injOn (hUf _ (hz t ht).2) (hγT t ht) hconst
  · rw [(key t ht).2]
    exact Submodule.coe_mem _

end Chart

variable [BoundarylessManifold I P]

/-- **Local existence of horizontal lifts.** Let `D` be a `C¹` Ehresmann connection on a map `f`
which is `C²` at `x₀`, on a source manifold without boundary modelled on a complete space. Let `γ`
be a `C¹` path on an open set `T` of times, and let `x₀` lie over `γ t₀` for some `t₀ ∈ T`. Then on
some open interval around `t₀` there is a horizontal lift of `γ` through `x₀` at time `t₀`. -/
theorem exists_isHorizontalLiftOn [CompleteSpace E] (hD : IsEhresmannConnection I J 1 f D)
    {x₀ : P} (hf : ContMDiffAt I J 2 f x₀) {T : Set ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) J 1 γ T)
    (hT : IsOpen T) (ht₀ : t₀ ∈ T) (hx₀ : f x₀ = γ t₀) :
    ∃ ε > 0, ∃ c : ℝ → P, c t₀ = x₀ ∧ IsHorizontalLiftOn f D γ c (Ioo (t₀ - ε) (t₀ + ε)) := by
  obtain ⟨U, hU, hx₀U, hUt, hUf, hA⟩ := exists_isOpen_lipschitzOnWith_chartLift hD hf
  set ψ := extChartAt J (f x₀)
  -- The times of `T` at which `γ` lies in the chart at `f x₀`, where `ψ ∘ γ` is `C¹`.
  set T₀ := T ∩ γ ⁻¹' ψ.source
  have hT₀ : IsOpen T₀ := hγ.continuousOn.isOpen_inter_preimage hT (isOpen_extChartAt_source _)
  have hγ₀ : ContDiffOn ℝ 1 (fun r ↦ ψ (γ r)) T₀ := by
    refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := 1)).comp
      (hγ.mono inter_subset_left) fun r hr ↦ ?_)
    rw [← extChartAt_source (I := J)]
    exact hr.2
  set S := graphLiftDomain (univ ×ˢ U) (fun r ↦ ψ (γ r)) T₀
  set V := graphLiftField (fun q : F × E ↦ chartLift hD x₀ q.2) (fun r ↦ ψ (γ r))
  have hVL := fun q (hq : q ∈ S) ↦
    exists_lipschitzOnWith_graphLiftField (isOpen_univ.prod hU) hA hγ₀ hT₀ hq
  have hmem : (t₀, extChartAt I x₀ x₀) ∈ S :=
    mem_graphLiftDomain.2 ⟨⟨ht₀, show γ t₀ ∈ ψ.source from hx₀ ▸ mem_extChartAt_source (f x₀)⟩,
      mem_univ _, hx₀U⟩
  have hI := (self_mem_odeMaximalInterval_iff (isOpen_graphLiftDomain (isOpen_univ.prod hU)
    hγ₀.continuousOn hT₀) (continuousOn_graphLiftField hA.continuousOn hγ₀ hT₀) hVL).2 hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_odeMaximalInterval t₀ hI
  rw [Real.ball_eq_Ioo] at hball
  set z := odeMaximalSolution V S t₀ (extChartAt I x₀ x₀)
  refine ⟨ε, hε, fun t ↦ (extChartAt I x₀).symm (z t), by
    simp only [z, odeMaximalSolution_self, extChartAt_to_inv], ?_⟩
  have hS : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), t ∈ T₀ ∧ z t ∈ U := fun t ht ↦ by
    have h := mem_graphLiftDomain.1
      (prodMk_odeMaximalSolution_mem_of_mem_odeMaximalInterval (hball ht))
    exact ⟨h.1, h.2.2⟩
  refine isHorizontalLiftOn_extChartAt_symm_comp hD hU hUt hUf isOpen_Ioo isPreconnected_Ioo
    ⟨by linarith, by linarith⟩ (fun t ht ↦ (hS t ht).1.2)
    (fun t ht ↦ (hγ₀.differentiableOn one_ne_zero).differentiableAt
      (hT₀.mem_nhds (hS t ht).1)) (fun t ht ↦ ⟨?_, (hS t ht).2⟩)
    (odeMaximalSolution_self) hx₀
  simpa only [V, graphLiftField_apply] using hasDerivAt_odeMaximalSolution hVL (hball ht)

/-- **Local uniqueness of horizontal lifts.** Let `D` be a `C¹` Ehresmann connection on a map `f`,
on a source manifold without boundary. Let `γ` be a `C¹` path on a neighbourhood `s` of `t₀`, and
let `c₁` and `c₂` be horizontal lifts of `γ` on `s` with `c₁ t₀ = c₂ t₀`, a point at which `f` is
`C²`. Then `c₁` and `c₂` agree near `t₀`. -/
theorem eventuallyEq_of_isHorizontalLiftOn (hD : IsEhresmannConnection I J 1 f D)
    (hf : ContMDiffAt I J 2 f (c₁ t₀)) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) J 1 γ s) (hs : s ∈ 𝓝 t₀)
    (h₁ : IsHorizontalLiftOn f D γ c₁ s) (h₂ : IsHorizontalLiftOn f D γ c₂ s)
    (h : c₁ t₀ = c₂ t₀) : c₁ =ᶠ[𝓝 t₀] c₂ := by
  set x₀ := c₁ t₀
  obtain ⟨U, hU, hx₀U, -, -, hA⟩ := exists_isOpen_lipschitzOnWith_chartLift hD hf
  set ψ := extChartAt J (f x₀)
  -- Work at the interior times of `s` at which `γ` lies in the chart at `f x₀`.
  set T₀ := interior s ∩ γ ⁻¹' ψ.source
  have hT₀ : IsOpen T₀ := (hγ.continuousOn.mono interior_subset).isOpen_inter_preimage
    isOpen_interior (isOpen_extChartAt_source _)
  have hγ₀ : ContDiffOn ℝ 1 (fun r ↦ ψ (γ r)) T₀ := by
    refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := 1)).comp
      (hγ.mono (inter_subset_left.trans interior_subset)) fun r hr ↦ ?_)
    rw [← extChartAt_source (I := J)]
    exact hr.2
  have hγt₀ : γ t₀ ∈ ψ.source := by
    rw [← h₁.apply_eq (mem_of_mem_nhds hs)]
    exact mem_extChartAt_source (f x₀)
  have hT₀t₀ : T₀ ∈ 𝓝 t₀ := hT₀.mem_nhds ⟨mem_interior_iff_mem_nhds.2 hs, hγt₀⟩
  set S := graphLiftDomain (univ ×ˢ U) (fun r ↦ ψ (γ r)) T₀
  set V := graphLiftField (fun q : F × E ↦ chartLift hD x₀ q.2) (fun r ↦ ψ (γ r))
  have hVL := fun q (hq : q ∈ S) ↦
    exists_lipschitzOnWith_graphLiftField (isOpen_univ.prod hU) hA hγ₀ hT₀ hq
  -- Near `t₀`, each lift lies in the chart at `x₀`, and its reading there solves the lift equation.
  have hsol : ∀ {c : ℝ → P}, IsHorizontalLiftOn f D γ c s → c t₀ = x₀ → ∀ᶠ t in 𝓝 t₀,
      c t ∈ (extChartAt I x₀).source ∧
        HasDerivAt (fun r ↦ extChartAt I x₀ (c r)) (V (t, extChartAt I x₀ (c t))) t ∧
        (t, extChartAt I x₀ (c t)) ∈ S := by
    intro c hc hc₀
    have hcont := hc.continuousAt (mem_of_mem_nhds hs)
    have hsrc : ∀ᶠ t in 𝓝 t₀, c t ∈ (extChartAt I x₀).source :=
      hcont.preimage_mem_nhds (hc₀ ▸ extChartAt_source_mem_nhds _)
    have hφc : ∀ᶠ t in 𝓝 t₀, extChartAt I x₀ (c t) ∈ U :=
      ((continuousAt_extChartAt x₀).comp_of_eq hcont hc₀).preimage_mem_nhds
        (hU.mem_nhds (hc₀ ▸ hx₀U))
    filter_upwards [hsrc, hφc, hT₀t₀] with t hts htU htT
    refine ⟨hts, ?_, mem_graphLiftDomain.2 ⟨htT, mem_univ _, htU⟩⟩
    simpa only [V, graphLiftField_apply] using hasDerivAt_extChartAt_comp hD hc
      (mem_interior_iff_mem_nhds.1 htT.1) hts htT.2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hsol h₁ rfl).and (hsol h₂ h.symm))
  have ht₀ : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  have heq : ∀ {c : ℝ → P}, (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), c t ∈ (extChartAt I x₀).source ∧
      HasDerivAt (fun r ↦ extChartAt I x₀ (c r)) (V (t, extChartAt I x₀ (c t))) t ∧
      (t, extChartAt I x₀ (c t)) ∈ S) → c t₀ = x₀ →
      EqOn (odeMaximalSolution V S t₀ (extChartAt I x₀ x₀)) (fun r ↦ extChartAt I x₀ (c r))
        (Ioo (t₀ - ε) (t₀ + ε)) := fun hc hc₀ ↦
    eqOn_odeMaximalSolution hVL (fun t ht ↦ (hc t ht).2) ht₀ (by rw [hc₀])
  have e₁ := heq (c := c₁) (fun t ht ↦ (hball t (by rwa [Real.ball_eq_Ioo])).1) rfl
  have e₂ := heq (c := c₂) (fun t ht ↦ (hball t (by rwa [Real.ball_eq_Ioo])).2) h.symm
  filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with t ht
  have h₁t := (hball t (by rwa [Real.ball_eq_Ioo])).1.1
  have h₂t := (hball t (by rwa [Real.ball_eq_Ioo])).2.1
  exact (extChartAt I x₀).injOn h₁t h₂t ((e₁ ht).symm.trans (e₂ ht))

/-- **Uniqueness of horizontal lifts.** Let `D` be a `C¹` Ehresmann connection on a map `f`, on a
Hausdorff source manifold without boundary. Let `γ` be a `C¹` path on a preconnected open set `s`
of times, and let `c₁` and `c₂` be horizontal lifts of `γ` on `s` along which `f` is `C²`. If
`c₁ t₀ = c₂ t₀` for some `t₀ ∈ s`, then `c₁` and `c₂` agree on `s`. -/
theorem eqOn_of_isHorizontalLiftOn [T2Space P] (hD : IsEhresmannConnection I J 1 f D)
    (hf : ∀ t ∈ s, ContMDiffAt I J 2 f (c₁ t)) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) J 1 γ s)
    (hs : IsOpen s) (hs' : IsPreconnected s) (h₁ : IsHorizontalLiftOn f D γ c₁ s)
    (h₂ : IsHorizontalLiftOn f D γ c₂ s) (ht₀ : t₀ ∈ s) (h : c₁ t₀ = c₂ t₀) : EqOn c₁ c₂ s := by
  -- The times near which the lifts agree form an open subset of `s` which is closed in `s`.
  have hsub : s ⊆ {t | c₁ =ᶠ[𝓝 t] c₂} := by
    refine hs'.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨t₀, ht₀, hD.eventuallyEq_of_isHorizontalLiftOn (hf t₀ ht₀) hγ (hs.mem_nhds ht₀) h₁ h₂ h⟩ ?_
    rintro t ⟨htc, hts⟩
    have hct : c₁ t = c₂ t := tendsto_nhds_unique_of_frequently_eq (h₁.continuousAt hts)
      (h₂.continuousAt hts) ((mem_closure_iff_frequently.1 htc).mono fun _ hr ↦ hr.eq_of_nhds)
    exact hD.eventuallyEq_of_isHorizontalLiftOn (hf t hts) hγ (hs.mem_nhds hts) h₁ h₂ hct
  exact fun t ht ↦ (hsub ht).eq_of_nhds

end IsEhresmannConnection

end TauCeti
