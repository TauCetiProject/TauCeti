/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Maximum modulus principle: constant norm implies constant

Consequences of the maximum modulus principle on a complex manifold without boundary. A holomorphic
map into a strictly convex normed space whose norm has a local maximum at a point is locally
constant (`Complex.eventually_eq_of_mdifferentiableAt_of_isLocalMax_norm`). On a preconnected open
set, a holomorphic map into a strictly convex normed space whose norm is constant is constant there
(`MDifferentiableOn.eqOn_const_of_norm_eq_const`), and in the norm-one case the constant has norm
`1` (`MDifferentiableOn.exists_eqOn_const_of_norm_eq_one`, into a nontrivial strictly convex normed
space). The local form for constant norm is `MDifferentiableOn.eventually_eq_of_norm_eq_const`.
These are general facts about complex manifolds, used for uniqueness of local holomorphic factors.

The local maximum statement is the manifold version of Mathlib's
`Complex.eventually_eq_of_isLocalMax_norm` (`Mathlib.Analysis.Complex.AbsMax`). The constant-norm
argument follows the strict-convexity proof of Mathlib's manifold
`MDifferentiableOn.eqOn_of_isPreconnected_of_isMaxOn_norm` (`Mathlib.Geometry.Manifold.Complex`).

## Main results

* `Complex.eventually_eq_of_mdifferentiableAt_of_isLocalMax_norm`: a holomorphic map into a
  strictly convex normed space whose norm has a local maximum at a point is locally constant.
* `MDifferentiableOn.eqOn_const_of_norm_eq_const`: a holomorphic map into a strictly convex normed
  space whose norm is constant on a preconnected open set is constant there.
* `MDifferentiableOn.exists_eqOn_const_of_norm_eq_one`: a holomorphic map into a nontrivial
  strictly convex normed space whose norm is `1` on a preconnected open set is constant there,
  with a value of norm `1`.
* `MDifferentiableOn.eventually_eq_of_norm_eq_const`: a holomorphic map into a strictly convex
  normed space whose norm is constant near a point is locally constant.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., McGraw–Hill, 1979, Chapter 4, §3.4 (the maximum
  principle).
-/

public section

noncomputable section

open Filter Set
open scoped Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Maximum modulus principle, local maximum.** A holomorphic map into a strictly convex normed
space whose norm has a local maximum at a point is constant near that point. -/
theorem Complex.eventually_eq_of_mdifferentiableAt_of_isLocalMax_norm [StrictConvexSpace ℝ F]
    {f : M → F} {c : M} (hd : ∀ᶠ z in 𝓝 c, MDifferentiableAt I 𝓘(ℂ, F) f z)
    (hc : IsLocalMax (norm ∘ f) c) :
    ∀ᶠ y in 𝓝 c, f y = f c := by
  filter_upwards [Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax hd hc,
    Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax
      (hd.mono fun _ h => h.add mdifferentiableAt_const) hc.norm_add_self] with y h₁ h₂
  simp only [Pi.add_apply] at h₂
  exact eq_of_norm_eq_of_norm_add_eq h₁ (by simp only [h₂, SameRay.rfl.norm_add, h₁])

namespace MDifferentiableOn

/-- A holomorphic map into a strictly convex normed space whose norm is constant near a point of a
complex manifold is locally constant. -/
theorem eventually_eq_of_norm_eq_const [StrictConvexSpace ℝ F] {V : Set M} {h : M → F}
    (hh : MDifferentiableOn I 𝓘(ℂ, F) h V) (hVopen : IsOpen V) {x : M} (hx : x ∈ V)
    (hnorm : ∀ y ∈ V, ‖h y‖ = ‖h x‖) :
    ∀ᶠ y in 𝓝 x, h y = h x := by
  have hd : ∀ᶠ z in 𝓝 x, MDifferentiableAt I 𝓘(ℂ, F) h z := by
    filter_upwards [hVopen.mem_nhds hx] with z hz
    exact (hh z hz).mdifferentiableAt (hVopen.mem_nhds hz)
  have hmax : IsLocalMax (norm ∘ h) x := by
    filter_upwards [hVopen.mem_nhds hx] with y hy
    rw [Function.comp_apply, Function.comp_apply, hnorm y hy]
  exact Complex.eventually_eq_of_mdifferentiableAt_of_isLocalMax_norm hd hmax

/-- **Maximum modulus principle, constant norm.** A holomorphic map into a strictly convex normed
space on a preconnected open subset of a complex manifold whose norm is constant is constant
there. -/
theorem eqOn_const_of_norm_eq_const [StrictConvexSpace ℝ F] {V : Set M} {h : M → F}
    (hh : MDifferentiableOn I 𝓘(ℂ, F) h V) (hVopen : IsOpen V) (hVpre : IsPreconnected V)
    {x : M} (hx : x ∈ V) (hnorm : ∀ y ∈ V, ‖h y‖ = ‖h x‖) :
    EqOn h (fun _ => h x) V := by
  have hmax : IsMaxOn (norm ∘ h) V x := by
    refine isMaxOn_iff.mpr fun y hy => ?_
    rw [Function.comp_apply, Function.comp_apply, hnorm y hy]
  exact hh.eqOn_of_isPreconnected_of_isMaxOn_norm hVpre hVopen hx hmax

/-- **Maximum modulus principle, norm one.** A holomorphic map into a nontrivial strictly convex
normed space on a preconnected open subset of a complex manifold whose norm is `1` there is
constant with a value of norm `1`. -/
theorem exists_eqOn_const_of_norm_eq_one [StrictConvexSpace ℝ F] [Nontrivial F] {V : Set M}
    {h : M → F} (hh : MDifferentiableOn I 𝓘(ℂ, F) h V) (hVopen : IsOpen V)
    (hVpre : IsPreconnected V) (hnorm : ∀ x ∈ V, ‖h x‖ = 1) :
    ∃ c : F, ‖c‖ = 1 ∧ EqOn h (fun _ => c) V := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨c, hc⟩ := exists_norm_eq F zero_le_one
    exact ⟨c, hc, fun _ hx => hx.elim⟩
  · obtain ⟨x0, hx0⟩ := hne
    refine ⟨h x0, hnorm x0 hx0, ?_⟩
    exact hh.eqOn_const_of_norm_eq_const hVopen hVpre hx0 fun y hy => by
      rw [hnorm y hy, hnorm x0 hx0]

end MDifferentiableOn

end

end
