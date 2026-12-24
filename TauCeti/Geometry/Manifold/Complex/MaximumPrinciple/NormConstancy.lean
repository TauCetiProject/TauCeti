/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Maximum modulus principle: constant norm implies constant

Consequences of the maximum modulus principle on a complex manifold without boundary: a holomorphic
map into a strictly convex normed space whose norm is constant on a preconnected open set is
constant there (`MDifferentiableOn.exists_eqOn_const_of_norm_eq_const`). The norm-one case
(`MDifferentiableOn.exists_eqOn_const_of_norm_eq_one`) gives a value of norm `1`, and the local
form (`MDifferentiableOn.eventually_eq_of_norm_eq_const`) says that such a map is locally
constant. These are general facts about complex manifolds, used for uniqueness of local
holomorphic factors.

## Main results

* `MDifferentiableOn.exists_eqOn_const_of_norm_eq_const`: a holomorphic map into a strictly convex
  normed space whose norm is constant on a preconnected open set of a complex manifold is
  constant.
* `MDifferentiableOn.exists_eqOn_const_of_norm_eq_one`: the norm-one case, with a value of norm
  `1`.
* `MDifferentiableOn.eventually_eq_of_norm_eq_const`: a holomorphic map into a strictly convex
  normed space whose norm is constant is locally constant.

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

namespace MDifferentiableOn

/-- **Maximum modulus principle, constant norm.** A holomorphic map into a strictly convex normed
space on a preconnected open subset of a complex manifold whose norm is constant there is
constant. -/
theorem exists_eqOn_const_of_norm_eq_const [StrictConvexSpace ℝ F] {V : Set M} {h : M → F}
    (hh : MDifferentiableOn I 𝓘(ℂ, F) h V) (hVopen : IsOpen V) (hVpre : IsPreconnected V)
    (hnorm : ∀ x ∈ V, ∀ y ∈ V, ‖h x‖ = ‖h y‖) :
    ∃ c : F, EqOn h (fun _ => c) V := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ hx => hx.elim⟩
  obtain ⟨x0, hx0⟩ := hne
  have hmax : IsMaxOn (norm ∘ h) V x0 := by
    refine isMaxOn_iff.mpr fun y hy => ?_
    exact (hnorm y hy x0 hx0).le
  exact ⟨h x0, hh.eqOn_of_isPreconnected_of_isMaxOn_norm hVpre hVopen hx0 hmax⟩

/-- **Maximum modulus principle, norm one.** A holomorphic map into a strictly convex normed space
on a preconnected open subset of a complex manifold whose norm is `1` there is constant with a
value of norm `1`. -/
theorem exists_eqOn_const_of_norm_eq_one [StrictConvexSpace ℝ F] [Nontrivial F] {V : Set M}
    {h : M → F} (hh : MDifferentiableOn I 𝓘(ℂ, F) h V) (hVopen : IsOpen V)
    (hVpre : IsPreconnected V) (hnorm : ∀ x ∈ V, ‖h x‖ = 1) :
    ∃ c : F, ‖c‖ = 1 ∧ EqOn h (fun _ => c) V := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨c, hc⟩ := exists_norm_eq F zero_le_one
    exact ⟨c, hc, fun _ hx => hx.elim⟩
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨c, hc⟩ := hh.exists_eqOn_const_of_norm_eq_const hVopen hVpre
    (fun x hx y hy => (hnorm x hx).trans (hnorm y hy).symm)
  refine ⟨c, ?_, hc⟩
  have hcx : h x0 = c := hc hx0
  rw [← hcx]
  exact hnorm x0 hx0

/-- A holomorphic map into a strictly convex normed space whose norm is constant on an open subset
of a complex manifold is locally constant. -/
theorem eventually_eq_of_norm_eq_const [StrictConvexSpace ℝ F] {V : Set M} {h : M → F}
    (hh : MDifferentiableOn I 𝓘(ℂ, F) h V) (hVopen : IsOpen V) {x : M} (hx : x ∈ V)
    (hnorm : ∀ y ∈ V, ‖h y‖ = ‖h x‖) :
    ∀ᶠ y in 𝓝 x, h y = h x := by
  classical
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let C : Set M := connectedComponentIn V x
  have hCopen : IsOpen C := hVopen.connectedComponentIn
  have hCpre : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCsub : C ⊆ V := connectedComponentIn_subset V x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  obtain ⟨c, hhc⟩ := (MDifferentiableOn.mono hh hCsub).exists_eqOn_const_of_norm_eq_const
    hCopen hCpre (fun y hy z hz => (hnorm y (hCsub hy)).trans (hnorm z (hCsub hz)).symm)
  have hcx : h x = c := hhc hxC
  filter_upwards [hCopen.mem_nhds hxC] with y hy
  rw [hhc hy, hcx]

end MDifferentiableOn

end

end
