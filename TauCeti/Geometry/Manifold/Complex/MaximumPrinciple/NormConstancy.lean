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
map whose norm is constant on a preconnected open set is constant there
(`MDifferentiableOn.exists_eqOn_const_of_norm_eq_const`), and a holomorphic map whose norm is `1`
there is constant with a value of norm `1` (`MDifferentiableOn.exists_eqOn_const_of_norm_eq_one`).
The latter is the form used for uniqueness of local holomorphic factors, but it is a general fact
about complex manifolds.

The norm-one and local forms are `MDifferentiableOn.exists_eqOn_const_of_norm_eq_one` and
`MDifferentiableOn.eventually_eq_of_norm_eq_one`.

## Main results

* `MDifferentiableOn.exists_eqOn_const_of_norm_eq_const`: a holomorphic map of constant norm on a
  preconnected open set of a complex manifold is constant.
* `MDifferentiableOn.exists_eqOn_const_of_norm_eq_one`: the norm-one case, with a value of norm
  `1`.
* `MDifferentiableOn.eventually_eq_of_norm_eq_one`: a holomorphic map of norm `1` is locally
  constant.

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

/-- **Maximum modulus principle, constant norm.** A holomorphic map on a preconnected open subset
of a complex manifold whose norm is constant there is constant. -/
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

/-- **Maximum modulus principle, norm one.** A holomorphic map on a preconnected open subset of a
complex manifold whose norm is `1` there is constant with a value of norm `1`. -/
theorem exists_eqOn_const_of_norm_eq_one [StrictConvexSpace ℝ F] [Nontrivial F] {V : Set M}
    {h : M → F} (hh : MDifferentiableOn I 𝓘(ℂ, F) h V) (hVopen : IsOpen V)
    (hVpre : IsPreconnected V) (hnorm : ∀ x ∈ V, ‖h x‖ = 1) :
    ∃ c : F, ‖c‖ = 1 ∧ EqOn h (fun _ => c) V := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨c, hc⟩ : ∃ c : F, ‖c‖ = 1 := by
      obtain ⟨x, hx⟩ := exists_ne (0 : F)
      have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      refine ⟨(‖x‖⁻¹ : ℝ) • x, ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hxnorm]
    exact ⟨c, hc, fun _ hx => hx.elim⟩
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨c, hc⟩ := hh.exists_eqOn_const_of_norm_eq_const hVopen hVpre
    (fun x hx y hy => (hnorm x hx).trans (hnorm y hy).symm)
  refine ⟨c, ?_, hc⟩
  have hcx : h x0 = c := hc hx0
  rw [← hcx]
  exact hnorm x0 hx0

/-- A holomorphic map of norm `1` on an open subset of a complex manifold is locally constant. -/
theorem eventually_eq_of_norm_eq_one [StrictConvexSpace ℝ F] [Nontrivial F] {V : Set M}
    {h : M → F} (hh : MDifferentiableOn I 𝓘(ℂ, F) h V) (hVopen : IsOpen V)
    (hnorm : ∀ x ∈ V, ‖h x‖ = 1) {x : M} (hx : x ∈ V) :
    ∀ᶠ y in 𝓝 x, h y = h x := by
  classical
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let C : Set M := connectedComponentIn V x
  have hCopen : IsOpen C := hVopen.connectedComponentIn
  have hCpre : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCsub : C ⊆ V := connectedComponentIn_subset V x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  obtain ⟨c, _, hhc⟩ := (MDifferentiableOn.mono hh hCsub).exists_eqOn_const_of_norm_eq_one
    hCopen hCpre
    (fun y hy => hnorm y (hCsub hy))
  have hcx : h x = c := hhc hxC
  filter_upwards [hCopen.mem_nhds hxC] with y hy
  rw [hhc hy, hcx]

end MDifferentiableOn

end

end
