/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Trivialization
public import TauCeti.Geometry.Manifold.Morse.Bott.Bundle.Transversality
public import TauCeti.Geometry.Manifold.Morse.Bott.TrajectorySpace
import Mathlib.Topology.LocalAtTarget
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Trajectories of a lifted pseudo-gradient are base trajectories times the fibre

Let `π : Z → B` be a differentiable map between compact boundaryless manifolds, `X` a
pseudo-gradient adapted to `f` on `B` and `Y` one adapted to `f ∘ π` on `Z`, both in the
Morse–Bott sense, with `dπ (Y z) = X (π z)`. The trajectories of `Y` lie over those of `X`
(`TauCeti.IsBottAdaptedPseudoGradient.apply_flow`), and the trajectories of `Y` from the fibre
`Z_a = π⁻¹ {a}` over a critical point `a` to the fibre over `b` are the points over the
trajectories of `X` from `a` to `b`
(`TauCeti.IsBottAdaptedPseudoGradient.biUnion_unstableSet_preimage` and
`TauCeti.IsBottAdaptedPseudoGradient.biUnion_stableSet_preimage`).
This file identifies them with pairs of a base trajectory and a point of `Z_a`,

`𝓜_Z(Z_a, Z_b) ≃ₜ 𝓜_B(a, b) × Z_a`,

the trajectory over a base trajectory `u` starting at the point `ε` of `Z_a` being the horizontal
lift of `u` from `ε`, when `Y` is the horizontal lift of `X` for a connection which is the
product connection of a local trivialization near `a`.

**The product hypothesis.** Let `e : π⁻¹ U ≃ U × N` be a local trivialization of `π` over an open
neighbourhood `U` of `a`, a `Bundle.Trivialization`. The hypothesis is that the fibre coordinate
`(e z).2` is constant along the orbits of `Y` as long as they stay over `U`: in the coordinates of
`e`, the field `Y` is `(X, 0)`. This holds for the horizontal lift of `X` for an Ehresmann
connection equal to the product connection of `e` over `U`, and globally for the field `(X, 0)` on
a product `B × N`.

**The backward endpoint.** A point `z` over the unstable manifold of `a` flows backward into
`π⁻¹ U` and stays there from some time `T` on. Its fibre coordinate is then constant, so the
backward endpoint `ε(z) ∈ Z_a` has the fibre coordinate of `φ_T z`
(`TauCeti.IsBottAdaptedPseudoGradient.snd_trivialization_unstableEndpoint`). Hence a point of `Z`
over the unstable manifold of `a` is determined by its projection and its backward endpoint
(`TauCeti.IsBottAdaptedPseudoGradient.eq_of_apply_eq_of_unstableEndpoint_eq`), and every pair of
a point `y` of the unstable manifold and a point `ε` of `Z_a` arises: flow `y` backward into `U`,
lift it there to the point of fibre coordinate `(e ε).2` and flow forward again
(`TauCeti.IsBottAdaptedPseudoGradient.exists_apply_eq_and_unstableEndpoint_eq`).

**The homeomorphism.** If moreover no other critical point of `f` lies near `a`, the backward
endpoint map of `Y` is continuous on `π⁻¹ (W^u(a))`, so `z ↦ (π z, ε(z))` is a continuous
bijection from `π⁻¹ s` onto `s × Z_a` for every subset `s` of the unstable manifold of `a`. Its
first component is the restriction of the proper map `π`, so it is proper, hence a homeomorphism
(`TauCeti.IsBottAdaptedPseudoGradient.exists_homeomorph_preimage_prod_of_subset_unstableSet`).
Taking for `s` a level slice of the trajectories from `a` to `b`, and identifying both trajectory
spaces with their level slices
(`TauCeti.IsBottAdaptedPseudoGradient.exists_orbitQuotient_homeomorph_levelSlice`), gives the
identification of the spaces of unparametrized trajectories, under which the source map of
`𝓜_Z(Z_a, Z_b)` is the second projection
(`TauCeti.IsBottAdaptedPseudoGradient.exists_orbitQuotient_homeomorph_prod`). For the field
`(X, 0)` on a product `B × N`, with its global trivialization, this is
`𝓜_{B × N}({a} × N, {b} × N) ≃ₜ 𝓜_B(a, b) × N`
(`TauCeti.IsBottAdaptedPseudoGradient.exists_orbitQuotient_homeomorph_prod_comp_fst`).

## Main results

In the namespace `TauCeti.IsBottAdaptedPseudoGradient`:

* `snd_trivialization_unstableEndpoint`: the fibre coordinate of the backward endpoint.
* `eq_of_apply_eq_of_unstableEndpoint_eq`, `exists_apply_eq_and_unstableEndpoint_eq`: a point over
  the unstable manifold of `a` is determined by its projection and its backward endpoint, and both
  can be prescribed.
* `exists_homeomorph_preimage_prod_of_subset_unstableSet`: `π⁻¹ s ≃ₜ s × Z_a` by
  `z ↦ (π z, ε(z))`, for `s` in the unstable manifold of `a`.
* `exists_orbitQuotient_homeomorph_prod`: `𝓜_Z(Z_a, Z_b) ≃ₜ 𝓜_B(a, b) × Z_a`, with the source map
  as second component.
* `exists_orbitQuotient_homeomorph_prod_comp_fst`: the case of the trivial bundle `B × N → B`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (Morse–Bott functions pulled back to fibre
  bundles).
* A. Banyaga and D. E. Hurtubise, *Lectures on Morse Homology*, Kluwer, 2004, Section 3.5
  (Morse–Bott functions).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : Type*} [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) ∞ B]
  [CompactSpace B] [T2Space B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ, F) ∞ Z]
  [CompactSpace Z] [T2Space Z]
  {N : Type*} [TopologicalSpace N]
  {f : B → ℝ} {X : (x : B) → TangentSpace 𝓘(ℝ, E) x} {Y : (z : Z) → TangentSpace 𝓘(ℝ, F) z}
  {π : Z → B} {a b : B}

namespace IsBottAdaptedPseudoGradient

/-! ### The fibre coordinate of the backward endpoint -/

omit [CompactSpace B] [T2Space B] in
/-- **The fibre coordinate of a backward endpoint.** Let `e` be a local trivialization of `π` in
whose fibre coordinate the orbits of `Y` are constant as long as they lie over its base set. If
the backward endpoint of `z` and the backward orbit of `z` from the time `T` on lie over the base
set, then the backward endpoint of `z` has the fibre coordinate of `φ_T z`. -/
theorem snd_trivialization_unstableEndpoint {g : Z → ℝ} (hY : IsBottAdaptedPseudoGradient g Y)
    (e : Bundle.Trivialization N π)
    (hYe : ∀ z, ∀ t ≤ 0, (∀ s ∈ Icc t 0, π (hY.flow s z) ∈ e.baseSet) →
      (e (hY.flow t z)).2 = (e z).2)
    {z : Z} (hz : π (hY.unstableEndpoint z) ∈ e.baseSet) {T : ℝ}
    (hT : ∀ s ≤ T, π (hY.flow s z) ∈ e.baseSet) :
    (e (hY.unstableEndpoint z)).2 = (e (hY.flow T z)).2 := by
  -- The fibre coordinate is constant on the backward orbit from `φ_T z` on.
  have hconst : ∀ s ≤ T, (e (hY.flow s z)).2 = (e (hY.flow T z)).2 := fun s hs ↦ by
    have h := hYe (hY.flow T z) (s - T) (by linarith) fun r hr ↦ by
      rw [← Flow.map_add]
      exact hT _ (by linarith [hr.2])
    rwa [← Flow.map_add, sub_add_cancel] at h
  -- Over the base set the orbit is the lift `e.symm (π (φ_s z), (e (φ_T z)).2)` of its projection,
  -- which converges to the lift of the projection of the backward endpoint.
  set ε := hY.unstableEndpoint z
  have hsrc : ε ∈ e.source := e.mem_source.2 hz
  have hlift : ∀ s ≤ T,
      hY.flow s z = e.toOpenPartialHomeomorph.symm (π (hY.flow s z), (e (hY.flow T z)).2) :=
    fun s hs ↦ by rw [← hconst s hs, e.symm_apply_mk_proj (e.mem_source.2 (hT s hs))]
  have hlim : Tendsto (fun s ↦ e.toOpenPartialHomeomorph.symm (π (hY.flow s z),
      (e (hY.flow T z)).2)) atBot (𝓝 (e.toOpenPartialHomeomorph.symm (π ε, (e (hY.flow T z)).2))) :=
    (e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.2 hz)).tendsto.comp
      (((e.continuousAt_proj hsrc).tendsto.comp (hY.tendsto_flow_unstableEndpoint z)).prodMk_nhds
        tendsto_const_nhds)
  have hε : ε = e.toOpenPartialHomeomorph.symm (π ε, (e (hY.flow T z)).2) :=
    tendsto_nhds_unique (hY.tendsto_flow_unstableEndpoint z)
      (hlim.congr' ((eventually_le_atBot T).mono fun s hs ↦ (hlift s hs).symm))
  rw [hε, e.apply_symm_apply' hz]

omit [CompactSpace B] [T2Space B] in
/-- The backward orbit of a point whose backward endpoint lies over an open set `U` eventually
lies over `U`. -/
private theorem exists_forall_le_apply_flow_mem {g : Z → ℝ} (hY : IsBottAdaptedPseudoGradient g Y)
    (hπ : Continuous π) {U : Set B} (hU : IsOpen U) {z : Z} (hz : π (hY.unstableEndpoint z) ∈ U) :
    ∃ T, ∀ s ≤ T, π (hY.flow s z) ∈ U :=
  eventually_atBot.1 <|
    ((hπ.tendsto _).comp (hY.tendsto_flow_unstableEndpoint z)).eventually (hU.mem_nhds hz)

/-! ### Points over the unstable manifold -/

/-- The backward endpoint of a point over the unstable manifold of `a` lies over `a`. -/
private theorem apply_unstableEndpoint_eq (hX : IsBottAdaptedPseudoGradient f X)
    (hY : IsBottAdaptedPseudoGradient (f ∘ π) Y) (hπ : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, E) π)
    (hYX : ∀ z, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π z (Y z) = X (π z)) {z : Z}
    (hz : π z ∈ hX.flow.unstableSet a) : π (hY.unstableEndpoint z) = a := by
  rw [hX.apply_unstableEndpoint hY hπ hYX, hX.unstableEndpoint_eq_iff_mem_unstableSet]
  exact hz

section Lift

variable (hX : IsBottAdaptedPseudoGradient f X) (hY : IsBottAdaptedPseudoGradient (f ∘ π) Y)
  (hπ : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, E) π)
  (hYX : ∀ z, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π z (Y z) = X (π z)) (e : Bundle.Trivialization N π)
  (hYe : ∀ z, ∀ t ≤ 0, (∀ s ∈ Icc t 0, π (hY.flow s z) ∈ e.baseSet) →
    (e (hY.flow t z)).2 = (e z).2)
include hX hπ hYX hYe

/-- **A point over the unstable manifold is determined by its projection and its backward
endpoint.** If the fibre coordinate of a local trivialization `e` over a neighbourhood of `a` is
constant along the orbits of `Y` over its base set, then two points of `Z` over the same point of
the unstable manifold of `a` with the same backward endpoint are equal. -/
theorem eq_of_apply_eq_of_unstableEndpoint_eq (ha : a ∈ e.baseSet) {z z' : Z}
    (hz : π z ∈ hX.flow.unstableSet a) (hπz : π z = π z')
    (hzz' : hY.unstableEndpoint z = hY.unstableEndpoint z') : z = z' := by
  have hza := hX.apply_unstableEndpoint_eq hY hπ hYX hz
  have hz'a := hX.apply_unstableEndpoint_eq hY hπ hYX (hπz ▸ hz)
  obtain ⟨T, hT⟩ := hY.exists_forall_le_apply_flow_mem hπ.continuous e.open_baseSet
    (hza.symm ▸ ha)
  obtain ⟨T', hT'⟩ := hY.exists_forall_le_apply_flow_mem hπ.continuous e.open_baseSet
    (hz'a.symm ▸ ha)
  set S := min T T'
  -- At the time `S` both orbits lie over the base set, with the same projection and fibre
  -- coordinate, so they agree there.
  have hS : hY.flow S z = hY.flow S z' := by
    have hπS : π (hY.flow S z) = π (hY.flow S z') := by
      rw [hX.apply_flow hY hπ hYX, hX.apply_flow hY hπ hYX, hπz]
    have hsnd : (e (hY.flow S z)).2 = (e (hY.flow S z')).2 := by
      rw [← hY.snd_trivialization_unstableEndpoint e hYe (hza.symm ▸ ha)
          fun s hs ↦ hT s (hs.trans (min_le_left _ _)),
        ← hY.snd_trivialization_unstableEndpoint e hYe (hz'a.symm ▸ ha)
          fun s hs ↦ hT' s (hs.trans (min_le_right _ _)), hzz']
    refine e.eq_of_apply_eq (hT S (min_le_left _ _)) (hT' S (min_le_right _ _)) (Prod.ext ?_ hsnd)
    rw [e.coe_fst' (hT S (min_le_left _ _)), e.coe_fst' (hT' S (min_le_right _ _)), hπS]
  have h := congrArg (hY.flow (-S)) hS
  rwa [← Flow.map_add, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply,
    Flow.map_zero_apply] at h

/-- **Every projection and backward endpoint is attained.** If the fibre coordinate of a local
trivialization `e` over a neighbourhood of `a` is constant along the orbits of `Y` over its base
set, then for every point `y` of the unstable manifold of `a` and every point `ε` of the fibre
over `a` there is a point of `Z` over `y` with backward endpoint `ε`: the horizontal lift of the
trajectory through `y` starting at `ε`. -/
theorem exists_apply_eq_and_unstableEndpoint_eq (ha : a ∈ e.baseSet) {y : B}
    (hy : y ∈ hX.flow.unstableSet a) {ε : Z} (hε : π ε = a) :
    ∃ z, π z = y ∧ hY.unstableEndpoint z = ε := by
  obtain ⟨T, hT⟩ : ∃ T, ∀ s ≤ T, hX.flow s y ∈ e.baseSet :=
    eventually_atBot.1 <| (Flow.mem_unstableSet.1 hy).eventually (e.open_baseSet.mem_nhds ha)
  -- Lift `φ_T y` to the point of fibre coordinate `(e ε).2`, and flow back by `T`.
  set w := e.toOpenPartialHomeomorph.symm (hX.flow T y, (e ε).2)
  have hwT : hX.flow T y ∈ e.baseSet := hT T le_rfl
  have hπw : π w = hX.flow T y := e.proj_symm_apply' hwT
  have hπz : π (hY.flow (-T) w) = y := by
    rw [hX.apply_flow hY hπ hYX, hπw, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  refine ⟨hY.flow (-T) w, hπz, ?_⟩
  have hza := hX.apply_unstableEndpoint_eq hY hπ hYX (hπz ▸ hy)
  -- Both endpoints lie over `a`, with the fibre coordinate `(e ε).2`.
  have hsnd : (e (hY.unstableEndpoint (hY.flow (-T) w))).2 = (e ε).2 := by
    rw [hY.snd_trivialization_unstableEndpoint e hYe (hza.symm ▸ ha) (T := T) fun s hs ↦ by
        rw [hX.apply_flow hY hπ hYX, hπz]
        exact hT s hs,
      ← Flow.map_add, add_neg_cancel, Flow.map_zero_apply, e.apply_symm_apply' hwT]
  refine e.eq_of_apply_eq (hza.symm ▸ ha) (hε.symm ▸ ha) (Prod.ext ?_ hsnd)
  rw [e.coe_fst' (hza.symm ▸ ha), e.coe_fst' (hε.symm ▸ ha), hza, hε]

end Lift

/-! ### The homeomorphism -/

section Homeomorph

variable (hX : IsBottAdaptedPseudoGradient f X) (hY : IsBottAdaptedPseudoGradient (f ∘ π) Y)
  (hπ : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, E) π)
  (hYX : ∀ z, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π z (Y z) = X (π z)) (e : Bundle.Trivialization N π)
  (hYe : ∀ z, ∀ t ≤ 0, (∀ s ∈ Icc t 0, π (hY.flow s z) ∈ e.baseSet) →
    (e (hY.flow t z)).2 = (e z).2)
  (hiso : ∀ᶠ y in 𝓝 a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 → y = a) (ha : a ∈ e.baseSet)
include hX hπ hYX hYe hiso ha

/-- **Points over the unstable manifold are pairs.** Let `e` be a local trivialization of `π`
over a neighbourhood of a point `a` with no other critical point of `f` near it, in whose fibre
coordinate the orbits of `Y` are constant as long as they lie over its base set. For every
subset `s` of the unstable manifold of `a`, the map `z ↦ (π z, ε(z))`, sending a point to its
projection and its backward endpoint, is a homeomorphism from `π⁻¹ s` onto `s × π⁻¹ {a}`. -/
theorem exists_homeomorph_preimage_prod_of_subset_unstableSet {s : Set B}
    (hs : s ⊆ hX.flow.unstableSet a) :
    ∃ Φ : ↥(π ⁻¹' s) ≃ₜ ↥s × ↥(π ⁻¹' {a}),
      ∀ z, ((Φ z).1 : B) = π z ∧ ((Φ z).2 : Z) = hY.unstableEndpoint z := by
  have hend (z : ↥(π ⁻¹' s)) : π (hY.unstableEndpoint z) = a :=
    hX.apply_unstableEndpoint_eq hY hπ hYX (hs z.property)
  let Λ : ↥(π ⁻¹' s) → ↥s × ↥(π ⁻¹' {a}) := fun z ↦
    (⟨π z, z.property⟩, ⟨hY.unstableEndpoint z, hend z⟩)
  have hΛ : Bijective Λ := by
    refine ⟨fun z z' h ↦ Subtype.ext ?_, fun ⟨y, ε⟩ ↦ ?_⟩
    · exact hX.eq_of_apply_eq_of_unstableEndpoint_eq hY hπ hYX e hYe ha (hs z.property)
        (congrArg Subtype.val (congrArg Prod.fst h))
        (congrArg Subtype.val (congrArg Prod.snd h))
    · obtain ⟨z, hzy, hzε⟩ :=
        hX.exists_apply_eq_and_unstableEndpoint_eq hY hπ hYX e hYe ha
          (hs y.property) ε.property
      exact ⟨⟨z, by rw [mem_preimage, hzy]; exact y.property⟩,
        Prod.ext (Subtype.ext hzy) (Subtype.ext hzε)⟩
  -- The critical points of `f ∘ π` near the fibre over `a` lie in that fibre: there `Y` vanishes,
  -- so `X` vanishes at their projections, which are critical points of `f` near `a`.
  have hSo : ∀ p ∈ π ⁻¹' {a}, ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, F) 𝓘(ℝ) (f ∘ π) q = 0 →
      q ∈ π ⁻¹' {a} := fun p hp ↦ by
    have hiso' : ∀ᶠ y in 𝓝 (π p), mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 → y = a := by
      rwa [mem_singleton_iff.1 (mem_preimage.1 hp)]
    filter_upwards [(hπ.continuous.tendsto p).eventually hiso'] with q hq hcrit
    refine hq (hX.eq_zero_iff.1 ?_)
    rw [← hYX, hY.eq_zero_of_mfderiv_eq_zero hcrit, map_zero]
  have hcont₂ : Continuous fun z : ↥(π ⁻¹' s) ↦ hY.unstableEndpoint z :=
    (hY.continuousOn_unstableEndpoint (c := f a) (fun p hp ↦ congrArg f hp) hSo).comp_continuous
      continuous_subtypeVal fun z ↦ hY.mem_biUnion_unstableSet_iff.2 (hend z)
  have hcont : Continuous Λ :=
    ((hπ.continuous.comp continuous_subtypeVal).subtype_mk _).prodMk (hcont₂.subtype_mk _)
  -- The first component of `Λ` is the restriction of the proper map `π`, so `Λ` is proper.
  have hproper : IsProperMap Λ :=
    isProperMap_of_comp_of_t2 hcont continuous_fst
      (IsProperMap.restrictPreimage hπ.continuous.isProperMap s)
  exact ⟨(Equiv.ofBijective Λ hΛ).toHomeomorphOfContinuousClosed hcont hproper.isClosedMap,
    fun _ ↦ ⟨rfl, rfl⟩⟩

end Homeomorph

/-! ### Unparametrized trajectories -/

/-- **Trajectories between critical fibres are base trajectories times the fibre.** Let `e` be a
local trivialization of `π` over a neighbourhood of a point `a` with no other critical point of
`f` near it, in whose fibre coordinate the orbits of `Y` are constant as long as they lie
over its base set, and let `f b < f a`. The space `𝓜_Z(Z_a, Z_b)` of unparametrized trajectories
of `Y` from the fibre over `a` to the fibre over `b` is homeomorphic to `𝓜_B(a, b) × Z_a`: the
trajectory through `z` goes to the pair of the base trajectory through `π z` and the source of the
trajectory, its backward endpoint. -/
theorem exists_orbitQuotient_homeomorph_prod (hX : IsBottAdaptedPseudoGradient f X)
    (hY : IsBottAdaptedPseudoGradient (f ∘ π) Y) (hπ : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, E) π)
    (hYX : ∀ z, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π z (Y z) = X (π z)) (e : Bundle.Trivialization N π)
    (hYe : ∀ z, ∀ t ≤ 0, (∀ s ∈ Icc t 0, π (hY.flow s z) ∈ e.baseSet) →
      (e (hY.flow t z)).2 = (e z).2)
    (hiso : ∀ᶠ y in 𝓝 a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 → y = a) (ha : a ∈ e.baseSet)
    (hab : f b < f a) :
    ∃ Ψ : Quotient (hY.flow.orbitRelOn
          ((⋃ p ∈ π ⁻¹' {a}, hY.flow.unstableSet p) ∩ ⋃ q ∈ π ⁻¹' {b}, hY.flow.stableSet q)) ≃ₜ
        Quotient (hX.flow.orbitRelOn
          ((⋃ p ∈ ({a} : Set B), hX.flow.unstableSet p) ∩
            ⋃ q ∈ ({b} : Set B), hX.flow.stableSet q)) × ↥(π ⁻¹' {a}),
      (∀ (z : ↥((⋃ p ∈ π ⁻¹' {a}, hY.flow.unstableSet p) ∩ ⋃ q ∈ π ⁻¹' {b}, hY.flow.stableSet q))
        (y : ↥((⋃ p ∈ ({a} : Set B), hX.flow.unstableSet p) ∩
          ⋃ q ∈ ({b} : Set B), hX.flow.stableSet q)),
        π z = y → (Ψ (Quotient.mk _ z)).1 = Quotient.mk _ y) ∧
        ∀ γ, ((Ψ γ).2 : Z) = hY.trajectorySource (π ⁻¹' {a}) (π ⁻¹' {b}) γ := by
  obtain ⟨c, hbc, hca⟩ := exists_between hab
  obtain ⟨ΦZ, hΦZ⟩ := hY.exists_orbitQuotient_homeomorph_levelSlice (c := f a) (d := f b)
    (C := π ⁻¹' {a}) (D := π ⁻¹' {b}) (fun p hp ↦ congrArg f hp) (fun q hq ↦ congrArg f hq)
    hbc hca
  obtain ⟨ΦB, hΦB⟩ := hX.exists_orbitQuotient_homeomorph_levelSlice (C := {a}) (D := {b})
    (fun p hp ↦ congrArg f hp) (fun q hq ↦ congrArg f hq) hbc hca
  -- The level slice upstairs is the preimage of the level slice downstairs.
  have hslice : (⋃ p ∈ π ⁻¹' {a}, hY.flow.unstableSet p) ∩
      (⋃ q ∈ π ⁻¹' {b}, hY.flow.stableSet q) ∩ {z | (f ∘ π) z = c} =
      π ⁻¹' ((⋃ p ∈ ({a} : Set B), hX.flow.unstableSet p) ∩
        (⋃ q ∈ ({b} : Set B), hX.flow.stableSet q) ∩ {y | f y = c}) := by
    rw [hX.biUnion_unstableSet_preimage hY hπ hYX, hX.biUnion_stableSet_preimage hY hπ hYX,
      preimage_inter, preimage_inter, preimage_ofPred_eq (p := fun y ↦ f y = c), comp_def]
  obtain ⟨Φ, hΦ⟩ := hX.exists_homeomorph_preimage_prod_of_subset_unstableSet hY hπ hYX e hYe hiso
    ha (s := (⋃ p ∈ ({a} : Set B), hX.flow.unstableSet p) ∩
      (⋃ q ∈ ({b} : Set B), hX.flow.stableSet q) ∩ {y | f y = c})
    fun y hy ↦ by simpa using hy.1.1
  -- `Homeomorph.setCongr` is built from `Set.equivOfEq`, which keeps the underlying point.
  have hsc (w) : ((Homeomorph.setCongr hslice w : ↥(π ⁻¹' _)) : Z) = w := (rfl)
  refine ⟨ΦZ.trans ((Homeomorph.setCongr hslice).trans
    (Φ.trans (ΦB.symm.prodCongr (Homeomorph.refl _)))), fun z y hzy ↦ ?_, fun γ ↦ ?_⟩
  · -- The slice point `w` of the trajectory through `z` is `φ_t z` for some `t`.
    obtain ⟨t, ht⟩ : ∃ t, hY.flow t z.val = (ΦZ (Quotient.mk _ z)).val := by
      have h := hΦZ (ΦZ (Quotient.mk _ z))
      rw [Homeomorph.symm_apply_apply] at h
      exact (Flow.orbitRelOn_apply _ _).1 (Quotient.exact h.symm)
    simp only [Homeomorph.trans_apply, Homeomorph.coe_prodCongr, Prod.map_fst, hΦB]
    refine Quotient.sound ((Flow.orbitRelOn_apply _ _).2 ⟨t, ?_⟩)
    rw [(hΦ _).1, hsc, ← hzy, ← ht, hX.apply_flow hY hπ hYX]
  · -- Both components are read at the slice point `w` of `γ`.
    obtain ⟨w, rfl⟩ := ΦZ.symm.surjective γ
    simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, Homeomorph.coe_prodCongr,
      Prod.map_snd, Homeomorph.refl_apply, id_eq]
    rw [(hΦ _).2, hΦZ, trajectorySource_mk, hsc]

/-! ### The trivial bundle -/

section Prod

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [ChartedSpace G N] [IsManifold 𝓘(ℝ, G) ∞ N] [CompactSpace N] [T2Space N]

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

/-- **Trajectories on a product are base trajectories times the fibre.** For a pseudo-gradient `X`
adapted to `f` on `B` in the Morse–Bott sense, a point `a` with no other critical point of `f`
near it, and `f b < f a`, the space of unparametrized trajectories of the field `(X, 0)`
on `B × N` (`TauCeti.IsBottAdaptedPseudoGradient.comp_fst`) from `{a} × N` to `{b} × N` is
homeomorphic to `𝓜_B(a, b) × N`: the trajectory through `(y, n)` goes to the pair of the base
trajectory through `y` and `n`. -/
theorem exists_orbitQuotient_homeomorph_prod_comp_fst (hX : IsBottAdaptedPseudoGradient f X)
    (hiso : ∀ᶠ y in 𝓝 a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 → y = a) (hab : f b < f a) :
    ∃ Ψ : Quotient ((hX.comp_fst (E' := G) (N := N)).flow.orbitRelOn
          ((⋃ p ∈ Prod.fst ⁻¹' {a}, (hX.comp_fst (E' := G) (N := N)).flow.unstableSet p) ∩
            ⋃ q ∈ Prod.fst ⁻¹' {b}, (hX.comp_fst (E' := G) (N := N)).flow.stableSet q)) ≃ₜ
        Quotient (hX.flow.orbitRelOn
          ((⋃ p ∈ ({a} : Set B), hX.flow.unstableSet p) ∩
            ⋃ q ∈ ({b} : Set B), hX.flow.stableSet q)) × N,
      (∀ (z : ↥((⋃ p ∈ Prod.fst ⁻¹' {a}, (hX.comp_fst (E' := G) (N := N)).flow.unstableSet p) ∩
            ⋃ q ∈ Prod.fst ⁻¹' {b}, (hX.comp_fst (E' := G) (N := N)).flow.stableSet q))
        (y : ↥((⋃ p ∈ ({a} : Set B), hX.flow.unstableSet p) ∩
          ⋃ q ∈ ({b} : Set B), hX.flow.stableSet q)),
        z.val.1 = y → (Ψ (Quotient.mk _ z)).1 = Quotient.mk _ y) ∧
        ∀ z, (Ψ (Quotient.mk _ z)).2 = z.val.2 := by
  -- The global trivialization of `B × N → B`.
  let e := (Homeomorph.refl (B × N)).toTrivialization (proj := Prod.fst) fun _ ↦ rfl
  have he (p : B × N) : e p = p := congrFun (Homeomorph.coe_toTrivialization _ _) p
  have ha : a ∈ e.baseSet := eq_univ_iff_forall.1 (Homeomorph.toTrivialization_baseSet _ _) a
  have hπ : MDifferentiable 𝓘(ℝ, E × G) 𝓘(ℝ, E) (Prod.fst : B × N → B) := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiable_fst
  have hYX (p : B × N) : mfderiv 𝓘(ℝ, E × G) 𝓘(ℝ, E) Prod.fst p
      (Manifold.prodVectorField X (0 : (z : N) → TangentSpace 𝓘(ℝ, G) z) p) = X p.1 := by
    rw [modelWithCornersSelf_prod, mfderiv_fst_apply (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, G)),
      Manifold.prodVectorField_fst]
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := hX.exists_orbitQuotient_homeomorph_prod
    (hX.comp_fst (E' := G) (N := N)) hπ hYX e
    (fun z t _ _ ↦ by rw [he, he, hX.flow_comp_fst_apply]) hiso ha hab
  refine ⟨Ψ.trans ((Homeomorph.refl _).prodCongr (e.preimageSingletonHomeomorph ha)),
    fun z y hzy ↦ hΨ₁ z y hzy, fun z ↦ ?_⟩
  -- The fibre coordinate of the source `(ε(y), n)` of the trajectory through `(y, n)` is `n`.
  have h := (hΨ₂ (Quotient.mk _ z)).trans ((hX.comp_fst (E' := G) (N := N)).trajectorySource_mk z)
  rw [hX.unstableEndpoint_comp_fst] at h
  simp only [Homeomorph.trans_apply, Homeomorph.coe_prodCongr, Prod.map_snd,
    Bundle.Trivialization.preimageSingletonHomeomorph_apply, he]
  rw [h]

end Prod

end IsBottAdaptedPseudoGradient

end TauCeti
