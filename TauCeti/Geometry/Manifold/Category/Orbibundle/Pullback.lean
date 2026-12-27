/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Category.Orbibundle
public import TauCeti.Geometry.Manifold.Groupoid.Functor
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Topology.VectorBundle.Pullback.InCoordinates

/-!
# Pullbacks of orbibundles along smooth functors

Let `K : D ⥤ C` be a `C^n` functor between categories whose objects and total arrows are
manifolds (`CategoryTheory.Functor.IsContMDiff`), for instance a smooth functor between proper
étale presentations of orbifolds, and let `ρ` be an orbibundle structure on a vector bundle `V`
over the objects of `C` (`TauCeti.Orbibundle`). The pullback `K*V` of `V` along the object map
of `K` has fibre `V (K x)` over `x`, and an arrow `a : x ⟶ y` of `D` acts on it through its image:

`a • v = K(a) • v,  for v ∈ V (K x)`.

This is again an orbibundle (`TauCeti.Orbibundle.pullback`). Identities and composites act
correctly because `K` preserves them, and the action is `C^n` in the total arrow because it is the
action of `ρ` composed with the map `K` induces on total arrows: in the preferred trivializations
of the pullback bundle, the action of `a` has the coordinates of the action of `K(a)` in those of
`V` (`ContinuousLinearMap.inCoordinates_pullback`).

Every arrow of `D` is kept, so at an object `x` the isotropy representation of the pullback is the
isotropy representation of `ρ` at `K x` restricted along `K : End x → End (K x)`
(`TauCeti.Orbibundle.isotropyRepresentation_pullback`). For instance, for the functor
`[*/Γ] ⥤ [*/Γ']` given by a homomorphism of finite groups `Γ →* Γ'`, an orbibundle on `[*/Γ']` is
a representation of `Γ'`, and its pullback is the restricted representation of `Γ`, which is in
general nontrivial although every element of `Γ` acts trivially on the single object.

The pullback `x ↦ s (K x)` of an invariant section `s` of `V` is an invariant section of the
pullback orbibundle (`TauCeti.Orbibundle.pullback_mem_invariantSections`), which gives the
pullback of invariant sections as a linear map
(`TauCeti.Orbibundle.invariantSectionsPullback`). For the tangent orbibundles of étale Lie
groupoids, the derivative of the object map of a smooth functor is equivariant from the tangent
orbibundle of `D` to the pullback of that of `C`
(`TauCeti.Orbibundle.tangent_act_map_comp_mfderiv`). Pullback along a smooth functor is the first
leg of the pullback of orbibundles along a generalized map, a span of smooth functors whose other
leg is an essential equivalence.

## Main definitions

* `TauCeti.Orbibundle.pullback`: the pullback of an orbibundle along a `C^n` functor.
* `TauCeti.Orbibundle.invariantSectionsPullback`: the pullback of invariant sections, as a linear
  map.

## Main results

* `TauCeti.Orbibundle.pullback_act`: an arrow acts on the pullback through its image.
* `TauCeti.Orbibundle.isotropyRepresentation_pullback`: the isotropy representations of the
  pullback are restrictions of those of `ρ`.
* `TauCeti.Orbibundle.pullback_mem_invariantSections`: invariant sections pull back to invariant
  sections.

## References

* I. Moerdijk and D. A. Pronk, *Orbifolds, sheaves and groupoids*, K-Theory 12 (1997), 3–21
  (pullbacks of sheaves and bundles along homomorphisms of étale groupoids).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge University Press,
  2007, Chapter 2 (orbifold vector bundles and their pullbacks).
-/

public section

noncomputable section

open Bundle CategoryTheory
open scoped Manifold ContDiff

namespace TauCeti

namespace Orbibundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H E' H' A G A' G' : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'}
  [NormedAddCommGroup A] [NormedSpace 𝕜 A] [TopologicalSpace G] {J : ModelWithCorners 𝕜 A G}
  [NormedAddCommGroup A'] [NormedSpace 𝕜 A'] [TopologicalSpace G']
  {J' : ModelWithCorners 𝕜 A' G'} {n : ℕ∞ω}
  {C : Type*} [Category C] [TopologicalSpace C] [ChartedSpace H C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace G (Quiver.Total C)]
  {D : Type*} [Category D] [TopologicalSpace D] [ChartedSpace H' D]
  [TopologicalSpace (Quiver.Total D)] [ChartedSpace G' (Quiver.Total D)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : C → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  (ρ : Orbibundle J n F V) {K : D ⥤ C} (hK : K.IsContMDiff I' I J' J n)

/-- The **pullback of an orbibundle** along a `C^n` functor `K : D ⥤ C`: the pullback of `V` along
the object map of `K`, on which an arrow `a` of `D` acts by the action of `K.map a`. -/
def pullback : Orbibundle J' n F (ContinuousMap.ofClass hK.objContMDiffMap *ᵖ V) where
  act a := ρ.act (K.map a)
  act_id x := by
    -- The fibres of the pullback are those of `V` along `K.obj`, so the identity of a pullback
    -- fibre is the identity of the corresponding fibre of `V`.
    have h : ρ.act (K.map (𝟙 x)) = ContinuousLinearMap.id 𝕜 (V (K.obj x)) := by
      rw [K.map_id, ρ.act_id]
    exact h
  act_comp a b := by
    have h : ρ.act (K.map (a ≫ b)) = (ρ.act (K.map b)).comp (ρ.act (K.map a)) := by
      rw [K.map_comp, ρ.act_comp]
    exact h
  contMDiffAt_inCoordinates_act b₀ := by
    simp only [ContinuousLinearMap.inCoordinates_pullback]
    -- The coordinates are those of the action of `ρ` along the map of total arrows of `K`.
    exact (ρ.contMDiffAt_inCoordinates_act (K.toPrefunctor.mapTotal b₀)).comp b₀
      (hK.contMDiff_mapTotal b₀)

/-- An arrow acts on the pullback orbibundle by the action of its image. -/
@[simp]
theorem pullback_act {x y : D} (a : x ⟶ y) : (ρ.pullback hK).act a = ρ.act (K.map a) :=
  (rfl)

/-- **The isotropy representations of a pullback.** At an object `x`, the isotropy
representation of the pullback orbibundle is the isotropy representation of `ρ` at `K x`,
restricted along the monoid homomorphism `End x →* End (K x)` given by `K`. -/
@[simp]
theorem isotropyRepresentation_pullback (x : D) :
    (ρ.pullback hK).isotropyRepresentation x =
      (ρ.isotropyRepresentation (K.obj x)).comp (K.mapEnd x) := by
  ext f v
  rw [isotropyRepresentation_apply, pullback_act]
  -- The right side is an isotropy representation of `ρ`, applied on the fibre `V (K.obj x)` of
  -- which the pullback fibre is a synonym, so it is unfolded as a term.
  exact (ρ.isotropyRepresentation_apply (K.obj x) (K.mapEnd x f) v).symm

/-- **Invariant sections pull back to invariant sections.** If `s` is an invariant section of `V`,
then its pullback `x ↦ s (K x)` is an invariant section of the pullback orbibundle. -/
theorem pullback_mem_invariantSections {s : ContMDiffSection I F n V}
    (hs : s ∈ ρ.invariantSections I) :
    s.pullback hK.objContMDiffMap ∈ (ρ.pullback hK).invariantSections I' :=
  -- The pulled-back section is a section of a synonym of `V` along `K.obj`, so its values are
  -- unfolded by `pullback_apply` as terms.
  (ρ.pullback hK).mem_invariantSections_iff.2 fun x y a ↦
    (congrArg (ρ.act (K.map a)) (s.pullback_apply hK.objContMDiffMap x)).trans
      ((ρ.mem_invariantSections_iff.1 hs (K.map a)).trans
        (s.pullback_apply hK.objContMDiffMap y).symm)

/-- The pullback of invariant sections along a `C^n` functor, as a linear map from the invariant
sections of `ρ` to those of its pullback. -/
def invariantSectionsPullback :
    ρ.invariantSections I →ₗ[𝕜] (ρ.pullback hK).invariantSections I' :=
  (ContMDiffSection.pullbackLinearMap I F n V hK.objContMDiffMap).restrict
    fun _ hs ↦ by simpa using ρ.pullback_mem_invariantSections hK hs

-- Normalize the continuous-map coercion in the implicit pullback-bundle type, as for
-- `ContMDiffSection.pullback_apply`.
/-- The pullback of an invariant section is its pullback as a section. -/
@[simp]
theorem coe_invariantSectionsPullback_apply (s : ρ.invariantSections I) :
    dsimp% only [ContinuousMap.coe_ofClass]
      ((ρ.invariantSectionsPullback hK s : ContMDiffSection I' F n
        (ContinuousMap.ofClass hK.objContMDiffMap *ᵖ V)) =
        (s : ContMDiffSection I F n V).pullback hK.objContMDiffMap) := by
  -- The restricted linear map applies `ContMDiffSection.pullbackLinearMap` to the underlying
  -- section.
  exact ContMDiffSection.pullbackLinearMap_apply hK.objContMDiffMap (s : ContMDiffSection I F n V)

end Orbibundle

end TauCeti
