/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Dimension
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Stabilizer.TwistedInertia
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer
import TauCeti.AlgebraicGeometry.Fibers.TotalDimension
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.Topology.KrullDimension.Basic

/-!
# The dimension of the twisted inertia of a group action

Let an algebraic group `G` over a field act on a scheme `X` of finite type, and let `φ` be an
equivariant endomorphism of `X`. The twisted inertia (`TauCeti.twistedInertia`) is the scheme of
pairs `(g, x)` with `g • x = φ x`. This file bounds its dimension by the dimension of `G`.

Let `x` be a rational point of `X`, and let `T` be the fiber of its orbit morphism over `φ x`, the
scheme of elements `u` with `u • x = φ x`. Over the orbit of `x` each fiber of the projection
`(g, y) ↦ y` has the dimension of `T` (`TauCeti.twistedInertia.isPullback_orbitMap`). The scheme `T`
is empty or a torsor under the stabilizer of `x`, and the dimensions of the orbit and of the
stabilizer add up to the dimension of `G`. So the twisted inertia has dimension at most `dim G` if
the orbits of rational points cover the image of its projection.

For the conjugation action and `φ x = x ^ q` this is the argument of Fargues and Scholze. They
restrict `x` to the unipotent elements, and there the orbits are the unipotent conjugacy classes.
This restriction is not in this file.

## Main declarations

* `TauCeti.locallyOfFiniteType_twistedInertia`: the twisted inertia is locally of finite type over
  each base scheme, if `G` and `X` are.
* `TauCeti.topologicalKrullDim_twistedInertia_le`: its dimension is at most the dimension of `G` if
  orbits of rational points cover the image of the projection.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.1.4.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ModObj
open _root_.AlgebraicGeometry

namespace TauCeti

open SchemeAction

universe u

/-- The twisted inertia is locally of finite type over the base when the acting monoid and the
scheme are. -/
instance locallyOfFiniteType_twistedInertia {S : Scheme.{u}} (G : Over S) {X : Over S} [MonObj G]
    [ModObj G X] (φ : X ⟶ X) [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom] :
    LocallyOfFiniteType (twistedInertia G φ).hom := by
  have hd : LocallyOfFiniteType (prod.lift (𝟙 X) (𝟙 X)).left :=
    Over.locallyOfFiniteType_left _
  have he : LocallyOfFiniteType (equalizer.ι γ[G,X] (snd G X ≫ φ)).left :=
    MorphismProperty.of_isPullback
      ((isPullback_equalizer_prod γ[G,X] (snd G X ≫ φ)).map (Over.forget _)).flip hd
  have : LocallyOfFiniteType (G ⊗ X).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  rw [← Over.w (twistedInertia.incl G φ), ← twistedInertia.isoEqualizer_hom_ι, Over.comp_left]
  infer_instance

variable {k : Type u} [Field k] (G : Over (Spec (.of k))) {X : Over (Spec (.of k))}
  [GrpObj G] [ModObj G X] [LocallyOfFiniteType G.hom] [CompactSpace G.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left]

/-- **The dimension of the twisted inertia.** Let an algebraic group `G` over a field act on a
scheme `X` of finite type, and let `φ` be an equivariant endomorphism of `X`. If the orbits of some
rational points of `X` contain each point `p` such that some `g` sends `p` to `φ p`, then the scheme
of pairs `(g, p)` with `g • p = φ p` has dimension at most the dimension of `G`. -/
theorem topologicalKrullDim_twistedInertia_le (φ : X ⟶ X) [IsModHom G φ] {I : Type*}
    (x : I → (𝟙_ (Over (Spec (.of k))) ⟶ X))
    (hx : ∀ p ∈ Set.range (twistedInertia.toSpace G φ).left, ∃ i, p ∈ orbit G (x i)) :
    topologicalKrullDim (twistedInertia G φ).left ≤ topologicalKrullDim G.left := by
  let : G.left.Over (Spec (.of k)) := ⟨G.hom⟩
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  let : (twistedInertia G φ).left.Over (Spec (.of k)) := ⟨(twistedInertia G φ).hom⟩
  have : LocallyOfFiniteType (G.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType G.hom›
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : LocallyOfFiniteType ((twistedInertia G φ).left ↘ Spec (.of k)) :=
    locallyOfFiniteType_twistedInertia G φ
  have : (twistedInertia.toSpace G φ).left.IsOver (Spec (.of k)) := ⟨Over.w _⟩
  rw [(twistedInertia.toSpace G φ).left.topologicalKrullDim_eq_iSup_height_add_fiber k]
  refine iSup_le fun p ↦ ?_
  by_cases hp : p ∈ Set.range (twistedInertia.toSpace G φ).left
  · obtain ⟨i, hi⟩ := hx p hp
    have : (orbitMap G (x i)).left.IsOver (Spec (.of k)) := ⟨Over.w _⟩
    rw [(orbitMap G (x i)).left.topologicalKrullDim_eq_iSup_height_add_fiber k]
    refine le_trans ?_ (le_iSup (fun p : X.left ↦ (Order.height p : WithBot ℕ∞) +
      topologicalKrullDim ((orbitMap G (x i)).left.fiber p)) p)
    refine add_le_add_right ?_ _
    rw [topologicalKrullDim_fiber_orbitMap_of_mem G (x i) hi]
    obtain ⟨g, rfl⟩ := (mem_orbit G (x i) p).mp hi
    have hs : IsPullback (twistedInertia.ofOrbit G φ (x i)).left
        (fst G (orbitFiber G (x i) (x i ≫ φ))).left (twistedInertia.toSpace G φ).left
        (orbitMap G (x i)).left := by
      simpa only [Over.forget_obj, Over.forget_map] using
        (twistedInertia.isPullback_orbitMap G φ (x i)).map (Over.forget _)
    have : LocallyOfFiniteType (twistedInertia.toSpace G φ).left :=
      Over.locallyOfFiniteType_left _
    rw [← TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_of_isPullback hs g, Over.fst_left,
      TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_pullback_fst_of_field]
    exact topologicalKrullDim_orbitFiber_le G _ _
  · have : IsEmpty ((twistedInertia.toSpace G φ).left.fiber p) := by
      refine ((twistedInertia.toSpace G φ).left.fiberHomeo p).toEquiv.isEmpty_congr.mpr ?_
      exact ⟨fun y ↦ hp ⟨y.val, y.property⟩⟩
    rw [topologicalKrullDim_eq_bot_iff.mpr this, WithBot.add_bot]
    exact bot_le

end TauCeti
