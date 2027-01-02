/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Dimension
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Stabilizer.TwistedInertia
import TauCeti.AlgebraicGeometry.Fibers.TotalDimension
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# The dimension of the twisted inertia of a group action

Let a group scheme `G` locally of finite type over a field act on a scheme `X` locally of finite
type, and let `φ` be an endomorphism of `X`. The twisted inertia (`TauCeti.twistedInertia`) is the
scheme of pairs `(g, x)` with `g • x = φ x`. Its dimension is at most that of `G` when the orbits
of rational points cover the image of the projection `(g, x) ↦ x`.

Both dimensions are computed point by point. For a morphism to `X`, the dimension of the source is
the supremum of `height p + dim (fiber over p)` over the points `p` of `X`. Apply this to the
projection `(g, y) ↦ y` of the twisted inertia and to the orbit morphism of a rational point `x`.
Let `p` be in the orbit of `x`. The fiber of the orbit morphism over `p` has the dimension of the
stabilizer of `x`. The fiber of the projection over `p` is, after a field extension, a fiber of the
orbit morphism (`TauCeti.twistedInertia.isPullback_ofOrbitPair`), so it has at most this dimension.
Hence the twisted inertia has dimension at most `dim G` if the orbits of rational points cover the
image of its projection. The endomorphism `φ` need not be equivariant.

For the conjugation action and `φ x = x ^ q` this is the argument of Fargues and Scholze. They
restrict `x` to the unipotent elements, and there the orbits are the unipotent conjugacy classes.
This restriction is not in this file.

## Main declarations

* `TauCeti.locallyOfFiniteType_twistedInertia`: the twisted inertia is locally of finite type over
  each base scheme, if `G` and `X` are.
* `TauCeti.topologicalKrullDim_twistedInertia_le`: its dimension is at most the dimension of `G` if
  orbits of rational points cover the image of the projection.
* `TauCeti.topologicalKrullDim_twistedInertia_le_of_geometricPoint`: the same bound, with the
  hypothesis on the orbits stated for points with values in algebraically closed fields.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.1.4.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ModObj Opposite
open _root_.AlgebraicGeometry

namespace TauCeti

open SchemeAction

universe u

/-- The twisted inertia is locally of finite type over the base when the acting monoid and the
scheme are. -/
instance locallyOfFiniteType_twistedInertia {S : Scheme.{u}} (G : Over S) {X : Over S} [MonObj G]
    [ModObj G X] (φ : X ⟶ X) [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom] :
    LocallyOfFiniteType (twistedInertia G φ).hom := by
  have he : LocallyOfFiniteType (equalizer.ι γ[G,X] (snd G X ≫ φ)).left := by
    rw [← Over.forget_map, ← equalizerComparison_comp_π _ _ (Over.forget S)]
    infer_instance
  have : LocallyOfFiniteType (G ⊗ X).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  rw [← Over.w (twistedInertia.incl G φ), ← twistedInertia.isoEqualizer_hom_ι, Over.comp_left]
  infer_instance

variable {k : Type u} [Field k] (G : Over (Spec (.of k))) {X : Over (Spec (.of k))}
  [GrpObj G] [ModObj G X] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom]

/-- **The dimension of the twisted inertia.** Let a group scheme `G` locally of finite
type over a field act on a scheme `X` locally of finite type, and let `φ` be an endomorphism of `X`.
If the orbits of some rational points of `X` contain the image of the projection `(g, p) ↦ p` of the
twisted inertia, then the scheme of pairs `(g, p)` with `g • p = φ p` has dimension at most the
dimension of `G`. -/
theorem topologicalKrullDim_twistedInertia_le (φ : X ⟶ X) {I : Type*}
    (x : I → (𝟙_ (Over (Spec (.of k))) ⟶ X))
    (hx : ∀ p ∈ Set.range (twistedInertia.toSpace G φ).left, ∃ i, p ∈ orbit G (x i)) :
    topologicalKrullDim (twistedInertia G φ).left ≤ topologicalKrullDim G.left := by
  have : LocallyOfFiniteType (G.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType G.hom›
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : LocallyOfFiniteType ((twistedInertia G φ).left ↘ Spec (.of k)) :=
    locallyOfFiniteType_twistedInertia G φ
  rw [(twistedInertia.toSpace G φ).left.topologicalKrullDim_eq_iSup_height_add_fiber k]
  refine iSup_le fun p ↦ ?_
  by_cases hp : p ∈ Set.range (twistedInertia.toSpace G φ).left
  · obtain ⟨i, hi⟩ := hx p hp
    rw [(orbitMap G (x i)).left.topologicalKrullDim_eq_iSup_height_add_fiber k]
    refine le_iSup_of_le p (add_le_add_right ?_ _)
    obtain ⟨g, rfl⟩ := (mem_orbit G (x i) p).mp hi
    rw [topologicalKrullDim_fiber_orbitMap G (x i) g]
    have hs : IsPullback (twistedInertia.ofOrbitPair G φ (x i)).left
        (pullback.snd (orbitMap G (x i)) (orbitMap G (x i) ≫ φ)).left
        (twistedInertia.toSpace G φ).left (orbitMap G (x i)).left := by
      simpa only [Over.forget_obj, Over.forget_map] using
        (twistedInertia.isPullback_ofOrbitPair G φ (x i)).map (Over.forget _)
    have ho : IsPullback (pullback.fst (orbitMap G (x i)) (orbitMap G (x i) ≫ φ)).left
        (pullback.snd (orbitMap G (x i)) (orbitMap G (x i) ≫ φ)).left (orbitMap G (x i)).left
        (orbitMap G (x i) ≫ φ).left := by
      simpa only [Over.forget_obj, Over.forget_map] using
        (IsPullback.of_hasPullback (orbitMap G (x i)) (orbitMap G (x i) ≫ φ)).map (Over.forget _)
    have : LocallyOfFiniteType (twistedInertia.toSpace G φ).left :=
      (twistedInertia.toSpace G φ).left.locallyOfFiniteType_of_isOver (Spec (.of k))
    rw [← TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_of_isPullback hs g,
      TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_of_isPullback ho g]
    exact topologicalKrullDim_fiber_orbitMap_le G (x i) _
  · rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_eq_bot_of_notMem_range
      (twistedInertia.toSpace G φ).left hp, WithBot.add_bot]
    exact bot_le

/-- **The dimension of the twisted inertia, by geometric points.** In
`TauCeti.topologicalKrullDim_twistedInertia_le` it is sufficient to examine points with values in
algebraically closed fields `E`: if `g • p = φ p` for `E`-points `g` and `p`, then `p` must be a
translate by `G(E)` of one of the rational points `x i`. -/
theorem topologicalKrullDim_twistedInertia_le_of_geometricPoint (φ : X ⟶ X) {I : Type*}
    (x : I → (𝟙_ (Over (Spec (.of k))) ⟶ X))
    (hx : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra k E]
      (g : (algSpec (.of k)).obj (op (CommAlgCat.of k E)) ⟶ G)
      (p : (algSpec (.of k)).obj (op (CommAlgCat.of k E)) ⟶ X), g • p = p ≫ φ →
        ∃ (i : I) (a : (algSpec (.of k)).obj (op (CommAlgCat.of k E)) ⟶ G),
          a • (toUnit _ ≫ x i) = p) :
    topologicalKrullDim (twistedInertia G φ).left ≤ topologicalKrullDim G.left := by
  refine topologicalKrullDim_twistedInertia_le G φ x ?_
  rintro _ ⟨t, rfl⟩
  -- The geometric point over `t` is a point with values in an algebraically closed `k`-algebra.
  let E := AlgebraicClosure ((twistedInertia G φ).left.residueField t)
  let b : Spec (.of E) ⟶ (twistedInertia G φ).left :=
    (twistedInertia G φ).left.fromSpecAlgebraicClosure t
  let := (Spec.preimage (b ≫ (twistedInertia G φ).hom)).hom.toAlgebra
  let c : (algSpec (.of k)).obj (op (CommAlgCat.of k E)) ⟶ twistedInertia G φ :=
    Over.homMk b (by
      -- `algebraMap k E` is by definition the homomorphism of the algebra structure chosen above.
      rw [algSpec_obj_hom]
      exact (Spec.map_preimage _).symm)
  obtain ⟨i, a, ha⟩ := hx E (c ≫ twistedInertia.toGroup G φ) (c ≫ twistedInertia.toSpace G φ)
    (twistedInertia.comp_toGroup_smul G φ c)
  rw [← comp_orbitMap] at ha
  let z : Spec (.of E) := (⊥ : PrimeSpectrum E)
  have hz : b z = t := (twistedInertia G φ).left.fromSpecAlgebraicClosure_apply t z
  -- At `z`, the equation `ha` in `Over (Spec k)` is the required equation by `Over.comp_left` and
  -- `Scheme.Hom.comp_apply`, which hold by definition.
  have h : (orbitMap G (x i)).left (a.left z) = (twistedInertia.toSpace G φ).left (b z) :=
    congr($(congrArg CommaMorphism.left ha) z)
  exact ⟨i, (mem_orbit G (x i) _).mpr ⟨a.left z, h.trans (by rw [hz])⟩⟩

end TauCeti
