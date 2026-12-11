/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Stabilizer
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Transitive actions and orbit covers

Over an algebraically closed field, transitivity on rational points makes the geometric orbit
of a rational point the whole ambient scheme. If the ambient scheme is reduced, its orbit
immersion is an isomorphism. The orbit map to the original scheme is then a faithfully flat
morphism locally of finite presentation, and is smooth exactly when the scheme-theoretic
stabilizer is smooth. The acting group need not be reduced.

These statements transfer the orbit projection's scheme-theoretic properties to a homogeneous
variety. In particular they provide the cover needed to descend morphisms from the group to
the variety; a bijection on rational points alone would not provide such descent.

## References

* J. S. Milne, *Algebraic Groups* (2017), §7.c, Proposition 7.4, and §7.e,
  Propositions 7.11 and 7.15.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti.SchemeAction

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (Spec (.of k))) {X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]
  [LocallyOfFiniteType G.hom] [CompactSpace G.left] [LocallyOfFiniteType X.hom]
  (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)

/-- The full geometric orbit is the whole scheme exactly when every rational point is a
translate of the chosen point by a rational group point. No reducedness is required. -/
theorem orbit_eq_univ_iff :
    orbit G x = Set.univ ↔
      ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
        ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = y := by
  have : IsLocallyNoetherian X.left :=
    LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hf : LocallyOfFiniteType ((orbitMap G x).left ≫ X.hom) := by
    rw [Over.w]
    infer_instance
  rw [orbit_def, Set.range_eq_univ,
    (orbitMap G x).left.surjective_iff_forall_rationalPoint X.hom]
  constructor
  · intro h y
    obtain ⟨g, hg⟩ := h y.left (by simp)
    have hw : g ≫ G.hom = 𝟙 _ := by
      rw [← Over.w (orbitMap G x), ← Category.assoc, hg]
      simp
    let g' : 𝟙_ (Over (Spec (.of k))) ⟶ G := Over.homMk g hw
    refine ⟨g', Over.OverMorphism.ext ?_⟩
    exact (left_comp_orbitMap_left G x g').symm.trans hg
  · intro h y hy
    obtain ⟨g, hg⟩ := h (Over.homMk y (by simpa using hy))
    exact ⟨g.left, (left_comp_orbitMap_left G x g).trans (congrArg Over.Hom.left hg)⟩

/-- Rational transitivity makes the orbit morphism surjective on all scheme points,
including nonclosed points. -/
theorem surjective_orbitMap_of_transitive
    (h : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = y) :
    Surjective (orbitMap G x).left := by
  exact ⟨Set.range_eq_univ.mp (by rw [← orbit_def, (orbit_eq_univ_iff G x).mpr h])⟩

variable [CompactSpace X.left]

omit [IsAlgClosed k] in
/-- For a reduced scheme with a full geometric orbit, the actual orbit immersion is an
isomorphism of schemes. -/
theorem isIso_orbitι_of_orbit_eq_univ [IsReduced X.left] (h : orbit G x = Set.univ) :
    IsIso (orbitι G x) := by
  have : Surjective (orbitι G x) := ⟨Set.range_eq_univ.mp ((range_orbitι G x).trans h)⟩
  have : IsClosedImmersion (orbitι G x) :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [range_orbitι, h]; exact isClosed_univ)
  exact isIso_of_isClosedImmersion_of_surjective _

/-- A transitive orbit map onto a reduced finite-type scheme is flat, even for a nonreduced
acting group. Combined with surjectivity, this gives faithful flatness. -/
theorem flat_orbitMap_of_transitive [IsReduced X.left]
    (h : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = y) :
    Flat (orbitMap G x).left := by
  have := isIso_orbitι_of_orbit_eq_univ G x ((orbit_eq_univ_iff G x).mpr h)
  have : IsReduced (orbitScheme G x) := isReduced_of_isOpenImmersion (orbitι G x)
  have := flat_toOrbit_of_isAlgClosed G x
  rw [← toOrbit_ι]
  infer_instance

/-- For a transitive action on a reduced finite-type scheme, smoothness of the orbit map is
equivalent to smoothness of the scheme-theoretic stabilizer, in every characteristic. -/
theorem smooth_orbitMap_iff_of_transitive [IsReduced X.left]
    (h : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = y) :
    Smooth (orbitMap G x).left ↔ Smooth (stabilizer G x).hom := by
  have := isIso_orbitι_of_orbit_eq_univ G x ((orbit_eq_univ_iff G x).mpr h)
  have : IsReduced (orbitScheme G x) := isReduced_of_isOpenImmersion (orbitι G x)
  have := flat_toOrbit_of_isAlgClosed G x
  rw [← toOrbit_ι]
  constructor
  · intro hs
    have := hs
    have ht : Smooth ((toOrbit G x ≫ orbitι G x) ≫ inv (orbitι G x)) := inferInstance
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at ht
    exact (smooth_toOrbit_iff G x).mp ht
  · intro hs
    have := (smooth_toOrbit_iff G x).mpr hs
    infer_instance

end TauCeti.SchemeAction
