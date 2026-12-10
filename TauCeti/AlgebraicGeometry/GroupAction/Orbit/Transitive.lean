/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Stabilizer
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Equivariance
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Orbit maps of homogeneous varieties

Let a finite-type group scheme act on a finite-type scheme over an algebraically closed field.
Transitivity on rational points detects whether the geometric orbit contains every point of
the underlying topological space. If the action is transitive on rational points and the
acted-on scheme is reduced, its orbit immersion is an isomorphism and the orbit map to
the original scheme is faithfully flat and locally of finite presentation.
This supplies the covering map needed to identify a homogeneous variety with the fppf
quotient by its scheme-theoretic stabilizer.

When the action is transitive on rational points and the acted-on scheme is reduced,
the orbit map is smooth exactly when that stabilizer is smooth. Reducedness of the
acted-on scheme matters: on a nonreduced scheme the orbit subscheme can contain every
point, and hence every rational point, yet be a proper closed subscheme of a nontrivial
infinitesimal thickening, so `orbitι` need not be an isomorphism. No connectedness,
affineness, separatedness, projectivity or reducedness hypothesis on the acting group is
needed here.

## References

* J. S. Milne, *Algebraic Groups* (2017), §7.c, Proposition 7.4(a) (orbit identification
  and faithful flatness); §7.e, Propositions 7.11 and 7.15 (quotients and smoothness).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

namespace TauCeti.SchemeAction

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (Spec (.of k))) {X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]
  [LocallyOfFiniteType G.hom] [CompactSpace G.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)

/-- A geometric orbit contains every point of the underlying topological space exactly when
every rational point is a translate of its base point. This compares all scheme points, including
nonclosed ones, with rational transitivity and does not require reducedness. -/
theorem orbit_eq_univ_iff :
    orbit G x = Set.univ ↔
      ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X, ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = y := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  rw [(isConstructible_orbit G x).eq_iff_forall_rationalPoint X.hom
    Topology.IsConstructible.univ]
  constructor
  · intro h y
    exact (left_apply_mem_orbit_iff G x y (IsLocalRing.closedPoint k)).mp
      ((h y.left (Over.w y)).mpr (Set.mem_univ _))
  · intro h p hp
    let y : 𝟙_ (Over (Spec (.of k))) ⟶ X := Over.homMk p hp
    exact iff_of_true ((left_apply_mem_orbit_iff G x y (IsLocalRing.closedPoint k)).mpr
      (h y)) (Set.mem_univ _)

/-- Rational transitivity makes the orbit map surjective on all scheme points. -/
theorem surjective_orbitMap_of_transitive
    (h : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = y) :
    Surjective (orbitMap G x).left := by
  constructor
  exact Set.range_eq_univ.mp ((orbit_def G x).symm.trans ((orbit_eq_univ_iff G x).mpr h))

/-- For a reduced homogeneous scheme, the canonical orbit immersion is an isomorphism
of schemes, rather than merely a bijection on rational points. -/
theorem isIso_orbitι_of_transitive [IsReduced X.left]
    (h : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = y) :
    IsIso (orbitι G x) := by
  have hrange : Set.range (orbitι G x) = Set.univ := by
    rw [range_orbitι, (orbit_eq_univ_iff G x).mpr h]
  have : Surjective (orbitι G x) := ⟨Set.range_eq_univ.mp hrange⟩
  have : IsClosedImmersion (orbitι G x) :=
    IsClosedImmersion.of_isPreimmersion _ (hrange ▸ isClosed_univ)
  exact isIso_of_isClosedImmersion_of_surjective _

/-- The orbit map to a reduced homogeneous scheme is flat.
Together with surjectivity and local finite presentation, it is
an fppf cover of the original scheme. -/
theorem flat_orbitMap_of_transitive [IsReduced X.left]
    (h : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = y) :
    Flat (orbitMap G x).left := by
  have := isIso_orbitι_of_transitive G x h
  have : IsReduced (orbitScheme G x) := isReduced_of_isOpenImmersion (orbitι G x)
  have : JacobsonSpace (orbitScheme G x) :=
    LocallyOfFiniteType.jacobsonSpace (orbitToBase G x)
  have : IsLocallyNoetherian (orbitScheme G x) :=
    LocallyOfFiniteType.isLocallyNoetherian (orbitToBase G x)
  have : Flat (toOrbit G x) :=
    (toOrbit G x).flat_of_transitive_closedPoints_of_finiteType
      (fun g ↦ (Over.forget _).mapIso (leftTranslation g)) (orbitTranslation G x)
      (fun g ↦ (toOrbit_orbitTranslation_hom G x g).symm)
      (fun _ _ hy hz ↦ exists_orbitTranslation_eq G x hy hz)
  rw [← toOrbit_ι]
  infer_instance

/-- On a reduced homogeneous scheme, the orbit map is smooth exactly when its actual
scheme-theoretic stabilizer is smooth. In particular,
rational transitivity alone does not discard infinitesimal stabilizers. -/
theorem smooth_orbitMap_iff_of_transitive [IsReduced X.left]
    (h : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = y) :
    Smooth (orbitMap G x).left ↔ Smooth (stabilizer G x).hom := by
  have := isIso_orbitι_of_transitive G x h
  rw [← toOrbit_ι, MorphismProperty.cancel_right_of_respectsIso (P := @Smooth)]
  refine ⟨smooth_stabilizer_of_smooth_toOrbit G x, fun hs ↦ ?_⟩
  let := hs
  have hf := flat_orbitMap_of_transitive G x h
  rw [← toOrbit_ι, MorphismProperty.cancel_right_of_respectsIso (P := @Flat)] at hf
  let := hf
  have hp : Smooth (fst G (stabilizer G x)).left := by
    rw [Over.fst_left]
    infer_instance
  exact MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact
    (isPullback_toOrbit_rightMul G x) hp

end TauCeti.SchemeAction
