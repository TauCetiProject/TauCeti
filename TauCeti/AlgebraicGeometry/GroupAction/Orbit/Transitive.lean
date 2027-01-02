/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Fppf
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Stabilizer.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Transitive actions and orbit covers

Let `G` be a group scheme of finite type over an algebraically closed field acting on a
scheme `X` locally of finite type. Transitivity on rational points makes the geometric orbit
of a rational point the whole ambient scheme. If `X` is moreover reduced and of finite type,
its orbit immersion is an isomorphism. The orbit map to the original scheme is then a
faithfully flat morphism locally of finite presentation, and is smooth exactly when the
scheme-theoretic stabilizer is smooth. The acting group need not be reduced.

These statements transfer the orbit projection's scheme-theoretic properties to a homogeneous
variety. In particular they provide the cover needed to descend morphisms from the group to
the variety; a bijection on rational points alone would not provide such descent: the orbit
map induces a locally surjective map of fppf sheaves of points
(`TauCeti.SchemeAction.isLocallySurjective_pointsSheafFunctor_map_orbitMap`).

For an arbitrary group scheme acting on a connected scheme locally of finite type, it is enough
that the orbits of all rational points are open: then there is only one orbit
(`TauCeti.SchemeAction.orbit_eq_univ_of_forall_isOpen`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §7.c, Proposition 7.4, and §7.e,
  Propositions 7.11 and 7.15.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti.SchemeAction

universe u

/-- **Open orbits fill a connected scheme.** Let a group scheme `G` over an algebraically closed
field `k` act on a connected scheme `X` locally of finite type over `k`. If the geometric orbit of
every rational point of `X` is open, then the geometric orbit of each rational point is all
of `X`. -/
theorem orbit_eq_univ_of_forall_isOpen {k : Type u} [Field k] [IsAlgClosed k]
    (G : Over (Spec (.of k))) {X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]
    [LocallyOfFiniteType X.hom] [PreconnectedSpace X.left]
    (h : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X, IsOpen (orbit G y))
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) : orbit G x = Set.univ := by
  -- The orbits disjoint from that of `x` cover its complement, since every nonempty closed subset
  -- of `X` contains a rational point and orbits which meet are equal.
  let W : Set X.left := ⋃ (y) (_ : Disjoint (orbit G x) (orbit G y)), orbit G y
  have hW : IsOpen W := isOpen_iUnion fun y ↦ isOpen_iUnion fun _ ↦ h y
  have hcover : orbit G x ∪ W = Set.univ := by
    by_contra hne
    obtain ⟨z, hz, hzC⟩ := ((h x).union hW).isClosed_compl.isLocallyClosed.exists_rationalPoint_mem
      X.hom (Set.nonempty_compl.2 hne)
    let y : 𝟙_ (Over (Spec (.of k))) ⟶ X := Over.homMk z hz
    have hy : z (IsLocalRing.closedPoint k) ∈ orbit G y := left_apply_mem_orbit G y _
    by_cases hd : Disjoint (orbit G x) (orbit G y)
    · exact hzC (Or.inr (Set.mem_iUnion₂.2 ⟨y, hd, hy⟩))
    · have hxy : orbit G x = orbit G y :=
        orbit_eq_orbit_of_nonempty_inter G x y (Set.not_disjoint_iff_nonempty_inter.1 hd)
      exact hzC (Or.inl (hxy ▸ hy))
  have hclopen : IsClopen (orbit G x) := isClopen_of_disjoint_cover_open hcover.ge (h x) hW
    (Set.disjoint_iUnion₂_right.2 fun _ hd ↦ hd)
  exact hclopen.eq_univ ⟨_, left_apply_mem_orbit G x (IsLocalRing.closedPoint k)⟩

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (Spec (.of k))) {X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]
  [LocallyOfFiniteType G.hom] [CompactSpace G.left] [LocallyOfFiniteType X.hom]
  (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)

/-- For a finite-type group acting on a scheme locally of finite type, the full geometric orbit
is the whole scheme exactly when every rational point is a translate of the chosen point by a
rational group point. No reducedness is required. -/
theorem orbit_eq_univ_iff :
    orbit G x = Set.univ ↔
      ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
        ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = y := by
  constructor
  · exact fun h y ↦
      (left_apply_mem_orbit_iff G x y (IsLocalRing.closedPoint k)).mp (h ▸ Set.mem_univ _)
  · intro h
    have : IsLocallyNoetherian X.left :=
      LocallyOfFiniteType.isLocallyNoetherian X.hom
    have hf : LocallyOfFiniteType ((orbitMap G x).left ≫ X.hom) := by
      rw [Over.w]
      infer_instance
    rw [orbit_def, Set.range_eq_univ,
      (orbitMap G x).left.surjective_iff_forall_rationalPoint X.hom]
    intro y hy
    obtain ⟨g, hg⟩ := h (Over.homMk y (by simpa using hy))
    exact ⟨g.left, (left_comp_orbitMap_left G x g).trans (congrArg Over.Hom.left hg)⟩

/-- For a finite-type group acting on a scheme locally of finite type, rational transitivity
makes the orbit morphism surjective on all scheme points, including nonclosed points. -/
theorem surjective_orbitMap_of_transitive
    (h : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = y) :
    Surjective (orbitMap G x).left := by
  exact ⟨Set.range_eq_univ.mp (by rw [← orbit_def, (orbit_eq_univ_iff G x).mpr h])⟩

variable [CompactSpace X.left]

omit [IsAlgClosed k] in
/-- For a finite-type group acting on a reduced finite-type scheme with a full geometric orbit,
the actual orbit immersion is an isomorphism of schemes. -/
theorem isIso_orbitι_of_orbit_eq_univ [IsReduced X.left] (h : orbit G x = Set.univ) :
    IsIso (orbitι G x) := by
  have : Surjective (orbitι G x) := ⟨Set.range_eq_univ.mp ((range_orbitι G x).trans h)⟩
  have : IsClosedImmersion (orbitι G x) :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [range_orbitι, h]; exact isClosed_univ)
  exact isIso_of_isClosedImmersion_of_surjective _

/-- For a transitive action of a finite-type group on a reduced finite-type scheme, the orbit
immersion of a rational point is an isomorphism of schemes. -/
theorem isIso_orbitι_of_transitive [IsReduced X.left]
    (h : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = y) :
    IsIso (orbitι G x) :=
  isIso_orbitι_of_orbit_eq_univ G x ((orbit_eq_univ_iff G x).mpr h)

/-- For a transitive action of a finite-type group on a reduced finite-type scheme, the
projection from the group onto the orbit scheme is flat, even for a nonreduced acting group. -/
theorem flat_toOrbit_of_transitive [IsReduced X.left]
    (h : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = y) :
    Flat (toOrbit G x) := by
  have := isIso_orbitι_of_transitive G x h
  have : IsReduced (orbitScheme G x) := isReduced_of_isOpenImmersion (orbitι G x)
  exact flat_toOrbit_of_isAlgClosed G x

/-- For a transitive action of a finite-type group, the orbit map onto a reduced finite-type
scheme is flat, even for a nonreduced acting group. Combined with surjectivity, this gives
faithful flatness. -/
theorem flat_orbitMap_of_transitive [IsReduced X.left]
    (h : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = y) :
    Flat (orbitMap G x).left := by
  have := isIso_orbitι_of_transitive G x h
  have := flat_toOrbit_of_transitive G x h
  rw [← toOrbit_ι]
  infer_instance

/-- For a transitive action of a finite-type group on a reduced finite-type scheme, smoothness
of the orbit map is equivalent to smoothness of the scheme-theoretic stabilizer, in every
characteristic. -/
theorem smooth_orbitMap_iff_of_transitive [IsReduced X.left]
    (h : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = y) :
    Smooth (orbitMap G x).left ↔ Smooth (stabilizer G x).hom := by
  have := isIso_orbitι_of_transitive G x h
  have := flat_toOrbit_of_transitive G x h
  rw [← toOrbit_ι, ← smooth_toOrbit_iff G x]
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using
    (inferInstance : Smooth ((toOrbit G x ≫ orbitι G x) ≫ inv (orbitι G x)))

omit [CompactSpace X.left] in
/-- **Transitive orbit maps are fppf covers.** For a finite-type group acting transitively on the
rational points of a reduced finite-type scheme over an algebraically closed field, every
`A`-valued point of the scheme lifts along the orbit map after an fppf cover of `Spec A`. -/
theorem isLocallySurjective_pointsSheafFunctor_map_orbitMap [IsReduced X.left]
    (h : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = y) :
    Sheaf.IsLocallySurjective ((CommAlgCat.pointsSheafFunctor k).map (orbitMap G x)) := by
  have := surjective_orbitMap_of_transitive G x h
  have : CompactSpace X.left :=
    Function.Surjective.compactSpace (orbitMap G x).left.continuous (orbitMap G x).left.surjective
  have := flat_orbitMap_of_transitive G x h
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  -- Over the noetherian scheme `X`, finite type gives finite presentation.
  infer_instance

end TauCeti.SchemeAction
