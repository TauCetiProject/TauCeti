/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Equivariant
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Stabilizer
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Transitive

/-!
# Homogeneous varieties are quotients by stabilizers

Let `G = Spec H` be an affine group scheme of finite type over an algebraically closed field `k`,
acting on a reduced scheme `X` of finite type over `k`, and let `x` be a rational point of `X`.
Suppose that `G(k)` acts transitively on the rational points of `X`. Then the orbit map
`G ⟶ X`, `g ↦ g • x`, exhibits `X` as representing the fppf homogeneous quotient `G/N`, where
`N` is the scheme-theoretic stabilizer of `x`, cut out by
`TauCeti.SchemeAction.stabilizerHopfIdeal H x`
(`TauCeti.SchemeAction.fppfHomogeneousQuotientStabilizerIso`). Under this identification the
quotient projection is the orbit map, and the given action of `G` on `X` is the action of `G` on
the quotient `G/N`, so the identification is `G`-equivariant.

The proof applies the recognition criterion
`CommHopfAlgCat.fppfHomogeneousQuotientIsoPointsSheaf`. The fibres of the orbit map on points
with values in every `k`-algebra are the left cosets of `N`, by the definition of the
scheme-theoretic stabilizer. The orbit map is an fppf cover, so its map of sheaves of points is
locally surjective (`TauCeti.SchemeAction.isLocallySurjective_pointsSheafFunctor_map_orbitMap`).
The isomorphism is constructed from the universal property of the quotient, not by upgrading a
bijection on rational points.

The instances `LocallyOfFiniteType` and `CompactSpace` of `Spec H` are not found through
`Scheme.asOver`, so they are supplied explicitly by `inferInstanceAs`.

Neither `G` nor `N` need be reduced: no smoothness hypothesis on the stabilizer is needed.
Smoothness of `X`, as for a homogeneous variety, in particular supplies its reducedness.

## Main declarations

* `TauCeti.SchemeAction.fppfHomogeneousQuotientStabilizerIso`: **`X` represents `G/N`**.
* `TauCeti.SchemeAction.fppfHomogeneousQuotientStabilizerIso_hom`: it is the recognition
  isomorphism for the orbit map.
* `TauCeti.SchemeAction.representedQuotientProjection_fppfHomogeneousQuotientStabilizerIso`: the
  quotient projection `G ⟶ X` is the orbit map.
* `TauCeti.SchemeAction.modObj_eq_representedQuotientModObj`: the action of `G` on `X` is the
  action on the quotient `G/N`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §7.e, Propositions 7.11 and 7.15, and Proposition 5.22.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace TauCeti.SchemeAction

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] (H : _root_.CommHopfAlgCat.{u} k)
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [ModObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X]
  [LocallyOfFiniteType X.hom] [IsReduced X.left]
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
  (htrans : ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X,
    ∃ g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)), g • x = y)

/-- **Homogeneous orbit comparison.** For a finite-type group `G = Spec H` acting transitively on
the rational points of a reduced finite-type scheme `X` over an algebraically closed field, the
orbit map of a rational point `x` identifies the fppf homogeneous quotient `G/N` by the
scheme-theoretic stabilizer `N` of `x` with the sheaf of points of `X`. -/
noncomputable def fppfHomogeneousQuotientStabilizerIso :
    _root_.CommHopfAlgCat.fppfHomogeneousQuotient H (stabilizerHopfIdeal H x) ≅
      CommAlgCat.pointsSheaf X :=
  @_root_.CommHopfAlgCat.fppfHomogeneousQuotientIsoPointsSheaf _ _ H _ _
    (orbitMap ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) x)
    (mapMulEquiv_mul_comp_orbitMap H x)
    (@isLocallySurjective_pointsSheafFunctor_map_orbitMap _ _ _ _ _ _ _
      (inferInstanceAs (LocallyOfFiniteType (Spec (CommRingCat.of H) ↘ Spec (CommRingCat.of k))))
      (inferInstanceAs (CompactSpace (Spec (CommRingCat.of H)))) _ x _ htrans)
    fun A g g' h ↦ (inv_mul_mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff H x A g g').mpr h

/-- The forward map of `fppfHomogeneousQuotientStabilizerIso` is that of the recognition
isomorphism `CommHopfAlgCat.fppfHomogeneousQuotientIsoPointsSheaf` for the orbit map of `x`. -/
@[simp]
theorem fppfHomogeneousQuotientStabilizerIso_hom :
    (fppfHomogeneousQuotientStabilizerIso H x htrans).hom =
      (@_root_.CommHopfAlgCat.fppfHomogeneousQuotientIsoPointsSheaf _ _ H _ _
        (orbitMap ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) x)
        (mapMulEquiv_mul_comp_orbitMap H x)
        (@isLocallySurjective_pointsSheafFunctor_map_orbitMap _ _ _ _ _ _ _
          (inferInstanceAs
            (LocallyOfFiniteType (Spec (CommRingCat.of H) ↘ Spec (CommRingCat.of k))))
          (inferInstanceAs (CompactSpace (Spec (CommRingCat.of H)))) _ x _ htrans)
        fun A g g' h ↦
          (inv_mul_mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff H x A g g').mpr h).hom :=
  (rfl)

/-- Under `fppfHomogeneousQuotientStabilizerIso`, the projection from `G` onto the quotient is
the orbit map of `x`. -/
@[simp]
theorem representedQuotientProjection_fppfHomogeneousQuotientStabilizerIso :
    _root_.CommHopfAlgCat.representedQuotientProjection H _
        (fppfHomogeneousQuotientStabilizerIso H x htrans) =
      orbitMap ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) x := by
  have := @isLocallySurjective_pointsSheafFunctor_map_orbitMap _ _ _ _ _ _ _
    (inferInstanceAs (LocallyOfFiniteType (Spec (CommRingCat.of H) ↘ Spec (CommRingCat.of k))))
    (inferInstanceAs (CompactSpace (Spec (CommRingCat.of H)))) _ x _ htrans
  exact _root_.CommHopfAlgCat.representedQuotientProjection_fppfHomogeneousQuotientIsoPointsSheaf ..

attribute [local instance] ModObj.regular in
/-- **The identification is equivariant.** The given action of `G` on `X` is the action of `G` on
the quotient `G/N` transported along `fppfHomogeneousQuotientStabilizerIso`. -/
theorem modObj_eq_representedQuotientModObj :
    ‹ModObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X› =
      _root_.CommHopfAlgCat.representedQuotientModObj H _
        (fppfHomogeneousQuotientStabilizerIso H x htrans) := by
  have : IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (_root_.CommHopfAlgCat.representedQuotientProjection H _
        (fppfHomogeneousQuotientStabilizerIso H x htrans)) := by
    rw [representedQuotientProjection_fppfHomogeneousQuotientStabilizerIso]
    exact isModHom_orbitMap _ rfl x
  exact _root_.CommHopfAlgCat.eq_representedQuotientModObj _

end TauCeti.SchemeAction
