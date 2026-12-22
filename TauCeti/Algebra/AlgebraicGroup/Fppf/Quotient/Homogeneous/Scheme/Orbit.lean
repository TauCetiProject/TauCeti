/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Equivariant
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Stabilizer
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Transitive
public import TauCeti.AlgebraicGeometry.Over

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
* `CommHopfAlgCat.stabilizerHopfIdeal_eq_bot_iff_isIso_hom`: the stabilizer is the whole group
  exactly when `X` is the base point.

## References

* J. S. Milne, *Algebraic Groups* (2017), §7.e, Propositions 7.11 and 7.15, and Proposition 5.22.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace TauCeti.SchemeAction

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] (H : _root_.CommHopfAlgCat.{u} k)
  [Algebra.FiniteType k H]

variable {X : Over (Spec (CommRingCat.of k))}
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
    (isLocallySurjective_pointsSheafFunctor_map_orbitMap _ x htrans)
    fun A g g' h ↦ (inv_mul_mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff H x A g g').mpr h

/-- The forward map of `fppfHomogeneousQuotientStabilizerIso` is that of the recognition
isomorphism `CommHopfAlgCat.fppfHomogeneousQuotientIsoPointsSheaf` for the orbit map of `x`. -/
@[simp]
theorem fppfHomogeneousQuotientStabilizerIso_hom :
    (fppfHomogeneousQuotientStabilizerIso H x htrans).hom =
      (@_root_.CommHopfAlgCat.fppfHomogeneousQuotientIsoPointsSheaf _ _ H _ _
        (orbitMap ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) x)
        (mapMulEquiv_mul_comp_orbitMap H x)
        (isLocallySurjective_pointsSheafFunctor_map_orbitMap _ x htrans)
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
  have := isLocallySurjective_pointsSheafFunctor_map_orbitMap _ x htrans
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

include htrans in
/-- A reduced homogeneous scheme whose scheme-theoretic stabilizer is the whole acting group
is the base point as a scheme. No smoothness of the acting group is required. -/
theorem _root_.CommHopfAlgCat.isIso_hom_of_stabilizerHopfIdeal_eq_bot
    (h : stabilizerHopfIdeal H x = ⊥) : IsIso X.hom := by
  -- Evaluate the stabilizer condition at the universal group point, so the resulting
  -- constancy is an equality of scheme morphisms, not just of rational points.
  obtain ⟨g, hid⟩ := Spec.mapMulEquiv.surjective
    (𝟙 ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  have hfixed := (mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff H x
    (CommAlgCat.of k H) g).mp
      (by rw [h, CommHopfAlgCat.quotientPointsSubgroup_bot]; trivial)
  have hconstant := (mem_stabilizerPoints_iff _ x _).mp hfixed
  rw [hid, Category.id_comp] at hconstant
  have hepi : Epi (orbitMap ((Spec (CommRingCat.of H)).asOver
      (Spec (CommRingCat.of k))) x).left := by
    rw [← representedQuotientProjection_fppfHomogeneousQuotientStabilizerIso H x htrans]
    infer_instance
  have hx : X.hom ≫ x.left = 𝟙 X.left := by
    apply (cancel_epi (orbitMap ((Spec (CommRingCat.of H)).asOver
      (Spec (CommRingCat.of k))) x).left).mp
    simpa only [Over.comp_left, Over.toUnit_left, ← Category.assoc, Over.w,
      Category.comp_id] using (congrArg Over.Hom.left hconstant).symm
  exact ⟨⟨x.left, hx, by simp⟩⟩

include htrans in
/-- **The stabilizer is everything exactly at the base point.** A reduced homogeneous scheme is
the base point as a scheme exactly when the scheme-theoretic stabilizer of a rational point is
the whole acting group. -/
theorem _root_.CommHopfAlgCat.stabilizerHopfIdeal_eq_bot_iff_isIso_hom :
    stabilizerHopfIdeal H x = ⊥ ↔ IsIso X.hom :=
  ⟨CommHopfAlgCat.isIso_hom_of_stabilizerHopfIdeal_eq_bot H x htrans,
    fun _ ↦ CommHopfAlgCat.stabilizerHopfIdeal_eq_bot_of_isIso_hom H x⟩

end TauCeti.SchemeAction
