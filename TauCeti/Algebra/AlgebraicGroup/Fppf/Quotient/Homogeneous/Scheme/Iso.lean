/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Orbit

/-!
# Equivariant isomorphisms of homogeneous quotient schemes

Two represented homogeneous quotients over an algebraically closed field are equivariantly
isomorphic exactly when their defining subgroup schemes are conjugate by a rational point.
This is a scheme-theoretic conjugacy criterion, without reducedness or smoothness assumptions
on either subgroup. It allows a classification of stabilizers up to conjugacy to classify
homogeneous schemes with their given actions.

The right-multiplication morphism `xP ↦ xgQ` is invertible exactly when `gQg⁻¹ = P`.
The criterion is transported from the native fppf quotient to its representing schemes via
`CommAlgCat.fullyFaithfulPointsSheafFunctor`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §7.e and Proposition 5.22.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

universe u

section Ring

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R}
  {I J : TauCeti.HopfIdeal R H} {X Y : Over (Spec (CommRingCat.of R))}
  (eI : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)
  (eJ : fppfHomogeneousQuotient H J ≅ CommAlgCat.pointsSheaf Y)

/-- The morphism `xP ↦ xgQ` of representing schemes is invertible exactly when the subgroup
scheme `gQg⁻¹` equals `P`. The orientation in Hopf ideals is `J.conjugate g = I`. -/
theorem isIso_representedQuotientRightMul_iff
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R))
    (h : J.conjugate g ≤ I) :
    IsIso (representedQuotientRightMul H eI eJ g h) ↔ J.conjugate g = I := by
  rw [← isIso_fppfHomogeneousQuotientRightMul_iff H g h,
    ← isIso_iff_of_reflects_iso _ (CommAlgCat.pointsSheafFunctor R),
    pointsSheafFunctor_map_representedQuotientRightMul,
    isIso_comp_left_iff, isIso_comp_right_iff]

end Ring

section AlgClosed

attribute [local instance] ModObj.regular

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k}
  {I J : TauCeti.HopfIdeal k H} {X Y : Over (Spec (CommRingCat.of k))}
  (eI : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)
  (eJ : fppfHomogeneousQuotient H J ≅ CommAlgCat.pointsSheaf Y)
  [ModObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X]
  [ModObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y]
  [IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    (representedQuotientProjection H I eI)]
  [IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    (representedQuotientProjection H J eJ)]

include eI eJ in
/-- **Equivariant isomorphism is conjugacy of subgroup schemes.** For schemes representing
`G/P` and `G/Q` with their quotient actions, a `G`-equivariant isomorphism exists exactly when
`P = gQg⁻¹` for some rational point `g`. This includes non-smooth subgroup schemes. -/
theorem exists_iso_isModHom_iff_exists_conjugate_eq :
    (∃ e : X ≅ Y, IsModHom ((Spec (CommRingCat.of H)).asOver
        (Spec (CommRingCat.of k))) e.hom) ↔
      ∃ g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k),
        J.conjugate g = I := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨g, hg, h⟩ := (isModHom_iff_exists_eq_representedQuotientRightMul eI eJ).mp he
    exact ⟨g, (isIso_representedQuotientRightMul_iff eI eJ g hg).mp
      (h ▸ inferInstanceAs (IsIso e.hom))⟩
  · rintro ⟨g, hg⟩
    let f := representedQuotientRightMul H eI eJ g hg.le
    have : IsIso f := (isIso_representedQuotientRightMul_iff eI eJ g hg.le).mpr hg
    exact ⟨asIso f, isModHom_representedQuotientRightMul eI eJ g hg.le⟩

end AlgClosed

section Homogeneous

attribute [local instance] ModObj.regular

variable {k : Type u} [Field k] [IsAlgClosed k] (H : _root_.CommHopfAlgCat.{u} k)
  [Algebra.FiniteType k H] {X Y : Over (Spec (CommRingCat.of k))}
  [ModObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X]
  [LocallyOfFiniteType X.hom] [IsReduced X.left]
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
  (htrans : ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X,
    ∃ g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)), g • x = y)
  {J : TauCeti.HopfIdeal k H}
  (eJ : fppfHomogeneousQuotient H J ≅ CommAlgCat.pointsSheaf Y)

include htrans in
/-- A reduced homogeneous scheme is equivariantly isomorphic to a represented quotient
`G/J` exactly when its scheme-theoretic stabilizer is conjugate to `J`. The target carries
its quotient action. This combines orbit recognition with the quotient conjugacy criterion. -/
theorem exists_iso_isModHom_iff_exists_conjugate_eq_stabilizerHopfIdeal :
    (let := representedQuotientModObj H J eJ
      ∃ e : X ≅ Y, IsModHom ((Spec (CommRingCat.of H)).asOver
        (Spec (CommRingCat.of k))) e.hom) ↔
      ∃ g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k),
        J.conjugate g = SchemeAction.stabilizerHopfIdeal H x := by
  let eX := SchemeAction.fppfHomogeneousQuotientStabilizerIso H x htrans
  have : IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (representedQuotientProjection H _ eX) := by
    rw [SchemeAction.representedQuotientProjection_fppfHomogeneousQuotientStabilizerIso]
    exact isModHom_orbitMap _ rfl x
  let := representedQuotientModObj H J eJ
  have := isModHom_representedQuotientProjection H J eJ
  exact exists_iso_isModHom_iff_exists_conjugate_eq eX eJ

end Homogeneous

end CommHopfAlgCat
