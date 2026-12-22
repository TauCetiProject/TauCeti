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
Conversely, on a scheme representing `G/P` with its quotient action, the scheme-theoretic
stabilizer of every rational point is a conjugate of `P`. Over any commutative base ring,
the stabilizer of a closed section represented by `g` is `gPg⁻¹`.
The criterion is transported from the native fppf quotient to its representing schemes via
`CommAlgCat.fullyFaithfulPointsSheafFunctor`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §7.e and Proposition 5.22.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

universe u

/-- Fix the bundled base so instance search can reuse Mathlib's braided spectrum functor. -/
noncomputable local instance algSpecBraided {R : Type u} [CommRing R] :
    (algSpec (CommRingCat.of R)).Braided := braidedAlgSpec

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

attribute [local instance] ModObj.regular

variable [ModObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) X]
  [IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)))
    (representedQuotientProjection H I eI)]

/-- The stabilizer of the identity coset in a represented quotient `G/P` is `P`,
over any commutative base ring. -/
theorem stabilizerHopfIdeal_representedQuotientProjection_one
    [IsClosedImmersion
      (η[(Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))] ≫
        representedQuotientProjection H I eI).left] :
    SchemeAction.stabilizerHopfIdeal H
      (η[(Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))] ≫
        representedQuotientProjection H I eI) = I := by
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ ?_
  ext h
  rw [SchemeAction.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff,
    MulAction.mem_stabilizer_iff, ← Category.assoc, ← Hom.one_def,
    ← map_one Spec.mapMulEquiv,
    mapMulEquiv_smul_mapMulEquiv_comp_representedQuotientProjection, mul_one, eq_comm,
    mapMulEquiv_comp_representedQuotientProjection_eq_iff, inv_one, one_mul]

/-- The stabilizer of the image `x` of `g` in a represented quotient `G/P` is `gPg⁻¹`,
over any commutative base ring, provided this section is closed. -/
theorem stabilizerHopfIdeal_representedQuotientProjection
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R))
    (x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ X) [IsClosedImmersion x.left]
    (hx : Spec.mapMulEquiv g ≫ representedQuotientProjection H I eI = toUnit _ ≫ x) :
    SchemeAction.stabilizerHopfIdeal H x = I.conjugate g := by
  -- Give the spectrum functor's unit its explicit relative-spectrum codomain so rewriting
  -- does not need to unfold its image of the monoidal unit.
  let ε : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶
      (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of R)) :=
    Functor.LaxMonoidal.ε (algSpec (CommRingCat.of R))
  let p := ε ≫ Spec.mapMulEquiv g
  let x₀ := η[(Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))] ≫
    representedQuotientProjection H I eI
  have hp : toUnit _ ≫ p = Spec.mapMulEquiv g := by
    dsimp only [p]
    have : IsIso ε :=
      inferInstanceAs (IsIso (Functor.LaxMonoidal.ε (algSpec (CommRingCat.of R))))
    have hε : toUnit _ ≫ ε = 𝟙 _ := by
      rw [toUnit_unique (toUnit _) (inv ε), IsIso.inv_hom_id]
    rw [← Category.assoc, hε, Category.id_comp]
  have hbase : ε ≫ Spec.mapMulEquiv
      (1 : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) ≫
        representedQuotientProjection H I eI = x₀ := by
    simp only [map_one, Hom.one_def, ← Category.assoc, toUnit_unique (_ ≫ _) (toUnit _),
      toUnit_unit, Category.id_comp, x₀]
  have hpx : p • x₀ = x := by
    calc
      p • x₀ = (ε ≫ Spec.mapMulEquiv g) •
          (ε ≫ Spec.mapMulEquiv 1 ≫ representedQuotientProjection H I eI) := by
        rw [hbase]
      _ = ε ≫ Spec.mapMulEquiv g ≫ representedQuotientProjection H I eI := by
        rw [← ModObj.comp_smul]
        exact congrArg (ε ≫ ·) (by simpa only [mul_one] using
          mapMulEquiv_smul_mapMulEquiv_comp_representedQuotientProjection eI g 1)
      _ = x := by
        simpa only [← Category.assoc, toUnit_unique (_ ≫ _) (toUnit _), toUnit_unit,
          Category.id_comp] using congrArg (ε ≫ ·) hx
  have : IsClosedImmersion x₀.left := by
    have hx₀ : p⁻¹ • x = x₀ := by rw [← hpx, inv_smul_smul]
    rw [← hx₀]
    infer_instance
  simpa only [hpx, hp, MulEquiv.symm_apply_apply, x₀,
    stabilizerHopfIdeal_representedQuotientProjection_one] using
    SchemeAction.stabilizerHopfIdeal_smul H x₀ p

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

include eI in
/-- **Stabilizers of a represented quotient are conjugates of the subgroup.** On a scheme
representing `G/P` with its quotient action, the scheme-theoretic stabilizer of every rational
point is `gPg⁻¹` for some rational point `g`. This includes non-smooth subgroup schemes. -/
theorem exists_conjugate_eq_stabilizerHopfIdeal (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k),
      I.conjugate g = SchemeAction.stabilizerHopfIdeal H x := by
  obtain ⟨p, hp⟩ :=
    exists_mapMulEquiv_comp_representedQuotientProjection_eq H I eI (toUnit _ ≫ x)
  exact ⟨p, (stabilizerHopfIdeal_representedQuotientProjection eI p x hp).symm⟩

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
