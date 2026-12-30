/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Equivariant
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.ProjectionTorsor
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Stabilizer
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Transitive
public import TauCeti.AlgebraicGeometry.Over
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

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

Conversely, on a scheme representing `G/P` with its quotient action, over any commutative base
ring, the section represented by `g` is the translate of the identity coset by `g`, and, if this
section is closed, its stabilizer is `gPg⁻¹`. Over an algebraically closed field every rational
point is such a translate, so `G(k)` acts transitively on the rational points of `G/P`, and the
stabilizer of every rational point is a conjugate of `P`.

Over any commutative base ring, let `P` be smooth and let `x` be a section of `G/P`, which need not
lift to `G`. Then the orbit map `g ↦ g • x` is smooth: over the fibre of the projection `G ⟶ G/P`
at `x`, which is a smooth cover of the base, it is a translate of this projection.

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
* `CommHopfAlgCat.stabilizerHopfIdeal_representedQuotientProjection`: in a represented quotient
  `G/P`, the stabilizer of the image of `g` is `gPg⁻¹`.
* `CommHopfAlgCat.exists_conjugate_eq_stabilizerHopfIdeal`: over an algebraically closed field,
  every rational point of a represented quotient `G/P` has a stabilizer conjugate to `P`.
* `CommHopfAlgCat.exists_smul_representedQuotientProjection_one_eq`: over an algebraically
  closed field, every rational point of a represented quotient `G/P` is a translate of the
  identity coset, so the quotient action is transitive on rational points.
* `CommHopfAlgCat.smooth_orbitMap_left`: for smooth `P`, the orbit map of every section of `G/P` is
  smooth.

## References

* J. S. Milne, *Algebraic Groups* (2017), §7.e, Propositions 7.11 and 7.15, and Proposition 5.22.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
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

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat CartesianMonoidalCategory

universe u

section Ring

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R}
  {I : TauCeti.HopfIdeal R H} {X : Over (Spec (CommRingCat.of R))}
  (eI : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)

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

/-- **Rational cosets are translates of the identity coset.** In a represented quotient `G/P`
with its quotient action, over any commutative base ring, the section represented by a
point `g` of `G` is the translate by `g` of the identity coset. -/
theorem smul_representedQuotientProjection_one_eq
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R))
    (x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ X)
    (hx : Spec.mapMulEquiv g ≫ representedQuotientProjection H I eI = toUnit _ ≫ x) :
    (specSectionsMulEquiv R _).symm (Spec.mapMulEquiv g) •
      (η[(Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))] ≫
        representedQuotientProjection H I eI) = x := by
  let u := toUnit ((Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of R)))
  have : IsIso u := by
    rw [toUnit_unique u (eqToHom (Scheme.Spec_asOver_self_eq_tensorUnit R))]
    infer_instance
  rw [← cancel_epi u, ModObj.comp_smul, toUnit_comp_specSectionsMulEquiv_symm, ← hx,
    ← Category.assoc, ← Hom.one_def, ← map_one Spec.mapMulEquiv]
  simpa only [mul_one] using
    mapMulEquiv_smul_mapMulEquiv_comp_representedQuotientProjection eI g 1

/-- The stabilizer of the image `x` of `g` in a represented quotient `G/P` is `gPg⁻¹`,
over any commutative base ring, provided this section is closed. -/
theorem stabilizerHopfIdeal_representedQuotientProjection
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R))
    (x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ X) [IsClosedImmersion x.left]
    (hx : Spec.mapMulEquiv g ≫ representedQuotientProjection H I eI = toUnit _ ≫ x) :
    SchemeAction.stabilizerHopfIdeal H x = I.conjugate g := by
  let p := (specSectionsMulEquiv R _).symm (Spec.mapMulEquiv g)
  let x₀ := η[(Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))] ≫
    representedQuotientProjection H I eI
  have hpx : p • x₀ = x := smul_representedQuotientProjection_one_eq eI g x hx
  have : IsClosedImmersion x₀.left := by
    have hx₀ : p⁻¹ • x = x₀ := by rw [← hpx, inv_smul_smul]
    rw [← hx₀]
    infer_instance
  simpa only [hpx, p, toUnit_comp_specSectionsMulEquiv_symm, MulEquiv.symm_apply_apply, x₀,
    stabilizerHopfIdeal_representedQuotientProjection_one] using
    SchemeAction.stabilizerHopfIdeal_smul H x₀ p

/-- The orbit map of the identity coset of a represented quotient `G/P` is the projection from
`G`. -/
@[simp]
theorem orbitMap_representedQuotientProjection_one :
    orbitMap ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)))
        (η[(Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))] ≫
          representedQuotientProjection H I eI) = representedQuotientProjection H I eI := by
  have h := comp_orbitMap ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) (𝟙 _)
    η[(Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))]
  rw [Category.id_comp, Hom.smul_def, ModObj.smul_eq_mul, ← Hom.mul_def, ← Hom.one_def,
    mul_one] at h
  rw [← orbitMap_comp, h, Category.id_comp]

include eI in
/-- **Orbit maps of a homogeneous quotient are smooth.** If `X` represents the quotient `G/P` by a
smooth closed subgroup, with its quotient action, then the orbit map `g ↦ g • x` of every section
`x` of `X` is smooth, even if `x` does not lift to a section of `G`. -/
theorem smooth_orbitMap_left [Smooth (quotientSpec H I).X.hom]
    (x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ X) :
    Smooth (orbitMap ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) x).left := by
  let q := representedQuotientProjection H I eI
  have : Surjective q.left :=
    inferInstanceAs (Surjective (representedQuotientProjection H I eI).left)
  have : Smooth q.left := inferInstanceAs (Smooth (representedQuotientProjection H I eI).left)
  have : IsAffineHom q.left :=
    inferInstanceAs (IsAffineHom (representedQuotientProjection H I eI).left)
  -- The fibre `Z` of the projection over `x` covers the base, and `x` lifts to `G` over `Z`.
  -- The source of `x.left` is `Spec R` by unfolding the tensor unit of `Over (Spec R)`.
  let s : Spec (CommRingCat.of R) ⟶ X.left := x.left
  have hs : s ≫ X.hom = 𝟙 _ := (Over.w x).trans (by simp)
  let Z : Over (Spec (CommRingCat.of R)) := Over.mk (pullback.snd q.left s)
  let g : Z ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)) :=
    Over.homMk (pullback.fst q.left s) (by
      rw [← Over.w q, pullback.condition_assoc, hs, Category.comp_id]
      exact (Over.mk_hom _).symm)
  have hZ : ((@Surjective ⊓ @Flat ⊓ @QuasiCompact) : MorphismProperty Scheme) Z.hom :=
    ⟨⟨inferInstanceAs (Surjective (pullback.snd q.left s)),
      inferInstanceAs (Flat (pullback.snd q.left s))⟩,
      inferInstanceAs (QuasiCompact (pullback.snd q.left s))⟩
  have : ((@Surjective ⊓ @Flat ⊓ @QuasiCompact) :
      MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
    have : ((@Surjective ⊓ @Flat) : MorphismProperty Scheme.{u}).IsStableUnderBaseChange := .inf
    .inf
  refine MorphismProperty.orbitMap_left_of_smul_eq (P := @Smooth) g ?_ hZ
    (y := η[(Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))] ≫ q)
    (by rwa [orbitMap_representedQuotientProjection_one])
  have hg : g • (toUnit Z ≫ η[(Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))]) = g := by
    rw [Hom.smul_def, ModObj.smul_eq_mul, ← Hom.mul_def, ← Hom.one_def, mul_one]
  rw [← Category.assoc, ← IsModHom.map_smul, hg]
  ext1
  rw [Over.comp_left, Over.comp_left, Over.toUnit_left]
  exact pullback.condition

end Ring

section AlgClosed

attribute [local instance] ModObj.regular

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k}
  {I : TauCeti.HopfIdeal k H} {X : Over (Spec (CommRingCat.of k))}
  (eI : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)
  [ModObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X]
  [IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    (representedQuotientProjection H I eI)]

include eI in
/-- **Stabilizers of a represented quotient are conjugates of the subgroup.** Over an
algebraically closed field, on a scheme representing `G/P` with its quotient action, the
scheme-theoretic stabilizer of every rational point is `gPg⁻¹` for some rational point `g`.
This includes non-smooth subgroup schemes. -/
theorem exists_conjugate_eq_stabilizerHopfIdeal (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k),
      I.conjugate g = SchemeAction.stabilizerHopfIdeal H x := by
  obtain ⟨p, hp⟩ :=
    exists_mapMulEquiv_comp_representedQuotientProjection_eq H I eI (toUnit _ ≫ x)
  exact ⟨p, (stabilizerHopfIdeal_representedQuotientProjection eI p x hp).symm⟩

include eI in
/-- **Represented quotients are homogeneous.** Over an algebraically closed field, on a scheme
representing `G/P` with its quotient action, every rational point is a translate of the identity
coset by a rational point of `G`. So `G(k)` acts transitively on the rational points. -/
theorem exists_smul_representedQuotientProjection_one_eq
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
        (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)),
      g • (η[(Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))] ≫
        representedQuotientProjection H I eI) = x := by
  obtain ⟨p, hp⟩ :=
    exists_mapMulEquiv_comp_representedQuotientProjection_eq H I eI (toUnit _ ≫ x)
  exact ⟨_, smul_representedQuotientProjection_one_eq eI p x hp⟩

end AlgClosed

end CommHopfAlgCat
