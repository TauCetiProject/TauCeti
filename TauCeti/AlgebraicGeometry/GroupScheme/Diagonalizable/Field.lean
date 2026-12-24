/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.MultiplicativeType
public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Equivalence
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.FppfLocal
import TauCeti.AlgebraicGeometry.Sites.FppfAlgClosed

/-!
# Diagonalizable group schemes and groups of multiplicative type over fields

Let `k` be a field. The predicates `TauCeti.GroupScheme.IsDiagonalizable` and
`TauCeti.GroupScheme.IsMultiplicativeType` on group schemes over `Spec k` are defined over an
arbitrary base, the second by diagonalizability over the members of an fppf cover. This file
compares them with the coordinate-side definitions over a field: a finite-type Hopf algebra is
diagonalizable when it is spanned by its group-like elements, and of multiplicative type when it
becomes so over an algebraic closure of `k`.

For diagonalizable groups the two definitions agree over `k` itself. For groups of multiplicative
type, a group split over an algebraic closure is split over a finite extension `L` of `k`, and
`Spec L ⟶ Spec k` is an fppf cover. Conversely an fppf cover of `Spec k` pulls back to an fppf
cover of the spectrum of an algebraic closure, and every fppf cover of the spectrum of an
algebraically closed field has a member with a section, so over such a field a group of
multiplicative type is diagonalizable. For instance, the norm-one torus of a separable quadratic
extension is of multiplicative type and split by that extension, but it is not diagonalizable.

## Main declarations

* `TauCeti.GroupScheme.isDiagonalizable_iff_diagonalizableGroupSchemeProperty`: over a field,
  `IsDiagonalizable` is the Hopf-spectrum criterion `diagonalizableGroupSchemeProperty`.
* `TauCeti.GroupScheme.isMultiplicativeType_iff_isDiagonalizable_of_isAlgClosed` and
  `TauCeti.GroupScheme.isTorus_iff_isSplitTorus_of_isAlgClosed`: over an algebraically closed
  field, groups of multiplicative type are diagonalizable and tori are split.
* `TauCeti.GroupScheme.isDiagonalizable_hopfSpec_iff` and
  `TauCeti.GroupScheme.isDiagonalizable_pullback_hopfSpec_iff`: the Hopf spectrum of a finite-type
  Hopf algebra is diagonalizable, respectively diagonalizable after a field extension, exactly
  when the Hopf algebra, respectively its base change, is spanned by group-like elements.
* `TauCeti.GroupScheme.isMultiplicativeType_hopfSpec_iff`: the Hopf spectrum of a finite-type
  Hopf algebra `H` is of multiplicative type exactly when `H` satisfies
  `TauCeti.multiplicativeTypeCommHopfAlgProperty`.
* `TauCeti.GroupScheme.isMultiplicativeType_iff_multiplicativeTypeAffineGroupSchemeProperty`: a
  finite-type affine group scheme over `k` is of multiplicative type exactly when it satisfies
  `TauCeti.multiplicativeTypeAffineGroupSchemeProperty`.
* `TauCeti.GroupScheme.isMultiplicativeType_iff_exists_iso_hopfSpec`: a group scheme over `k` is
  of multiplicative type exactly when it is the Hopf spectrum of a finite-type Hopf algebra of
  multiplicative type.

## References

* B. Conrad, *Reductive group schemes*, Definition B.1.1.
* J. S. Milne, *Algebraic Groups* (2017), Definition 12.14.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

open Opposite DiagonalizableGroup in
/-- Over a field `k`, `IsDiagonalizable` agrees with the Hopf-spectrum criterion
`diagonalizableGroupSchemeProperty`. -/
theorem isDiagonalizable_iff_diagonalizableGroupSchemeProperty {k : Type u} [Field k]
    {G : Grp (Over (Spec (CommRingCat.of k)))} :
    IsDiagonalizable G ↔ diagonalizableGroupSchemeProperty k G := by
  rw [← essImage_schemeFunctor]
  constructor
  · intro hG
    obtain ⟨M, _, _, ⟨e⟩⟩ := isDiagonalizable_iff.mp hG
    let D := FGCommGrpCat.of (Multiplicative M)
    exact ⟨op D, ⟨eqToIso (schemeFunctor_obj k (op D)) ≪≫
      (diagonalizableSpecIso M k).symm ≪≫ e.symm⟩⟩
  · rintro ⟨M, ⟨e⟩⟩
    let D := FGCommGrpCat.of (Multiplicative (Additive M.unop))
    have c : D ≅ M.unop :=
      ObjectProperty.isoMk CommGrpCat.isFG
        (MulEquiv.multiplicativeAdditive (H := M.unop)).toCommGrpIso
    exact (isDiagonalizable_diagonalizable (Additive M.unop)).of_iso
      (diagonalizableSpecIso (Additive M.unop) k ≪≫
        (eqToIso (schemeFunctor_obj k (op D))).symm ≪≫
        (schemeFunctor k).mapIso c.op.symm ≪≫ e)

section IsAlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K] {G : Grp (Over (Spec (CommRingCat.of K)))}

/-- Over an algebraically closed field, a group scheme is of multiplicative type exactly when it
is diagonalizable. -/
theorem isMultiplicativeType_iff_isDiagonalizable_of_isAlgClosed :
    IsMultiplicativeType G ↔ IsDiagonalizable G :=
  ⟨fun hG ↦
    let ⟨𝒰, h⟩ := isMultiplicativeType_iff.mp hG
    let ⟨i, _, hs⟩ := 𝒰.exists_comp_eq_id_of_isAlgClosed
    prop_of_baseChange_of_comp_eq_id (P := IsDiagonalizable) (fun e hG ↦ hG.of_iso e)
      (fun f _ hG ↦ hG.baseChange f) hs (h i),
    IsDiagonalizable.isMultiplicativeType⟩

/-- Over an algebraically closed field, a group scheme is a torus exactly when it is a split
torus. -/
theorem isTorus_iff_isSplitTorus_of_isAlgClosed : IsTorus G ↔ IsSplitTorus G :=
  ⟨fun hG ↦
    let ⟨𝒰, h⟩ := isTorus_iff.mp hG
    let ⟨i, _, hs⟩ := 𝒰.exists_comp_eq_id_of_isAlgClosed
    prop_of_baseChange_of_comp_eq_id (P := IsSplitTorus) (fun e hG ↦ hG.of_iso e)
      (fun f _ hG ↦ hG.baseChange f) hs (h i),
    IsSplitTorus.isTorus⟩

end IsAlgClosed

section HopfSpec

open Opposite DiagonalizableGroup

variable {k : Type u} [Field k]

/-- Over a field, the Hopf spectrum of a finite-type Hopf algebra `H` is diagonalizable exactly
when `H` is spanned by its group-like elements. -/
theorem isDiagonalizable_hopfSpec_iff (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    IsDiagonalizable ((hopfSpec (CommRingCat.of k)).obj (op H.obj)) ↔
      groupLikeSpannedProperty k H := by
  rw [isDiagonalizable_iff_diagonalizableGroupSchemeProperty,
    diagonalizableGroupSchemeProperty_iff]
  refine ⟨fun ⟨H', hH', ⟨e⟩⟩ ↦ ?_, fun hH ↦ ⟨H, hH, ⟨Iso.refl _⟩⟩⟩
  exact (groupLikeSpannedProperty k).prop_of_iso
    ((finiteTypeCommHopfAlgProperty k).ι.preimageIso
      (hopfSpec.fullyFaithful.preimageIso e).unop).symm hH'

/-- Let `L` be a field extension of `k`. The base change to `L` of the Hopf spectrum of a
finite-type Hopf algebra `H` over `k` is diagonalizable exactly when the base change of `H` to `L`
is spanned by its group-like elements. -/
theorem isDiagonalizable_pullback_hopfSpec_iff (L : Type u) [Field L] [Algebra k L]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    IsDiagonalizable ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L)))).mapGrp.obj
        ((hopfSpec (CommRingCat.of k)).obj (op H.obj))) ↔
      groupLikeSpannedProperty L (FiniteTypeCommHopfAlgCat.baseChange (K := L) H) :=
  ⟨fun h ↦ (isDiagonalizable_hopfSpec_iff _).mp
      (h.of_iso (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso H.obj)),
    fun h ↦ ((isDiagonalizable_hopfSpec_iff _).mpr h).of_iso
      (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso H.obj).symm⟩

/-- Over a field `k`, the Hopf spectrum of a finite-type Hopf algebra `H` is of multiplicative
type, that is diagonalizable over the members of an fppf cover of `Spec k`, exactly when `H` is
spanned by its group-like elements after base change to an algebraic closure of `k`. -/
theorem isMultiplicativeType_hopfSpec_iff (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    IsMultiplicativeType ((hopfSpec (CommRingCat.of k)).obj (op H.obj)) ↔
      multiplicativeTypeCommHopfAlgProperty k H := by
  refine ⟨fun hG ↦ ?_, fun hH ↦ ?_⟩
  · exact (multiplicativeTypeCommHopfAlgProperty_iff k H).mpr
      ((isDiagonalizable_pullback_hopfSpec_iff (AlgebraicClosure k) H).mp
        (isMultiplicativeType_iff_isDiagonalizable_of_isAlgClosed.mp (hG.baseChange _)))
  · -- `H` is split by a finite extension `L` of `k`, and `Spec L ⟶ Spec k` is an fppf cover.
    obtain ⟨L, _, hL⟩ := hH.exists_finiteDimensional_groupLikeSpanned_baseChange
    let f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k L))
    have : IsFinite f := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
    have hf : LocallyOfFinitePresentation f :=
      LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
    exact isMultiplicativeType_iff.mpr ⟨Scheme.Hom.cover
      (P := (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u})) f
      ⟨inferInstance, hf⟩, fun _ ↦ (isDiagonalizable_pullback_hopfSpec_iff L H).mpr hL⟩

/-- A finite-type affine group scheme over a field `k` is of multiplicative type as a group scheme
over `Spec k`, that is diagonalizable over the members of an fppf cover of `Spec k`, exactly when
its coordinate Hopf algebra is diagonalizable over an algebraic closure of `k`. -/
theorem isMultiplicativeType_iff_multiplicativeTypeAffineGroupSchemeProperty
    (G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) :
    IsMultiplicativeType G.obj.obj ↔ multiplicativeTypeAffineGroupSchemeProperty k G := by
  let E := finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k
  let e : (hopfSpec (CommRingCat.of k)).obj (op (E.inverse.obj G).unop.obj) ≅ G.obj.obj :=
    ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat.functorCompιIso k).app
        (E.inverse.obj G)).symm ≪≫
      ((finiteTypeAffineGroupSchemeProperty (CommRingCat.of k)).ι ⋙
        (affineGroupSchemeProperty (CommRingCat.of k)).ι).mapIso (E.counitIso.app G)
  rw [multiplicativeTypeAffineGroupSchemeProperty_iff, ← isMultiplicativeType_hopfSpec_iff]
  exact ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- A group scheme over a field `k` is of multiplicative type exactly when it is isomorphic to the
Hopf spectrum of a finite-type Hopf algebra which is diagonalizable over an algebraic closure of
`k`. -/
theorem isMultiplicativeType_iff_exists_iso_hopfSpec {G : Grp (Over (Spec (CommRingCat.of k)))} :
    IsMultiplicativeType G ↔ ∃ H : FiniteTypeCommHopfAlgCat.{u, u} k,
      multiplicativeTypeCommHopfAlgProperty k H ∧
        Nonempty ((hopfSpec (CommRingCat.of k)).obj (op H.obj) ≅ G) := by
  refine ⟨fun hG ↦ ?_, fun ⟨H, hH, ⟨e⟩⟩ ↦ ((isMultiplicativeType_hopfSpec_iff H).mpr hH).of_iso e⟩
  have := hG.isAffineHom
  have := hG.locallyOfFinitePresentation
  obtain ⟨H, ⟨e⟩⟩ := essImage_hopfSpec.mpr (isAffine_of_isAffineHom G.X.hom)
  have : LocallyOfFiniteType ((hopfSpec (CommRingCat.of k)).obj H).X.hom := by
    rw [← Over.w e.hom.hom.hom]
    infer_instance
  exact ⟨⟨H.unop, (algebraFiniteType_iff_locallyOfFiniteType_hopfSpec k H.unop).mpr this⟩,
    (isMultiplicativeType_hopfSpec_iff _).mp (hG.of_iso e.symm), ⟨e⟩⟩

end HopfSpec

end TauCeti.GroupScheme
