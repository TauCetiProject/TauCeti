/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Condensed.TopComparison
public import TauCeti.Algebra.AlgebraicGroup.CondensedFamily
public import TauCeti.Condensed.AffinePoints
public import TauCeti.Condensed.RelativelyDiscrete

/-!
# Condensed points with relatively discrete coefficients

Let `R` be a topological ring, and let `B` and `A` be commutative `R`-algebras, without a topology.
The condensed points of `Spec B` with values in the relatively discrete condensed algebra of `A`
(`TauCeti.condensedPoints`, `TauCeti.relativelyDiscrete`) are the condensed set of Fargues and
Scholze that is written `G(A)` for `B` the coordinate ring of an affine group `G`. This file
describes them by families of points in the sense of `TauCeti.IsCondensedFamily`:

* the sections over a compact Hausdorff space `S` are the condensed families of points of `Spec B`
  with values in `A`, indexed by `S`;
* the morphisms from the condensed set of a Hausdorff space `X` are the condensed families indexed
  by `X`.

## Main definitions

* `TauCeti.relativelyDiscretePoints B A`: the condensed set of points.
* `TauCeti.relativelyDiscretePoints.sectionsEquiv`: its sections.
* `TauCeti.relativelyDiscretePoints.homEquiv`: the morphisms to it from the condensed set of a
  Hausdorff space.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

universe w u

open CategoryTheory Opposite WithConv

namespace TauCeti

variable {R : Type w} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

variable (R) in
/-- The condensed set of points of `Spec B` with values in the relatively discrete condensed algebra
of `A`. -/
noncomputable abbrev relativelyDiscretePoints (B A : Type (u + 1)) [CommRing B] [Algebra R B]
    [CommRing A] [Algebra R A] : CondensedSet.{u} :=
  ((condensedPoints R).obj (op (.of R B))).obj ((relativelyDiscrete R).obj (.of R A))

variable {B A A' : Type (u + 1)} [CommRing B] [Algebra R B] [CommRing A] [Algebra R A]
  [CommRing A'] [Algebra R A']

namespace relativelyDiscretePoints

section Sections

variable {S T : CompHaus.{u}}

variable (R B A S) in
/-- **Sections of the condensed points.** The sections over a compact Hausdorff space `S` are the
condensed families of points of `Spec B` with values in `A`, indexed by `S`. -/
noncomputable def sectionsEquiv :
    (relativelyDiscretePoints R B A).obj.obj (op S) ≃
      {x : S → WithConv (B →ₐ[R] A) // IsCondensedFamily x} :=
  (condensedPointsSectionsEquiv _ _ _).trans <|
    (AlgEquiv.refl.arrowCongr (relativelyDiscreteSectionsEquiv (.of R A) S)).trans <|
      (WithConv.equiv _).symm.trans (fgContinuousPointsEquiv R B A S)

/-- The coordinates of the family of a section are the values of the FG-continuous functions that
the section, as a homomorphism of algebras, assigns to the elements of `B`. -/
theorem ofConv_sectionsEquiv_apply
    (x : (relativelyDiscretePoints R B A).obj.obj (op S)) (s : S) (b : B) :
    ((sectionsEquiv R B A S x).val s).ofConv b =
      (relativelyDiscreteSectionsEquiv (.of R A) S
        (condensedPointsSectionsEquiv (.of R B) _ _ x b)).val s := by
  simp [sectionsEquiv]

/-- Restriction of sections along `π : T ⟶ S` is composition of families with `π`. -/
@[simp]
theorem sectionsEquiv_map (π : T ⟶ S)
    (x : (relativelyDiscretePoints R B A).obj.obj (op S)) (t : T) :
    (sectionsEquiv R B A T
      ((relativelyDiscretePoints R B A).obj.map π.op x)).val t =
      (sectionsEquiv R B A S x).val (π t) := by
  ext b
  rw [ofConv_sectionsEquiv_apply,
    ofConv_sectionsEquiv_apply, condensedPointsSectionsEquiv_map]
  exact (congr(($(relativelyDiscreteSectionsEquiv_map π _)).val t)).trans
    (fgContinuousComap_apply ..)

/-- A homomorphism `f : A →ₐ[R] A'` acts on sections by composition of points with `f`. -/
theorem sectionsEquiv_map_app (f : A →ₐ[R] A')
    (x : (relativelyDiscretePoints R B A).obj.obj (op S)) (s : S) :
    (sectionsEquiv R B A' S ((((condensedPoints R).obj (op (.of R B))).map
      ((relativelyDiscrete R).map (CommAlgCat.ofHom f))).hom.app (op S) x)).val s =
      toConv (f.comp ((sectionsEquiv R B A S x).val s).ofConv) := by
  ext b
  rw [ofConv_sectionsEquiv_apply, condensedPointsSectionsEquiv_obj_map]
  refine (congr(($(relativelyDiscreteSectionsEquiv_map_app (CommAlgCat.ofHom f) _)).val s)).trans ?_
  simp [ofConv_sectionsEquiv_apply]

end Sections

section Hom

variable {X : Type u} [TopologicalSpace X]

/-- The section of the condensed set of `X` over `S` that is given by a continuous map `S → X`. -/
-- By the definition of `TopCat.toCondensedSet`, the sections over `S` are the continuous maps.
def toCondensedSetSection {S : CompHaus.{u}} (g : C(S, X)) :
    (TopCat.of (ULift.{u + 1} X)).toCondensedSet.obj.obj (op S) :=
  (⟨ULift.up, continuous_uliftUp⟩ : C(X, ULift.{u + 1} X)).comp g

theorem toCondensedSetSection_surjective {S : CompHaus.{u}} :
    Function.Surjective (toCondensedSetSection (X := X) (S := S)) :=
  fun g ↦ ⟨(⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u + 1} X, X)).comp g, rfl⟩

/-- Restriction of a section of the condensed set of `X` along `π` is composition with `π`. -/
-- Not a simp lemma: `simp` unfolds the restriction maps of `TopCat.toCondensedSet`.
theorem map_toCondensedSetSection {S T : CompHaus.{u}} (π : T ⟶ S) (g : C(S, X)) :
    (TopCat.of (ULift.{u + 1} X)).toCondensedSet.obj.map π.op (toCondensedSetSection g) =
      toCondensedSetSection (g.comp π.hom.hom) := (rfl)

/-- The family of points of a morphism from the condensed set of `X`: its member at `t` is the value
of the morphism at the point `t`, a section over the one-point space. -/
noncomputable def familyOfHom
    (F : (TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ relativelyDiscretePoints R B A) (t : X) :
    WithConv (B →ₐ[R] A) :=
  (sectionsEquiv R B A (CompHaus.of PUnit)
    (F.hom.app _ (toCondensedSetSection (.const _ t)))).val PUnit.unit

/-- A morphism from the condensed set of `X` sends a continuous map `g : S → X` to the composite of
its family of points with `g`. -/
@[simp]
theorem sectionsEquiv_app
    (F : (TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ relativelyDiscretePoints R B A)
    {S : CompHaus.{u}} (g : C(S, X)) (s : S) :
    (sectionsEquiv R B A S (F.hom.app _ (toCondensedSetSection g))).val s =
      familyOfHom F (g s) := by
  -- The value at `s` is the restriction along the inclusion of the point `s`.
  have h := NatTrans.naturality_apply F.hom ((CompHaus.of PUnit).const s).op
    (toCondensedSetSection g)
  rw [map_toCondensedSetSection] at h
  rw [familyOfHom]
  exact (sectionsEquiv_map ((CompHaus.of PUnit).const s) _
    PUnit.unit).symm.trans congr((sectionsEquiv R B A _ $h).val _).symm

/-- The family of points of a morphism from the condensed set of a Hausdorff space is condensed. -/
theorem isCondensedFamily_familyOfHom [T2Space X]
    (F : (TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ relativelyDiscretePoints R B A) :
    IsCondensedFamily (familyOfHom F) := by
  refine isCondensedFamily_iff.2 fun b ↦ fgContinuousOnCompacts_iff_forall_comp.2 fun S _ _ _ g ↦ ?_
  have h : IsCondensedFamily fun s : S ↦ familyOfHom F (g s) :=
    funext (sectionsEquiv_app (S := .of S) F g) ▸
      (sectionsEquiv R B A (.of S) _).property
  exact fgContinuousOnCompacts_iff_fgContinuous.1 (isCondensedFamily_iff.1 h b)

/-- The section over `S` that a condensed family on `X` assigns to a continuous map `S → X`. -/
private noncomputable def sectionOfFamily {S : CompHaus.{u}} {x : X → WithConv (B →ₐ[R] A)}
    (hx : IsCondensedFamily x) (g : C(S, ULift.{u + 1} X)) :
    (relativelyDiscretePoints R B A).obj.obj (op S) :=
  (sectionsEquiv R B A S).symm
    ⟨fun s ↦ x (g s).down, hx.comp (by fun_prop)⟩

private theorem val_sectionOfFamily {S : CompHaus.{u}} {x : X → WithConv (B →ₐ[R] A)}
    (hx : IsCondensedFamily x) (g : C(S, ULift.{u + 1} X)) (s : S) :
    (sectionsEquiv R B A S (sectionOfFamily hx g)).val s =
      x (g s).down := by
  rw [sectionOfFamily, Equiv.apply_symm_apply]

/-- The morphism from the condensed set of `X` given by a condensed family of points: it sends a
continuous map `g : S → X` to the composite of the family with `g`. -/
noncomputable def homOfFamily {x : X → WithConv (B →ₐ[R] A)} (hx : IsCondensedFamily x) :
    (TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ relativelyDiscretePoints R B A :=
  ⟨{app S := ↾fun g ↦ sectionOfFamily (S := S.unop) hx g
    naturality S T π := by
      ext g
      apply (sectionsEquiv R B A T.unop).injective
      ext t : 2
      -- By the definition of `TopCat.toCondensedSet`, restriction along `π` is composition.
      exact (val_sectionOfFamily hx (ContinuousMap.comp g π.unop.hom.hom) t).trans <|
        (val_sectionOfFamily hx g (π.unop t)).symm.trans
          (sectionsEquiv_map π.unop (sectionOfFamily hx g) t).symm }⟩

@[simp]
theorem familyOfHom_homOfFamily {x : X → WithConv (B →ₐ[R] A)} (hx : IsCondensedFamily x) :
    familyOfHom (homOfFamily hx) = x := by
  ext t : 1
  exact val_sectionOfFamily (S := .of PUnit) hx _ PUnit.unit

/-- A morphism from the condensed set of `X` is determined by its family of points. -/
theorem familyOfHom_injective :
    Function.Injective (familyOfHom (R := R) (B := B) (A := A) (X := X)) := by
  intro F G h
  apply Sheaf.hom_ext
  ext S g
  obtain ⟨g, rfl⟩ := toCondensedSetSection_surjective (S := S.unop) g
  apply (sectionsEquiv R B A S.unop).injective
  ext s : 2
  exact (sectionsEquiv_app F g s).trans <|
    (congrFun h _).trans (sectionsEquiv_app G g s).symm

/-- The family of a morphism is natural in the algebra of values. -/
theorem familyOfHom_comp_map (f : A →ₐ[R] A')
    (F : (TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ relativelyDiscretePoints R B A) (t : X) :
    familyOfHom (F ≫ ((condensedPoints R).obj (op (.of R B))).map
      ((relativelyDiscrete R).map (CommAlgCat.ofHom f))) t =
      toConv (f.comp (familyOfHom F t).ofConv) := by
  rw [familyOfHom, familyOfHom]
  exact sectionsEquiv_map_app (S := .of PUnit) f _ PUnit.unit

variable (R B A X) in
/-- **Morphisms to the condensed points.** The morphisms from the condensed set of a Hausdorff space
`X` to the condensed points of `Spec B` with values in the relatively discrete algebra of `A` are
the condensed families of points indexed by `X`. -/
noncomputable def homEquiv [T2Space X] :
    ((TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ relativelyDiscretePoints R B A) ≃
      {x : X → WithConv (B →ₐ[R] A) // IsCondensedFamily x} where
  toFun F := ⟨familyOfHom F, isCondensedFamily_familyOfHom F⟩
  invFun x := homOfFamily x.property
  left_inv _ := familyOfHom_injective (familyOfHom_homOfFamily _)
  right_inv _ := Subtype.ext (familyOfHom_homOfFamily _)

end Hom

end relativelyDiscretePoints

end TauCeti
