/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import TauCeti.CategoryTheory.Localization.EssSurj
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# Verdier quotients computed by orthogonal subcategories

Let `P` be a triangulated subcategory of a triangulated category `C`, and `L : C ⥤ D` a
localization with respect to `P.trW`, for instance the Verdier quotient `C / P`. Let `Q` be a
class of objects right orthogonal to `P`: no nonzero morphisms from `P` to `Q`. Mathlib's
`CategoryTheory.ObjectProperty.rightOrthogonal.map_bijective_of_isTriangulated` shows that `L` is
bijective on morphisms into objects of `Q`, so the restriction `Q.ι ⋙ L` is fully faithful. If
moreover every object `X` has a morphism `X ⟶ Y` in `P.trW` with `Y` in `Q` (a resolution by `Q`),
then `Q.ι ⋙ L` is essentially surjective, by the general
`CategoryTheory.ObjectProperty.essSurj_ι_comp_of_exists_to`, hence an equivalence `Q ≌ D`.

This applies to `Q = P.rightOrthogonal` if every object `X` sits in a distinguished triangle
`S ⟶ X ⟶ N ⟶ S⟦1⟧` with `S` in `P` and `N` right orthogonal to `P`, that is, if
`P.extensionProduct P.rightOrthogonal = ⊤`. Then `D` is locally small if `C` is, and `L` has a right
adjoint, which sends an object of `D` to the corresponding object right orthogonal to `P`.
Conversely, if `L` has a right adjoint, then `P.rightOrthogonal.ι ⋙ L` is an equivalence.

The dual of the statement on resolutions holds for left orthogonal classes with morphisms `Y ⟶ X` in
`P.trW`.

Typical instances: bounded below complexes of injectives compute the bounded below derived category
of an exact category with enough injectives, and K-projective or K-injective complexes compute
unbounded derived categories.

## Main results

* `CategoryTheory.ObjectProperty.isEquivalence_ι_comp_of_le_rightOrthogonal`: resolutions by a right
  orthogonal class give an equivalence with the localization.
* `CategoryTheory.ObjectProperty.isEquivalence_ι_comp_of_le_leftOrthogonal`: the dual statement.
* `CategoryTheory.ObjectProperty.rightOrthogonalAdjunction`: the right adjoint of `L` with values in
  the right orthogonal of `P`.
* `CategoryTheory.ObjectProperty.isEquivalence_ι_rightOrthogonal_comp_of_extensionProduct_eq_top`,
  `CategoryTheory.ObjectProperty.isLeftAdjoint_of_extensionProduct_eq_top`,
  `CategoryTheory.ObjectProperty.locallySmall_of_extensionProduct_eq_top`: the equivalence, the
  adjoint and local smallness from decomposition triangles.
* `CategoryTheory.ObjectProperty.isEquivalence_ι_rightOrthogonal_comp_of_adjunction`: the
  equivalence from a right adjoint of `L`.
* `CategoryTheory.ObjectProperty.preservesColimitsOfShape_of_adjunction_of_rightOrthogonal`: the
  right adjoint preserves the colimits under which the right orthogonal is closed.

## References

* Mathlib's `CategoryTheory.ObjectProperty.rightOrthogonal.map_bijective_of_isTriangulated` and
  `CategoryTheory.ObjectProperty.leftOrthogonal.map_bijective_of_isTriangulated`, which give the
  fully faithfulness.
-/

public section

universe w

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {P : ObjectProperty C} [P.IsTriangulated] (L : C ⥤ D) [L.IsLocalization P.trW]
  {Q : ObjectProperty C}

/-- A localization with respect to `P.trW` is full on a class of objects right orthogonal to
`P`. -/
theorem full_ι_comp_of_le_rightOrthogonal (hQ : Q ≤ P.rightOrthogonal) : (Q.ι ⋙ L).Full where
  map_surjective {X Y} g := by
    obtain ⟨f, hf⟩ := ((hQ _ Y.property).map_bijective_of_isTriangulated L X.obj).surjective g
    exact ⟨ObjectProperty.homMk f, hf⟩

/-- A localization with respect to `P.trW` is faithful on a class of objects right orthogonal to
`P`. -/
theorem faithful_ι_comp_of_le_rightOrthogonal (hQ : Q ≤ P.rightOrthogonal) :
    (Q.ι ⋙ L).Faithful where
  map_injective {X Y} _ _ h :=
    ObjectProperty.hom_ext _
      (((hQ _ Y.property).map_bijective_of_isTriangulated L X.obj).injective h)

/-- **Resolutions by a right orthogonal class compute the localization**: if `Q` is right
orthogonal to `P` and every object has a morphism in `P.trW` to an object of `Q`, then
`Q.ι ⋙ L` is an equivalence. -/
theorem isEquivalence_ι_comp_of_le_rightOrthogonal (hQ : Q ≤ P.rightOrthogonal)
    (hs : ∀ X : C, ∃ (Y : C) (s : X ⟶ Y), Q Y ∧ P.trW s) : (Q.ι ⋙ L).IsEquivalence where
  faithful := faithful_ι_comp_of_le_rightOrthogonal L hQ
  full := full_ι_comp_of_le_rightOrthogonal L hQ
  essSurj := essSurj_ι_comp_of_exists_to P.trW L hs

variable (P) in
/-- If a localization `L` with respect to `P.trW` restricts to an equivalence on the right
orthogonal of `P`, then the inverse of this equivalence, followed by the inclusion, is right adjoint
to `L`. -/
noncomputable def rightOrthogonalAdjunction [(P.rightOrthogonal.ι ⋙ L).IsEquivalence] :
    L ⊣ (P.rightOrthogonal.ι ⋙ L).asEquivalence.inverse ⋙ P.rightOrthogonal.ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        ((P.rightOrthogonal.ι ⋙ L).asEquivalence.counitIso.app Y).homToEquiv.symm.trans
          (Equiv.ofBijective _ ((((P.rightOrthogonal.ι ⋙ L).asEquivalence.inverse.obj Y).property
            ).map_bijective_of_isTriangulated L X)).symm
      homEquiv_naturality_left_symm f g := by simp
      homEquiv_naturality_right {X Y Y'} f g := by
        apply ((((P.rightOrthogonal.ι ⋙ L).asEquivalence.inverse.obj Y').property
          ).map_bijective_of_isTriangulated L X).injective
        simp only [Equiv.trans_apply, Functor.map_comp, Equiv.ofBijective_apply_symm_apply]
        simpa using f ≫= (P.rightOrthogonal.ι ⋙ L).asEquivalence.counitIso.inv.naturality g }

variable (P) in
/-- The counit of `CategoryTheory.ObjectProperty.rightOrthogonalAdjunction` is the counit of the
equivalence with the right orthogonal. -/
@[simp]
theorem rightOrthogonalAdjunction_counit [(P.rightOrthogonal.ι ⋙ L).IsEquivalence] :
    (rightOrthogonalAdjunction P L).counit =
      (P.rightOrthogonal.ι ⋙ L).asEquivalence.counit := by
  ext Y
  simp [rightOrthogonalAdjunction]

/-- If a localization `L` with respect to `P.trW` has a right adjoint, then the right orthogonal of
`P` is equivalent to the localization. -/
theorem isEquivalence_ι_rightOrthogonal_comp_of_adjunction {R : D ⥤ C} (adj : L ⊣ R) :
    (P.rightOrthogonal.ι ⋙ L).IsEquivalence where
  faithful := faithful_ι_comp_of_le_rightOrthogonal L le_rfl
  full := full_ι_comp_of_le_rightOrthogonal L le_rfl
  essSurj := ⟨fun Y ↦ by
    have hY : P.rightOrthogonal (R.obj Y) := by
      rw [← isLocal_trW]
      intro A B s hs
      have := Localization.inverts L P.trW s hs
      exact (adj.map_comp_bijective_iff s Y).1 (asIso (L.map s)).homFromEquiv.symm.bijective
    have := Localization.essSurj L P.trW
    let e := L.objObjPreimageIso Y
    -- The counit at `Y` is an isomorphism. A section `σ` corresponds to `e` under the adjunction.
    let σ := e.inv ≫ L.map (adj.homEquiv _ _ e.hom)
    have hσ : σ ≫ adj.counit.app Y = 𝟙 Y := by simp [σ, ← adj.homEquiv_counit]
    obtain ⟨g, hg⟩ := (hY.map_bijective_of_isTriangulated L _).surjective (adj.counit.app Y ≫ σ)
    have hg' : g = 𝟙 _ := (adj.homEquiv _ _).symm.injective (by simp [adj.homEquiv_counit, hg, hσ])
    exact ⟨⟨R.obj Y, hY⟩, ⟨⟨adj.counit.app Y, σ, by simp [← hg, hg'], hσ⟩⟩⟩⟩

variable (P) in
include P in
/-- Let `L` be a localization with respect to `P.trW`. If the right orthogonal of `P` is closed
under colimits of shape `J`, then every right adjoint of `L` preserves these colimits. -/
theorem preservesColimitsOfShape_of_adjunction_of_rightOrthogonal {R : D ⥤ C} (adj : L ⊣ R)
    (J : Type*) [Category* J] [HasColimitsOfShape J C]
    [P.rightOrthogonal.IsClosedUnderColimitsOfShape J] : PreservesColimitsOfShape J R :=
  have := isEquivalence_ι_rightOrthogonal_comp_of_adjunction (P := P) L adj
  preservesColimitsOfShape_of_natIso ((rightOrthogonalAdjunction P L).rightAdjointUniq adj)

section Decomposition

variable (h : P.extensionProduct P.rightOrthogonal = ⊤)
include h

/-- If every object `X` sits in a distinguished triangle `S ⟶ X ⟶ N ⟶ S⟦1⟧` with `S` in `P` and `N`
right orthogonal to `P`, then the right orthogonal of `P` is equivalent to the localization with
respect to `P.trW`. -/
theorem isEquivalence_ι_rightOrthogonal_comp_of_extensionProduct_eq_top :
    (P.rightOrthogonal.ι ⋙ L).IsEquivalence :=
  isEquivalence_ι_comp_of_le_rightOrthogonal L le_rfl fun X ↦ by
    obtain ⟨S, N, a, b, c, hT, hS, hN⟩ :=
      (P.extensionProduct_iff P.rightOrthogonal X).1 (by simp [h])
    exact ⟨N, b, hN, trW.mk' _ hT hS⟩

include L in
/-- If every object is an extension of an object right orthogonal to `P` by an object of `P`, then
the localization with respect to `P.trW` is locally small whenever `C` is. -/
theorem locallySmall_of_extensionProduct_eq_top [LocallySmall.{w} C] : LocallySmall.{w} D :=
  have := isEquivalence_ι_rightOrthogonal_comp_of_extensionProduct_eq_top L h
  (locallySmall_congr (P.rightOrthogonal.ι ⋙ L).asEquivalence).1 inferInstance

/-- If every object is an extension of an object right orthogonal to `P` by an object of `P`, then
the localization with respect to `P.trW` has a right adjoint. The adjoint is computed by
`CategoryTheory.ObjectProperty.rightOrthogonalAdjunction`. -/
theorem isLeftAdjoint_of_extensionProduct_eq_top : L.IsLeftAdjoint :=
  have := isEquivalence_ι_rightOrthogonal_comp_of_extensionProduct_eq_top L h
  (rightOrthogonalAdjunction P L).isLeftAdjoint

end Decomposition

/-- A localization with respect to `P.trW` is full on a class of objects left orthogonal to
`P`. -/
theorem full_ι_comp_of_le_leftOrthogonal (hQ : Q ≤ P.leftOrthogonal) : (Q.ι ⋙ L).Full where
  map_surjective {X Y} g := by
    obtain ⟨f, hf⟩ := ((hQ _ X.property).map_bijective_of_isTriangulated L Y.obj).surjective g
    exact ⟨ObjectProperty.homMk f, hf⟩

/-- A localization with respect to `P.trW` is faithful on a class of objects left orthogonal to
`P`. -/
theorem faithful_ι_comp_of_le_leftOrthogonal (hQ : Q ≤ P.leftOrthogonal) :
    (Q.ι ⋙ L).Faithful where
  map_injective {X Y} _ _ h :=
    ObjectProperty.hom_ext _
      (((hQ _ X.property).map_bijective_of_isTriangulated L Y.obj).injective h)

/-- **Resolutions by a left orthogonal class compute the localization**: if `Q` is left
orthogonal to `P` and every object has a morphism in `P.trW` from an object of `Q`, then
`Q.ι ⋙ L` is an equivalence. -/
theorem isEquivalence_ι_comp_of_le_leftOrthogonal (hQ : Q ≤ P.leftOrthogonal)
    (hs : ∀ X : C, ∃ (Y : C) (s : Y ⟶ X), Q Y ∧ P.trW s) : (Q.ι ⋙ L).IsEquivalence where
  faithful := faithful_ι_comp_of_le_leftOrthogonal L hQ
  full := full_ι_comp_of_le_leftOrthogonal L hQ
  essSurj := essSurj_ι_comp_of_exists_from P.trW L hs

end CategoryTheory.ObjectProperty
