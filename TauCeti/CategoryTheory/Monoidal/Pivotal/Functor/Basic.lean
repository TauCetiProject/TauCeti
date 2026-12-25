/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Pivotal functors

A strong monoidal functor `F : C ⥤ D` between rigid categories carries a canonical isomorphism
`δ_X = F.mapRightDualIso X : F.obj Xᘁ ≅ (F.obj X)ᘁ`. When `C` and `D` are pivotal, with pivotal
isomorphisms `φ`, the functor `F` is *pivotal* if it carries the pivotal structure of `C` to that
of `D`:
`F.map φ_X = φ_{F X} ≫ (δ_X)ᘁ ≫ δ_{Xᘁ}⁻¹`,
an identity of morphisms `F.obj X ⟶ F.obj Xᘁᘁ` along the path
`F.obj X ⟶ (F.obj X)ᘁᘁ ⟶ (F.obj Xᘁ)ᘁ ⟶ F.obj Xᘁᘁ`.
Equivalently, `F` is pivotal exactly when `F.map φ_X ≫ κ_X = φ_{F X}` for every `X`, where
`κ_X = F.mapDoubleRightDualIso X : F.obj Xᘁᘁ ≅ (F.obj X)ᘁᘁ` is the bidual comparison.

The identity functor is pivotal, and a composite of pivotal functors is pivotal. A pivotal functor
preserves the left and right traces, and hence the left and right dimensions, up to the unit
comparison `ε F : 𝟙_ D ⟶ F.obj (𝟙_ C)`: for instance
`rightTrace (F.map f) = ε F ≫ F.map (rightTrace f) ≫ η F`. Between spherical categories it
therefore preserves the trace and the quantum dimension. The left partial trace is also preserved,
through the tensor comparisons at its untraced source and target.

A braided functor carries the Drinfeld isomorphism `u_X` of `X` to that of `F.obj X`, up to the
comparisons `δ`; equivalently, `F.map u_X ≫ κ_X = u_{F X}`. Consequently every braided functor
between symmetric rigid categories is pivotal for their canonical pivotal structures.

## Main declarations

* `CategoryTheory.Functor.IsPivotal`: a strong monoidal functor between pivotal categories that
  preserves the pivotal structure;
* `CategoryTheory.Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom`:
  the pivotal condition in terms of the bidual comparison;
* `CategoryTheory.Functor.map_pivotalIsoApp_hom_whiskerRight_evaluation`: a pivotal functor
  preserves the pairing of `X` with `Xᘁ` given by the pivotal isomorphism;
* `CategoryTheory.Functor.map_pivotalExactPairing_coevaluation`: the corresponding coevaluation
  is preserved through the right-dual comparison;
* `CategoryTheory.Functor.leftPartialTrace_map`: a pivotal functor preserves the left partial trace
  through its tensor comparisons;
* `CategoryTheory.Functor.isPivotal_id`, `CategoryTheory.Functor.isPivotal_id_iff_eq`, and
  `CategoryTheory.Functor.isPivotal_comp`: identities and composites of pivotal functors are
  pivotal, and `𝟭 C` is pivotal between two pivotal structures on `C` iff they agree;
* `CategoryTheory.Functor.eq_of_isPivotal`: a faithful functor is pivotal for at most one pivotal
  structure on its source;
* `CategoryTheory.Functor.IsPivotal.of_comp_faithful`: a functor is pivotal if its composite with a
  faithful pivotal functor is pivotal;
* `CategoryTheory.Functor.rightTrace_map` and `CategoryTheory.Functor.leftTrace_map`: a pivotal
  functor preserves the two traces, with the corollaries `CategoryTheory.Functor.rightDim_map`,
  `CategoryTheory.Functor.leftDim_map`, `CategoryTheory.Functor.trace_map` and
  `CategoryTheory.Functor.quantumDim_map`;
* `CategoryTheory.Functor.map_drinfeldIso_hom_comp_mapRightDualIso_hom`: a braided functor
  preserves Drinfeld isomorphisms, restated along the bidual comparison by
  `CategoryTheory.Functor.map_drinfeldIso_hom_comp_mapDoubleRightDualIso_hom` and
  `CategoryTheory.Functor.map_drinfeldIso_inv`;
* `CategoryTheory.Functor.isPivotal_of_braided`: a braided functor between symmetric rigid
  categories is pivotal.

## References

* A. Henriques, D. Penneys, J. Tener, *Categorified trace for module tensor categories over
  braided tensor categories*, [arXiv:1509.02937](https://arxiv.org/abs/1509.02937), §2.1
* M. Bärenz, J. Barrett, *Dichromatic State Sum Models for Four-Manifolds from Pivotal Functors*,
  [doi:10.1007/s00220-017-3012-9](https://doi.org/10.1007/s00220-017-3012-9), §§2.1.3–2.1.4
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §4.7
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open TauCeti

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [MonoidalCategory C]
variable {D : Type*} [Category* D] [MonoidalCategory D]

section Pivotal

variable [RigidCategory C] [PivotalCategory C] [RigidCategory D] [PivotalCategory D]
variable (F : C ⥤ D) [F.Monoidal]

/-- A strong monoidal functor `F` between pivotal categories is *pivotal* if it carries the
pivotal isomorphism `φ_X` of `C` to the pivotal isomorphism `φ_{F X}` of `D`, transported along
the comparisons `δ_X : F.obj Xᘁ ≅ (F.obj X)ᘁ` and `δ_{Xᘁ}`. -/
class IsPivotal : Prop where
  /-- The image of `φ_X` is `φ_{F X} ≫ (δ_X)ᘁ ≫ δ_{Xᘁ}⁻¹`. -/
  map_pivotalIsoApp_hom (X : C) : F.map (pivotalIsoApp X).hom =
    (pivotalIsoApp (F.obj X)).hom ≫ ((F.mapRightDualIso X).hom)ᘁ ≫ (F.mapRightDualIso Xᘁ).inv

/-- The defining identity of a pivotal functor, with the comparison `δ_{Xᘁ}` moved to the left:
`F.map φ_X ≫ δ_{Xᘁ} = φ_{F X} ≫ (δ_X)ᘁ`. -/
@[reassoc]
theorem map_pivotalIsoApp_hom_comp_mapRightDualIso_hom [F.IsPivotal] (X : C) :
    F.map (pivotalIsoApp X).hom ≫ (F.mapRightDualIso Xᘁ).hom =
      (pivotalIsoApp (F.obj X)).hom ≫ ((F.mapRightDualIso X).hom)ᘁ := by
  rw [IsPivotal.map_pivotalIsoApp_hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

variable {F} in
/-- A monoidal functor is pivotal as soon as `F.map φ_X ≫ δ_{Xᘁ} = φ_{F X} ≫ (δ_X)ᘁ` for every
`X`. -/
theorem IsPivotal.mk' (h : ∀ X : C, F.map (pivotalIsoApp X).hom ≫ (F.mapRightDualIso Xᘁ).hom =
    (pivotalIsoApp (F.obj X)).hom ≫ ((F.mapRightDualIso X).hom)ᘁ) : F.IsPivotal where
  map_pivotalIsoApp_hom X := by rw [← Category.assoc, Iso.eq_comp_inv, h]

variable {F} in
/-- A monoidal functor is pivotal if and only if it carries `φ_X` to `φ_{F X}` along the bidual
comparison `κ_X : F.obj Xᘁᘁ ≅ (F.obj X)ᘁᘁ`, that is, `F.map φ_X ≫ κ_X = φ_{F X}` for every `X`. -/
theorem isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom :
    F.IsPivotal ↔ ∀ X : C,
      F.map (pivotalIsoApp X).hom ≫ (F.mapDoubleRightDualIso X).hom =
        (pivotalIsoApp (F.obj X)).hom := by
  refine ⟨fun _ X => ?_, fun h => ⟨fun X => ?_⟩⟩
  · rw [IsPivotal.map_pivotalIsoApp_hom, Category.assoc, ← mapDoubleRightDualIso_inv,
      Iso.inv_hom_id, Category.comp_id]
  · rw [← mapDoubleRightDualIso_inv, ← h X, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A pivotal monoidal functor carries the pairing `(φ_X ▷ Xᘁ) ≫ ε` of `X` with `Xᘁ` to that of
`F X` with `(F X)ᘁ`, through the comparison `F Xᘁ ≅ (F X)ᘁ`. -/
theorem map_pivotalIsoApp_hom_whiskerRight_evaluation [F.IsPivotal] (X : C) :
    μ F X Xᘁ ≫ F.map ((pivotalIsoApp X).hom ▷ Xᘁ ≫ ε_ Xᘁ Xᘁᘁ) ≫ Functor.OplaxMonoidal.η F =
      F.obj X ◁ (F.mapRightDualIso X).hom ≫ (pivotalIsoApp (F.obj X)).hom ▷ (F.obj X)ᘁ ≫
        ε_ (F.obj X)ᘁ (F.obj X)ᘁᘁ := by
  have hφ := F.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom.mp inferInstance X
  -- The comparison `F Xᘁ ≅ (F X)ᘁ` cancels against its inverse in the evaluation of the bidual.
  calc
    _ = F.map (pivotalIsoApp X).hom ▷ F.obj Xᘁ ≫
          μ F Xᘁᘁ Xᘁ ≫ F.map (ε_ Xᘁ Xᘁᘁ) ≫ Functor.OplaxMonoidal.η F := by simp
    _ = F.obj X ◁ (F.mapRightDualIso X).hom ≫ F.map (pivotalIsoApp X).hom ▷ (F.obj X)ᘁ ≫
          (F.mapDoubleRightDualIso X).hom ▷ (F.obj X)ᘁ ≫ ε_ (F.obj X)ᘁ (F.obj X)ᘁᘁ := by
      rw [F.mapDoubleRightDualIso_hom_whiskerRight_evaluation, whisker_exchange_assoc,
        whiskerLeft_hom_inv_assoc]
    _ = _ := by rw [← hφ, comp_whiskerRight_assoc]

/-- The identity functor is pivotal. -/
instance isPivotal_id : (𝟭 C).IsPivotal where
  map_pivotalIsoApp_hom X := by simp

omit [PivotalCategory C] in
/-- A faithful strong monoidal functor is pivotal for at most one pivotal structure on its
source. -/
theorem eq_of_isPivotal [F.Faithful] (P Q : PivotalCategory C)
    (hP : @IsPivotal C _ _ D _ _ _ P _ _ F _) (hQ : @IsPivotal C _ _ D _ _ _ Q _ _ F _) :
    P = Q := by
  have hP := (@isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom
    C _ _ D _ _ _ P _ _ F _).mp hP
  have hQ := (@isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom
    C _ _ D _ _ _ Q _ _ F _).mp hQ
  refine PivotalCategory.ext (Iso.ext (NatTrans.ext (funext fun X => F.map_injective ?_)))
  exact (congrArg F.map (@pivotalIso_hom_app C _ _ _ P X)).trans
    (((cancel_mono (F.mapDoubleRightDualIso X).hom).mp ((hP X).trans (hQ X).symm)).trans
      (congrArg F.map (@pivotalIso_hom_app C _ _ _ Q X)).symm)

/-- The identity functor `𝟭 C` is pivotal from a pivotal structure `P` to a pivotal structure `Q`
if and only if `P = Q`. -/
@[simp]
theorem isPivotal_id_iff_eq {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    (P Q : PivotalCategory C) :
    @IsPivotal C _ _ C _ _ _ P _ Q (𝟭 C) _ ↔ P = Q := by
  constructor
  · exact fun h => @eq_of_isPivotal C _ _ C _ _ _ _ Q (𝟭 C) _ _ P Q h (@isPivotal_id C _ _ _ Q)
  · rintro rfl
    let := P
    infer_instance

omit [PivotalCategory C] in
/-- A pivotal functor `G` carries the value that `F.IsPivotal` prescribes for `F.map φ_X` to the
value that `(F ⋙ G).IsPivotal` prescribes for `(F ⋙ G).map φ_X`. -/
private theorem map_pivotalIsoApp_hom_comp_mapRightDualIso {E : Type*} [Category* E]
    [MonoidalCategory E] [RigidCategory E] [PivotalCategory E] (G : D ⥤ E) [G.Monoidal]
    [G.IsPivotal] (X : C) :
    G.map ((pivotalIsoApp (F.obj X)).hom ≫ ((F.mapRightDualIso X).hom)ᘁ ≫
        (F.mapRightDualIso Xᘁ).inv) =
      (pivotalIsoApp ((F ⋙ G).obj X)).hom ≫ (((F ⋙ G).mapRightDualIso X).hom)ᘁ ≫
        ((F ⋙ G).mapRightDualIso Xᘁ).inv := by
  rw [← mapDoubleRightDualIso_inv, ← mapDoubleRightDualIso_inv, Functor.map_comp,
    IsPivotal.map_pivotalIsoApp_hom, ← mapDoubleRightDualIso_inv, mapDoubleRightDualIso_comp,
    Iso.trans_inv, Functor.mapIso_inv, Category.assoc]
  simp only [Functor.comp_obj]

/-- A composite of pivotal functors is pivotal. -/
instance isPivotal_comp {E : Type*} [Category* E] [MonoidalCategory E] [RigidCategory E]
    [PivotalCategory E] (G : D ⥤ E) [G.Monoidal] [F.IsPivotal] [G.IsPivotal] :
    (F ⋙ G).IsPivotal where
  map_pivotalIsoApp_hom X := by
    rw [Functor.comp_map, IsPivotal.map_pivotalIsoApp_hom,
      map_pivotalIsoApp_hom_comp_mapRightDualIso]

/-- **A functor is pivotal if its composite with a faithful pivotal functor is pivotal.** -/
theorem IsPivotal.of_comp_faithful {E : Type*} [Category* E] [MonoidalCategory E]
    [RigidCategory E] [PivotalCategory E] (G : D ⥤ E) [G.Monoidal] [G.Faithful] [G.IsPivotal]
    [(F ⋙ G).IsPivotal] : F.IsPivotal where
  map_pivotalIsoApp_hom X := G.map_injective <|
    (IsPivotal.map_pivotalIsoApp_hom (F := F ⋙ G) X).trans
      (map_pivotalIsoApp_hom_comp_mapRightDualIso F G X).symm

/-- **A pivotal functor preserves the right trace**: the right trace of `F.map f` is the image of
the right trace of `f`, read in `𝟙_ D ⟶ 𝟙_ D` through the unit comparison of `F`. -/
theorem rightTrace_map [F.IsPivotal] {X : C} (f : X ⟶ X) :
    rightTrace (F.map f) = ε F ≫ F.map (rightTrace f) ≫ η F := by
  rw [rightTrace_eq_pivotalIsoApp, rightTrace_eq_pivotalIsoApp]
  simp only [Functor.map_comp, map_whiskerRight, Category.assoc, μ_δ_assoc]
  -- Rewrite the image of the evaluation of `(Xᘁ, Xᘁᘁ)` and of the coevaluation of `(X, Xᘁ)`
  -- through the comparisons `δ`, and use that `F` is pivotal to replace `F.map φ_X ≫ δ_{Xᘁ}`.
  rw [← mapRightDualIso_hom_whiskerRight_evaluation,
    ← comp_whiskerRight_assoc (F.map (pivotalIsoApp X).hom),
    F.map_pivotalIsoApp_hom_comp_mapRightDualIso_hom, comp_whiskerRight_assoc,
    rightAdjointMate_comp_evaluation, ← coevaluation_whiskerLeft_mapRightDualIso_inv_assoc]
  -- The comparison `δ_X` now slides around the loop and cancels against its inverse.
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, whiskerLeft_inv_hom_assoc]

/-- **A pivotal functor preserves the left trace**: the left trace of `F.map f` is the image of
the left trace of `f`, read in `𝟙_ D ⟶ 𝟙_ D` through the unit comparison of `F`. -/
theorem leftTrace_map [F.IsPivotal] {X : C} (f : X ⟶ X) :
    leftTrace (F.map f) = ε F ≫ F.map (leftTrace f) ≫ η F := by
  rw [← rightTrace_rightAdjointMate, ← rightTrace_rightAdjointMate, ← F.rightTrace_map,
    ← rightTrace_conj (F.mapRightDualIso X), mapRightDualIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- A pivotal functor preserves the coevaluation of the pivotal pairing through its tensor,
unit, and right-dual comparisons. -/
@[reassoc]
theorem map_pivotalExactPairing_coevaluation [F.IsPivotal] (X : C) :
    ε F ≫ F.map (@ExactPairing.coevaluation C _ _ Xᘁ X (pivotalExactPairing X)) ≫ δ F Xᘁ X =
      @ExactPairing.coevaluation D _ _ (F.obj X)ᘁ (F.obj X) (pivotalExactPairing (F.obj X)) ≫
        (F.mapRightDualIso X).inv ▷ F.obj X := by
  have hφ : (F.mapRightDualIso Xᘁ).inv ≫ F.map (pivotalIsoApp X).inv =
      ((F.mapRightDualIso X).inv)ᘁ ≫ (pivotalIsoApp (F.obj X)).inv := by
    rw [← cancel_mono (F.map (pivotalIsoApp X).hom ≫ (F.mapRightDualIso Xᘁ).hom),
      Category.assoc, Iso.inv_hom_id_map_assoc, Iso.inv_hom_id,
      Category.assoc, F.map_pivotalIsoApp_hom_comp_mapRightDualIso_hom, Iso.inv_hom_id_assoc,
      ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
  simp only [pivotalExactPairing_coevaluation, Functor.map_comp, map_whiskerLeft,
    Category.assoc, μ_δ, Category.comp_id]
  rw [← coevaluation_whiskerLeft_mapRightDualIso_inv_assoc, ← MonoidalCategory.whiskerLeft_comp,
    hφ, MonoidalCategory.whiskerLeft_comp, coevaluation_comp_rightAdjointMate_assoc,
    ← whisker_exchange]

/-- A pivotal functor preserves the left partial trace, with the untraced source and target
transported by the functor and the tensors identified by its monoidal comparisons. -/
theorem leftPartialTrace_map [F.IsPivotal] {X Y Z : C} (h : X ⊗ Y ⟶ X ⊗ Z) :
    leftPartialTrace (μ F X Y ≫ F.map h ≫ δ F X Z) = F.map (leftPartialTrace h) := by
  rw [leftPartialTrace_def, leftPartialTrace_def]
  -- Bring the unit and tensor comparisons next to the image of the cup and cap.
  simp only [Functor.map_comp, map_leftUnitor_inv, map_whiskerRight, map_associator,
    map_whiskerLeft, map_associator_inv, map_leftUnitor, Category.assoc, μ_δ_assoc]
  simp only [← comp_whiskerRight_assoc]
  rw [F.map_pivotalExactPairing_coevaluation, ← F.mapRightDualIso_hom_whiskerRight_evaluation]
  -- Slide the inverse dual comparison from the cup around the trace to cancel at the cap.
  simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc ((F.mapRightDualIso X).inv ▷ F.obj X),
    inv_hom_whiskerRight, id_whiskerRight, Category.id_comp]

/-- A pivotal functor preserves the right dimension. -/
theorem rightDim_map [F.IsPivotal] (X : C) :
    rightDim (F.obj X) = ε F ≫ F.map (rightDim X) ≫ η F := by
  rw [← rightTrace_id, ← rightTrace_id, ← F.map_id, F.rightTrace_map]

/-- A pivotal functor preserves the left dimension. -/
theorem leftDim_map [F.IsPivotal] (X : C) :
    leftDim (F.obj X) = ε F ≫ F.map (leftDim X) ≫ η F := by
  rw [← leftTrace_id, ← leftTrace_id, ← F.map_id, F.leftTrace_map]

variable [SphericalCategory C] [SphericalCategory D]

/-- A pivotal functor between spherical categories preserves the trace. -/
theorem trace_map [F.IsPivotal] {X : C} (f : X ⟶ X) :
    trace (F.map f) = ε F ≫ F.map (trace f) ≫ η F := by
  rw [trace_eq_rightTrace, trace_eq_rightTrace, F.rightTrace_map]

/-- A pivotal functor between spherical categories preserves the quantum dimension. -/
theorem quantumDim_map [F.IsPivotal] (X : C) :
    quantumDim (F.obj X) = ε F ≫ F.map (quantumDim X) ≫ η F := by
  rw [quantumDim_eq_rightDim, quantumDim_eq_rightDim, F.rightDim_map]

end Pivotal

section Braided

variable [BraidedCategory C] [RightRigidCategory C] [BraidedCategory D] [RightRigidCategory D]
variable (F : C ⥤ D) [F.Braided]

/-- A braided functor carries the Drinfeld isomorphism of `X` to that of `F.obj X`, transported
along the comparisons `δ_X : F.obj Xᘁ ≅ (F.obj X)ᘁ` and `δ_{Xᘁ}`. -/
@[reassoc]
theorem map_drinfeldIso_hom_comp_mapRightDualIso_hom (X : C) :
    F.map (drinfeldIso X).hom ≫ (F.mapRightDualIso Xᘁ).hom =
      (drinfeldIso (F.obj X)).hom ≫ ((F.mapRightDualIso X).hom)ᘁ := by
  refine ExactPairing.rightHom_ext (X := F.obj Xᘁ) ?_
  -- Both sides evaluate to the braided evaluation of `(F.obj X, F.obj Xᘁ)`: on the left, this is
  -- the image of the corresponding identity in `C`.
  have h : F.map ((drinfeldIso X).hom ▷ Xᘁ) ≫ F.map (ε_ Xᘁ Xᘁᘁ) =
      F.map (β_ X Xᘁ).hom ≫ F.map (ε_ X Xᘁ) := by
    rw [← F.map_comp, drinfeldIso_hom_comp_evaluation, F.map_comp]
  simp only [comp_whiskerRight, Category.assoc, mapRightDualIso_hom_whiskerRight_evaluation,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, μ_natural_left_assoc,
    reassoc_of% h, LaxBraided.braided_assoc, drinfeldIso_hom_comp_evaluation,
    BraidedCategory.braiding_naturality_right_assoc]

/-- A braided functor carries the Drinfeld isomorphism of `X` to that of `F.obj X` along the
bidual comparison `κ_X : F.obj Xᘁᘁ ≅ (F.obj X)ᘁᘁ`: `F.map u_X ≫ κ_X = u_{F X}`. -/
@[reassoc]
theorem map_drinfeldIso_hom_comp_mapDoubleRightDualIso_hom (X : C) :
    F.map (drinfeldIso X).hom ≫ (F.mapDoubleRightDualIso X).hom = (drinfeldIso (F.obj X)).hom := by
  rw [mapDoubleRightDualIso_hom, map_drinfeldIso_hom_comp_mapRightDualIso_hom_assoc,
    ← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id, Category.comp_id]

/-- A braided functor carries the inverse Drinfeld isomorphism of `X` to that of `F.obj X`, after
the bidual comparison: `F.map u_X⁻¹ = κ_X ≫ u_{F X}⁻¹`. -/
theorem map_drinfeldIso_inv (X : C) :
    F.map (drinfeldIso X).inv =
      (F.mapDoubleRightDualIso X).hom ≫ (drinfeldIso (F.obj X)).inv := by
  rw [Iso.eq_comp_inv, ← map_drinfeldIso_hom_comp_mapDoubleRightDualIso_hom, ← F.map_comp_assoc,
    Iso.inv_hom_id, F.map_id, Category.id_comp]

end Braided

section Symmetric

variable [SymmetricCategory C] [RigidCategory C] [SymmetricCategory D] [RigidCategory D]

/-- A braided functor between symmetric rigid categories is pivotal for their canonical pivotal
structures. -/
instance isPivotal_of_braided (F : C ⥤ D) [F.Braided] : F.IsPivotal :=
  IsPivotal.mk' fun X => by
    simpa only [pivotalIsoApp_eq_drinfeldIso] using F.map_drinfeldIso_hom_comp_mapRightDualIso_hom X

end Symmetric

end CategoryTheory.Functor
