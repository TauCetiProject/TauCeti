/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Exact
public import TauCeti.CategoryTheory.Center.Decomposition
public import TauCeti.CategoryTheory.Monoidal.Action.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.Scalar.Center
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Schur

/- AI assistance: aided by Muse Spark and Codex -/

/-!
# Faithfulness for actions of multitensor categories

For a split tensor unit, the two actions of its summand idempotents detect the left and right
corners of an object. The dual evaluation of a nonzero corner is nonzero in the corresponding
simple unit summand. Evaluation on a fixed module object preserves that quotient when the
action preserves epimorphisms.

The support definition is Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*,
Definition 7.12.9, p. 156. The finite exact hypotheses for the dual-category application
are those of the corrected opening of §7.12.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped BigOperators

namespace SplitTensorUnit

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C]
  {ι : Type*} {U : ι → C} [HasBiproduct U]
  (splitting : 𝟙_ C ≅ ⨁ U)

/-- The inclusion of a summand of the chosen tensor-unit biproduct. -/
noncomputable def incl (i : ι) : U i ⟶ 𝟙_ C :=
  biproduct.ι U i ≫ splitting.inv

/-- The projection to a summand of the chosen tensor-unit biproduct. -/
noncomputable def proj (i : ι) : 𝟙_ C ⟶ U i :=
  splitting.hom ≫ biproduct.π U i

@[reassoc (attr := simp)]
theorem incl_proj_self (i : ι) : incl splitting i ≫ proj splitting i = 𝟙 (U i) := by
  simp [incl, proj]

@[reassoc]
theorem incl_proj_ne {i j : ι} (h : i ≠ j) : incl splitting i ≫ proj splitting j = 0 := by
  simp [incl, proj, biproduct.ι_π_ne _ h]

/-- The tensor-unit idempotent selecting a chosen summand. -/
noncomputable def projector (i : ι) : End (𝟙_ C) :=
  End.of (proj splitting i ≫ incl splitting i)

@[simp]
theorem projector_asHom (i : ι) :
    (projector splitting i).asHom = proj splitting i ≫ incl splitting i := by
  rfl

/-- The summand projectors add to the identity of the unit. -/
theorem sum_inclusions_projections [Fintype ι] :
    ∑ i, proj splitting i ≫ incl splitting i = 𝟙 (𝟙_ C) := by
  simp only [incl, proj, Category.assoc, ← Preadditive.comp_sum]
  simp only [← Category.assoc (biproduct.π U _), ← Preadditive.sum_comp,
    biproduct.total, Category.id_comp, Iso.hom_inv_id]

section PreadditiveTensor

variable [MonoidalPreadditive C]

omit [MonoidalPreadditive C] in
private theorem scalarApp_self (s : End (𝟙_ C) →+* CatCenter C)
    (hUnit : ∀ p, (s p).app (𝟙_ C) = p.asHom) (i : ι) :
    (s (projector splitting i)).app (U i) = 𝟙 (U i) := by
  have h := (s (projector splitting i)).naturality (incl splitting i)
  rw [hUnit, projector_asHom, incl_proj_self_assoc] at h
  calc
    (s (projector splitting i)).app (U i) =
        ((s (projector splitting i)).app (U i) ≫ incl splitting i) ≫ proj splitting i := by
      simp
    _ = 𝟙 (U i) := by rw [← h, incl_proj_self]

omit [MonoidalPreadditive C] in
private theorem scalarApp_ne (s : End (𝟙_ C) →+* CatCenter C)
    (hUnit : ∀ p, (s p).app (𝟙_ C) = p.asHom) {i j : ι} (hij : i ≠ j) :
    (s (projector splitting i)).app (U j) = 0 := by
  have h := (s (projector splitting i)).naturality (incl splitting j)
  rw [hUnit, projector_asHom, incl_proj_ne_assoc splitting hij.symm, zero_comp] at h
  calc
    (s (projector splitting i)).app (U j) =
        ((s (projector splitting i)).app (U j) ≫ incl splitting j) ≫ proj splitting j := by
      simp
    _ = 0 := by rw [← h, zero_comp]

/-- The right action of the selected scalar is the identity on its own unit summand. -/
@[simp]
theorem rightProjector_summand (i : ι) :
    (scalarRightRingHom C (projector splitting i)).app (U i) = 𝟙 _ :=
  scalarApp_self splitting (scalarRightRingHom C) End.scalarRightRingHom_app_unit i

/-- The left action of the selected scalar is the identity on its own unit summand. -/
@[simp]
theorem leftProjector_summand (i : ι) :
    (scalarLeftRingHom C (projector splitting i)).app (U i) = 𝟙 _ :=
  scalarApp_self splitting (scalarLeftRingHom C) End.scalarLeftRingHom_app_unit i

/-- The right action of the selected scalar vanishes on every other unit summand. -/
theorem rightProjector_summand_ne {i j : ι} (h : i ≠ j) :
    (scalarRightRingHom C (projector splitting i)).app (U j) = 0 :=
  scalarApp_ne splitting (scalarRightRingHom C) End.scalarRightRingHom_app_unit h

/-- The left action of the selected scalar vanishes on every other unit summand. -/
theorem leftProjector_summand_ne {i j : ι} (h : i ≠ j) :
    (scalarLeftRingHom C (projector splitting i)).app (U j) = 0 :=
  scalarApp_ne splitting (scalarLeftRingHom C) End.scalarLeftRingHom_app_unit h

omit [MonoidalPreadditive C] in
private theorem comp_proj_ne_zero
    (s : End (𝟙_ C) →+* CatCenter C)
    (hUnit : ∀ p, (s p).app (𝟙_ C) = p.asHom)
    {X : C} (i : ι) (hX : (s (projector splitting i)).app X = 𝟙 X)
    {f : X ⟶ 𝟙_ C} (hf : f ≠ 0) :
    f ≫ proj splitting i ≠ 0 := by
  intro hz
  have h := (s (projector splitting i)).naturality f
  rw [hUnit, projector_asHom, hX, Category.id_comp, ← Category.assoc, hz, zero_comp] at h
  exact hf h.symm

/-- Evaluation of a nonzero object supported on the right at a simple summand maps
epimorphically to that summand. -/
theorem epi_rightEvaluation [HasImages C] [HasEqualizers C]
    {X : C} [HasRightDual X] (i : ι) [Simple (U i)]
    (hX : ¬ IsZero X)
    (hSupport : (scalarRightRingHom C (projector splitting i)).app X = 𝟙 X) :
    Epi (ε_ X Xᘁ ≫ proj splitting i) := by
  apply epi_of_ne_zero_to_simple
  apply comp_proj_ne_zero splitting (scalarRightRingHom C) End.scalarRightRingHom_app_unit i
  · rw [End.scalarRightRingHom_app_tensor, hSupport, whiskerLeft_id]
  · exact evaluation_ne_zero hX

/-- Evaluation of a nonzero object supported on the left at a simple summand maps
epimorphically to that summand. -/
theorem epi_leftEvaluation [HasImages C] [HasEqualizers C]
    {X : C} [HasLeftDual X] (i : ι) [Simple (U i)]
    (hX : ¬ IsZero X)
    (hSupport : (scalarLeftRingHom C (projector splitting i)).app X = 𝟙 X) :
    Epi (ε_ (ᘁX) X ≫ proj splitting i) := by
  apply epi_of_ne_zero_to_simple
  apply comp_proj_ne_zero splitting (scalarLeftRingHom C) End.scalarLeftRingHom_app_unit i
  · rw [End.scalarLeftRingHom_app_tensor, hSupport, id_whiskerRight]
  · exact evaluation_ne_zero (fun hz ↦ hX (isZero_right_of_isZero_left hz))

end PreadditiveTensor

include splitting in
/-- A finite unit splitting detects whether the image of the unit under an additive
functor is zero. -/
theorem isZero_unit_obj_of_isZero_summand_obj [Finite ι] {D : Type*} [Category D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (h : ∀ i, IsZero (F.obj (U i))) :
    IsZero (F.obj (𝟙_ C)) := by
  classical
  let := Fintype.ofFinite ι
  apply IsZero.of_epi_eq_zero (𝟙 _)
  have hsum : ∑ i, F.map (proj splitting i ≫ incl splitting i) = 𝟙 _ := by
    rw [← Functor.map_sum, sum_inclusions_projections]
    exact F.map_id _
  rw [← hsum]
  exact Finset.sum_eq_zero (fun i _ ↦ by
    rw [Functor.map_comp, (h i).eq_of_tgt (F.map (proj splitting i)) 0, zero_comp])

section Action

open MonoidalLeftAction

variable {M : Type*} [Category M] [Preadditive M] [MonoidalLeftAction C M]

/-- An object acts by zero when every value of its native action functor is zero. -/
@[expose]
def ActsByZero (X : C) : Prop :=
  ∀ m : M, IsZero ((actionLeft M X).obj m)

omit [Preadditive C] in
/-- Acting by zero means that the action functor is a zero object of the functor category. -/
theorem actsByZero_iff_isZero_actionLeft (X : C) :
    ActsByZero (M := M) X ↔ IsZero (actionLeft M X) := by
  constructor
  · intro h
    apply IsZero.of_epi_eq_zero (𝟙 _)
    ext m
    exact (h m).eq_of_src _ _
  · intro h m
    exact ((evaluation M M).obj m).map_isZero h

omit [Preadditive C] [Preadditive M] in
private theorem actsByZero_tensor_of_left {X Y : C} (h : ActsByZero (M := M) X) :
    ActsByZero (M := M) (X ⊗ Y) :=
  fun m ↦ (h ((actionLeft M Y).obj m)).of_iso (αₗ X Y m)

omit [Preadditive C] in
private theorem actsByZero_tensor_of_right {X Y : C} [(actionLeft M X).Additive]
    (h : ActsByZero (M := M) Y) : ActsByZero (M := M) (X ⊗ Y) :=
  fun m ↦ ((actionLeft M X).map_isZero (h m)).of_iso (αₗ X Y m)

variable [∀ m : M, (actionRight C m).PreservesEpimorphisms]

omit [Preadditive C] in
private theorem actsByZero_of_epi {X Y : C} (f : X ⟶ Y) [Epi f]
    (h : ActsByZero (M := M) X) : ActsByZero (M := M) Y := by
  intro m
  have hm : Epi ((actionRight C m).map f) := (actionRight C m).map_epi f
  exact IsZero.of_epi_eq_zero ((actionRight C m).map f) ((h m).eq_of_src _ _)

variable [∀ X : C, (actionLeft M X).Additive]

private theorem actsByZero_rightSummand_of_support
    [MonoidalPreadditive C] [HasImages C] [HasEqualizers C]
    {X : C} [HasRightDual X] (i : ι) [Simple (U i)]
    (hX : ¬ IsZero X)
    (hSupport : (scalarRightRingHom C (projector splitting i)).app X = 𝟙 X)
    (h : ActsByZero (M := M) X) : ActsByZero (M := M) (U i) := by
  have he := epi_rightEvaluation splitting i hX hSupport
  exact actsByZero_of_epi (ε_ X Xᘁ ≫ proj splitting i) (actsByZero_tensor_of_right h)

omit [∀ X : C, (actionLeft M X).Additive] in
private theorem actsByZero_leftSummand_of_support
    [MonoidalPreadditive C] [HasImages C] [HasEqualizers C]
    {X : C} [HasLeftDual X] (i : ι) [Simple (U i)]
    (hX : ¬ IsZero X)
    (hSupport : (scalarLeftRingHom C (projector splitting i)).app X = 𝟙 X)
    (h : ActsByZero (M := M) X) : ActsByZero (M := M) (U i) := by
  have he := epi_leftEvaluation splitting i hX hSupport
  exact actsByZero_of_epi (ε_ (ᘁX) X ≫ proj splitting i) (actsByZero_tensor_of_left h)

include splitting in
/-- A nonzero corner with simple left and right unit summands transfers being killed by
the action in both directions. -/
theorem actsByZero_iff_of_nonzero_corner
    [MonoidalPreadditive C] [HasImages C] [HasEqualizers C] [RigidCategory C]
    (X : C) (i j : ι) [Simple (U i)] [Simple (U j)]
    (hX : ¬ IsZero ((U i ⊗ X) ⊗ U j)) :
    ActsByZero (M := M) (U i) ↔ ActsByZero (M := M) (U j) := by
  constructor
  · intro hi
    apply actsByZero_rightSummand_of_support splitting j hX
    · simp only [End.scalarRightRingHom_app_tensor, rightProjector_summand, whiskerLeft_id]
    · exact actsByZero_tensor_of_left (actsByZero_tensor_of_left hi)
  · intro hj
    apply actsByZero_leftSummand_of_support splitting i hX
    · simp only [End.scalarLeftRingHom_app_tensor, leftProjector_summand, id_whiskerRight]
    · exact actsByZero_tensor_of_right hj

include splitting in
/-- Faithfulness in the sense of the split unit is equivalent to detecting every nonzero
object of the actor. -/
theorem detects_all_iff_detects_unitSummands [Finite ι]
    [MonoidalPreadditive C] [HasImages C] [HasEqualizers C] [RightRigidCategory C]
    [∀ i, Simple (U i)] :
    (∀ X : C, ¬ IsZero X → ¬ ActsByZero (M := M) X) ↔
      (∀ i, ¬ ActsByZero (M := M) (U i)) := by
  constructor
  · intro h i
    exact h (U i) (Simple.not_isZero (U i))
  · intro hu X hX hA
    classical
    have hs : ∃ i, ¬ IsZero (X ⊗ U i) := by
      by_contra! hz
      have ht := isZero_unit_obj_of_isZero_summand_obj splitting (tensorLeft X) hz
      exact hX (ht.of_iso (ρ_ X).symm)
    obtain ⟨i, hi⟩ := hs
    apply hu i
    apply actsByZero_rightSummand_of_support splitting i hi
    · simp only [End.scalarRightRingHom_app_tensor, rightProjector_summand, whiskerLeft_id]
    · exact actsByZero_tensor_of_left hA

end Action

section Cut

open CatCenter

variable [Finite ι] [MonoidalPreadditive C]

omit [MonoidalPreadditive C] in
private theorem eq_of_precomp_tensorUnitSummands {D : Type*} [Category D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {Y : D} {f g : F.obj (𝟙_ C) ⟶ Y}
    (h : ∀ i, F.map (incl splitting i) ≫ f = F.map (incl splitting i) ≫ g) : f = g := by
  let := Fintype.ofFinite ι
  have e : ∑ i, F.map (proj splitting i) ≫ F.map (incl splitting i) = 𝟙 _ := by
    simp only [← Functor.map_comp]
    rw [← Functor.map_sum, sum_inclusions_projections]
    exact F.map_id _
  calc
    f = (∑ i, F.map (proj splitting i) ≫ F.map (incl splitting i)) ≫ f := by
      rw [e, Category.id_comp]
    _ = (∑ i, F.map (proj splitting i) ≫ F.map (incl splitting i)) ≫ g := by
      simp only [Preadditive.sum_comp, Category.assoc, h]
    _ = g := by rw [e, Category.id_comp]

private noncomputable def cornerIncl (X : C) (i j : ι) : (U i ⊗ X) ⊗ U j ⟶ X :=
  (U i ⊗ X) ◁ incl splitting j ≫ (incl splitting i ▷ X) ▷ (𝟙_ C) ≫
    (ρ_ (𝟙_ C ⊗ X)).hom ≫ (λ_ X).hom

private theorem eq_of_precomp_corners {X Y : C} {f g : X ⟶ Y}
    (h : ∀ i j, cornerIncl splitting X i j ≫ f = cornerIncl splitting X i j ≫ g) :
    f = g := by
  apply (cancel_epi ((ρ_ (𝟙_ C ⊗ X)).hom ≫ (λ_ X).hom)).1
  apply eq_of_precomp_tensorUnitSummands splitting (tensorRight X ⋙ tensorRight (𝟙_ C))
  intro i
  apply eq_of_precomp_tensorUnitSummands splitting (tensorLeft (U i ⊗ X))
  intro j
  change ((_ ◁ incl splitting j) ≫ (_ ▷ X ▷ (𝟙_ C)) ≫ _) =
    ((_ ◁ incl splitting j) ≫ (_ ▷ X ▷ (𝟙_ C)) ≫ _)
  simpa only [cornerIncl, Category.assoc] using h i j

/-- The scalar projector selecting the summands indexed by a finite cut. -/
noncomputable def cutScalar (S : Finset ι) : End (𝟙_ C) :=
  ∑ i ∈ S, projector splitting i

omit [Finite ι] [MonoidalPreadditive C] in
private theorem cutScalar_summand [DecidableEq ι] (s : End (𝟙_ C) →+* CatCenter C)
    (hUnit : ∀ p, (s p).app (𝟙_ C) = p.asHom) (S : Finset ι) (i : ι) :
    (s (cutScalar splitting S)).app (U i) = if i ∈ S then 𝟙 (U i) else 0 := by
  simp only [cutScalar, map_sum, CatCenter.app_sum]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, Finset.sum_eq_single_of_mem i hi]
    · exact scalarApp_self splitting s hUnit i
    · exact fun j _ hji ↦ scalarApp_ne splitting s hUnit hji
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun j hj ↦
      scalarApp_ne splitting s hUnit (fun hji ↦ hi (hji ▸ hj))

omit [Finite ι] [MonoidalPreadditive C] in
/-- The scalar of a finite cut is idempotent. -/
theorem cutScalar_idempotent (S : Finset ι) : IsIdempotentElem (cutScalar splitting S) := by
  classical
  unfold IsIdempotentElem cutScalar
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi]
  · apply End.homEquiv.injective
    change (proj splitting i ≫ incl splitting i) ≫ (proj splitting i ≫ incl splitting i) =
      proj splitting i ≫ incl splitting i
    simp
  · intro j _ hj
    apply End.homEquiv.injective
    change (proj splitting j ≫ incl splitting j) ≫ (proj splitting i ≫ incl splitting i) = 0
    rw [Category.assoc, incl_proj_ne_assoc splitting hj, zero_comp, comp_zero]

/-- If the mixed corners for a cut vanish, the corresponding scalar has the same left and right
action on every object. -/
theorem cutScalar_left_eq_right (S : Finset ι)
    (h : ∀ i j, (i ∈ S ↔ j ∈ S) ∨ ∀ X : C, IsZero ((U i ⊗ X) ⊗ U j)) :
    scalarLeftRingHom C (cutScalar splitting S) =
      scalarRightRingHom C (cutScalar splitting S) := by
  classical
  ext X
  apply eq_of_precomp_corners splitting
  intro i j
  cases h i j with
  | inr hz => exact (hz X).eq_of_src _ _
  | inl hmem =>
    rw [(scalarLeftRingHom C _).naturality (cornerIncl splitting X i j),
      (scalarRightRingHom C _).naturality (cornerIncl splitting X i j)]
    simp only [End.scalarLeftRingHom_app_tensor, End.scalarRightRingHom_app_tensor,
      cutScalar_summand splitting (scalarLeftRingHom C) End.scalarLeftRingHom_app_unit,
      cutScalar_summand splitting (scalarRightRingHom C) End.scalarRightRingHom_app_unit,
      ← hmem]
    split_ifs <;> simp

end Cut

end SplitTensorUnit

/-!
## Factors from a central scalar

When the left and right actions of an idempotent scalar agree, the category where it
acts as the identity uses its image on the original unit as the new tensor unit.
-/

namespace BalancedScalar

open CatCenter

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {r : End (𝟙_ C)}

private theorem isIdempotentLeft (hr : IsIdempotentElem r) :
    IsIdempotentElem (scalarLeftRingHom C r) := by
  rw [IsIdempotentElem, ← map_mul, hr.eq]

variable [IsIdempotentComplete C] (hr : IsIdempotentElem r)
  (h : scalarLeftRingHom C r = scalarRightRingHom C r)

private abbrev factor := (scalarLeftRingHom C r).isIdentityOn.FullSubcategory

private noncomputable abbrev unit : factor (C := C) (r := r) :=
  ⟨image (isIdempotentLeft hr) (𝟙_ C), isIdentityOn_image _ _⟩

private noncomputable abbrev unitIncl := imageι (isIdempotentLeft hr) (𝟙_ C)

private noncomputable abbrev unitProj := imageπ (isIdempotentLeft hr) (𝟙_ C)

@[reassoc]
private theorem leftProjIncl (X : factor (C := C) (r := r)) :
    (unitProj hr ▷ X.obj) ≫ (unitIncl hr ▷ X.obj) = 𝟙 (𝟙_ C ⊗ X.obj) := by
  rw [← comp_whiskerRight, imageπ_imageι, End.scalarLeftRingHom_app_unit]
  have e := X.property
  rw [isIdentityOn_iff, End.scalarLeftRingHom_app] at e
  rw [← Iso.inv_hom_id (λ_ X.obj)] at e
  exact (cancel_mono (λ_ X.obj).hom).1 ((cancel_epi (λ_ X.obj).inv).1 (by
    simpa only [Category.assoc, Category.id_comp] using e))

include h in
@[reassoc]
private theorem rightProjIncl (X : factor (C := C) (r := r)) :
    (X.obj ◁ unitProj hr) ≫ (X.obj ◁ unitIncl hr) = 𝟙 (X.obj ⊗ 𝟙_ C) := by
  rw [← whiskerLeft_comp, imageπ_imageι, End.scalarLeftRingHom_app_unit]
  have e := X.property
  have e' := congrArg (fun z : CatCenter C ↦ z.app X.obj) h
  rw [isIdentityOn_iff, e', End.scalarRightRingHom_app] at e
  rw [← Iso.inv_hom_id (ρ_ X.obj)] at e
  exact (cancel_mono (ρ_ X.obj).hom).1 ((cancel_epi (ρ_ X.obj).inv).1 (by
    simpa only [Category.assoc, Category.id_comp] using e))

include h in
@[instance_reducible]
private noncomputable def factorStruct : MonoidalCategoryStruct (factor (C := C) (r := r)) where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj, by
    rw [isIdentityOn_iff, End.scalarLeftRingHom_app_tensor, isIdentityOn_iff.1 X.property,
      id_whiskerRight]⟩
  tensorHom f g := ObjectProperty.homMk (f.hom ⊗ₘ g.hom)
  whiskerLeft X _ _ g := ObjectProperty.homMk (X.obj ◁ g.hom)
  whiskerRight f Y := ObjectProperty.homMk (f.hom ▷ Y.obj)
  tensorUnit := unit hr
  associator X Y Z := ObjectProperty.isoMk _ (α_ X.obj Y.obj Z.obj)
  leftUnitor X := ObjectProperty.isoMk _
    { hom := unitIncl hr ▷ X.obj ≫ (λ_ X.obj).hom
      inv := (λ_ X.obj).inv ≫ unitProj hr ▷ X.obj
      hom_inv_id := by
        simp [← comp_whiskerRight, imageι_imageπ]
      inv_hom_id := by
        simp only [Category.assoc, leftProjIncl_assoc, Iso.inv_hom_id] }
  rightUnitor X := ObjectProperty.isoMk _
    { hom := X.obj ◁ unitIncl hr ≫ (ρ_ X.obj).hom
      inv := (ρ_ X.obj).inv ≫ X.obj ◁ unitProj hr
      hom_inv_id := by
        simp [← whiskerLeft_comp, imageι_imageπ]
      inv_hom_id := by
        simp only [Category.assoc, rightProjIncl_assoc hr h, Iso.inv_hom_id] }

/-- The full subcategory where a balanced scalar idempotent acts as the identity is
monoidal, with its unit obtained by splitting the idempotent on the original unit. -/
@[instance_reducible]
private noncomputable def factorMonoidal : MonoidalCategory (factor (C := C) (r := r)) := by
  letI := factorStruct hr h
  exact MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y ↦ ObjectProperty.hom_ext _ (by
      exact id_tensorHom_id X.obj Y.obj))
    (id_tensorHom := fun X _ _ f ↦ ObjectProperty.hom_ext _ (by
      exact id_tensorHom X.obj f.hom))
    (tensorHom_id := fun f X ↦ ObjectProperty.hom_ext _ (by
      exact tensorHom_id f.hom X.obj))
    (tensorHom_comp_tensorHom := fun f g f' g' ↦ ObjectProperty.hom_ext _ (by
      exact tensorHom_comp_tensorHom f.hom g.hom f'.hom g'.hom))
    (associator_naturality := fun f g k ↦ ObjectProperty.hom_ext _ (by
      exact associator_naturality f.hom g.hom k.hom))
    (leftUnitor_naturality := fun {X Y} f ↦ ObjectProperty.hom_ext _ (by
      change (𝟙 (unit hr).obj ⊗ₘ f.hom) ≫ unitIncl hr ▷ Y.obj ≫ (λ_ Y.obj).hom =
        (unitIncl hr ▷ X.obj ≫ (λ_ X.obj).hom) ≫ f.hom
      rw [id_tensorHom, whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]))
    (rightUnitor_naturality := fun {X Y} f ↦ ObjectProperty.hom_ext _ (by
      change (f.hom ⊗ₘ 𝟙 (unit hr).obj) ≫ Y.obj ◁ unitIncl hr ≫ (ρ_ Y.obj).hom =
        (X.obj ◁ unitIncl hr ≫ (ρ_ X.obj).hom) ≫ f.hom
      rw [tensorHom_id, ← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]))
    (pentagon := fun W X Y Z ↦ ObjectProperty.hom_ext _ (by
      change ((α_ W.obj X.obj Y.obj).hom ⊗ₘ 𝟙 Z.obj) ≫
        (α_ W.obj (X.obj ⊗ Y.obj) Z.obj).hom ≫
          (𝟙 W.obj ⊗ₘ (α_ X.obj Y.obj Z.obj).hom) =
          (α_ (W.obj ⊗ X.obj) Y.obj Z.obj).hom ≫ (α_ W.obj X.obj (Y.obj ⊗ Z.obj)).hom
      simpa only [id_tensorHom, tensorHom_id] using pentagon W.obj X.obj Y.obj Z.obj))
    (triangle := fun X Y ↦ ObjectProperty.hom_ext _ (by
      change (α_ X.obj (unit hr).obj Y.obj).hom ≫
        (𝟙 X.obj ⊗ₘ (unitIncl hr ▷ Y.obj ≫ (λ_ Y.obj).hom)) =
          ((X.obj ◁ unitIncl hr ≫ (ρ_ X.obj).hom) ⊗ₘ 𝟙 Y.obj)
      rw [id_tensorHom, tensorHom_id, whiskerLeft_comp, comp_whiskerRight,
        ← Category.assoc, ← associator_naturality_middle, Category.assoc, triangle]))

omit [IsIdempotentComplete C] in
include hr h in
private theorem app_tensorHom (X Y : C) :
    ((scalarLeftRingHom C r).app X ⊗ₘ (scalarLeftRingHom C r).app Y) =
      (scalarLeftRingHom C r).app (X ⊗ Y) := by
  rw [tensorHom_def, ← End.scalarLeftRingHom_app_tensor, h,
    ← End.scalarRightRingHom_app_tensor, ← h, ← CatCenter.mul_app, (isIdempotentLeft hr).eq]

private noncomputable def imageTensorIso (X Y : C) :
    image (isIdempotentLeft hr) X ⊗ image (isIdempotentLeft hr) Y ≅
      image (isIdempotentLeft hr) (X ⊗ Y) where
  hom := (imageι (isIdempotentLeft hr) X ⊗ₘ imageι (isIdempotentLeft hr) Y) ≫
    imageπ (isIdempotentLeft hr) (X ⊗ Y)
  inv := imageι (isIdempotentLeft hr) (X ⊗ Y) ≫
    (imageπ (isIdempotentLeft hr) X ⊗ₘ imageπ (isIdempotentLeft hr) Y)
  hom_inv_id := by
    rw [Category.assoc, imageπ_imageι_assoc, ← app_tensorHom hr h,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [imageι_app_assoc, imageι_imageπ, id_tensorHom_id]
  inv_hom_id := by
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, imageπ_imageι, imageπ_imageι,
      app_tensorHom hr h]
    rw [imageι_app_assoc, imageι_imageπ]

@[reassoc (attr := simp)]
private theorem imageTensorIso_hom_ι (X Y : C) :
    (imageTensorIso hr h X Y).hom ≫ imageι (isIdempotentLeft hr) (X ⊗ Y) =
      imageι (isIdempotentLeft hr) X ⊗ₘ imageι (isIdempotentLeft hr) Y := by
  dsimp [imageTensorIso]
  rw [Category.assoc, imageπ_imageι, ← app_tensorHom hr h, tensorHom_comp_tensorHom,
    imageι_app, imageι_app]

include hr h in
private theorem imageTensor_leftUnit (X : C) :
    unitIncl hr ▷ image _ X ≫ (λ_ (image _ X)).hom =
      (imageTensorIso hr h (𝟙_ C) X).hom ≫ ((imageFunctor _).map (λ_ X).hom).hom := by
  rw [← cancel_mono (imageι (isIdempotentLeft hr) X)]
  simp only [Category.assoc, imageFunctor_map_hom_imageι, imageTensorIso_hom_ι_assoc]
  rw [← leftUnitor_naturality]
  simp only [tensorHom_def, Category.assoc]

include hr h in
private theorem imageTensor_rightUnit (X : C) :
    image _ X ◁ unitIncl hr ≫ (ρ_ (image _ X)).hom =
      (imageTensorIso hr h X (𝟙_ C)).hom ≫ ((imageFunctor _).map (ρ_ X).hom).hom := by
  rw [← cancel_mono (imageι (isIdempotentLeft hr) X)]
  simp only [Category.assoc, imageFunctor_map_hom_imageι, imageTensorIso_hom_ι_assoc]
  rw [← rightUnitor_naturality]
  simp only [tensorHom_def', Category.assoc]

include hr h in
private theorem imageTensor_assoc (X Y Z : C) :
    (imageTensorIso hr h X Y).hom ▷ image _ Z ≫
      (imageTensorIso hr h (X ⊗ Y) Z).hom ≫ ((imageFunctor _).map (α_ X Y Z).hom).hom =
    (α_ (image _ X) (image _ Y) (image _ Z)).hom ≫ image _ X ◁
      (imageTensorIso hr h Y Z).hom ≫ (imageTensorIso hr h X (Y ⊗ Z)).hom := by
  rw [← cancel_mono (imageι (isIdempotentLeft hr) (X ⊗ (Y ⊗ Z)))]
  simp only [Category.assoc, imageFunctor_map_hom_imageι, imageTensorIso_hom_ι_assoc,
    imageTensorIso_hom_ι]
  rw [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom,
    imageTensorIso_hom_ι, imageTensorIso_hom_ι, associator_naturality]

private noncomputable def imageCoreMonoidal :
    letI := factorMonoidal hr h
    (imageFunctor (isIdempotentLeft hr)).CoreMonoidal := by
  letI := factorMonoidal hr h
  refine
    { εIso := Iso.refl _
      μIso := fun X Y ↦ ObjectProperty.isoMk _ (imageTensorIso hr h X Y)
      μIso_hom_natural_left := ?_
      μIso_hom_natural_right := ?_
      associativity := ?_
      left_unitality := ?_
      right_unitality := ?_ }
  · intro X Y f Z
    apply ObjectProperty.hom_ext
    change ((imageFunctor _).map f).hom ▷ image _ Z ≫ (imageTensorIso hr h Y Z).hom =
      (imageTensorIso hr h X Z).hom ≫ ((imageFunctor _).map (f ▷ Z)).hom
    rw [← cancel_mono (imageι (isIdempotentLeft hr) (Y ⊗ Z)), Category.assoc,
      imageTensorIso_hom_ι, Category.assoc, imageFunctor_map_hom_imageι,
      imageTensorIso_hom_ι_assoc]
    rw [whiskerRight_comp_tensorHom, imageFunctor_map_hom_imageι, tensorHom_comp_whiskerRight]
  · intro X Y Z f
    apply ObjectProperty.hom_ext
    change image _ Z ◁ ((imageFunctor _).map f).hom ≫ (imageTensorIso hr h Z Y).hom =
      (imageTensorIso hr h Z X).hom ≫ ((imageFunctor _).map (Z ◁ f)).hom
    rw [← cancel_mono (imageι (isIdempotentLeft hr) (Z ⊗ Y)), Category.assoc,
      imageTensorIso_hom_ι, Category.assoc, imageFunctor_map_hom_imageι,
      imageTensorIso_hom_ι_assoc]
    rw [whiskerLeft_comp_tensorHom, imageFunctor_map_hom_imageι, tensorHom_comp_whiskerLeft]
  · intro X Y Z
    exact ObjectProperty.hom_ext _ (imageTensor_assoc hr h X Y Z)
  · intro X
    apply ObjectProperty.hom_ext
    change unitIncl hr ▷ image _ X ≫ (λ_ (image _ X)).hom =
      𝟙 _ ▷ image _ X ≫ (imageTensorIso hr h (𝟙_ C) X).hom ≫
        ((imageFunctor _).map (λ_ X).hom).hom
    rw [id_whiskerRight, Category.id_comp]
    exact imageTensor_leftUnit hr h X
  · intro X
    apply ObjectProperty.hom_ext
    change image _ X ◁ unitIncl hr ≫ (ρ_ (image _ X)).hom =
      image _ X ◁ 𝟙 _ ≫ (imageTensorIso hr h X (𝟙_ C)).hom ≫
        ((imageFunctor _).map (ρ_ X).hom).hom
    rw [whiskerLeft_id, Category.id_comp]
    exact imageTensor_rightUnit hr h X

end BalancedScalar

universe v u

/-- An equivalence with a product of two monoidal categories whose units are both nonzero. -/
structure MonoidalProductDecomposition (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  left : Type u
  right : Type u
  [leftCategory : Category.{v} left]
  [rightCategory : Category.{v} right]
  [leftMonoidal : MonoidalCategory left]
  [rightMonoidal : MonoidalCategory right]
  equivalence : C ≌ left × right
  monoidal : equivalence.functor.Monoidal
  leftUnit_ne_zero : ¬ IsZero (𝟙_ left)
  rightUnit_ne_zero : ¬ IsZero (𝟙_ right)

namespace BalancedScalar

open CatCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [IsIdempotentComplete C] [HasFiniteBiproducts C]
  {r : End (𝟙_ C)} (hr : IsIdempotentElem r)
  (h : scalarLeftRingHom C r = scalarRightRingHom C r)

private def boolPair {A : Bool → Type*} [∀ b, Category (A b)] :
    (∀ b, A b) ≌ A false × A true where
  functor := (Pi.eval A false).prod' (Pi.eval A true)
  inverse :=
    { obj p := fun b ↦ Bool.rec p.1 p.2 b
      map f b := by
        cases b
        · exact f.1
        · exact f.2
      map_id X := by funext b; cases b <;> rfl
      map_comp f g := by funext b; cases b <;> rfl }
  unitIso := NatIso.ofComponents (fun X ↦ Pi.isoMk fun b ↦ by cases b <;> exact Iso.refl _)
    (fun f ↦ by funext b; cases b <;> simp)
  counitIso := NatIso.ofComponents (fun X ↦ Iso.refl _) (fun f ↦ by simp)
  functor_unitIso_comp X := Prod.hom_ext (by simp) (by simp)

private def binary (r : End (𝟙_ C)) : Bool → CatCenter C :=
  fun b ↦ Bool.rec (scalarLeftRingHom C r) (scalarLeftRingHom C (1 - r)) b

omit [IsIdempotentComplete C] [HasFiniteBiproducts C] in
private theorem binary_complete (hr : IsIdempotentElem r) :
    CompleteOrthogonalIdempotents (binary r) where
  idem b := by
    cases b
    · exact isIdempotentLeft hr
    · exact isIdempotentLeft hr.one_sub
  ortho := by
    intro i j hne
    cases i <;> cases j <;> try exact False.elim (hne rfl)
    · simp [binary, ← map_mul, mul_sub, hr.eq]
    · simp [binary, ← map_mul, sub_mul, hr.eq]
  complete := by simp [binary, map_sub]

omit [HasFiniteBiproducts C] in
private theorem unit_ne_zero (hne : r ≠ 0) : ¬ IsZero (unit hr) := by
  intro hz
  have hz' := (scalarLeftRingHom C r).isIdentityOn.ι.map_isZero hz
  apply hne
  apply End.homEquiv.injective
  change r.asHom = 0
  rw [← End.scalarLeftRingHom_app_unit, ← imageπ_imageι (isIdempotentLeft hr)]
  change unitProj hr ≫ unitIncl hr = 0
  rw [hz'.eq_of_src (unitIncl hr) 0, comp_zero]

include hr h in
/-- A balanced idempotent scalar and its nonzero complement give a nontrivial monoidal
product splitting. -/
noncomputable def decomposition (hne : r ≠ 0) (hcne : 1 - r ≠ 0) :
    MonoidalProductDecomposition C := by
  let h' : scalarLeftRingHom C (1 - r) = scalarRightRingHom C (1 - r) := by
    rw [map_sub, map_sub, map_one, map_one, h]
  letI leftMon : MonoidalCategory (factor (C := C) (r := r)) := factorMonoidal hr h
  letI rightMon : MonoidalCategory (factor (C := C) (r := 1 - r)) :=
    factorMonoidal hr.one_sub h'
  let E := (CatCenter.decompositionEquivalence (binary_complete hr)).trans
    (boolPair (A := fun b ↦ (binary r b).isIdentityOn.FullSubcategory))
  refine
    { left := factor (C := C) (r := r)
      right := factor (C := C) (r := 1 - r)
      leftMonoidal := leftMon
      rightMonoidal := rightMon
      equivalence := E
      monoidal := ?_
      leftUnit_ne_zero := unit_ne_zero hr hne
      rightUnit_ne_zero := unit_ne_zero hr.one_sub hcne }
  change ((imageFunctor (isIdempotentLeft hr)).prod'
    (imageFunctor (isIdempotentLeft hr.one_sub))).Monoidal
  letI := (imageCoreMonoidal hr h).toMonoidal
  letI := (imageCoreMonoidal hr.one_sub h').toMonoidal
  infer_instance

end BalancedScalar

namespace SplitTensorUnit

open MonoidalLeftAction

variable {C : Type*} [Category C] [MonoidalCategory C] [Abelian C]
  {ι : Type*} {U : ι → C} [HasBiproduct U]
  {M : Type*} [Category M] [Preadditive M] [MonoidalLeftAction C M]

/-- Additive, pointwise exact action is faithful when it detects the simple unit summands. -/
theorem curriedAction_faithful (splitting : 𝟙_ C ≅ ⨁ U)
    [Finite ι] [MonoidalPreadditive C]
    [RightRigidCategory C] [∀ i, Simple (U i)]
    [∀ m : M, (actionRight C m).Additive] [∀ m : M, (actionRight C m).PreservesMonomorphisms]
    [∀ m : M, (actionRight C m).PreservesEpimorphisms] [∀ X : C, (actionLeft M X).Additive]
    (h : ∀ i, ¬ ActsByZero (M := M) (U i)) : (curriedAction C M).Faithful := by
  classical
  let : (curriedAction C M).Additive :=
    { map_add := by
        intro _ _ f g
        ext m
        exact (actionRight C m).map_add (f := f) (g := g) }
  let : (curriedAction C M).PreservesMonomorphisms :=
    { preserves := fun f _ ↦ by
        let (m : M) : Mono (((curriedAction C M).map f).app m) :=
          (actionRight C m).map_mono f
        exact NatTrans.mono_of_mono_app _ }
  let : (curriedAction C M).PreservesEpimorphisms :=
    { preserves := fun f _ ↦ by
        let (m : M) : Epi (((curriedAction C M).map f).app m) :=
          (actionRight C m).map_epi f
        exact NatTrans.epi_of_epi_app _ }
  apply Functor.faithful_of_forall_isZero
  intro X hX
  by_contra hn
  exact (detects_all_iff_detects_unitSummands (M := M) splitting).2 h X hn
    ((actsByZero_iff_isZero_actionLeft X).2 hX)


/-- A proper nonempty cut with zero mixed corners splits the actor as a nontrivial monoidal
product. The units in the two factors are the images of the two complementary projectors. -/
noncomputable def cutMonoidalProduct [Finite ι] [MonoidalPreadditive C]
    [∀ i, Simple (U i)] (splitting : 𝟙_ C ≅ ⨁ U) (S : Finset ι)
    (hS : ∃ i, i ∈ S) (hcS : ∃ j, j ∉ S)
    (h : ∀ i j, (i ∈ S ↔ j ∈ S) ∨ ∀ X : C, IsZero ((U i ⊗ X) ⊗ U j)) :
    MonoidalProductDecomposition C := by
  classical
  let : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  refine BalancedScalar.decomposition (cutScalar_idempotent splitting S)
    (cutScalar_left_eq_right splitting S h) ?_ ?_
  · obtain ⟨i, hi⟩ := hS
    intro h0
    have e := congrArg (fun r ↦ (scalarLeftRingHom C r).app (U i)) h0
    rw [cutScalar_summand splitting _ End.scalarLeftRingHom_app_unit,
      ite_eq_left hi, map_zero, CatCenter.app_zero] at e
    exact Simple.not_isZero (U i) (IsZero.of_epi_eq_zero (𝟙 _) e)
  · obtain ⟨j, hj⟩ := hcS
    intro h0
    have e := congrArg (fun r ↦ (scalarLeftRingHom C r).app (U j)) h0
    rw [map_sub, map_one, CatCenter.app_sub, CatCenter.app_one,
      cutScalar_summand splitting _ End.scalarLeftRingHom_app_unit, ite_eq_right hj,
      sub_zero, map_zero, CatCenter.app_zero] at e
    exact Simple.not_isZero (U j) (IsZero.of_epi_eq_zero (𝟙 _) e)

section Indecomposable

variable [Finite ι] [MonoidalPreadditive C] [RigidCategory C] [∀ i, Simple (U i)]
  [∀ X : C, (actionLeft M X).Additive]
  [∀ m : M, (actionRight C m).PreservesEpimorphisms]
  [∀ m : M, (actionRight C m).Additive]

/-- An indecomposable multitensor category detects every unit summand in a nonzero module.
Indecomposability excludes monoidal products with two nonzero units. -/
theorem detects_unitSummands_of_indecomposable (splitting : 𝟙_ C ≅ ⨁ U)
    (hind : IsEmpty (MonoidalProductDecomposition C)) (hM : ∃ m : M, ¬ IsZero m) :
    ∀ i, ¬ ActsByZero (M := M) (U i) := by
  classical
  let := Fintype.ofFinite ι
  intro j hj
  let S : Finset ι := Finset.univ.filter fun i ↦ ¬ ActsByZero (M := M) (U i)
  have memS (i : ι) : i ∈ S ↔ ¬ ActsByZero (M := M) (U i) := by simp [S]
  have hS : ∃ i, i ∈ S := by
    by_contra! hn
    obtain ⟨m, hm⟩ := hM
    have hz : ∀ i, IsZero ((actionRight C m).obj (U i)) := by
      intro i
      by_contra h
      exact hn i ((memS i).2 (fun hA ↦ h (hA m)))
    exact hm ((isZero_unit_obj_of_isZero_summand_obj splitting (actionRight C m) hz).of_iso
      (λₗ[C] m).symm)
  apply hind.false
  refine cutMonoidalProduct splitting S hS ⟨j, fun hj' ↦ (memS j).1 hj' hj⟩ ?_
  intro k l
  by_cases heq : k ∈ S ↔ l ∈ S
  · exact Or.inl heq
  · exact Or.inr fun X ↦ by
      by_contra hX
      exact heq ((memS k).trans ((not_congr
        (actsByZero_iff_of_nonzero_corner (M := M) splitting X k l hX)).trans (memS l).symm))

/-- The action of an indecomposable multitensor category on a nonzero module
detects all nonzero objects. -/
theorem detects_all_of_indecomposable (splitting : 𝟙_ C ≅ ⨁ U)
    (hind : IsEmpty (MonoidalProductDecomposition C)) (hM : ∃ m : M, ¬ IsZero m)
    (X : C) (hX : ¬ IsZero X) : ¬ ActsByZero (M := M) X :=
  (detects_all_iff_detects_unitSummands (M := M) splitting).2
    (detects_unitSummands_of_indecomposable splitting hind hM) X hX

/-- The ordinary curried action of an indecomposable multitensor category on a nonzero
module is faithful under pointwise exactness. -/
theorem curriedAction_faithful_of_indecomposable
    [∀ m : M, (actionRight C m).PreservesMonomorphisms] (splitting : 𝟙_ C ≅ ⨁ U)
    (hind : IsEmpty (MonoidalProductDecomposition C)) (hM : ∃ m : M, ¬ IsZero m) :
    (curriedAction C M).Faithful :=
  curriedAction_faithful splitting (detects_unitSummands_of_indecomposable splitting hind hM)

end Indecomposable

end SplitTensorUnit
end TauCeti
