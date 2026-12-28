/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Quasi-tensor comparisons

A functor between monoidal categories can have invertible unit and tensor comparisons
without respecting the associator. This is the comparison data used in quasi-Hopf
reconstruction (Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §§5.1, 5.12).
Keeping it separate from the underlying functor allows different choices on the same functor.

The constructions follow Mathlib’s `Functor.CoreMonoidal`, `LaxMonoidal.comp`,
`Monoidal.coreMonoidalTransport` and `NatTrans.IsMonoidal`. We allow both unit triangles to
fail initially. Their defects are natural automorphisms of the functor and agree at the
unit. Correcting one triangle and then the other gives normalized comparisons with the
original unit identification. This changes the tensorator, and need not give an isomorphic
quasi-tensor structure.
-/

public section

open CategoryTheory Category MonoidalCategory

namespace CategoryTheory.Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

/-- Invertible comparisons on a functor, before imposing unit or associator coherence. -/
@[ext]
structure QuasiTensor (F : C ⥤ D) where
  /-- Identification of the unit with its image. -/
  εIso : 𝟙_ D ≅ F.obj (𝟙_ C)
  /-- Comparison from the tensor of the images to the image of the tensor. -/
  μIso : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)
  /-- Naturality of the tensor comparison in both variables. -/
  μIso_hom_natural : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
    (F.map f ⊗ₘ F.map g) ≫ (μIso X' Y').hom = (μIso X Y).hom ≫ F.map (f ⊗ₘ g)

namespace QuasiTensor

attribute [reassoc (attr := simp)] μIso_hom_natural

variable {F G H : C ⥤ D} (Q : F.QuasiTensor)

@[reassoc (attr := simp)]
lemma μIso_hom_natural_left {X X' : C} (f : X ⟶ X') (Y : C) :
    F.map f ▷ F.obj Y ≫ (Q.μIso X' Y).hom = (Q.μIso X Y).hom ≫ F.map (f ▷ Y) := by
  simpa using Q.μIso_hom_natural f (𝟙 Y)

@[reassoc (attr := simp)]
lemma μIso_hom_natural_right (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    F.obj X ◁ F.map g ≫ (Q.μIso X Y').hom = (Q.μIso X Y).hom ≫ F.map (X ◁ g) := by
  simpa using Q.μIso_hom_natural (𝟙 X) g

/-- Naturality of the inverse tensor comparison in both inputs. -/
@[reassoc (attr := simp)]
lemma μIso_inv_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (Q.μIso X Y).inv ≫ (F.map f ⊗ₘ F.map g) = F.map (f ⊗ₘ g) ≫ (Q.μIso X' Y').inv :=
  (CommSq.horiz_inv ⟨(Q.μIso_hom_natural f g).symm⟩).w

@[reassoc (attr := simp)]
lemma μIso_inv_natural_left {X X' : C} (f : X ⟶ X') (Y : C) :
    (Q.μIso X Y).inv ≫ F.map f ▷ F.obj Y = F.map (f ▷ Y) ≫ (Q.μIso X' Y).inv := by
  simpa using Q.μIso_inv_natural f (𝟙 Y)

@[reassoc (attr := simp)]
lemma μIso_inv_natural_right (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    (Q.μIso X Y).inv ≫ F.obj X ◁ F.map g = F.map (X ◁ g) ≫ (Q.μIso X Y').inv := by
  simpa using Q.μIso_inv_natural (𝟙 X) g

/-- The comparison as an isomorphism of bifunctors. -/
def μNatIso : F.prod F ⋙ tensor D ≅ tensor C ⋙ F :=
  NatIso.ofComponents (fun p ↦ Q.μIso p.1 p.2) fun f ↦ Q.μIso_hom_natural f.1 f.2

@[simp]
lemma μNatIso_app (p : C × C) : Q.μNatIso.app p = Q.μIso p.1 p.2 := (rfl)

@[simp]
lemma μNatIso_hom_app (p : C × C) :
    Q.μNatIso.hom.app p = (Q.μIso p.1 p.2).hom := (rfl)

@[simp]
lemma μNatIso_inv_app (p : C × C) :
    Q.μNatIso.inv.app p = (Q.μIso p.1 p.2).inv := (rfl)

/-- The two unit triangles for quasi-tensor comparisons. -/
structure IsNormalized : Prop where
  /-- Compatibility with the left unitor. -/
  left_unitality (X : C) :
    (λ_ (F.obj X)).hom = Q.εIso.hom ▷ F.obj X ≫ (Q.μIso (𝟙_ C) X).hom ≫ F.map (λ_ X).hom
  /-- Compatibility with the right unitor. -/
  right_unitality (X : C) :
    (ρ_ (F.obj X)).hom = F.obj X ◁ Q.εIso.hom ≫ (Q.μIso X (𝟙_ C)).hom ≫ F.map (ρ_ X).hom

attribute [reassoc] IsNormalized.left_unitality IsNormalized.right_unitality

/-- Forget the coherence laws of a monoidal functor. -/
def ofMonoidal (F : C ⥤ D) [F.Monoidal] : F.QuasiTensor where
  εIso := Monoidal.εIso F
  μIso := Monoidal.μIso F
  μIso_hom_natural f g := LaxMonoidal.μ_natural F f g

@[simp]
lemma ofMonoidal_εIso (F : C ⥤ D) [F.Monoidal] :
    (ofMonoidal F).εIso = Monoidal.εIso F := (rfl)

@[simp]
lemma ofMonoidal_μIso (F : C ⥤ D) [F.Monoidal] (X Y : C) :
    (ofMonoidal F).μIso X Y = Monoidal.μIso F X Y := (rfl)

@[simp]
lemma isNormalized_ofMonoidal (F : C ⥤ D) [F.Monoidal] : (ofMonoidal F).IsNormalized :=
  ⟨LaxMonoidal.left_unitality F, LaxMonoidal.right_unitality F⟩

/-- Normalized comparisons satisfying the associativity diagram give precisely the data
needed to build a monoidal functor via `CoreMonoidal.toMonoidal`. -/
def toCoreMonoidal (h : Q.IsNormalized) (assoc : ∀ X Y Z : C,
    (Q.μIso X Y).hom ▷ F.obj Z ≫ (Q.μIso (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (Q.μIso Y Z).hom ≫
        (Q.μIso X (Y ⊗ Z)).hom) : F.CoreMonoidal where
  εIso := Q.εIso
  μIso := Q.μIso
  μIso_hom_natural_left := Q.μIso_hom_natural_left
  μIso_hom_natural_right X f := Q.μIso_hom_natural_right X f
  associativity := assoc
  left_unitality := h.left_unitality
  right_unitality := h.right_unitality

@[simp]
lemma toCoreMonoidal_εIso (h : Q.IsNormalized) (assoc) :
    (Q.toCoreMonoidal h assoc).εIso = Q.εIso := (rfl)

@[simp]
lemma toCoreMonoidal_μIso (h : Q.IsNormalized) (assoc) (X Y : C) :
    (Q.toCoreMonoidal h assoc).μIso X Y = Q.μIso X Y := (rfl)

/-- Forgetting the monoidal structure built from `Q` recovers its comparisons. -/
lemma ofMonoidal_toCoreMonoidal (h : Q.IsNormalized) (assoc) :
    letI := (Q.toCoreMonoidal h assoc).toMonoidal
    ofMonoidal F = Q := (rfl)

/-- The natural automorphism obtained by going around the left unit triangle. -/
def leftDefect : F ≅ F :=
  NatIso.ofComponents (fun X ↦ (λ_ (F.obj X)).symm ≪≫ whiskerRightIso Q.εIso (F.obj X) ≪≫
    Q.μIso (𝟙_ C) X ≪≫ F.mapIso (λ_ X)) fun {X Y} f ↦ by
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, mapIso_hom]
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
        μIso_hom_natural_right_assoc, ← F.map_comp, leftUnitor_naturality, F.map_comp]
      simp only [Category.assoc]

/-- The natural automorphism obtained by going around the right unit triangle. -/
def rightDefect : F ≅ F :=
  NatIso.ofComponents (fun X ↦ (ρ_ (F.obj X)).symm ≪≫ whiskerLeftIso (F.obj X) Q.εIso ≪≫
    Q.μIso X (𝟙_ C) ≪≫ F.mapIso (ρ_ X)) fun {X Y} f ↦ by
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, mapIso_hom]
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
        μIso_hom_natural_left_assoc, ← F.map_comp, rightUnitor_naturality, F.map_comp]
      simp only [Category.assoc]

@[simp]
lemma leftDefect_hom_app (X : C) :
    Q.leftDefect.hom.app X = (λ_ (F.obj X)).inv ≫ Q.εIso.hom ▷ F.obj X ≫
      (Q.μIso (𝟙_ C) X).hom ≫ F.map (λ_ X).hom := (rfl)

@[simp]
lemma rightDefect_hom_app (X : C) :
    Q.rightDefect.hom.app X = (ρ_ (F.obj X)).inv ≫ F.obj X ◁ Q.εIso.hom ≫
      (Q.μIso X (𝟙_ C)).hom ≫ F.map (ρ_ X).hom := (rfl)

@[simp]
lemma leftDefect_inv_app (X : C) :
    Q.leftDefect.inv.app X = F.map (λ_ X).inv ≫ (Q.μIso (𝟙_ C) X).inv ≫
      Q.εIso.inv ▷ F.obj X ≫ (λ_ (F.obj X)).hom := by
  simp [leftDefect]

@[simp]
lemma rightDefect_inv_app (X : C) :
    Q.rightDefect.inv.app X = F.map (ρ_ X).inv ≫ (Q.μIso X (𝟙_ C)).inv ≫
      F.obj X ◁ Q.εIso.inv ≫ (ρ_ (F.obj X)).hom := by
  simp [rightDefect]

/-- At the unit the two defects agree, even before normalization. -/
lemma leftDefect_app_unit_eq_rightDefect :
    Q.leftDefect.app (𝟙_ C) = Q.rightDefect.app (𝟙_ C) := by
  apply Iso.ext
  rw [← cancel_epi Q.εIso.hom]
  simp only [Iso.app_hom, leftDefect_hom_app, rightDefect_hom_app,
    leftUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc, unitors_inv_equal,
    unitors_equal, whisker_exchange_assoc]

/-- Normalization is equivalent to the triviality of both natural automorphisms. -/
lemma isNormalized_iff :
    Q.IsNormalized ↔ Q.leftDefect = Iso.refl F ∧ Q.rightDefect = Iso.refl F := by
  constructor
  · intro h
    constructor
    · ext X
      simp only [leftDefect_hom_app, ← h.left_unitality, Iso.inv_hom_id,
        Iso.refl_hom, NatTrans.id_app]
    · ext X
      simp only [rightDefect_hom_app, ← h.right_unitality, Iso.inv_hom_id,
        Iso.refl_hom, NatTrans.id_app]
  · rintro ⟨hl, hr⟩
    constructor
    · intro X
      rw [← cancel_epi (λ_ (F.obj X)).inv, Iso.inv_hom_id, ← leftDefect_hom_app, hl]
      rfl
    · intro X
      rw [← cancel_epi (ρ_ (F.obj X)).inv, Iso.inv_hom_id, ← rightDefect_hom_app, hr]
      rfl

/-- Build comparisons directly from an identification of the unit and an isomorphism
of bifunctors, as obtained from a universal property of the Deligne product. -/
def ofNatIso (ε : 𝟙_ D ≅ F.obj (𝟙_ C)) (μ : F.prod F ⋙ tensor D ≅ tensor C ⋙ F) :
    F.QuasiTensor where
  εIso := ε
  μIso X Y := μ.app (X, Y)
  μIso_hom_natural f g := μ.hom.naturality (Prod.mkHom f g)

@[simp]
lemma ofNatIso_εIso (ε : 𝟙_ D ≅ F.obj (𝟙_ C)) (μ : F.prod F ⋙ tensor D ≅ tensor C ⋙ F) :
    (ofNatIso ε μ).εIso = ε := (rfl)

@[simp]
lemma ofNatIso_μIso (ε : 𝟙_ D ≅ F.obj (𝟙_ C)) (μ : F.prod F ⋙ tensor D ≅ tensor C ⋙ F)
    (X Y : C) : (ofNatIso ε μ).μIso X Y = μ.app (X, Y) := (rfl)

@[simp]
lemma ofNatIso_μNatIso (ε : 𝟙_ D ≅ F.obj (𝟙_ C)) (μ : F.prod F ⋙ tensor D ≅ tensor C ⋙ F) :
    (ofNatIso ε μ).μNatIso = μ := by
  ext p
  simp

@[simp]
lemma ofNatIso_self : ofNatIso Q.εIso Q.μNatIso = Q := by
  ext <;> simp

section Change

variable (a : F.prod F ⋙ tensor D ≅ F.prod F ⋙ tensor D)

/-- Change the comparison by precomposing with an automorphism of
`(X,Y) ↦ F(X) ⊗ F(Y)`, keeping the unit identification fixed. -/
def precompose : F.QuasiTensor :=
  ofNatIso Q.εIso (a ≪≫ Q.μNatIso)

@[simp]
lemma precompose_εIso : (Q.precompose a).εIso = Q.εIso := (rfl)

@[simp]
lemma precompose_μIso (X Y : C) :
    (Q.precompose a).μIso X Y = a.app (X, Y) ≪≫ Q.μIso X Y := (rfl)

@[simp]
lemma precompose_μNatIso : (Q.precompose a).μNatIso = a ≪≫ Q.μNatIso := by
  rw [precompose, ofNatIso_μNatIso]

@[simp]
lemma precompose_refl : Q.precompose (Iso.refl _) = Q := by
  simp [precompose]

/-- Successive changes act in reverse order on the input. -/
@[simp]
lemma precompose_precompose (b : F.prod F ⋙ tensor D ≅ F.prod F ⋙ tensor D) :
    (Q.precompose a).precompose b = Q.precompose (b ≪≫ a) := by
  simp [precompose, Iso.trans_assoc]

/-- Every change of tensor comparison at a fixed unit is induced by a unique
automorphism, given here in the precomposition convention. -/
theorem precompose_eq_iff (P : F.QuasiTensor) :
    Q.precompose a = P ↔ Q.εIso = P.εIso ∧ a = P.μNatIso ≪≫ Q.μNatIso.symm := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h, rfl⟩
    simp [precompose, h]

/-- Starting with normalized comparisons, a change is normalized precisely when
it acts trivially on all pairs with a unit input. -/
theorem isNormalized_precompose_iff (h : Q.IsNormalized) :
    (Q.precompose a).IsNormalized ↔
      (∀ X, a.app (𝟙_ C, X) = Iso.refl _) ∧ (∀ X, a.app (X, 𝟙_ C) = Iso.refl _) := by
  constructor
  · intro h'
    have cancel (X Y : C) {U V : D} (f : U ⟶ F.obj X ⊗ F.obj Y) [Epi f]
        (g : F.obj (X ⊗ Y) ⟶ V) [Mono g]
        (he : f ≫ ((Q.precompose a).μIso X Y).hom ≫ g = f ≫ (Q.μIso X Y).hom ≫ g) :
        a.app (X, Y) = Iso.refl _ := by
      rw [cancel_epi, cancel_mono, precompose_μIso, Iso.trans_hom] at he
      apply Iso.ext
      exact (cancel_mono (Q.μIso X Y).hom).mp (he.trans (id_comp _).symm)
    exact ⟨fun X ↦ cancel _ _ (Q.εIso.hom ▷ F.obj X) (F.map (λ_ X).hom)
      ((h'.left_unitality X).symm.trans (h.left_unitality X)),
      fun X ↦ cancel _ _ (F.obj X ◁ Q.εIso.hom) (F.map (ρ_ X).hom)
        ((h'.right_unitality X).symm.trans (h.right_unitality X))⟩
  · rintro ⟨hl, hr⟩
    exact ⟨fun X ↦ by simpa [hl] using h.left_unitality X,
      fun X ↦ by simpa [hr] using h.right_unitality X⟩

end Change

/-- Change the two inputs of the tensorator independently by natural automorphisms. -/
def adjust (a b : F ≅ F) : F.QuasiTensor :=
  Q.precompose (isoWhiskerRight (NatIso.prod a b) (tensor D))

@[simp]
lemma adjust_εIso (a b : F ≅ F) : (Q.adjust a b).εIso = Q.εIso := (rfl)

@[simp]
lemma adjust_μIso (a b : F ≅ F) (X Y : C) :
    (Q.adjust a b).μIso X Y = (a.app X ⊗ᵢ b.app Y) ≪≫ Q.μIso X Y := (rfl)

@[simp]
lemma adjust_refl : Q.adjust (Iso.refl F) (Iso.refl F) = Q := by
  ext <;> simp

/-- If the first adjustment fixes the unit, the second acts directly on the left defect. -/
lemma leftDefect_adjust (a b : F ≅ F) (ha : a.app (𝟙_ C) = Iso.refl _) :
    (Q.adjust a b).leftDefect = b ≪≫ Q.leftDefect := by
  ext X
  simp only [leftDefect_hom_app, adjust_εIso, adjust_μIso, ha, Iso.trans_hom,
    tensorIso_hom, Iso.refl_hom, Iso.app_hom, NatTrans.comp_app, Category.assoc]
  rw [whiskerRight_comp_tensorHom_assoc, comp_id, leftUnitor_inv_comp_tensorHom_assoc]

/-- If the second adjustment fixes the unit, the first acts directly on the right defect. -/
lemma rightDefect_adjust (a b : F ≅ F) (hb : b.app (𝟙_ C) = Iso.refl _) :
    (Q.adjust a b).rightDefect = a ≪≫ Q.rightDefect := by
  ext X
  simp only [rightDefect_hom_app, adjust_εIso, adjust_μIso, hb, Iso.trans_hom,
    tensorIso_hom, Iso.refl_hom, Iso.app_hom, NatTrans.comp_app, Category.assoc]
  rw [whiskerLeft_comp_tensorHom_assoc, comp_id, rightUnitor_inv_comp_tensorHom_assoc]

/-- The normalization of `Q` keeps the functor and unit identification fixed and satisfies
both unit triangles (`isNormalized_normalize`). It precomposes the tensorator with the inverse
left defect on the second input, then with the inverse remaining right defect on the first. -/
def normalize : F.QuasiTensor :=
  let P := Q.adjust (Iso.refl F) Q.leftDefect.symm
  P.adjust P.rightDefect.symm (Iso.refl F)

lemma normalize_def :
    Q.normalize = let P := Q.adjust (Iso.refl F) Q.leftDefect.symm
                  P.adjust P.rightDefect.symm (Iso.refl F) := (rfl)

@[simp]
lemma normalize_εIso : Q.normalize.εIso = Q.εIso := by
  simp [normalize_def]

@[simp]
lemma normalize_μIso (X Y : C) :
    Q.normalize.μIso X Y =
      let P := Q.adjust (Iso.refl F) Q.leftDefect.symm
      (P.rightDefect.symm.app X ⊗ᵢ Q.leftDefect.symm.app Y) ≪≫ Q.μIso X Y := by
  rw [normalize_def]
  ext
  simp [-tensorHom_id, -id_tensorHom]

/-- Both unit triangles commute after normalization. -/
@[simp]
theorem isNormalized_normalize : Q.normalize.IsNormalized := by
  let P := Q.adjust (Iso.refl F) Q.leftDefect.symm
  have hl : P.leftDefect = Iso.refl F := by
    rw [leftDefect_adjust _ _ _ (by rfl)]
    simp
  -- The remaining right defect fixes the unit, so correcting it preserves the left triangle.
  have hr : P.rightDefect.symm.app (𝟙_ C) = Iso.refl _ := by
    have h := P.leftDefect_app_unit_eq_rightDefect.symm
    rw [hl] at h
    exact congrArg Iso.symm h
  rw [normalize_def, isNormalized_iff]
  exact ⟨by rw [leftDefect_adjust _ _ _ hr, hl]; simp,
    by rw [rightDefect_adjust _ _ _ (by rfl)]; simp⟩

/-- Normalization fixes every choice already satisfying the unit laws. -/
@[simp]
theorem normalize_eq_self_iff : Q.normalize = Q ↔ Q.IsNormalized := by
  refine ⟨fun h ↦ h ▸ Q.isNormalized_normalize, fun h ↦ ?_⟩
  obtain ⟨hl, hr⟩ := Q.isNormalized_iff.mp h
  simp [normalize_def, hl, hr]

@[simp]
lemma normalize_normalize : Q.normalize.normalize = Q.normalize :=
  Q.normalize.normalize_eq_self_iff.mpr Q.isNormalized_normalize

/-- Compose the comparisons in the same order as the underlying functors. -/
def comp {K : D ⥤ E} (R : K.QuasiTensor) : (F ⋙ K).QuasiTensor where
  εIso := R.εIso ≪≫ K.mapIso Q.εIso
  μIso X Y := R.μIso (F.obj X) (F.obj Y) ≪≫ K.mapIso (Q.μIso X Y)
  μIso_hom_natural f g := by
    simp only [comp_obj, comp_map, Iso.trans_hom, mapIso_hom, Category.assoc,
      μIso_hom_natural_assoc, ← K.map_comp, μIso_hom_natural]

@[simp]
lemma comp_εIso {K : D ⥤ E} (R : K.QuasiTensor) :
    (Q.comp R).εIso = R.εIso ≪≫ K.mapIso Q.εIso := (rfl)

@[simp]
lemma comp_μIso {K : D ⥤ E} (R : K.QuasiTensor) (X Y : C) :
    (Q.comp R).μIso X Y = R.μIso (F.obj X) (F.obj Y) ≪≫ K.mapIso (Q.μIso X Y) := (rfl)

/-- Forgetting coherence commutes with composition of monoidal functors. -/
@[simp]
lemma comp_ofMonoidal (F : C ⥤ D) (K : D ⥤ E) [F.Monoidal] [K.Monoidal] :
    (ofMonoidal F).comp (ofMonoidal K) = ofMonoidal (F ⋙ K) := (rfl)

/-- A morphism of quasi-tensor structures is a natural transformation compatible
with the chosen unit identifications and tensor comparisons. -/
structure IsHom (P : G.QuasiTensor) (τ : F ⟶ G) : Prop where
  /-- Preservation of the unit identification. -/
  unit : Q.εIso.hom ≫ τ.app (𝟙_ C) = P.εIso.hom
  /-- Preservation of the tensorator. -/
  tensor (X Y : C) : (Q.μIso X Y).hom ≫ τ.app (X ⊗ Y) =
    (τ.app X ⊗ₘ τ.app Y) ≫ (P.μIso X Y).hom

attribute [reassoc] IsHom.unit IsHom.tensor

@[simp]
lemma isHom_id : Q.IsHom Q (𝟙 F) where
  unit := by simp
  tensor X Y := by simp

@[simp]
lemma isHom_ofMonoidal_iff [F.Monoidal] [G.Monoidal] (τ : F ⟶ G) :
    (ofMonoidal F).IsHom (ofMonoidal G) τ ↔ NatTrans.IsMonoidal τ :=
  ⟨fun h ↦ ⟨h.unit, h.tensor⟩, fun h ↦ ⟨h.unit, h.tensor⟩⟩

variable {Q} {P : G.QuasiTensor} {S : H.QuasiTensor} {τ : F ⟶ G} {σ : G ⟶ H}

/-- Both unit laws are preserved by composition of functors. -/
theorem IsNormalized.comp {K : D ⥤ E} {R : K.QuasiTensor}
    (h : Q.IsNormalized) (h' : R.IsNormalized) : (Q.comp R).IsNormalized where
  left_unitality X := by
    simp only [comp_obj, comp_map, comp_εIso, comp_μIso, Iso.trans_hom, mapIso_hom,
      comp_whiskerRight, Category.assoc, μIso_hom_natural_left_assoc, ← K.map_comp,
      ← h.left_unitality, ← h'.left_unitality]
  right_unitality X := by
    simp only [comp_obj, comp_map, comp_εIso, comp_μIso, Iso.trans_hom, mapIso_hom,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, μIso_hom_natural_right_assoc,
      ← K.map_comp, ← h.right_unitality, ← h'.right_unitality]

/-- Vertical composition of comparison-preserving maps. -/
lemma IsHom.comp (h : Q.IsHom P τ) (h' : P.IsHom S σ) : Q.IsHom S (τ ≫ σ) where
  unit := by rw [NatTrans.comp_app, h.unit_assoc, h'.unit]
  tensor X Y := by
    simp only [NatTrans.comp_app, h.tensor_assoc, h'.tensor, tensorHom_comp_tensorHom_assoc]

/-- Horizontal composition of comparison-preserving maps. -/
lemma IsHom.hcomp {K L : D ⥤ E} {R : K.QuasiTensor} {T : L.QuasiTensor} {ν : K ⟶ L}
    (h : Q.IsHom P τ) (h' : R.IsHom T ν) : (Q.comp R).IsHom (P.comp T) (τ ◫ ν) where
  unit := by
    simp only [comp_obj, comp_εIso, Iso.trans_hom, mapIso_hom, NatTrans.hcomp_app,
      Category.assoc, NatTrans.naturality_assoc, h'.unit_assoc, ← L.map_comp, h.unit]
  tensor X Y := by
    simp only [comp_obj, comp_μIso, Iso.trans_hom, mapIso_hom, NatTrans.hcomp_app,
      Category.assoc, NatTrans.naturality_assoc, h'.tensor_assoc, ← tensorHom_comp_tensorHom,
      μIso_hom_natural_assoc, ← L.map_comp, h.tensor]

/-- Compatibility with the comparisons passes to the inverse natural transformation. -/
lemma IsHom.inv {e : F ≅ G} (h : Q.IsHom P e.hom) : P.IsHom Q e.inv where
  unit := by simp [← h.unit]
  tensor X Y := by
    rw [← cancel_mono (e.hom.app (X ⊗ Y))]
    simp only [Category.assoc, Iso.inv_hom_id_app, comp_id, h.tensor,
      tensorHom_comp_tensorHom_assoc, id_tensorHom_id, id_comp]

/-- A morphism intertwines the left unit defects. -/
@[reassoc]
lemma IsHom.leftDefect_hom_comp (h : Q.IsHom P τ) :
    Q.leftDefect.hom ≫ τ = τ ≫ P.leftDefect.hom := by
  ext X
  simp only [NatTrans.comp_app, leftDefect_hom_app, Category.assoc, NatTrans.naturality,
    h.tensor_assoc, whiskerRight_comp_tensorHom_assoc, h.unit,
    leftUnitor_inv_comp_tensorHom_assoc]

/-- A morphism intertwines the right unit defects. -/
@[reassoc]
lemma IsHom.rightDefect_hom_comp (h : Q.IsHom P τ) :
    Q.rightDefect.hom ≫ τ = τ ≫ P.rightDefect.hom := by
  ext X
  simp only [NatTrans.comp_app, rightDefect_hom_app, Category.assoc, NatTrans.naturality,
    h.tensor_assoc, whiskerLeft_comp_tensorHom_assoc, h.unit,
    rightUnitor_inv_comp_tensorHom_assoc]

/-- Adjustments preserve a morphism when it intertwines the two pairs of automorphisms. -/
lemma IsHom.adjust (h : Q.IsHom P τ) {a b : F ≅ F} {a' b' : G ≅ G}
    (ha : a.hom ≫ τ = τ ≫ a'.hom) (hb : b.hom ≫ τ = τ ≫ b'.hom) :
    (Q.adjust a b).IsHom (P.adjust a' b') τ where
  unit := by simpa using h.unit
  tensor X Y := by
    simp only [adjust_μIso, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Category.assoc,
      h.tensor, tensorHom_comp_tensorHom_assoc, ← NatTrans.comp_app, ha, hb]

/-- The same natural transformation preserves the normalized comparisons. -/
theorem IsHom.normalize (h : Q.IsHom P τ) : Q.normalize.IsHom P.normalize τ := by
  rw [normalize_def, normalize_def]
  have hl : (Q.adjust (Iso.refl F) Q.leftDefect.symm).IsHom
      (P.adjust (Iso.refl G) P.leftDefect.symm) τ := by
    apply h.adjust (by simp)
    exact (CommSq.horiz_inv ⟨h.leftDefect_hom_comp⟩).w
  apply hl.adjust _ (by simp)
  exact (CommSq.horiz_inv ⟨hl.rightDefect_hom_comp⟩).w

variable (Q)

/-- Transport comparisons along a natural isomorphism of the underlying functors. -/
def transport (e : F ≅ G) : G.QuasiTensor where
  εIso := Q.εIso ≪≫ e.app _
  μIso X Y := (e.symm.app X ⊗ᵢ e.symm.app Y) ≪≫ Q.μIso X Y ≪≫ e.app _
  μIso_hom_natural f g := by
    dsimp
    rw [NatTrans.tensor_naturality_assoc, μIso_hom_natural_assoc, e.hom.naturality]
    simp only [Category.assoc]

@[simp]
lemma transport_εIso (e : F ≅ G) :
    (Q.transport e).εIso = Q.εIso ≪≫ e.app (𝟙_ C) := (rfl)

@[simp]
lemma transport_μIso (e : F ≅ G) (X Y : C) :
    (Q.transport e).μIso X Y =
      (e.symm.app X ⊗ᵢ e.symm.app Y) ≪≫ Q.μIso X Y ≪≫ e.app (X ⊗ Y) := (rfl)

/-- Transporting the comparisons of a monoidal functor agrees with monoidal transport. -/
lemma transport_ofMonoidal [F.Monoidal] (e : F ≅ G) :
    letI := Monoidal.transport e
    (ofMonoidal F).transport e = ofMonoidal G := (rfl)

/-- The transported comparisons make the given isomorphism comparison-preserving. -/
lemma isHom_transport (e : F ≅ G) : Q.IsHom (Q.transport e) e.hom where
  unit := by simp
  tensor X Y := by
    simp only [transport_μIso, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Iso.symm_hom,
      tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app, id_tensorHom_id, id_comp]

/-- Transport is the unique choice making the given isomorphism a morphism. -/
theorem transport_eq_iff (e : F ≅ G) : Q.transport e = P ↔ Q.IsHom P e.hom := by
  refine ⟨fun h ↦ h ▸ Q.isHom_transport e, fun h ↦ ?_⟩
  apply QuasiTensor.ext
  · apply Iso.ext
    simpa using h.unit
  · funext X Y
    apply Iso.ext
    simp only [transport_μIso, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Iso.symm_hom,
      h.tensor, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_app, id_tensorHom_id, id_comp]

@[simp]
lemma transport_refl : Q.transport (Iso.refl F) = Q :=
  (Q.transport_eq_iff _).mpr Q.isHom_id

@[simp]
lemma transport_transport (e : F ≅ G) (i : G ≅ H) :
    (Q.transport e).transport i = Q.transport (e ≪≫ i) := by
  symm
  exact (Q.transport_eq_iff _).mpr ((Q.isHom_transport e).comp ((Q.transport e).isHom_transport i))

/-- Normalization commutes with transport of the underlying functor. -/
lemma normalize_transport (e : F ≅ G) :
    (Q.transport e).normalize = Q.normalize.transport e :=
  ((Q.normalize.transport_eq_iff e).mpr (Q.isHom_transport e).normalize).symm

/-- Transport along a natural isomorphism preserves and reflects both unit laws. -/
@[simp]
theorem isNormalized_transport_iff (e : F ≅ G) :
    (Q.transport e).IsNormalized ↔ Q.IsNormalized := by
  rw [← normalize_eq_self_iff, normalize_transport, ← Q.normalize_eq_self_iff]
  exact ⟨fun h ↦ by simpa using congrArg (fun R ↦ transport R e.symm) h,
    fun h ↦ by rw [h]⟩

end QuasiTensor

end CategoryTheory.Functor
