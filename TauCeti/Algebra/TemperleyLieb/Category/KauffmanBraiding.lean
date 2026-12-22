/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center
public import TauCeti.Algebra.TemperleyLieb.Category.Algebra
public import TauCeti.Algebra.TemperleyLieb.Category.Rigid
public import TauCeti.CategoryTheory.Monoidal.KauffmanCrossing
import TauCeti.Algebra.TemperleyLieb.Category.Generation

/-!
# The Kauffman braiding of the Temperley–Lieb category

Let `A` be a unit of `R` and `δ = -(A ^ 2 + A⁻¹ ^ 2)`. The Kauffman crossing
`A • 𝟙 + A⁻¹ • (cap ≫ cup)` on two strands extends to a braiding of the monoidal category
`TLCat R δ`, `TauCeti.TLCat.kauffmanBraiding`.

The construction passes through the Drinfeld centre. First, moving one strand across `m` strands is
a composite of `m` crossings; it is natural because it is so for the cup and the cap, which generate
the category (`TauCeti.TLCat.tensor_induction`), by the four identities of
`TauCeti/CategoryTheory/Monoidal/KauffmanCrossing.lean`. This is a half-braiding on `of 1`. The
tensor product of the Drinfeld centre then gives half-braidings on all the objects `of n`, and they
are natural in `of n` by the same argument.

The braiding depends on `A`, not only on `δ`, so it is a definition and not an instance.

## References

* P. Tingley, *A minus sign that used to annoy me but now I know why it is there*, Definition 2.1.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

/-! ### Half-braidings and tensor products -/

namespace CategoryTheory.HalfBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The composite `a ⊗ (M ⊗ K) ⟶ (M ⊗ a) ⊗ K ⟶ (M ⊗ K) ⊗ a` that moves `a` across `M` and then
across `K`. -/
private def across {a M K : C} (f : a ⊗ M ⟶ M ⊗ a) (g : a ⊗ K ⟶ K ⊗ a) :
    a ⊗ M ⊗ K ⟶ (M ⊗ K) ⊗ a :=
  (α_ _ _ _).inv ≫ f ▷ K ≫ (α_ _ _ _).hom ≫ M ◁ g ≫ (α_ _ _ _).inv

private theorem across_unit {a M : C} (f : a ⊗ M ⟶ M ⊗ a) :
    across f ((ρ_ a).hom ≫ (λ_ a).inv) = a ◁ (ρ_ M).hom ≫ f ≫ (ρ_ M).inv ▷ a := by
  simp only [across]
  monoidal

private theorem across_assoc {a M K L : C} (f : a ⊗ M ⟶ M ⊗ a) (g : a ⊗ K ⟶ K ⊗ a)
    (h : a ⊗ L ⟶ L ⊗ a) :
    a ◁ (α_ M K L).hom ≫ across f (across g h) =
      across (across f g) h ≫ (α_ M K L).hom ▷ a := by
  simp only [across]
  monoidal

private theorem across_natural_right {a M K K' : C} (f : a ⊗ M ⟶ M ⊗ a) {g : a ⊗ K ⟶ K ⊗ a}
    {g' : a ⊗ K' ⟶ K' ⊗ a} (k : K ⟶ K') (hk : a ◁ k ≫ g' = g ≫ k ▷ a) :
    a ◁ M ◁ k ≫ across f g' = across f g ≫ (M ◁ k) ▷ a := by
  simp only [across]
  calc
    _ = 𝟙 _ ⊗≫ ((a ⊗ M) ◁ k ≫ f ▷ K') ⊗≫ M ◁ g' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ f ▷ K ⊗≫ M ◁ (a ◁ k ≫ g') ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [hk]; monoidal

private theorem across_natural_left {a M M' K : C} {f : a ⊗ M ⟶ M ⊗ a} {f' : a ⊗ M' ⟶ M' ⊗ a}
    (g : a ⊗ K ⟶ K ⊗ a) (k : M ⟶ M') (hk : a ◁ k ≫ f' = f ≫ k ▷ a) :
    a ◁ k ▷ K ≫ across f' g = across f g ≫ (k ▷ K) ▷ a := by
  simp only [across]
  calc
    _ = 𝟙 _ ⊗≫ (a ◁ k ≫ f') ▷ K ⊗≫ M' ◁ g ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ f ▷ K ⊗≫ (k ▷ (a ⊗ K) ≫ M' ◁ g) ⊗≫ 𝟙 _ := by rw [hk]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- If a morphism commutes with half-braidings at `U` and at `U'`, then it does so at `U ⊗ U'`. -/
private theorem comm_tensor {X Y : C} (bX : HalfBraiding X) (bY : HalfBraiding Y) (f : X ⟶ Y)
    {U U' : C} (hU : f ▷ U ≫ (bY.β U).hom = (bX.β U).hom ≫ U ◁ f)
    (hU' : f ▷ U' ≫ (bY.β U').hom = (bX.β U').hom ≫ U' ◁ f) :
    f ▷ (U ⊗ U') ≫ (bY.β (U ⊗ U')).hom = (bX.β (U ⊗ U')).hom ≫ (U ⊗ U') ◁ f := by
  rw [bX.monoidal, bY.monoidal]
  calc
    _ = 𝟙 _ ⊗≫ (f ▷ U ≫ (bY.β U).hom) ▷ U' ⊗≫ U ◁ (bY.β U').hom ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (bX.β U).hom ▷ U' ⊗≫ U ◁ (f ▷ U' ≫ (bY.β U').hom) ⊗≫ 𝟙 _ := by
      rw [hU]; monoidal
    _ = _ := by rw [hU']; monoidal

end CategoryTheory.HalfBraiding

namespace TauCeti.TLCat

open CategoryTheory.HalfBraiding

variable {R : Type u} [CommRing R] {δ : R} {A : Rˣ}

/-! ### One strand across `m` strands -/

section Construction

variable (hA : δ = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2))

include hA in
private theorem circle_one :
    η_ (of 1 : TLCat R δ) (of 1) ≫ ε_ (of 1 : TLCat R δ) (of 1) =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • 𝟙 (𝟙_ (TLCat R δ)) := by
  rw [coevaluation_comp_evaluation_one, ← hA]

/-- The crossing of two strands. -/
private noncomputable def cross : (of 1 : TLCat R δ) ⊗ of 1 ≅ of 1 ⊗ of 1 :=
  kauffmanCrossingIso (circle_one hA)

/-- One strand across `m` strands. -/
private noncomputable def strand : (m : ℕ) → ((of 1 : TLCat R δ) ⊗ of m ≅ of m ⊗ of 1)
  | 0 => ρ_ (of 1) ≪≫ (λ_ (of 1)).symm
  | m + 1 => (α_ (of 1) (of m) (of 1)).symm ≪≫ whiskerRightIso (strand m) (of 1) ≪≫
      α_ (of m) (of 1) (of 1) ≪≫ whiskerLeftIso (of m) (cross hA) ≪≫
        (α_ (of m) (of 1) (of 1)).symm

private theorem strand_zero :
    (strand hA 0).hom = (ρ_ (of 1 : TLCat R δ)).hom ≫ (λ_ (of 1)).inv := rfl

private theorem strand_succ (m : ℕ) :
    (strand hA (m + 1)).hom = across (strand hA m).hom (cross hA).hom := rfl

/-- The strand maps are multiplicative in the strands that are crossed. -/
private theorem strand_add (m k : ℕ) :
    (strand hA (m + k)).hom = across (strand hA m).hom (strand hA k).hom := by
  induction k with
  | zero =>
    have h := across_unit (strand hA m).hom
    have hρ : of 1 ◁ (ρ_ (of m : TLCat R δ)).hom = 𝟙 (of 1 ⊗ of m) := whiskerLeft_id _ _
    have hρ' : (ρ_ (of m : TLCat R δ)).inv ▷ of 1 = 𝟙 (of m ⊗ of 1) := id_whiskerRight _ _
    rw [hρ, hρ'] at h
    exact (h.trans ((Category.id_comp _).trans (Category.comp_id _))).symm
  | succ k ih =>
    have h := across_assoc (strand hA m).hom (strand hA k).hom (cross hA).hom
    have hα : of 1 ◁ (α_ (of m : TLCat R δ) (of k) (of 1)).hom = 𝟙 (of 1 ⊗ of (m + k + 1)) :=
      whiskerLeft_id _ _
    have hα' : (α_ (of m : TLCat R δ) (of k) (of 1)).hom ▷ of 1 = 𝟙 (of (m + k + 1) ⊗ of 1) :=
      id_whiskerRight _ _
    rw [hα, hα', ← ih, ← strand_succ, ← strand_succ] at h
    exact ((Category.comp_id _).symm.trans h.symm).trans (Category.id_comp _)

private theorem strand_one : (strand hA 1).hom = (cross hA).hom := by
  have h : (strand hA 1).hom = across ((ρ_ (of 1 : TLCat R δ)).hom ≫ (λ_ (of 1)).inv)
      (cross hA).hom := rfl
  have h' : across ((ρ_ (of 1 : TLCat R δ)).hom ≫ (λ_ (of 1)).inv) (cross hA).hom =
      of 1 ◁ (λ_ (of 1 : TLCat R δ)).hom ≫ (cross hA).hom ≫ (λ_ (of 1)).inv ▷ of 1 := by
    simp only [across]
    monoidal
  have hl : of 1 ◁ (λ_ (of 1 : TLCat R δ)).hom = 𝟙 (of 1 ⊗ of 1) := whiskerLeft_id _ _
  have hl' : (λ_ (of 1 : TLCat R δ)).inv ▷ of 1 = 𝟙 (of 1 ⊗ of 1) := id_whiskerRight _ _
  rw [h, h', hl, hl']
  exact (Category.id_comp _).trans (Category.comp_id _)

private theorem strand_two : (strand hA 2).hom = across (cross hA).hom (cross hA).hom :=
  (strand_succ hA 1).trans (by rw [strand_one])

/-- One strand across `m` strands is natural. -/
private theorem strand_natural {X Y : TLCat R δ} (f : X ⟶ Y) :
    of 1 ◁ f ≫ (strand hA Y.as).hom = (strand hA X.as).hom ≫ f ▷ of 1 := by
  induction f using tensor_induction with
  | id X => rw [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  | cup =>
    have h := whiskerLeft_coevaluation_kauffmanCrossing (circle_one hA)
    rw [coevaluation_one] at h
    refine (congrArg (of 1 ◁ cup ≫ ·) (strand_two hA)).trans ?_
    have h' := congrArg (· ≫ (α_ (of 1 : TLCat R δ) (of 1) (of 1)).inv) h
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
    exact h'.trans (Category.assoc _ _ _).symm
  | cap =>
    have h := kauffmanCrossing_evaluation_whiskerRight (circle_one hA)
    rw [evaluation_one] at h
    refine Eq.trans ?_ (congrArg (· ≫ cap ▷ of 1) (strand_two hA)).symm
    refine h.symm.trans ?_
    simp only [across, Category.assoc]
    rfl
  | comp f g hf hg =>
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, ← Category.assoc, hf,
      Category.assoc, comp_whiskerRight]
  | zero X Y => simp
  | add f g hf hg => simp only [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, hf, hg,
      MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]
  | smul r f hf => simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, hf,
      MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
  | whiskerLeft X f hf =>
    exact ((congrArg (_ ≫ ·) (strand_add hA _ _)).trans
      (across_natural_right (strand hA X.as).hom f hf)).trans
        (congrArg (· ≫ _) (strand_add hA _ _).symm)
  | whiskerRight f Z hf =>
    exact ((congrArg (_ ≫ ·) (strand_add hA _ _)).trans
      (across_natural_left (strand hA Z.as).hom f hf)).trans
        (congrArg (· ≫ _) (strand_add hA _ _).symm)

/-- The half-braiding of one strand. -/
private noncomputable def halfBraidingOne : HalfBraiding (of 1 : TLCat R δ) where
  β U := strand hA U.as
  monoidal U U' := by exact strand_add hA U.as U'.as
  naturality f := by exact strand_natural hA f

/-! ### `n` strands across an object -/

/-- The half-braiding of `n` strands, from the tensor product of the Drinfeld centre. -/
private noncomputable def halfBraiding : (n : ℕ) → HalfBraiding (of n : TLCat R δ)
  | 0 => (𝟙_ (Center (TLCat R δ))).2
  | n + 1 => (tensorObj (C := Center (TLCat R δ)) ⟨of n, halfBraiding n⟩
      ⟨of 1, halfBraidingOne hA⟩).2

/-- The object `of n` with its half-braiding, as an object of the Drinfeld centre. -/
private noncomputable def center (n : ℕ) : Center (TLCat R δ) := ⟨of n, halfBraiding hA n⟩

private noncomputable def centerOne : Center (TLCat R δ) := ⟨of 1, halfBraidingOne hA⟩

private theorem halfBraiding_succ (n : ℕ) (U : TLCat R δ) :
    ((halfBraiding hA (n + 1)).β U).hom = ((center hA n ⊗ centerOne hA).2.β U).hom := rfl

private theorem halfBraiding_add (n k : ℕ) (U : TLCat R δ) :
    ((halfBraiding hA (n + k)).β U).hom = ((center hA n ⊗ center hA k).2.β U).hom := by
  induction k generalizing U with
  | zero =>
    have h := (ρ_ (center hA n)).hom.comm U
    have hρ : (ρ_ (center hA n)).hom.f ▷ U = 𝟙 (of n ⊗ U) := id_whiskerRight _ _
    have hρ' : U ◁ (ρ_ (center hA n)).hom.f = 𝟙 (U ⊗ of n) := whiskerLeft_id _ _
    rw [hρ, hρ'] at h
    exact ((Category.id_comp _).symm.trans h).trans (Category.comp_id _)
  | succ k ih =>
    have h := (α_ (center hA n) (center hA k) (centerOne hA)).hom.comm U
    have hα : (α_ (center hA n) (center hA k) (centerOne hA)).hom.f ▷ U =
        𝟙 (of (n + k + 1) ⊗ U) := id_whiskerRight _ _
    have hα' : U ◁ (α_ (center hA n) (center hA k) (centerOne hA)).hom.f =
        𝟙 (U ⊗ of (n + k + 1)) := whiskerLeft_id _ _
    rw [hα, hα'] at h
    refine Eq.trans ?_ (((Category.id_comp _).symm.trans h).trans (Category.comp_id _)).symm
    refine (halfBraiding_succ hA (n + k) U).trans ?_
    simp only [Center.tensor_β, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    exact congrArg (fun t => (α_ (of (n + k)) (of 1) U).hom ≫
      of (n + k) ◁ ((halfBraidingOne hA).β U).hom ≫ (α_ (of (n + k)) U (of 1)).inv ≫
        t ▷ of 1 ≫ (α_ U (of (n + k)) (of 1)).hom) (ih U)

private theorem halfBraiding_one (U : TLCat R δ) :
    ((halfBraiding hA 1).β U).hom = ((halfBraidingOne hA).β U).hom := by
  have h := (λ_ (centerOne hA)).hom.comm U
  have hl : (λ_ (centerOne hA)).hom.f ▷ U = 𝟙 (of 1 ⊗ U) := id_whiskerRight _ _
  have hl' : U ◁ (λ_ (centerOne hA)).hom.f = 𝟙 (U ⊗ of 1) := whiskerLeft_id _ _
  rw [hl, hl'] at h
  exact (((Category.id_comp _).symm.trans h).trans (Category.comp_id _)).symm

/-- A half-braiding of `n` strands across no strands is given by the unitors. -/
private theorem halfBraiding_unit (n : ℕ) :
    ((halfBraiding hA n).β (𝟙_ (TLCat R δ))).hom = (ρ_ (of n)).hom ≫ (λ_ (of n)).inv := by
  induction n with
  | zero =>
    change (λ_ (𝟙_ (TLCat R δ))).hom ≫ (ρ_ (𝟙_ (TLCat R δ))).inv =
      (ρ_ (𝟙_ (TLCat R δ))).hom ≫ (λ_ (𝟙_ (TLCat R δ))).inv
    rw [unitors_equal, unitors_inv_equal]
  | succ n ih =>
    refine (halfBraiding_succ hA n _).trans ?_
    simp only [Center.tensor_β, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    have h₁ : ((center hA n).2.β (𝟙_ (TLCat R δ))).hom = (ρ_ (of n)).hom ≫ (λ_ (of n)).inv := ih
    have h₂ : ((centerOne hA).2.β (𝟙_ (TLCat R δ))).hom = (ρ_ (of 1)).hom ≫ (λ_ (of 1)).inv := rfl
    rw [h₁, h₂]
    change (α_ (of n) (of 1) (𝟙_ (TLCat R δ))).hom ≫
        of n ◁ ((ρ_ (of 1)).hom ≫ (λ_ (of 1)).inv) ≫ (α_ (of n) (𝟙_ (TLCat R δ)) (of 1)).inv ≫
          ((ρ_ (of n)).hom ≫ (λ_ (of n)).inv) ▷ of 1 ≫ (α_ (𝟙_ (TLCat R δ)) (of n) (of 1)).hom =
      (ρ_ (of n ⊗ of 1)).hom ≫ (λ_ (of n ⊗ of 1)).inv
    monoidal

/-- To commute with the half-braidings it is enough to do so with those across one strand. -/
private theorem comm_of_one {n m : ℕ} (f : (of n : TLCat R δ) ⟶ of m)
    (h : f ▷ of 1 ≫ ((halfBraiding hA m).β (of 1)).hom =
      ((halfBraiding hA n).β (of 1)).hom ≫ of 1 ◁ f) (U : TLCat R δ) :
    f ▷ U ≫ ((halfBraiding hA m).β U).hom = ((halfBraiding hA n).β U).hom ≫ U ◁ f := by
  obtain ⟨k⟩ := U
  induction k with
  | zero =>
    have h₀ : f ▷ 𝟙_ (TLCat R δ) ≫ ((halfBraiding hA m).β (𝟙_ (TLCat R δ))).hom =
        ((halfBraiding hA n).β (𝟙_ (TLCat R δ))).hom ≫ 𝟙_ (TLCat R δ) ◁ f := by
      rw [halfBraiding_unit, halfBraiding_unit]
      simp
    exact h₀
  | succ k ih => exact comm_tensor (halfBraiding hA n) (halfBraiding hA m) f ih h

private theorem halfBraiding_two :
    ((halfBraiding hA 2).β (of 1)).hom =
      (α_ (of 1) (of 1) (of 1)).hom ≫ of 1 ◁ (cross hA).hom ≫ (α_ (of 1) (of 1) (of 1)).inv ≫
        (cross hA).hom ▷ of 1 ≫ (α_ (of 1) (of 1) (of 1)).hom := by
  have h₁ : ((halfBraidingOne hA).β (of 1)).hom = (cross hA).hom := strand_one hA
  have h₂ : ((halfBraiding hA 2).β (of 1)).hom = (α_ (of 1) (of 1) (of 1)).hom ≫
      of 1 ◁ ((halfBraidingOne hA).β (of 1)).hom ≫ (α_ (of 1) (of 1) (of 1)).inv ≫
        ((halfBraiding hA 1).β (of 1)).hom ▷ of 1 ≫ (α_ (of 1) (of 1) (of 1)).hom := rfl
  rw [h₂, halfBraiding_one, h₁]

/-- The half-braidings are natural in the strands that cross. -/
private theorem halfBraiding_natural {X Y : TLCat R δ} (f : X ⟶ Y) (U : TLCat R δ) :
    f ▷ U ≫ ((halfBraiding hA Y.as).β U).hom = ((halfBraiding hA X.as).β U).hom ≫ U ◁ f := by
  induction f using tensor_induction generalizing U with
  | id X => rw [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  | cup =>
    refine comm_of_one hA cup ?_ U
    have h := coevaluation_whiskerRight_kauffmanCrossing (circle_one hA)
    rw [coevaluation_one] at h
    refine (congrArg (cup ▷ of 1 ≫ ·) (halfBraiding_two hA)).trans ?_
    have h' := congrArg (· ≫ (α_ (of 1 : TLCat R δ) (of 1) (of 1)).hom) h
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
    exact h'.trans (Category.assoc _ _ _).symm
  | cap =>
    refine comm_of_one hA cap ?_ U
    have h := kauffmanCrossing_whiskerLeft_evaluation (circle_one hA)
    rw [evaluation_one] at h
    refine Eq.trans ?_ (congrArg (· ≫ of 1 ◁ cap) (halfBraiding_two hA)).symm
    refine h.symm.trans ?_
    simp only [Category.assoc]
    rfl
  | comp f g hf hg =>
    rw [comp_whiskerRight, Category.assoc, hg, ← Category.assoc, hf, Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
  | zero X Y => simp
  | add f g hf hg => simp only [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, hf, hg,
      MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]
  | smul r f hf => simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, hf,
      MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
  | whiskerLeft X f hf =>
    let f' : center hA _ ⟶ center hA _ := ⟨f, hf⟩
    have h := (center hA X.as ◁ f').comm U
    exact ((congrArg (_ ≫ ·) (halfBraiding_add hA _ _ U)).trans h).trans
      (congrArg (· ≫ _) (halfBraiding_add hA _ _ U).symm)
  | whiskerRight f Z hf =>
    let f' : center hA _ ⟶ center hA _ := ⟨f, hf⟩
    have h := (f' ▷ center hA Z.as).comm U
    exact ((congrArg (_ ≫ ·) (halfBraiding_add hA _ _ U)).trans h).trans
      (congrArg (· ≫ _) (halfBraiding_add hA _ _ U).symm)

private theorem hexagon_forward (X Y Z : TLCat R δ) :
    (α_ X Y Z).hom ≫ ((halfBraiding hA X.as).β (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((halfBraiding hA X.as).β Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ ((halfBraiding hA X.as).β Z).hom := by
  rw [(halfBraiding hA X.as).monoidal]
  have h (P : (X ⊗ Y) ⊗ Z ⟶ (Y ⊗ X) ⊗ Z) (Q : Y ⊗ X ⊗ Z ⟶ Y ⊗ Z ⊗ X) :
      (α_ X Y Z).hom ≫ ((α_ X Y Z).inv ≫ P ≫ (α_ Y X Z).hom ≫ Q ≫ (α_ Y Z X).inv) ≫
        (α_ Y Z X).hom = P ≫ (α_ Y X Z).hom ≫ Q := by
    simp
  exact h _ _

private theorem hexagon_reverse (X Y Z : TLCat R δ) :
    (α_ X Y Z).inv ≫ ((halfBraiding hA (X ⊗ Y).as).β Z).hom ≫ (α_ Z X Y).inv =
      X ◁ ((halfBraiding hA Y.as).β Z).hom ≫ (α_ X Z Y).inv ≫
        ((halfBraiding hA X.as).β Z).hom ▷ Y := by
  have h (P : X ⊗ Y ⊗ Z ⟶ X ⊗ Z ⊗ Y) (Q : (X ⊗ Z) ⊗ Y ⟶ (Z ⊗ X) ⊗ Y) :
      (α_ X Y Z).inv ≫ ((α_ X Y Z).hom ≫ P ≫ (α_ X Z Y).inv ≫ Q ≫ (α_ Z X Y).hom) ≫
        (α_ Z X Y).inv = P ≫ (α_ X Z Y).inv ≫ Q := by
    simp
  exact (congrArg (fun t => (α_ X Y Z).inv ≫ t ≫ (α_ Z X Y).inv)
    (halfBraiding_add hA X.as Y.as Z)).trans (h _ _)

end Construction

/-! ### The braiding -/

/-- **The Kauffman braiding** of the Temperley–Lieb category at `δ = -(A ^ 2 + A⁻¹ ^ 2)`: the
braiding whose value on two strands is `A • 𝟙 + A⁻¹ • (cap ≫ cup)`
(`TauCeti.TLCat.kauffmanBraiding_one_one`). It depends on the unit `A`, so it is not an
instance. -/
@[implicit_reducible]
noncomputable def kauffmanBraiding (A : Rˣ) (hA : δ = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) :
    BraidedCategory (TLCat R δ) where
  braiding X Y := (halfBraiding hA X.as).β Y
  braiding_naturality_right X _ _ f := (halfBraiding hA X.as).naturality f
  braiding_naturality_left f Z := halfBraiding_natural hA f Z
  hexagon_forward X Y Z := hexagon_forward hA X Y Z
  hexagon_reverse X Y Z := hexagon_reverse hA X Y Z

/-- **The Kauffman braiding on two strands** is the Kauffman crossing. -/
theorem kauffmanBraiding_one_one (hA : δ = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) :
    ((kauffmanBraiding A hA).braiding (of 1) (of 1)).hom =
      (A : R) • 𝟙 (of 2) + (↑A⁻¹ : R) • (cap ≫ cup) := by
  have h : ((halfBraiding hA 1).β (of 1)).hom = (cross hA).hom :=
    (halfBraiding_one hA (of 1)).trans (strand_one hA)
  refine h.trans ?_
  have h' := kauffmanCrossing_def (of 1 : TLCat R δ) A
  rw [coevaluation_one, evaluation_one] at h'
  exact h'

/-- The Kauffman braiding on two strands is the image of the crossing of the presented
Temperley–Lieb algebra on two strands. -/
theorem kauffmanBraiding_one_one_eq_crossing (hA : δ = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2))
    (i : Fin (2 - 1)) :
    ((kauffmanBraiding A hA).braiding (of 1) (of 1)).hom =
      (TemperleyLieb.toTLAlg R δ 2 (TemperleyLieb.crossing δ (A : R) (↑A⁻¹ : R) i)).asHom := by
  rw [kauffmanBraiding_one_one, TemperleyLieb.crossing_def, map_add, map_smul, map_smul, map_one,
    TemperleyLieb.toTLAlg_e]
  simp only [End.add_asHom, End.smul_asHom, End.one_asHom, TLAlg.asHom_e_two]

/-! ### Uniqueness, and the braiding of `A⁻¹` -/

/-- **A braiding of the Temperley–Lieb category is determined by its value on two strands.** -/
theorem braiding_hom_ext (b b' : BraidedCategory (TLCat R δ))
    (h : (b.braiding (of 1) (of 1)).hom = (b'.braiding (of 1) (of 1)).hom) (X Y : TLCat R δ) :
    (b.braiding X Y).hom = (b'.braiding X Y).hom := by
  have h₁ (Y : TLCat R δ) : (b.braiding (of 1) Y).hom = (b'.braiding (of 1) Y).hom := by
    obtain ⟨k⟩ := Y
    induction k with
    | zero =>
      exact (@braiding_tensorUnit_right _ _ _ b (of 1)).trans
        (@braiding_tensorUnit_right _ _ _ b' (of 1)).symm
    | succ k ih =>
      refine (@BraidedCategory.braiding_tensor_right_hom _ _ _ b (of 1) (of k) (of 1)).trans
        (Eq.trans ?_ (@BraidedCategory.braiding_tensor_right_hom _ _ _ b' (of 1) (of k)
          (of 1)).symm)
      rw [ih, h]
  obtain ⟨n⟩ := X
  induction n with
  | zero =>
    exact (@braiding_tensorUnit_left _ _ _ b Y).trans
      (@braiding_tensorUnit_left _ _ _ b' Y).symm
  | succ n ih =>
    refine (@BraidedCategory.braiding_tensor_left_hom _ _ _ b (of n) (of 1) Y).trans
      (Eq.trans ?_ (@BraidedCategory.braiding_tensor_left_hom _ _ _ b' (of n) (of 1) Y).symm)
    rw [ih, h₁]

/-- **The two Kauffman braidings are inverse to each other**: the inverse of the braiding of `A`
on `X ⊗ Y` is the braiding of `A⁻¹` on `Y ⊗ X`. -/
theorem kauffmanBraiding_inv (hA : δ = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2))
    (hA' : δ = -((↑A⁻¹ : R) ^ 2 + (↑A⁻¹⁻¹ : R) ^ 2)) (X Y : TLCat R δ) :
    ((kauffmanBraiding A hA).braiding X Y).inv = ((kauffmanBraiding A⁻¹ hA').braiding Y X).hom := by
  refine braiding_hom_ext (@reverseBraiding _ _ _ (kauffmanBraiding A hA))
    (kauffmanBraiding A⁻¹ hA') ?_ Y X
  have h := kauffmanCrossing_comp_kauffmanCrossing_inv (circle_one hA)
  have h₁ : ((kauffmanBraiding A hA).braiding (of 1) (of 1)).hom =
      kauffmanCrossing (of 1 : TLCat R δ) A := by
    rw [kauffmanBraiding_one_one, kauffmanCrossing_def, coevaluation_one, evaluation_one]
    rfl
  have h₂ : ((kauffmanBraiding A⁻¹ hA').braiding (of 1) (of 1)).hom =
      kauffmanCrossing (of 1 : TLCat R δ) A⁻¹ := by
    rw [kauffmanBraiding_one_one, kauffmanCrossing_def, coevaluation_one, evaluation_one]
    rfl
  rw [← h₁, ← h₂] at h
  exact (Iso.inv_ext' h).symm

/-- When `A⁻¹ = A`, so that `δ = -2`, the Kauffman braiding is symmetric. -/
theorem kauffmanBraiding_symmetry (hA : δ = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) (h : A⁻¹ = A)
    (X Y : TLCat R δ) :
    ((kauffmanBraiding A hA).braiding X Y).hom ≫ ((kauffmanBraiding A hA).braiding Y X).hom =
      𝟙 (X ⊗ Y) := by
  have h₁ := kauffmanBraiding_inv hA (by rw [hA, inv_inv, add_comm]) X Y
  have h₂ (B : Rˣ) (hB : δ = -((B : R) ^ 2 + (↑B⁻¹ : R) ^ 2)) (e : B = A) :
      kauffmanBraiding B hB = kauffmanBraiding A hA := by
    subst e
    rfl
  rw [h₂ _ _ h] at h₁
  rw [← h₁, Iso.hom_inv_id]

end TauCeti.TLCat
