/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.Basic
public import TauCeti.CategoryTheory.Monoidal.Free.CircleCentral.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorPow.SelfDual
import TauCeti.CategoryTheory.Monoidal.Coherence

/-!
# Normal forms in the free monoidal category on a self-duality with central circle

An object of `TauCeti.CircleCentralSelfDualityCat` is a bracketed word in the generator and the
unit. After tensoring with the `n`-th tensor power of the generator on the right it is isomorphic to
a tensor power, by an isomorphism `TauCeti.CircleCentralSelfDualityCat.normalizeIso` built from
associators and unitors by recursion on the word. A morphism thereby becomes a morphism between
tensor powers of the generator, its normal form, in which associators and unitors are identities and
the cup and the cap act at the first two factors. So a property of morphisms between tensor powers
that holds for identities and for these cups and caps, and is closed under composition and under
adding a factor on the left, holds for every normal form
(`TauCeti.CircleCentralSelfDualityCat.normalForm_induction`).

The construction adapts `CategoryTheory.FreeMonoidalCategory.normalizeIsoApp` and the normalization
argument in `Mathlib.CategoryTheory.Monoidal.Free.Coherence` to cups and caps. There the additional
factors are on the left, and here they are on the right.

## Main definitions

* `TauCeti.CircleCentralSelfDualityCat.normalizeIso`: its identification with a tensor power.
* `TauCeti.CircleCentralSelfDualityCat.normalForm`: the normal form of a morphism.

## Main results

* `TauCeti.CircleCentralSelfDualityCat.normalForm_id`,
  `TauCeti.CircleCentralSelfDualityCat.normalForm_comp`,
  `TauCeti.CircleCentralSelfDualityCat.normalForm_whiskerRight`: normal forms of identities, of
  composites and of morphisms with a word added on the right.
* `TauCeti.CircleCentralSelfDualityCat.normalForm_whiskerLeft_generator`: the normal form of a
  morphism with a generator added on the left.
* `TauCeti.CircleCentralSelfDualityCat.normalForm_injective`: a morphism is determined by its normal
  form.
* `TauCeti.CircleCentralSelfDualityCat.normalForm_cup`,
  `TauCeti.CircleCentralSelfDualityCat.normalForm_cap`: normal forms of the cup and the cap.
* `TauCeti.CircleCentralSelfDualityCat.normalForm_induction`: the induction principle.

## References

* I. Beylin, P. Dybjer, *Extracting a proof of coherence for monoidal categories from a proof of
  normalization for monoids*, TYPES 1995.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

namespace CircleCentralSelfDualityCat

/-- A word, tensored with a tensor power of the generator, is a tensor power of the generator. -/
def normalizeIso : (X : FreeMonoidalCategory Unit) → (n : ℕ) →
    (ofWord X ⊗ tensorPow generator n ≅ tensorPow generator (X.addLength n))
  | .of _, _ => Iso.refl _
  | .unit, n => λ_ (tensorPow generator n)
  | .tensor X Y, n => α_ (ofWord X) (ofWord Y) (tensorPow generator n) ≪≫
      whiskerLeftIso (ofWord X) (normalizeIso Y n) ≪≫ normalizeIso X (Y.addLength n)

/-- The normal form of a morphism between words, on `n` additional strands. -/
def normalForm {X Y : FreeMonoidalCategory Unit} (f : ofWord X ⟶ ofWord Y) (n : ℕ) :
    tensorPow generator (X.addLength n) ⟶ tensorPow generator (Y.addLength n) :=
  (normalizeIso X n).inv ≫ f ▷ tensorPow generator n ≫ (normalizeIso Y n).hom

theorem normalForm_def {X Y : FreeMonoidalCategory Unit} (f : ofWord X ⟶ ofWord Y) (n : ℕ) :
    normalForm f n = (normalizeIso X n).inv ≫ f ▷ tensorPow generator n ≫ (normalizeIso Y n).hom :=
  (rfl)

/-- The generator, tensored with a tensor power, is by definition the next tensor power. -/
@[simp]
theorem normalizeIso_of (u : Unit) (n : ℕ) :
    normalizeIso (.of u) n = Iso.refl (generator ⊗ tensorPow generator n) :=
  (rfl)

/-- The identification of the unit word is the left unitor. -/
@[simp]
theorem normalizeIso_unit (n : ℕ) : normalizeIso (𝟙_ _) n = λ_ (tensorPow generator n) :=
  (rfl)

/-- The identification of a tensor product of words applies the two identifications in turn. -/
@[simp]
theorem normalizeIso_tensor (X Y : FreeMonoidalCategory Unit) (n : ℕ) :
    normalizeIso (X ⊗ Y) n = α_ (ofWord X) (ofWord Y) (tensorPow generator n) ≪≫
      whiskerLeftIso (ofWord X) (normalizeIso Y n) ≪≫ normalizeIso X (Y.addLength n) :=
  (rfl)

section

variable {X Y Z : FreeMonoidalCategory Unit}

private theorem normalForm_eq_eqToHom {f : ofWord X ⟶ ofWord Y} {n : ℕ}
    (h : X.addLength n = Y.addLength n)
    (hf : f ▷ tensorPow generator n ≫ (normalizeIso Y n).hom =
      (normalizeIso X n).hom ≫ eqToHom (congrArg (tensorPow generator) h)) :
    normalForm f n = eqToHom (congrArg (tensorPow generator) h) := by
  rw [normalForm_def, hf, Iso.inv_hom_id_assoc]

/-- The normal form of an identity is an identity. -/
@[simp]
theorem normalForm_id (X : FreeMonoidalCategory Unit) (n : ℕ) :
    normalForm (𝟙 (ofWord X)) n = 𝟙 _ := by
  rw [normalForm_def, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- Normal forms are compatible with composition. -/
@[simp]
theorem normalForm_comp (f : ofWord X ⟶ ofWord Y) (g : ofWord Y ⟶ ofWord Z) (n : ℕ) :
    normalForm (f ≫ g) n = normalForm f n ≫ normalForm g n := by
  simp [normalForm_def]

/-- A morphism is recovered from its normal form without additional strands. -/
theorem eq_comp_normalForm_zero_comp (f : ofWord X ⟶ ofWord Y) :
    f = (ρ_ (ofWord X)).inv ≫ (normalizeIso X 0).hom ≫ normalForm f 0 ≫
      (normalizeIso Y 0).inv ≫ (ρ_ (ofWord Y)).hom := by
  rw [normalForm_def]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact (Iso.eq_inv_comp _).mpr (rightUnitor_naturality f).symm

/-- A morphism is determined by its normal form without additional strands. -/
theorem normalForm_injective :
    Function.Injective fun f : ofWord X ⟶ ofWord Y ↦ normalForm f 0 := by
  intro f g (h : normalForm f 0 = normalForm g 0)
  rw [eq_comp_normalForm_zero_comp f, eq_comp_normalForm_zero_comp g, h]

/-- Adding a word on the right of a morphism replaces the additional strands of its normal form by
more additional strands. -/
@[simp]
theorem normalForm_whiskerRight (f : ofWord X ⟶ ofWord Y) (n : ℕ) :
    normalForm (X := X ⊗ Z) (Y := Y ⊗ Z) (f ▷ ofWord Z) n =
      normalForm f (Z.addLength n) := by
  rw [normalForm_def, normalForm_def, normalizeIso_tensor, normalizeIso_tensor, Iso.inv_comp_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [Iso.hom_inv_id_assoc, whisker_exchange_assoc, associator_naturality_left_assoc]

/-- The normal form of the cup is the cup at the first two factors. -/
@[simp]
theorem normalForm_cup (n : ℕ) :
    normalForm (X := 𝟙_ _) (Y := .of () ⊗ .of ()) (η_ generator generator) n =
      tensorPowCup generator n := by
  -- The identifications of the letters are identities by definition (`normalizeIso_of`).
  change (λ_ (tensorPow generator n)).inv ≫ η_ generator generator ▷ tensorPow generator n ≫
    (α_ generator generator (tensorPow generator n)).hom ≫ generator ◁ 𝟙 _ ≫ 𝟙 _ = _
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.comp_id, tensorPowCup_def]

/-- The normal form of the cap is the cap at the first two factors. -/
@[simp]
theorem normalForm_cap (n : ℕ) :
    normalForm (X := .of () ⊗ .of ()) (Y := 𝟙_ _) (ε_ generator generator) n =
      tensorPowCap generator n := by
  -- The identifications of the letters are identities by definition (`normalizeIso_of`).
  change ((𝟙 _ ≫ generator ◁ 𝟙 _) ≫ (α_ generator generator (tensorPow generator n)).inv) ≫
    ε_ generator generator ▷ tensorPow generator n ≫ (λ_ (tensorPow generator n)).hom = _
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp, tensorPowCap_def]

/-- Whiskering by a word on the left, on normal forms. -/
private def leftBy (Z : FreeMonoidalCategory Unit) {a b : ℕ}
    (g : tensorPow generator a ⟶ tensorPow generator b) :
    tensorPow generator (Z.addLength a) ⟶ tensorPow generator (Z.addLength b) :=
  (normalizeIso Z a).inv ≫ ofWord Z ◁ g ≫ (normalizeIso Z b).hom

private theorem normalForm_whiskerLeft (f : ofWord X ⟶ ofWord Y) (n : ℕ) :
    normalForm (X := Z ⊗ X) (Y := Z ⊗ Y) (ofWord Z ◁ f) n =
      leftBy Z (normalForm f n) := by
  rw [normalForm_def, leftBy, normalForm_def, normalizeIso_tensor, normalizeIso_tensor,
    Iso.inv_comp_eq]
  simp

private theorem leftBy_tensor (W Z : FreeMonoidalCategory Unit) {a b : ℕ}
    (g : tensorPow generator a ⟶ tensorPow generator b) :
    leftBy (W ⊗ Z) g = leftBy W (leftBy Z g) := by
  rw [leftBy, leftBy, leftBy, normalizeIso_tensor, normalizeIso_tensor, Iso.inv_comp_eq]
  -- The object of a tensor product of words is the tensor product of the objects by definition
  -- (`ofWord_tensor`).
  change (ofWord W ⊗ ofWord Z) ◁ g ≫ _ = _
  simp

private theorem leftBy_of (u : Unit) {a b : ℕ}
    (g : tensorPow generator a ⟶ tensorPow generator b) : leftBy (.of u) g = generator ◁ g := by
  -- `ofWord (.of u)` is the generator and `normalizeIso (.of u) _` is the identity by definition
  -- (`ofWord_of`, `normalizeIso_of`).
  change 𝟙 _ ≫ generator ◁ g ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

private theorem leftBy_unit {a b : ℕ} (g : tensorPow generator a ⟶ tensorPow generator b) :
    leftBy (𝟙_ _) g = g := by
  -- `ofWord (𝟙_ _)` is the unit and `normalizeIso (𝟙_ _) _` is the left unitor by definition
  -- (`ofWord_unit`, `normalizeIso_unit`).
  change (λ_ _).inv ≫ 𝟙_ _ ◁ g ≫ (λ_ _).hom = g
  rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- Adding a generator on the left of a morphism adds a strand on the left of its normal form. -/
@[simp]
theorem normalForm_whiskerLeft_generator (u : Unit) (f : ofWord X ⟶ ofWord Y) (n : ℕ) :
    normalForm (X := .of u ⊗ X) (Y := .of u ⊗ Y) (ofWord (.of u) ◁ f) n =
      generator ◁ normalForm f n :=
  (normalForm_whiskerLeft f n).trans (leftBy_of u _)

end

section

variable {motive : ∀ {a b : ℕ}, (tensorPow generator a ⟶ tensorPow generator b) → Prop} {n₀ : ℕ}

/-- A property which is closed under adding a strand on the left is closed under whiskering by a
word on the left. -/
private theorem leftBy_induction
    (whiskerLeft : ∀ {a b : ℕ} (f : tensorPow generator a ⟶ tensorPow generator b),
      n₀ ≤ a → n₀ ≤ b → motive f → motive (a := a + 1) (b := b + 1) (generator ◁ f))
    (Z : FreeMonoidalCategory Unit) {a b : ℕ} (g : tensorPow generator a ⟶ tensorPow generator b)
    (ha : n₀ ≤ a) (hb : n₀ ≤ b) (hg : motive g) : motive (leftBy Z g) := by
  induction Z generalizing a b with
  | of u =>
    rw [leftBy_of]
    exact whiskerLeft g ha hb hg
  | unit =>
    exact (leftBy_unit g).symm ▸ hg
  | tensor W Z hW hZ =>
    refine (leftBy_tensor W Z g).symm ▸ ?_
    exact hW _ (ha.trans (Z.le_addLength a)) (hb.trans (Z.le_addLength b)) (hZ g ha hb hg)

/-- The case of a morphism whose normal form is an identity. -/
private theorem normalForm_induction_of_eq
    (id : ∀ a, n₀ ≤ a → motive (𝟙 (tensorPow generator a)))
    {X Y : FreeMonoidalCategory Unit} (f : ofWord X ⟶ ofWord Y) {n : ℕ} (hn : n₀ ≤ n)
    (h : X.addLength n = Y.addLength n)
    (hf : f ▷ tensorPow generator n ≫ (normalizeIso Y n).hom =
      (normalizeIso X n).hom ≫ eqToHom (congrArg (tensorPow generator) h)) :
    motive (normalForm f n) := by
  have hid {a b : ℕ} (ha : n₀ ≤ a) (h : a = b) :
      motive (eqToHom (congrArg (tensorPow generator) h)) := by
    subst h
    exact id a ha
  rw [normalForm_eq_eqToHom h hf]
  exact hid (hn.trans (X.le_addLength n)) h

end

/-- **Induction on normal forms.** A property of morphisms between tensor powers of the generator
holds for the normal forms on at least `n₀` additional strands if it holds for the identities of at
least `n₀` strands and for the cups and caps at the first two factors beside at least `n₀` strands,
and is closed under composition through at least `n₀` strands and under adding a strand on the left
of a morphism between at least `n₀` strands. -/
theorem normalForm_induction
    {motive : ∀ {a b : ℕ}, (tensorPow generator a ⟶ tensorPow generator b) → Prop} (n₀ : ℕ)
    (id : ∀ a, n₀ ≤ a → motive (𝟙 (tensorPow generator a)))
    (comp : ∀ {a b c : ℕ} (f : tensorPow generator a ⟶ tensorPow generator b)
      (g : tensorPow generator b ⟶ tensorPow generator c),
      n₀ ≤ b → motive f → motive g → motive (f ≫ g))
    (whiskerLeft : ∀ {a b : ℕ} (f : tensorPow generator a ⟶ tensorPow generator b),
      n₀ ≤ a → n₀ ≤ b → motive f → motive (a := a + 1) (b := b + 1) (generator ◁ f))
    (cup : ∀ n, n₀ ≤ n → motive (tensorPowCup generator n))
    (cap : ∀ n, n₀ ≤ n → motive (tensorPowCap generator n))
    {X Y : FreeMonoidalCategory Unit} (f : ofWord X ⟶ ofWord Y) {n : ℕ} (hn : n₀ ≤ n) :
    motive (normalForm f n) := by
  have key {X Y : FreeMonoidalCategory Unit} (f : ofWord X ⟶ ofWord Y) {n : ℕ} (hn : n₀ ≤ n) :=
    normalForm_induction_of_eq (motive := motive) id f hn
  let Q := TensorSignature.Presented.quotientFunctor FreeSelfDualityCat.Rel ⋙ quotientFunctor
  obtain ⟨f, rfl⟩ := quotientFunctor.map_surjective f
  obtain ⟨f, rfl⟩ := (TensorSignature.Presented.quotientFunctor
    FreeSelfDualityCat.Rel).map_surjective f
  -- Both quotient functors are strict monoidal by definition: `Q.obj X` is `ofWord X.as`, and `Q`
  -- sends the structure morphisms, the cup, the cap and the whiskerings to those of
  -- `CircleCentralSelfDualityCat`. The next line and every case below use this.
  change motive (normalForm (Q.map f) n)
  induction f using TensorSignature.FreeMonoidal.Hom.inductionOn generalizing n with
  | id X =>
    exact key (𝟙 (ofWord X.as)) hn rfl (((congrArg (· ≫ _) (id_whiskerRight _ _)).trans
      (Category.id_comp _)).trans (Category.comp_id _).symm)
  | α_hom X Y Z =>
    exact key (X := .tensor (.tensor X.as Y.as) Z.as) (Y := .tensor X.as (.tensor Y.as Z.as))
      (α_ (ofWord X.as) (ofWord Y.as) (ofWord Z.as)).hom hn rfl
      ((associator_hom_whiskerRight_comp _ _ _).trans (Category.comp_id _).symm)
  | α_inv X Y Z =>
    exact key (X := .tensor X.as (.tensor Y.as Z.as)) (Y := .tensor (.tensor X.as Y.as) Z.as)
      (α_ (ofWord X.as) (ofWord Y.as) (ofWord Z.as)).inv hn rfl
      ((associator_inv_whiskerRight_comp _ _ _).trans (Category.comp_id _).symm)
  | l_hom X =>
    exact key (X := .tensor .unit X.as) (Y := X.as) (λ_ (ofWord X.as)).hom hn rfl
      ((leftUnitor_hom_whiskerRight_comp _).trans (Category.comp_id _).symm)
  | l_inv X =>
    exact key (X := X.as) (Y := .tensor .unit X.as) (λ_ (ofWord X.as)).inv hn rfl
      ((leftUnitor_inv_whiskerRight_comp _).trans (Category.comp_id _).symm)
  | ρ_hom X =>
    exact key (X := .tensor X.as .unit) (Y := X.as) (ρ_ (ofWord X.as)).hom hn rfl
      ((triangle_assoc _ _ _).symm.trans (Category.comp_id _).symm)
  | ρ_inv X =>
    exact key (X := X.as) (Y := .tensor X.as .unit) (ρ_ (ofWord X.as)).inv hn rfl
      ((rightUnitor_inv_whiskerRight_comp _).trans (Category.comp_id _).symm)
  | coupon c =>
    cases c with
    | cup => exact (normalForm_cup n).symm ▸ cup n hn
    | cap => exact (normalForm_cap n).symm ▸ cap n hn
  | @comp X Y Z f g hf hg =>
    rw [Functor.map_comp]
    exact (normalForm_comp (X := X.as) (Y := Y.as) (Z := Z.as) (Q.map f) (Q.map g) n).symm ▸
      comp _ _ (hn.trans (FreeMonoidalCategory.le_addLength _ n)) (hf hn) (hg hn)
  | @whiskerLeft X Y Z f hf =>
    exact normalForm_whiskerLeft (X := Y.as) (Y := Z.as) (Z := X.as) (Q.map f) n |>.symm ▸
      leftBy_induction whiskerLeft _ _ (hn.trans (FreeMonoidalCategory.le_addLength _ n))
        (hn.trans (FreeMonoidalCategory.le_addLength _ n)) (hf hn)
  | @whiskerRight X Y f Z hf =>
    exact normalForm_whiskerRight (X := X.as) (Y := Y.as) (Z := Z.as) (Q.map f) n |>.symm ▸
      hf (hn.trans (FreeMonoidalCategory.le_addLength _ n))

end CircleCentralSelfDualityCat

end TauCeti
