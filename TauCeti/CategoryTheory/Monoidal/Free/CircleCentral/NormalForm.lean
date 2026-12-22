/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.CircleCentral.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorPow.SelfDual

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

* `TauCeti.CircleCentralSelfDualityCat.ofWord`: the object given by a bracketed word.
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

namespace CategoryTheory.FreeMonoidalCategory

/-- The number of generators in a word, added to `n`. The recursion is chosen so that both
bracketings of a triple tensor product give the same number by definition. -/
@[expose, reducible] def addLength : FreeMonoidalCategory Unit → ℕ → ℕ
  | .of _, n => n + 1
  | .unit, n => n
  | .tensor X Y, n => addLength X (addLength Y n)

theorem le_addLength (X : FreeMonoidalCategory Unit) (n : ℕ) : n ≤ X.addLength n := by
  induction X generalizing n with
  | of => exact Nat.le_succ n
  | unit => exact le_rfl
  | tensor X Y hX hY => exact (hY n).trans (hX _)

end CategoryTheory.FreeMonoidalCategory

namespace TauCeti

section Coherence

/-! The structure isomorphisms of a monoidal category, after the reassociation used in
`TauCeti.CircleCentralSelfDualityCat.normalizeIso`. They are stated for arbitrary objects, so that
`simp` does not rewrite them into the structure isomorphisms of the free category. -/

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {x y z N A B D : C}

private theorem coherence_id (a : x ⊗ N ≅ A) : 𝟙 x ▷ N ≫ a.hom = a.hom ≫ 𝟙 A := by simp

private theorem coherence_α_hom (a : z ⊗ N ≅ A) (b : y ⊗ A ≅ B) (c : x ⊗ B ≅ D) :
    (α_ x y z).hom ▷ N ≫ (α_ x (y ⊗ z) N ≪≫
      whiskerLeftIso x (α_ y z N ≪≫ whiskerLeftIso y a ≪≫ b) ≪≫ c).hom =
    (α_ (x ⊗ y) z N ≪≫ whiskerLeftIso (x ⊗ y) a ≪≫
      α_ x y A ≪≫ whiskerLeftIso x b ≪≫ c).hom ≫ 𝟙 D := by
  simp

private theorem coherence_α_inv (a : z ⊗ N ≅ A) (b : y ⊗ A ≅ B) (c : x ⊗ B ≅ D) :
    (α_ x y z).inv ▷ N ≫ (α_ (x ⊗ y) z N ≪≫ whiskerLeftIso (x ⊗ y) a ≪≫
      α_ x y A ≪≫ whiskerLeftIso x b ≪≫ c).hom =
    (α_ x (y ⊗ z) N ≪≫
      whiskerLeftIso x (α_ y z N ≪≫ whiskerLeftIso y a ≪≫ b) ≪≫ c).hom ≫ 𝟙 D := by
  simp

private theorem coherence_l_hom (a : x ⊗ N ≅ A) : (λ_ x).hom ▷ N ≫ a.hom =
    (α_ (𝟙_ C) x N ≪≫ whiskerLeftIso (𝟙_ C) a ≪≫ λ_ A).hom ≫ 𝟙 A := by
  simp

private theorem coherence_l_inv (a : x ⊗ N ≅ A) :
    (λ_ x).inv ▷ N ≫ (α_ (𝟙_ C) x N ≪≫ whiskerLeftIso (𝟙_ C) a ≪≫ λ_ A).hom = a.hom ≫ 𝟙 A := by
  simp

private theorem coherence_ρ_hom (a : x ⊗ N ≅ A) : (ρ_ x).hom ▷ N ≫ a.hom =
    (α_ x (𝟙_ C) N ≪≫ whiskerLeftIso x (λ_ N) ≪≫ a).hom ≫ 𝟙 A := by
  simp

private theorem coherence_ρ_inv (a : x ⊗ N ≅ A) :
    (ρ_ x).inv ▷ N ≫ (α_ x (𝟙_ C) N ≪≫ whiskerLeftIso x (λ_ N) ≪≫ a).hom = a.hom ≫ 𝟙 A := by
  simp

private theorem coherence_cup (V : C) [ExactPairing V V] (n : ℕ) :
    (λ_ (tensorPow V n)).inv ≫ η_ V V ▷ tensorPow V n ≫ (α_ V V (tensorPow V n) ≪≫
      whiskerLeftIso V (Iso.refl (V ⊗ tensorPow V n)) ≪≫ Iso.refl (V ⊗ V ⊗ tensorPow V n)).hom =
    (λ_ (tensorPow V n)).inv ≫ η_ V V ▷ tensorPow V n ≫ (α_ V V (tensorPow V n)).hom := by
  simp

private theorem coherence_cap (V : C) [ExactPairing V V] (n : ℕ) :
    (α_ V V (tensorPow V n) ≪≫ whiskerLeftIso V (Iso.refl (V ⊗ tensorPow V n)) ≪≫
      Iso.refl (V ⊗ V ⊗ tensorPow V n)).inv ≫ ε_ V V ▷ tensorPow V n ≫ (λ_ (tensorPow V n)).hom =
    (α_ V V (tensorPow V n)).inv ≫ ε_ V V ▷ tensorPow V n ≫ (λ_ (tensorPow V n)).hom := by
  simp

end Coherence

namespace CircleCentralSelfDualityCat

/-- The object of `CircleCentralSelfDualityCat` given by a bracketed word in the generator. -/
abbrev ofWord (X : FreeMonoidalCategory Unit) : CircleCentralSelfDualityCat :=
  quotientFunctor.obj
    ((TensorSignature.Presented.quotientFunctor FreeSelfDualityCat.Rel).obj ⟨X⟩)

/-- The object of the word with one letter is the generator. -/
theorem ofWord_of (u : Unit) : ofWord (.of u) = generator := (rfl)

/-- The object of the unit word is the unit. -/
theorem ofWord_unit : ofWord .unit = 𝟙_ _ := (rfl)

/-- The object of a tensor product of words is the tensor product of the objects. -/
theorem ofWord_tensor (X Y : FreeMonoidalCategory Unit) :
    ofWord (.tensor X Y) = ofWord X ⊗ ofWord Y := (rfl)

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
theorem normalizeIso_of (u : Unit) (n : ℕ) :
    normalizeIso (.of u) n = Iso.refl (generator ⊗ tensorPow generator n) :=
  (rfl)

/-- The identification of the unit word is the left unitor. -/
theorem normalizeIso_unit (n : ℕ) : normalizeIso .unit n = λ_ (tensorPow generator n) :=
  (rfl)

/-- The identification of a tensor product of words applies the two identifications in turn. -/
theorem normalizeIso_tensor (X Y : FreeMonoidalCategory Unit) (n : ℕ) :
    normalizeIso (.tensor X Y) n = α_ (ofWord X) (ofWord Y) (tensorPow generator n) ≪≫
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
theorem normalForm_whiskerRight (f : ofWord X ⟶ ofWord Y) (n : ℕ) :
    normalForm (X := .tensor X Z) (Y := .tensor Y Z) (f ▷ ofWord Z) n =
      normalForm f (Z.addLength n) := by
  rw [normalForm_def, normalForm_def, normalizeIso_tensor, normalizeIso_tensor, Iso.inv_comp_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [Iso.hom_inv_id_assoc, whisker_exchange_assoc, associator_naturality_left_assoc]

/-- The normal form of the cup is the cup at the first two factors. -/
theorem normalForm_cup (n : ℕ) :
    normalForm (X := .unit) (Y := .tensor (.of ()) (.of ())) (η_ generator generator) n =
      tensorPowCup generator n :=
  (coherence_cup generator n).trans (tensorPowCup_def generator n).symm

/-- The normal form of the cap is the cap at the first two factors. -/
theorem normalForm_cap (n : ℕ) :
    normalForm (X := .tensor (.of ()) (.of ())) (Y := .unit) (ε_ generator generator) n =
      tensorPowCap generator n :=
  (coherence_cap generator n).trans (tensorPowCap_def generator n).symm

/-- Whiskering by a word on the left, on normal forms. -/
private def leftBy (Z : FreeMonoidalCategory Unit) {a b : ℕ}
    (g : tensorPow generator a ⟶ tensorPow generator b) :
    tensorPow generator (Z.addLength a) ⟶ tensorPow generator (Z.addLength b) :=
  (normalizeIso Z a).inv ≫ ofWord Z ◁ g ≫ (normalizeIso Z b).hom

private theorem normalForm_whiskerLeft (f : ofWord X ⟶ ofWord Y) (n : ℕ) :
    normalForm (X := .tensor Z X) (Y := .tensor Z Y) (ofWord Z ◁ f) n =
      leftBy Z (normalForm f n) := by
  rw [normalForm_def, leftBy, normalForm_def, normalizeIso_tensor, normalizeIso_tensor,
    Iso.inv_comp_eq]
  simp

private theorem leftBy_tensor (W Z : FreeMonoidalCategory Unit) {a b : ℕ}
    (g : tensorPow generator a ⟶ tensorPow generator b) :
    leftBy (.tensor W Z) g = leftBy W (leftBy Z g) := by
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
    leftBy .unit g = g := by
  -- `ofWord .unit` is the unit and `normalizeIso .unit _` is the left unitor by definition
  -- (`ofWord_unit`, `normalizeIso_unit`).
  change (λ_ _).inv ≫ 𝟙_ _ ◁ g ≫ (λ_ _).hom = g
  rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- Adding a generator on the left of a morphism adds a strand on the left of its normal form. -/
theorem normalForm_whiskerLeft_generator (u : Unit) (f : ofWord X ⟶ ofWord Y) (n : ℕ) :
    normalForm (X := .tensor (.of u) X) (Y := .tensor (.of u) Y) (ofWord (.of u) ◁ f) n =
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
    rw [leftBy_unit]
    exact hg
  | tensor W Z hW hZ =>
    rw [leftBy_tensor]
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
  | id X => exact key (𝟙 (ofWord X.as)) hn rfl (coherence_id _)
  | α_hom X Y Z =>
    exact key (X := .tensor (.tensor X.as Y.as) Z.as) (Y := .tensor X.as (.tensor Y.as Z.as))
      (α_ (ofWord X.as) (ofWord Y.as) (ofWord Z.as)).hom hn rfl (coherence_α_hom _ _ _)
  | α_inv X Y Z =>
    exact key (X := .tensor X.as (.tensor Y.as Z.as)) (Y := .tensor (.tensor X.as Y.as) Z.as)
      (α_ (ofWord X.as) (ofWord Y.as) (ofWord Z.as)).inv hn rfl (coherence_α_inv _ _ _)
  | l_hom X =>
    exact key (X := .tensor .unit X.as) (Y := X.as) (λ_ (ofWord X.as)).hom hn rfl
      (coherence_l_hom _)
  | l_inv X =>
    exact key (X := X.as) (Y := .tensor .unit X.as) (λ_ (ofWord X.as)).inv hn rfl
      (coherence_l_inv _)
  | ρ_hom X =>
    exact key (X := .tensor X.as .unit) (Y := X.as) (ρ_ (ofWord X.as)).hom hn rfl
      (coherence_ρ_hom _)
  | ρ_inv X =>
    exact key (X := X.as) (Y := .tensor X.as .unit) (ρ_ (ofWord X.as)).inv hn rfl
      (coherence_ρ_inv _)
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
