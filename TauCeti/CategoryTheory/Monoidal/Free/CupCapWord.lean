/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.CircleCentral
public import TauCeti.CategoryTheory.Monoidal.TensorPow.CupCapWord
import all TauCeti.CategoryTheory.Monoidal.Free.SelfDuality

/-!
# Morphisms of the free self-duality as words in cups and caps

In the monoidal category `TauCeti.CircleCentralSelfDualityCat` presented by a self-dual object with
central circle, every object is isomorphic to a tensor power of the generator
(`TauCeti.CircleCentralSelfDualityCat.exists_nonempty_iso_tensorPow`). For a suitable choice of
these isomorphisms, the morphisms from the unit are words in cups and caps, in the sense of
`TauCeti.IsCupCapWord` (`TauCeti.CircleCentralSelfDualityCat.exists_iso_forall_isCupCapWord`).

The proof interprets the free monoidal category on a cup and a cap at a self-dual object `V` of an
arbitrary monoidal category. A tensor word `X` in one letter, interpreted at `V` and tensored with a
tensor power of `V`, is isomorphic to a tensor power of `V` by moving all parentheses to the right
and removing the units. By induction on morphisms, all morphisms are interpreted as words in cups
and caps along these isomorphisms.

## References

* A. Joyal and R. Street, *The geometry of tensor calculus I*, Adv. Math. 88 (1991), 55–112.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti

section Interpretation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (V : C)

/-- The number of factors of `X ⊗ tensorPow V r`, for a tensor word `X` in one letter. It is
defined by recursion on `X` so that it does not depend on the parentheses and the units in `X`
definitionally. -/
private abbrev wordLength : FreeMonoidalCategory Unit → ℕ → ℕ
  | .of _, r => r + 1
  | .unit, r => r
  | .tensor X Y, r => wordLength X (wordLength Y r)

/-- The interpretation at `V` of a tensor word in one letter. -/
private abbrev wordObj (X : FreeMonoidalCategory Unit) : C :=
  FreeMonoidalCategory.projectObj (fun _ ↦ V) X

/-- Moving all parentheses in `X ⊗ tensorPow V r` to the right and removing the units. -/
private def wordTensorPowIso : (X : FreeMonoidalCategory Unit) → (r : ℕ) →
    (wordObj V X ⊗ tensorPow V r ≅ tensorPow V (wordLength X r))
  | .of _, _ => Iso.refl _
  | .unit, _ => λ_ _
  | .tensor X Y, r => α_ (wordObj V X) (wordObj V Y) (tensorPow V r) ≪≫
      whiskerLeftIso (wordObj V X) (wordTensorPowIso Y r) ≪≫ wordTensorPowIso X (wordLength Y r)

/-! The objects `wordObj V X` and `wordTensorPowIso V X r` compute by definition on tensor words.
The next lemmas are the coherence identities needed below, for arbitrary objects and isomorphisms
of `C`, so that they apply to interpreted tensor words after this computation. -/

section Coherence

variable {A A' B B' D P P' Q Q' S S' : C}

private theorem conj_unit_whiskerLeft (f : P ⟶ P') : (λ_ P).inv ≫ 𝟙_ C ◁ f ≫ (λ_ P').hom = f := by
  simp

private theorem conj_tensor_whiskerLeft (a : B ⊗ P ≅ Q) (a' : B ⊗ P' ≅ Q') (b : A ⊗ Q ≅ S)
    (b' : A ⊗ Q' ≅ S') (f : P ⟶ P') :
    (α_ A B P ≪≫ whiskerLeftIso A a ≪≫ b).inv ≫ (A ⊗ B) ◁ f ≫
        (α_ A B P' ≪≫ whiskerLeftIso A a' ≪≫ b').hom =
      b.inv ≫ A ◁ (a.inv ≫ B ◁ f ≫ a'.hom) ≫ b'.hom := by
  simp

private theorem conj_whiskerLeft (a : B ⊗ P ≅ Q) (a' : B' ⊗ P ≅ Q') (b : A ⊗ Q ≅ S)
    (b' : A ⊗ Q' ≅ S') (f : B ⟶ B') :
    (α_ A B P ≪≫ whiskerLeftIso A a ≪≫ b).inv ≫ (A ◁ f) ▷ P ≫
        (α_ A B' P ≪≫ whiskerLeftIso A a' ≪≫ b').hom =
      b.inv ≫ A ◁ (a.inv ≫ f ▷ P ≫ a'.hom) ≫ b'.hom := by
  simp

private theorem conj_whiskerRight (a : B ⊗ P ≅ Q) (b : A ⊗ Q ≅ S) (b' : A' ⊗ Q ≅ S')
    (f : A ⟶ A') :
    (α_ A B P ≪≫ whiskerLeftIso A a ≪≫ b).inv ≫ (f ▷ B) ▷ P ≫
        (α_ A' B P ≪≫ whiskerLeftIso A' a ≪≫ b').hom =
      b.inv ≫ f ▷ Q ≫ b'.hom := by
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, Category.assoc,
    associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc,
    whiskerLeft_inv_hom_assoc]

private theorem conj_comp (a : A ⊗ P ≅ Q) (b : B ⊗ P ≅ Q') (c : D ⊗ P ≅ S) (f : A ⟶ B)
    (g : B ⟶ D) : a.inv ≫ (f ≫ g) ▷ P ≫ c.hom =
      (a.inv ≫ f ▷ P ≫ b.hom) ≫ b.inv ≫ g ▷ P ≫ c.hom := by
  simp

private theorem associator_comp (a : D ⊗ P ≅ Q) (b : B ⊗ Q ≅ Q') (c : A ⊗ Q' ≅ S) :
    (α_ A B D).hom ▷ P ≫ (α_ A (B ⊗ D) P ≪≫
        whiskerLeftIso A (α_ B D P ≪≫ whiskerLeftIso B a ≪≫ b) ≪≫ c).hom =
      (α_ (A ⊗ B) D P ≪≫ whiskerLeftIso (A ⊗ B) a ≪≫
        α_ A B Q ≪≫ whiskerLeftIso A b ≪≫ c).hom := by
  simp

private theorem leftUnitor_comp (a : A ⊗ P ≅ Q) :
    (λ_ A).hom ▷ P ≫ a.hom = (α_ (𝟙_ C) A P ≪≫ whiskerLeftIso (𝟙_ C) a ≪≫ λ_ Q).hom := by
  simp

private theorem rightUnitor_comp (a : A ⊗ P ≅ Q) :
    (ρ_ A).hom ▷ P ≫ a.hom = (α_ A (𝟙_ C) P ≪≫ whiskerLeftIso A (λ_ P) ≪≫ a).hom := by
  simp

private theorem conj_of_tensor_of_hom (a : A ⊗ P ≅ Q) (f : A ⟶ B ⊗ B') :
    a.inv ≫ f ▷ P ≫ (α_ B B' P ≪≫ whiskerLeftIso B (Iso.refl (B' ⊗ P)) ≪≫ Iso.refl _).hom =
      a.inv ≫ f ▷ P ≫ (α_ B B' P).hom := by
  simp

private theorem conj_of_tensor_of_inv (a : A ⊗ P ≅ Q) (f : B ⊗ B' ⟶ A) :
    (α_ B B' P ≪≫ whiskerLeftIso B (Iso.refl (B' ⊗ P)) ≪≫ Iso.refl _).inv ≫ f ▷ P ≫ a.hom =
      (α_ B B' P).inv ≫ f ▷ P ≫ a.hom := by
  simp

private theorem conj_rightUnitor (i : S ≅ A) (j : S' ≅ B) (a : A ⊗ 𝟙_ C ≅ Q) (b : B ⊗ 𝟙_ C ≅ Q')
    {f : S ⟶ S'} {g : A ⟶ B} (h : f ≫ j.hom = i.hom ≫ g) :
    (i ≪≫ (ρ_ A).symm ≪≫ a).inv ≫ f ≫ (j ≪≫ (ρ_ B).symm ≪≫ b).hom = a.inv ≫ g ▷ 𝟙_ C ≫ b.hom := by
  simp [reassoc_of% h]

end Coherence

variable [ExactPairing V V]

/-- Tensoring a word in cups and caps on the left with an interpreted tensor word gives a word in
cups and caps. -/
private theorem isCupCapWord_wordObj_whiskerLeft :
    ∀ (X : FreeMonoidalCategory Unit) {m n : ℕ} {f : tensorPow V m ⟶ tensorPow V n},
      IsCupCapWord V f → IsCupCapWord V
        ((wordTensorPowIso V X m).inv ≫ wordObj V X ◁ f ≫ (wordTensorPowIso V X n).hom)
  | .of _, _, _, _, hf =>
    (congrArg (IsCupCapWord V) ((Category.id_comp _).trans (Category.comp_id _))).mpr hf.whiskerLeft
  | .unit, _, _, f, hf => (congrArg (IsCupCapWord V) (conj_unit_whiskerLeft f)).mpr hf
  | .tensor X Y, _, _, f, hf =>
    (congrArg (IsCupCapWord V) (conj_tensor_whiskerLeft _ _ _ _ f)).mpr
      (isCupCapWord_wordObj_whiskerLeft X (isCupCapWord_wordObj_whiskerLeft Y hf))

/-- A morphism of interpreted tensor words that is compatible with moving the parentheses gives
the identity of a tensor power. -/
private theorem isCupCapWord_of_comp_eq {X X' : C} {n : ℕ} {e : X ≅ tensorPow V n}
    {e' : X' ≅ tensorPow V n} {f : X ⟶ X'} (h : f ≫ e'.hom = e.hom) :
    IsCupCapWord V (e.inv ≫ f ≫ e'.hom) := by
  rw [h, Iso.inv_hom_id]
  exact .id n

/-- The version of `isCupCapWord_of_comp_eq` for the inverse of a structural isomorphism. -/
private theorem isCupCapWord_inv_of_comp_eq {A A' P : C} {n : ℕ} {e : A ⊗ P ≅ tensorPow V n}
    {e' : A' ⊗ P ≅ tensorPow V n} {i : A ≅ A'} (h : i.hom ▷ P ≫ e'.hom = e.hom) :
    IsCupCapWord V (e'.inv ≫ i.inv ▷ P ≫ e.hom) :=
  isCupCapWord_of_comp_eq V (by simp [← h])

open TensorSignature FreeSelfDualityCat in
/-- Along the isomorphisms `wordTensorPowIso`, the interpretation at `V` of every morphism of the
free monoidal category on a cup and a cap is a word in cups and caps. -/
private theorem isCupCapWord_lift_map {X Y : signature.FreeMonoidal} (f : X ⟶ Y) (r : ℕ) :
    IsCupCapWord V ((wordTensorPowIso V X.as r).inv ≫
      (FreeMonoidal.lift (fun _ ↦ V) (liftCoupon V)).map f ▷ tensorPow V r ≫
        (wordTensorPowIso V Y.as r).hom) := by
  induction f using FreeMonoidal.Hom.inductionOn generalizing r with
  | id X =>
    refine isCupCapWord_of_comp_eq V ?_
    exact (congrArg (fun h ↦ h ▷ tensorPow V r ≫ (wordTensorPowIso V X.as r).hom)
      (CategoryTheory.Functor.map_id _ X)).trans ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans
        (Category.id_comp _))
  | α_hom X Y Z =>
    rw [FreeMonoidal.lift_map_associator_hom]
    exact isCupCapWord_of_comp_eq V (associator_comp _ _ _)
  | α_inv X Y Z =>
    rw [FreeMonoidal.lift_map_associator_inv]
    exact isCupCapWord_inv_of_comp_eq V (associator_comp _ _ _)
  | l_hom X =>
    rw [FreeMonoidal.lift_map_leftUnitor_hom]
    exact isCupCapWord_of_comp_eq V (leftUnitor_comp _)
  | l_inv X =>
    rw [FreeMonoidal.lift_map_leftUnitor_inv]
    exact isCupCapWord_inv_of_comp_eq V (leftUnitor_comp _)
  | ρ_hom X =>
    rw [FreeMonoidal.lift_map_rightUnitor_hom]
    exact isCupCapWord_of_comp_eq V (rightUnitor_comp _)
  | ρ_inv X =>
    rw [FreeMonoidal.lift_map_rightUnitor_inv]
    exact isCupCapWord_inv_of_comp_eq V (rightUnitor_comp _)
  | coupon g =>
    rw [FreeMonoidal.lift_map_coupon]
    -- The interpretations of the two generating coupons are, by definition, the coevaluation and
    -- the evaluation of `V`.
    cases g with
    | cup =>
      exact (congrArg (IsCupCapWord V) ((conj_of_tensor_of_hom _ _).trans
        (tensorPowCup_def V r).symm)).mpr (.cup r)
    | cap =>
      exact (congrArg (IsCupCapWord V) ((conj_of_tensor_of_inv _ _).trans
        (tensorPowCap_def V r).symm)).mpr (.cap r)
  | comp f g hf hg =>
    rw [Functor.map_comp]
    exact (congrArg (IsCupCapWord V) (conj_comp _ _ _ _ _)).mpr ((hf r).comp (hg r))
  | whiskerLeft X f hf =>
    rw [FreeMonoidal.lift_map_whiskerLeft]
    exact (congrArg (IsCupCapWord V) (conj_whiskerLeft _ _ _ _ _)).mpr
      (isCupCapWord_wordObj_whiskerLeft V X.as (hf r))
  | whiskerRight f Z hf =>
    rw [FreeMonoidal.lift_map_whiskerRight]
    exact (congrArg (IsCupCapWord V) (conj_whiskerRight _ _ _ _)).mpr (hf (wordLength Z.as r))

end Interpretation

namespace CircleCentralSelfDualityCat

/-- **Morphisms from the unit are words in cups and caps.** For every object `Y` of the monoidal
category presented by a self-dual object with central circle, there are isomorphisms of the unit
with the zeroth tensor power of the generator, and of `Y` with some tensor power, along which every
morphism from the unit to `Y` is a word in cups and caps. -/
theorem exists_iso_forall_isCupCapWord (Y : CircleCentralSelfDualityCat) :
    ∃ (e₀ : 𝟙_ CircleCentralSelfDualityCat ≅ tensorPow generator 0) (n : ℕ)
      (e : Y ≅ tensorPow generator n), ∀ f : 𝟙_ CircleCentralSelfDualityCat ⟶ Y,
        IsCupCapWord generator (e₀.inv ≫ f ≫ e.hom) := by
  obtain ⟨i, -, -⟩ := FreeSelfDualityCat.lift_unique generator quotientFunctor (Iso.refl _)
    quotientFunctor_sendsSelfDuality
  let e (X : FreeSelfDualityCat) :
      quotientFunctor.obj X ≅ tensorPow generator (wordLength X.as.as 0) :=
    i.app X ≪≫ (ρ_ (wordObj generator X.as.as)).symm ≪≫ wordTensorPowIso generator X.as.as 0
  refine ⟨e (𝟙_ _), _, e Y.as, fun f ↦ ?_⟩
  obtain ⟨g, rfl⟩ := quotientFunctor.map_surjective (X := 𝟙_ _) (Y := Y.as) f
  obtain ⟨h, rfl⟩ := (TensorSignature.Presented.quotientFunctor _).map_surjective
    (X := 𝟙_ _) (Y := Y.as.as) g
  exact (congrArg (IsCupCapWord generator) (conj_rightUnitor _ _ _ _ (i.hom.naturality _))).mpr
    (isCupCapWord_lift_map generator h 0)

/-- Every object of the monoidal category presented by a self-dual object with central circle is
isomorphic to a tensor power of the generator. -/
theorem exists_nonempty_iso_tensorPow (Y : CircleCentralSelfDualityCat) :
    ∃ n, Nonempty (Y ≅ tensorPow generator n) :=
  let ⟨_, n, e, _⟩ := exists_iso_forall_isCupCapWord Y
  ⟨n, ⟨e⟩⟩

end CircleCentralSelfDualityCat

end TauCeti
