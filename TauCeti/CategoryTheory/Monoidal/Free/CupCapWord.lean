/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.CircleCentral
public import TauCeti.CategoryTheory.Monoidal.TensorPow.SelfDual.CupCapWord
import TauCeti.CategoryTheory.Monoidal.Category

/-!
# Morphisms of the free self-duality as words in cups and caps

In the monoidal category `TauCeti.CircleCentralSelfDualityCat` presented by a self-dual object with
central circle, every object is isomorphic to a tensor power of the generator
(`TauCeti.CircleCentralSelfDualityCat.exists_nonempty_iso_tensorPow`). For a suitable choice of
these isomorphisms, all morphisms are words in cups and caps, in the sense of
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

/-! The objects `wordObj V X` and `wordTensorPowIso V X r` compute by definition on tensor words,
so the coherence identities needed below are applied from `CategoryTheory.Iso`, where they are
stated for arbitrary objects and isomorphisms. -/

variable [ExactPairing V V]

/-- Tensoring a word in cups and caps on the left with an interpreted tensor word gives a word in
cups and caps. -/
private theorem isCupCapWord_wordObj_whiskerLeft :
    ∀ (X : FreeMonoidalCategory Unit) {m n : ℕ} {f : tensorPow V m ⟶ tensorPow V n},
      IsCupCapWord V f → IsCupCapWord V
        ((wordTensorPowIso V X m).inv ≫ wordObj V X ◁ f ≫ (wordTensorPowIso V X n).hom)
  | .of _, _, _, _, hf =>
    (congrArg (IsCupCapWord V) ((Category.id_comp _).trans (Category.comp_id _))).mpr hf.whiskerLeft
  | .unit, _, _, f, hf =>
    (congrArg (IsCupCapWord V) (show (λ_ _).inv ≫ 𝟙_ C ◁ f ≫ (λ_ _).hom = f by simp)).mpr hf
  | .tensor X Y, _, _, f, hf =>
    (congrArg (IsCupCapWord V) (Iso.conj_associator_trans_tensor_whiskerLeft _ _ _ _ f)).mpr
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

omit [ExactPairing V V] in
/-- On the tensor word with two letters, the source of the cap and the target of the cup,
`wordTensorPowIso` is the associator. -/
private theorem wordTensorPowIso_of_tensor_of (r : ℕ) :
    wordTensorPowIso V (.tensor (.of ()) (.of ())) r = α_ V V (tensorPow V r) := by
  ext
  -- This unfolds `wordTensorPowIso`, `wordObj` and `tensorPow V (r + 1)` together: the composite
  -- of isomorphisms defining `wordTensorPowIso` typechecks only up to these definitions, so `simp`
  -- cannot take its components after rewriting with the equations of `wordTensorPowIso`.
  change (α_ V V (tensorPow V r)).hom ≫ V ◁ 𝟙 (V ⊗ tensorPow V r) ≫ 𝟙 _ = _
  simp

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
    exact isCupCapWord_of_comp_eq V (Iso.associator_hom_whiskerRight_comp_associator_trans _ _ _)
  | α_inv X Y Z =>
    rw [FreeMonoidal.lift_map_associator_inv]
    exact isCupCapWord_inv_of_comp_eq V
      (Iso.associator_hom_whiskerRight_comp_associator_trans _ _ _)
  | l_hom X =>
    rw [FreeMonoidal.lift_map_leftUnitor_hom]
    exact isCupCapWord_of_comp_eq V (Iso.leftUnitor_hom_whiskerRight_comp_hom _)
  | l_inv X =>
    rw [FreeMonoidal.lift_map_leftUnitor_inv]
    exact isCupCapWord_inv_of_comp_eq V (Iso.leftUnitor_hom_whiskerRight_comp_hom _)
  | ρ_hom X =>
    rw [FreeMonoidal.lift_map_rightUnitor_hom]
    exact isCupCapWord_of_comp_eq V (Iso.rightUnitor_hom_whiskerRight_comp_hom _)
  | ρ_inv X =>
    rw [FreeMonoidal.lift_map_rightUnitor_inv]
    exact isCupCapWord_inv_of_comp_eq V (Iso.rightUnitor_hom_whiskerRight_comp_hom _)
  | coupon g =>
    have h := wordTensorPowIso_of_tensor_of V r
    cases g <;> simp only [FreeMonoidal.lift_map_coupon, liftCoupon_cup, liftCoupon_cap]
    · exact (congrArg (IsCupCapWord V) ((congrArg (fun k ↦ _ ≫ _ ≫ k.hom) h).trans
        (tensorPowCup_def V r).symm)).mpr (.cup r)
    · exact (congrArg (IsCupCapWord V) ((congrArg (fun k ↦ k.inv ≫ _ ≫ _) h).trans
        (tensorPowCap_def V r).symm)).mpr (.cap r)
  | comp f g hf hg =>
    rw [Functor.map_comp]
    exact (congrArg (IsCupCapWord V) (Iso.conj_whiskerRight_comp _ _ _ _ _)).mpr
      ((hf r).comp (hg r))
  | whiskerLeft X f hf =>
    rw [FreeMonoidal.lift_map_whiskerLeft]
    exact (congrArg (IsCupCapWord V)
        (Iso.conj_associator_trans_whiskerLeft_whiskerRight _ _ _ _ _)).mpr
      (isCupCapWord_wordObj_whiskerLeft V X.as (hf r))
  | whiskerRight f Z hf =>
    rw [FreeMonoidal.lift_map_whiskerRight]
    exact (congrArg (IsCupCapWord V)
        (Iso.conj_associator_trans_whiskerRight_whiskerRight _ _ _ _)).mpr
      (hf (wordLength Z.as r))

end Interpretation

namespace CircleCentralSelfDualityCat

/-- **All morphisms are words in cups and caps.** In the monoidal category presented by a self-dual
object with central circle, every object is isomorphic to a tensor power of the generator, with the
unit going to the zeroth one, in such a way that every morphism is a word in cups and caps along
these isomorphisms. -/
theorem exists_iso_forall_isCupCapWord :
    ∃ (len : CircleCentralSelfDualityCat → ℕ) (e : ∀ X, X ≅ tensorPow generator (len X)),
      len (𝟙_ _) = 0 ∧ ∀ {X Y} (f : X ⟶ Y), IsCupCapWord generator ((e X).inv ≫ f ≫ (e Y).hom) := by
  obtain ⟨i, -, -⟩ := FreeSelfDualityCat.lift_unique generator quotientFunctor (Iso.refl _)
    quotientFunctor_sendsSelfDuality
  let e (X : FreeSelfDualityCat) :
      quotientFunctor.obj X ≅ tensorPow generator (wordLength X.as.as 0) :=
    i.app X ≪≫ (ρ_ (wordObj generator X.as.as)).symm ≪≫ wordTensorPowIso generator X.as.as 0
  refine ⟨fun X ↦ wordLength X.as.as.as 0, fun X ↦ e X.as, rfl, fun {X Y} f ↦ ?_⟩
  obtain ⟨g, rfl⟩ := quotientFunctor.map_surjective (X := X.as) (Y := Y.as) f
  obtain ⟨h, rfl⟩ := (TensorSignature.Presented.quotientFunctor _).map_surjective
    (X := X.as.as) (Y := Y.as.as) g
  -- The naturality square of `i` at `h`, with `FreeSelfDualityCat.lift` computed on the class of
  -- `h`. By definition, `FreeMonoidal.lift` sends a tensor word to its `wordObj`, so the objects
  -- of this square are those in the composite of isomorphisms defining `e`.
  have hnat := i.hom.naturality ((TensorSignature.Presented.quotientFunctor _).map h)
  rw [TensorSignature.Presented.lift_map] at hnat
  exact (congrArg (IsCupCapWord generator)
      (Iso.conj_rightUnitor_symm_of_comp_eq _ _ _ _ hnat)).mpr
    (isCupCapWord_lift_map generator h 0)

/-- Every object of the monoidal category presented by a self-dual object with central circle is
isomorphic to a tensor power of the generator. -/
theorem exists_nonempty_iso_tensorPow (Y : CircleCentralSelfDualityCat) :
    ∃ n, Nonempty (Y ≅ tensorPow generator n) :=
  let ⟨len, e, _⟩ := exists_iso_forall_isCupCapWord
  ⟨len Y, ⟨e Y⟩⟩

end CircleCentralSelfDualityCat

end TauCeti
