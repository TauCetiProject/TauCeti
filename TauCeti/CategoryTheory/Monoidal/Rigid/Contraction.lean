/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Contracting with a frame of a dualizable object

Let `(Y, Y')` be an exact pairing in a monoidal category, so that a pairing `p : Y' ⊗ A ⟶ L` has
a transpose `A ⟶ Y ⊗ L`. Contraction with `τ : 𝟙 ⟶ Y'` is a map `Y ⊗ L ⟶ L`, and it carries the
transpose of `p` to `p` with `τ` inserted. If `Y'` is the coproduct of copies of `𝟙` along a family
`τ i`, as for a frame of a free module, and tensoring on the right preserves this coproduct, then
the contractions exhibit `Y ⊗ L` as the product of copies of `L`.

Let moreover `F` be a functor to a concrete category, for instance the cohomology of sheaves, such
that `F` preserves the product of copies of `L`, and the forgetful functor preserves the product of
copies of `F L`. Then `F` of the transpose of `p` is bijective exactly when the maps
`F (p (τ i ⊗ -))` identify `F A` with families in `F L`.

## Main declarations

* `TauCeti.ExactPairing.contraction`: contraction of `Y ⊗ L` with `τ : 𝟙 ⟶ Y'`.
* `TauCeti.ExactPairing.homEquiv_comp_contraction`: contracting the transpose of a pairing with `τ`
  inserts `τ` into the pairing.
* `TauCeti.ExactPairing.isLimitFanContraction`: contractions with a frame are the
  projections of a product.
* `TauCeti.ExactPairing.bijective_map_homEquiv_iff`: when a functor makes a transpose
  bijective.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] (Y : C) {Y' : C} [ExactPairing Y Y']

/-- Contraction of `Y ⊗ L` with `τ : 𝟙 ⟶ Y'`: evaluation against `τ`, which is the morphism
`Y ⟶ 𝟙` corresponding to `τ` under `homUnitEquiv`, on the first factor. -/
def contraction (τ : 𝟙_ C ⟶ Y') (L : C) : Y ⊗ L ⟶ L :=
  (homUnitEquiv Y Y').symm τ ▷ L ≫ (λ_ L).hom

/-- `contraction` in terms of evaluation against `τ`. -/
theorem contraction_def (τ : 𝟙_ C ⟶ Y') (L : C) :
    contraction Y τ L = (homUnitEquiv Y Y').symm τ ▷ L ≫ (λ_ L).hom :=
  (rfl)

/-- `contraction` in terms of the counit of `tensorLeftAdjunction`. -/
theorem contraction_eq_counit_app (τ : 𝟙_ C ⟶ Y') (L : C) :
    contraction Y τ L =
      (λ_ (Y ⊗ L)).inv ≫ τ ▷ (Y ⊗ L) ≫ (tensorLeftAdjunction Y Y').counit.app L := by
  rw [contraction, homUnitEquiv_symm_apply, tensorLeftAdjunction_counit_app]
  simp

/-- Contracting the transpose of `p : Y' ⊗ A ⟶ L` with `τ` is `p` with `τ` inserted. -/
@[reassoc (attr := simp)]
theorem homEquiv_comp_contraction {A L : C} (p : Y' ⊗ A ⟶ L) (τ : 𝟙_ C ⟶ Y') :
    dsimp% (tensorLeftAdjunction Y Y').homEquiv A L p ≫ contraction Y τ L =
      (λ_ A).inv ≫ τ ▷ A ≫ p := by
  have h := (tensorLeftAdjunction Y Y').homEquiv_counit A L
    ((tensorLeftAdjunction Y Y').homEquiv A L p)
  rw [Equiv.symm_apply_apply] at h
  dsimp only [curriedTensor, tensorLeft, Functor.id_obj] at h ⊢
  rw [contraction_eq_counit_app, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← h]

/-- Contraction with `τ` is natural in the other factor. -/
@[reassoc]
theorem contraction_naturality (τ : 𝟙_ C ⟶ Y') {L L' : C} (g : L ⟶ L') :
    Y ◁ g ≫ contraction Y τ L' = contraction Y τ L ≫ g := by
  rw [contraction, contraction, whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]

variable {ι : Type*} {τ : ι → (𝟙_ C ⟶ Y')}
  [∀ A : C, PreservesColimit (Discrete.functor fun _ : ι ↦ 𝟙_ C) (tensorRight A)]

/-- If `Y'` is the coproduct of copies of `𝟙` along `τ`, and tensoring on the right preserves this
coproduct, then `Y ⊗ L` is the product of copies of `L`, with the contractions with `τ i` as
projections. -/
def isLimitFanContraction (h : IsColimit (Cofan.mk Y' τ)) (L : C) :
    IsLimit (Fan.mk (Y ⊗ L) fun i ↦ contraction Y (τ i) L) :=
  let e (A : C) := (tensorLeftAdjunction Y Y').homEquiv A L
  -- `(tensorRight A).map (τ i)` is `τ i ▷ A` by definition.
  have hA (A : C) : IsColimit (Cofan.mk (f := fun _ ↦ 𝟙_ C ⊗ A) (Y' ⊗ A) fun i ↦ τ i ▷ A) :=
    isColimitCofanMkObjOfIsColimit (tensorRight A) _ _ h
  Fan.IsLimit.mk _
    (fun s ↦ e s.pt (Cofan.IsColimit.desc (hA s.pt) fun i ↦ (λ_ s.pt).hom ≫ s.proj i))
    (fun s i ↦ (homEquiv_comp_contraction Y _ _).trans <| by
      have hi := Cofan.IsColimit.fac (hA s.pt) (fun i ↦ (λ_ s.pt).hom ≫ s.proj i) i
      rw [cofan_mk_inj] at hi
      rw [hi, Iso.inv_hom_id_assoc])
    fun s m hm ↦ ((e s.pt).symm_apply_eq).mp <| Cofan.IsColimit.hom_ext (hA s.pt) _ _ fun i ↦ calc
      τ i ▷ s.pt ≫ (e s.pt).symm m
      _ = (λ_ s.pt).hom ≫ (λ_ s.pt).inv ≫ τ i ▷ s.pt ≫ (e s.pt).symm m :=
        (Iso.hom_inv_id_assoc _ _).symm
      -- `e s.pt` is the transposition of `homEquiv_comp_contraction`.
      _ = (λ_ s.pt).hom ≫ e s.pt ((e s.pt).symm m) ≫ contraction Y (τ i) L :=
        congrArg ((λ_ s.pt).hom ≫ ·) (homEquiv_comp_contraction Y ((e s.pt).symm m) (τ i)).symm
      _ = (λ_ s.pt).hom ≫ m ≫ contraction Y (τ i) L := by rw [Equiv.apply_symm_apply]
      _ = (λ_ s.pt).hom ≫ s.proj i := congrArg ((λ_ s.pt).hom ≫ ·) (hm i)
      _ = _ := (Cofan.IsColimit.fac (hA s.pt) (fun i ↦ (λ_ s.pt).hom ≫ s.proj i) i).symm

/-- **When a functor makes a transpose bijective.** Let `Y'` be the coproduct of copies of `𝟙`
along `τ`, a coproduct that tensoring on the right preserves. Let `F` be a functor to a concrete
category that preserves the product of copies of `L` indexed by `ι`, and suppose that the forgetful
functor preserves the product of copies of `F L`. Then `F` of the transpose of `p : Y' ⊗ A ⟶ L` is
bijective exactly when the maps `F (p (τ i ⊗ -))` identify the elements of `F A` with families of
elements of `F L`. -/
theorem bijective_map_homEquiv_iff {D : Type*} [Category* D] {FD : D → D → Type*}
    {CD : D → Type u} [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory D FD] (F : C ⥤ D)
    {A L : C} [PreservesLimit (Discrete.functor fun _ : ι ↦ L) F]
    [PreservesLimit (Discrete.functor fun _ : ι ↦ F.obj L) (forget D)]
    (h : IsColimit (Cofan.mk Y' τ)) (p : Y' ⊗ A ⟶ L) :
    Function.Bijective (F.map ((tensorLeftAdjunction Y Y').homEquiv A L p)) ↔
      Function.Bijective fun (x : ToType (F.obj A)) (i : ι) ↦
        F.map ((λ_ A).inv ≫ τ i ▷ A ≫ p) x := by
  have hF := Concrete.bijective_fan_projections
    (isLimitFanMkObjOfIsLimit F _ _ (isLimitFanContraction Y h L))
  rw [← hF.of_comp_iff']
  refine iff_of_eq (congrArg _ (funext₂ fun x i ↦ ?_))
  rw [← homEquiv_comp_contraction Y p (τ i), F.map_comp, ConcreteCategory.comp_apply,
    Function.comp_apply, fan_mk_proj]

end TauCeti.ExactPairing
