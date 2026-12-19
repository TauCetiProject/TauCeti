/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Sifted
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Basic.Finite.Sum
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# Free groups of finite rank over a group form a sifted category

The category of groups of finite free rank, with a homomorphism to a fixed group `Γ`, has binary
coproducts given by free products, and it is sifted. This is the indexing category of the colimit
over word maps between finitely generated free groups over `Γ`.

## Main results

* `CategoryTheory.ObjectProperty.hasBinaryCoproducts_costructuredArrow_of_exists_isColimit`:
  costructured arrows over `X` of a full subcategory have binary coproducts when each two objects
  of the subcategory have a coproduct in the ambient category that lies in the subcategory.
* `GrpCat.isFiniteFree`: the object property of having a finite free basis.
* `GrpCat.isFiniteFree_iff`: unfolding of `GrpCat.isFiniteFree`.
* `GrpCat.freeCofanIsColimit`: the free group on a disjoint union is the coproduct of free groups.
* `GrpCat.instHasBinaryCoproductsCostructuredArrowIsFiniteFree`: binary coproducts over `Γ`.
* `GrpCat.instIsSiftedCostructuredArrowIsFiniteFree`: the category over `Γ` is sifted.

## References

L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
arXiv:2102.13459 (2021), Section VIII.3.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C]

private abbrev coprodObj {P : ObjectProperty C} {X : C} (A B : CostructuredArrow P.ι X)
    {c : BinaryCofan (P.ι.obj A.left) (P.ι.obj B.left)} (hc : IsColimit c) (hP : P c.pt) :
    CostructuredArrow P.ι X :=
  CostructuredArrow.mk (Y := (⟨c.pt, hP⟩ : P.FullSubcategory))
    (BinaryCofan.IsColimit.desc hc A.hom B.hom)

@[simp]
private lemma coprodObj_hom {P : ObjectProperty C} {X : C} (A B : CostructuredArrow P.ι X)
    {c : BinaryCofan (P.ι.obj A.left) (P.ι.obj B.left)} (hc : IsColimit c) (hP : P c.pt) :
    (coprodObj A B hc hP).hom = BinaryCofan.IsColimit.desc hc A.hom B.hom :=
  rfl

private abbrev coprodInl {P : ObjectProperty C} {X : C} (A B : CostructuredArrow P.ι X)
    {c : BinaryCofan (P.ι.obj A.left) (P.ι.obj B.left)} (hc : IsColimit c) (hP : P c.pt) :
    A ⟶ coprodObj A B hc hP :=
  CostructuredArrow.homMk (ObjectProperty.homMk c.inl) (by simp)

private abbrev coprodInr {P : ObjectProperty C} {X : C} (A B : CostructuredArrow P.ι X)
    {c : BinaryCofan (P.ι.obj A.left) (P.ι.obj B.left)} (hc : IsColimit c) (hP : P c.pt) :
    B ⟶ coprodObj A B hc hP :=
  CostructuredArrow.homMk (ObjectProperty.homMk c.inr) (by simp)

private abbrev coprodDesc {P : ObjectProperty C} {X : C} (A B : CostructuredArrow P.ι X)
    {c : BinaryCofan (P.ι.obj A.left) (P.ι.obj B.left)} (hc : IsColimit c) (hP : P c.pt)
    (s : BinaryCofan A B) : coprodObj A B hc hP ⟶ s.pt :=
  CostructuredArrow.homMk
    (ObjectProperty.homMk (BinaryCofan.IsColimit.desc hc s.inl.left.hom s.inr.left.hom))
    (by
      refine BinaryCofan.IsColimit.hom_ext hc ?_ ?_
      · have w := CostructuredArrow.w s.inl
        simp only [ObjectProperty.ι_map] at w
        simp [w]
      · have w := CostructuredArrow.w s.inr
        simp only [ObjectProperty.ι_map] at w
        simp [w])

private lemma coprodDesc_uniq {P : ObjectProperty C} {X : C} (A B : CostructuredArrow P.ι X)
    {c : BinaryCofan (P.ι.obj A.left) (P.ι.obj B.left)} (hc : IsColimit c) (hP : P c.pt)
    (s : BinaryCofan A B) (m : coprodObj A B hc hP ⟶ s.pt)
    (h₁ : coprodInl A B hc hP ≫ m = s.inl) (h₂ : coprodInr A B hc hP ≫ m = s.inr) :
    m = coprodDesc A B hc hP s := by
  have e₁ : c.inl ≫ m.left.hom = s.inl.left.hom := by
    simpa using congrArg (fun f => f.left.hom) h₁
  have e₂ : c.inr ≫ m.left.hom = s.inr.left.hom := by
    simpa using congrArg (fun f => f.left.hom) h₂
  ext
  refine BinaryCofan.IsColimit.hom_ext hc ?_ ?_
  · simp [e₁]
  · simp [e₂]

/-- Costructured arrows over `X` of the inclusion of a full subcategory `P` have binary
coproducts when each two objects of `P` have a coproduct in `C` whose vertex lies in `P`. -/
theorem hasBinaryCoproducts_costructuredArrow_of_exists_isColimit (P : ObjectProperty C) (X : C)
    (h : ∀ A B : P.FullSubcategory, ∃ c : BinaryCofan (P.ι.obj A) (P.ι.obj B),
      Nonempty (IsColimit c) ∧ P c.pt) :
    HasBinaryCoproducts (CostructuredArrow P.ι X) := by
  have : ∀ {A B : CostructuredArrow P.ι X}, HasColimit (Limits.pair A B) := by
    intro A B
    obtain ⟨c, ⟨hc⟩, hP⟩ := h A.left B.left
    exact HasColimit.mk {
      cocone := BinaryCofan.mk (coprodInl A B hc hP) (coprodInr A B hc hP)
      isColimit := BinaryCofan.isColimitMk (coprodDesc A B hc hP)
        (fun s => by ext; simp) (fun s => by ext; simp)
        (fun s m h₁ h₂ => coprodDesc_uniq A B hc hP s m h₁ h₂) }
  exact hasBinaryCoproducts_of_hasColimit_pair _

end CategoryTheory.ObjectProperty

namespace GrpCat

/-- A group is of finite free rank if it has a free group basis indexed by a finite type. -/
def isFiniteFree : ObjectProperty GrpCat.{u} :=
  fun G => ∃ ι : Type u, Finite ι ∧ Nonempty (FreeGroupBasis ι G)

theorem isFiniteFree_iff {G : GrpCat.{u}} :
    isFiniteFree G ↔ ∃ ι : Type u, Finite ι ∧ Nonempty (FreeGroupBasis ι G) :=
  Iff.rfl

/-- The cofan of two groups with free group bases, with vertex the free group on the
disjoint union of the bases. -/
noncomputable abbrev freeCofan {A B : GrpCat.{u}} {ι κ : Type u} (bA : FreeGroupBasis ι A)
    (bB : FreeGroupBasis κ B) : BinaryCofan A B :=
  BinaryCofan.mk (P := of (FreeGroup (ι ⊕ κ)))
    (ofHom ((FreeGroup.map Sum.inl).comp bA.repr.toMonoidHom))
    (ofHom ((FreeGroup.map Sum.inr).comp bB.repr.toMonoidHom))

/-- **Free groups on a disjoint union.** The cofan `freeCofan` of two groups with free group
bases is a coproduct in `GrpCat`. -/
noncomputable def freeCofanIsColimit {A B : GrpCat.{u}} {ι κ : Type u} (bA : FreeGroupBasis ι A)
    (bB : FreeGroupBasis κ B) : IsColimit (freeCofan bA bB) :=
  BinaryCofan.isColimitMk
    (fun s => ofHom (FreeGroup.lift (Sum.elim (fun i => s.inl.hom (bA i))
      (fun j => s.inr.hom (bB j)))))
    (fun s => hom_ext (bA.ext_hom _ _ fun i => by simp))
    (fun s => hom_ext (bB.ext_hom _ _ fun j => by simp))
    (fun s m h₁ h₂ => hom_ext (FreeGroup.ext_hom _ _ fun x => by
      rcases x with i | j
      · simpa [freeCofan] using congrArg (fun f => f.hom (bA i)) h₁
      · simpa [freeCofan] using congrArg (fun f => f.hom (bB j)) h₂))

variable {Γ : GrpCat.{u}}

/-- Groups of finite free rank over `Γ` have binary coproducts. -/
instance instHasBinaryCoproductsCostructuredArrowIsFiniteFree :
    HasBinaryCoproducts (CostructuredArrow isFiniteFree.{u}.ι Γ) := by
  refine ObjectProperty.hasBinaryCoproducts_costructuredArrow_of_exists_isColimit _ Γ ?_
  rintro ⟨A, ιA, hιA, ⟨bA⟩⟩ ⟨B, ιB, hιB, ⟨bB⟩⟩
  have := hιA
  have := hιB
  exact ⟨freeCofan bA bB, ⟨freeCofanIsColimit bA bB⟩,
    isFiniteFree_iff.2 ⟨ιA ⊕ ιB, inferInstance, ⟨FreeGroupBasis.ofFreeGroup _⟩⟩⟩

/-- The free group on the empty basis, with the trivial map to `Γ`, is a group of finite free
rank over `Γ`. -/
instance instNonemptyCostructuredArrowIsFiniteFree :
    _root_.Nonempty (CostructuredArrow isFiniteFree.{u}.ι Γ) :=
  ⟨CostructuredArrow.mk
    (Y := (⟨of (FreeGroup PEmpty.{u + 1}), isFiniteFree_iff.2
      ⟨PEmpty.{u + 1}, inferInstance, ⟨FreeGroupBasis.ofFreeGroup _⟩⟩⟩ :
        isFiniteFree.FullSubcategory))
    (ofHom (1 : FreeGroup PEmpty.{u + 1} →* Γ))⟩

/-- **The category of free groups of finite rank over `Γ` is sifted.** -/
instance instIsSiftedCostructuredArrowIsFiniteFree :
    IsSifted (CostructuredArrow isFiniteFree.{u}.ι Γ) :=
  inferInstance

end GrpCat
