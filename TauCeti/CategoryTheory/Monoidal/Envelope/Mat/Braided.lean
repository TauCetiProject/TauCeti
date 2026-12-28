/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Basic

/-!
# The braiding on the matrix category

For a braided monoidal preadditive category `C`, the matrix category `Mat_ C` is braided: the
braiding of two finite families swaps the two indices and applies the braiding of `C` to each
entry. It is symmetric when `C` is symmetric. The embedding `Mat_.embedding C` is braided.

## Main declarations

* `CategoryTheory.Mat_.instBraidedCategory` and `CategoryTheory.Mat_.instSymmetricCategory`.
* `CategoryTheory.Mat_.braiding_eq`: the braiding is the monomial isomorphism
  (`CategoryTheory.Mat_.isoOfEquiv`) over `Equiv.prodComm`. Entry lemmas such as
  `CategoryTheory.Mat_.braiding_hom_comp_apply` compute composites with it.
* `CategoryTheory.Mat_.embeddingBraided`.
-/

public section

namespace CategoryTheory.Mat_

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]

/-- The braiding of `Mat_ C`: the monomial isomorphism which swaps the indices, with the braidings
of `C` as entries. After the instance below, `braiding_eq` states this for `β_ M N`. -/
private noncomputable def braidingIso (M N : Mat_ C) : M ⊗ N ≅ N ⊗ M :=
  isoOfEquiv (M := M ⊗ N) (N := N ⊗ M) (Equiv.prodComm M.ι N.ι)
    fun p ↦ β_ (M.X p.1) (N.X p.2)

omit [MonoidalPreadditive C] in
/-- Precomposing with the braiding of `Mat_ C` swaps the two row indices. -/
private theorem braidingIso_hom_comp_apply (M N : Mat_ C) {Q : Mat_ C} (g : N ⊗ M ⟶ Q)
    (p : (M ⊗ N).ι) (k : Q.ι) :
    ((braidingIso M N).hom ≫ g) p k = (β_ (M.X p.1) (N.X p.2)).hom ≫ g (p.2, p.1) k :=
  isoOfEquiv_hom_comp_apply _ _ g p k

omit [MonoidalPreadditive C] in
/-- Postcomposing with the inverse braiding of `Mat_ C` swaps the two column indices. -/
private theorem comp_braidingIso_inv_apply (M N : Mat_ C) {Q : Mat_ C} (f : Q ⟶ N ⊗ M) (k : Q.ι)
    (p : (M ⊗ N).ι) :
    (f ≫ (braidingIso M N).inv) k p = f k (p.2, p.1) ≫ (β_ (M.X p.1) (N.X p.2)).inv :=
  comp_isoOfEquiv_inv_apply _ _ f k p

/-- The entries of a composite with a right whiskering of the braiding of `Mat_ C`. -/
private theorem braidingIso_hom_whiskerRight_comp_apply (M N P : Mat_ C) {Q : Mat_ C}
    (g : (N ⊗ M) ⊗ P ⟶ Q) (p : ((M ⊗ N) ⊗ P).ι) (k : Q.ι) :
    ((braidingIso M N).hom ▷ P ≫ g) p k =
      ((β_ (M.X p.1.1) (N.X p.1.2)).hom ▷ P.X p.2) ≫ g ((p.1.2, p.1.1), p.2) k :=
  isoOfEquiv_hom_whiskerRight_comp_apply _ _ P g p k

/-- The entries of a composite with a left whiskering of the braiding of `Mat_ C`. -/
private theorem whiskerLeft_braidingIso_hom_comp_apply (M N P : Mat_ C) {Q : Mat_ C}
    (g : M ⊗ P ⊗ N ⟶ Q) (p : (M ⊗ N ⊗ P).ι) (k : Q.ι) :
    ((M ◁ (braidingIso N P).hom) ≫ g) p k =
      (M.X p.1 ◁ (β_ (N.X p.2.1) (P.X p.2.2)).hom) ≫ g (p.1, p.2.2, p.2.1) k :=
  whiskerLeft_isoOfEquiv_hom_comp_apply M _ _ g p k

omit [MonoidalPreadditive C] in
/-- The braiding of `Mat_ C` is natural in both arguments. -/
private theorem braidingIso_naturality {M₁ M₂ N₁ N₂ : Mat_ C} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    (f ⊗ₘ g) ≫ (braidingIso M₂ N₂).hom = (braidingIso M₁ N₁).hom ≫ (g ⊗ₘ f) := by
  rw [← Iso.eq_comp_inv, Category.assoc]
  ext p q
  simp only [braidingIso_hom_comp_apply, comp_braidingIso_inv_apply]
  simp

/-- The matrix category of a braided preadditive category is braided. -/
@[no_expose]
noncomputable instance instBraidedCategory : BraidedCategory (Mat_ C) where
  braiding := braidingIso
  braiding_naturality_right M _ _ f := by
    rw [← id_tensorHom, ← tensorHom_id]
    exact braidingIso_naturality (𝟙 M) f
  braiding_naturality_left f R := by
    rw [← id_tensorHom, ← tensorHom_id]
    exact braidingIso_naturality f (𝟙 R)
  hexagon_forward M N P := by
    refine (Category.comp_id _).symm.trans (Eq.trans ?_ (Category.comp_id _))
    ext p q
    simp only [Category.assoc, associator_hom_comp_apply, braidingIso_hom_comp_apply,
      braidingIso_hom_whiskerRight_comp_apply, whiskerLeft_braidingIso_hom_comp_apply]
    simp
  hexagon_reverse M N P := by
    refine (Category.comp_id _).symm.trans (Eq.trans ?_ (Category.comp_id _))
    ext p q
    simp only [Category.assoc, associator_inv_comp_apply, braidingIso_hom_comp_apply,
      braidingIso_hom_whiskerRight_comp_apply, whiskerLeft_braidingIso_hom_comp_apply]
    simp

/-- The braiding of `Mat_ C` is the monomial isomorphism which swaps the indices, with the
braidings of `C` as entries. -/
theorem braiding_eq (M N : Mat_ C) :
    β_ M N = isoOfEquiv (M := M ⊗ N) (N := N ⊗ M) (Equiv.prodComm M.ι N.ι)
      fun p ↦ β_ (M.X p.1) (N.X p.2) :=
  (rfl)

/-- The nonzero entries of the braiding of `Mat_ C` are the braidings of `C`. -/
@[simp]
theorem braiding_hom_apply_swap (M N : Mat_ C) (i : M.ι) (j : N.ι) :
    (β_ M N).hom (i, j) (j, i) = (β_ (M.X i) (N.X j)).hom := by
  rw [braiding_eq]
  exact isoOfEquiv_hom_apply_self (M := M ⊗ N) (N := N ⊗ M) (Equiv.prodComm M.ι N.ι) _ (i, j)

/-- The nonzero entries of the inverse braiding of `Mat_ C` are the inverse braidings of `C`. -/
@[simp]
theorem braiding_inv_apply_swap (M N : Mat_ C) (i : M.ι) (j : N.ι) :
    (β_ M N).inv (j, i) (i, j) = (β_ (M.X i) (N.X j)).inv := by
  rw [braiding_eq]
  exact isoOfEquiv_inv_apply_self (M := M ⊗ N) (N := N ⊗ M) (Equiv.prodComm M.ι N.ι) _ (i, j)

/-! The lemmas on entries of composites are not `simp` lemmas, as for the associator: `simp`
expands an entry of a composite into a sum by `Mat_.comp_apply`. -/

/-- Precomposing with the braiding of `Mat_ C` swaps the two row indices. -/
theorem braiding_hom_comp_apply (M N : Mat_ C) {Q : Mat_ C} (g : N ⊗ M ⟶ Q)
    (p : (M ⊗ N).ι) (k : Q.ι) :
    ((β_ M N).hom ≫ g) p k = (β_ (M.X p.1) (N.X p.2)).hom ≫ g (p.2, p.1) k := by
  rw [braiding_eq]
  exact isoOfEquiv_hom_comp_apply _ _ g p k

/-- Postcomposing with the inverse braiding of `Mat_ C` swaps the two column indices. -/
theorem comp_braiding_inv_apply (M N : Mat_ C) {Q : Mat_ C} (f : Q ⟶ N ⊗ M) (k : Q.ι)
    (p : (M ⊗ N).ι) :
    (f ≫ (β_ M N).inv) k p = f k (p.2, p.1) ≫ (β_ (M.X p.1) (N.X p.2)).inv := by
  rw [braiding_eq]
  exact comp_isoOfEquiv_inv_apply _ _ f k p

/-- The entries of a composite with a right whiskering of the braiding of `Mat_ C`. -/
theorem braiding_hom_whiskerRight_comp_apply (M N P : Mat_ C) {Q : Mat_ C}
    (g : (N ⊗ M) ⊗ P ⟶ Q) (p : ((M ⊗ N) ⊗ P).ι) (k : Q.ι) :
    ((β_ M N).hom ▷ P ≫ g) p k =
      ((β_ (M.X p.1.1) (N.X p.1.2)).hom ▷ P.X p.2) ≫ g ((p.1.2, p.1.1), p.2) k := by
  rw [braiding_eq]
  exact isoOfEquiv_hom_whiskerRight_comp_apply _ _ P g p k

/-- The entries of a composite with a left whiskering of the braiding of `Mat_ C`. -/
theorem whiskerLeft_braiding_hom_comp_apply (M N P : Mat_ C) {Q : Mat_ C}
    (g : M ⊗ P ⊗ N ⟶ Q) (p : (M ⊗ N ⊗ P).ι) (k : Q.ι) :
    ((M ◁ (β_ N P).hom) ≫ g) p k =
      (M.X p.1 ◁ (β_ (N.X p.2.1) (P.X p.2.2)).hom) ≫ g (p.1, p.2.2, p.2.1) k := by
  rw [braiding_eq]
  exact whiskerLeft_isoOfEquiv_hom_comp_apply M _ _ g p k

/-- The matrix category of a symmetric preadditive category is symmetric. -/
noncomputable instance instSymmetricCategory {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [SymmetricCategory C] :
    SymmetricCategory (Mat_ C) where
  symmetry M N := by
    refine (Category.comp_id _).symm.trans ?_
    ext ⟨i, j⟩ q
    simp only [Category.assoc, braiding_hom_comp_apply]
    simp

/-- The embedding of a braided preadditive category into its matrix category is braided. -/
noncomputable instance embeddingBraided : (embedding C).Braided where
  toMonoidal := embeddingMonoidal
  braided X Y := by
    ext ⟨a, b⟩ u
    rw [embedding_μ, embedding_μ, braiding_hom_comp_apply]
    simp only [comp_apply, tensorObj_ι, Fintype.sum_unique,
      embeddingTensorIso_hom_apply, embedding_map_apply]
    -- The entries of `(embedding C).obj X` are `X` only after unfolding `Mat_.embedding`, which
    -- `change` does; `simp` does not see it.
    change 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 (Y ⊗ X)
    simp

end CategoryTheory.Mat_
