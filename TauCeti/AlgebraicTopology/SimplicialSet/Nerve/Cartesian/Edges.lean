/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian.Restricted
public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Edges

/-!
# Edges of the restricted cartesian nerve

A restricted edge of the bisimplicial set of cartesian grids is a factorization
`X ⟶ Y ⟶ Z` with the first map in `E₂` and the second in `E₁`. Only the identity
conditions are needed. The restriction of a square to such a pair reads off its
top and right sides.
-/

open CategoryTheory ComposableArrows Opposite Simplicial CategoryTheory.Prod

universe u v

namespace TauCeti.cartesianBiNerve

variable {C : Type u} [Category.{v} C] {E₁ E₂ : MorphismProperty C}

/-- A grid with one row is recovered from that row. -/
private lemma row_eq (H : Fin 1 × Fin 2 ⥤ C) :
    CategoryTheory.Prod.snd (Fin 1) (Fin 2) ⋙
      mk₁ (ComposableArrows.hom (CategoryTheory.Prod.sectR (0 : Fin 1) (Fin 2) ⋙ H)) = H := by
  have h : CategoryTheory.Prod.snd (Fin 1) (Fin 2) ⋙
      CategoryTheory.Prod.sectR (0 : Fin 1) (Fin 2) = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun x => Prod.ext (Subsingleton.elim _ _) rfl)
      (fun _ _ _ => CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  rw [mk₁_hom, ← Functor.assoc, h, Functor.id_comp]

/-- A grid with one column is recovered from that column. -/
private lemma column_eq (V : Fin 2 × Fin 1 ⥤ C) :
    CategoryTheory.Prod.fst (Fin 2) (Fin 1) ⋙
      mk₁ (ComposableArrows.hom (CategoryTheory.Prod.sectL (Fin 2) (0 : Fin 1) ⋙ V)) = V := by
  have h : CategoryTheory.Prod.fst (Fin 2) (Fin 1) ⋙
      CategoryTheory.Prod.sectL (Fin 2) (0 : Fin 1) = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun x => Prod.ext rfl (Subsingleton.elim _ _))
      (fun _ _ _ => CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  rw [mk₁_hom, ← Functor.assoc, h, Functor.id_comp]

variable [E₁.ContainsIdentities] [E₂.ContainsIdentities]

private def toPair (F : {F : ComposableArrows C 2 // E₂ (F.map' 0 1) ∧ E₁ (F.map' 1 2)}) :
    restrictedDiagonal.EdgePair (cartesianBiNerve C E₁ E₂) := by
  let H : (cartesianBiNerve C E₁ E₂).obj (op ⦋0⦌, op ⦋1⦌) :=
    ⟨CategoryTheory.Prod.snd _ _ ⋙ mk₁ (F.val.map' 0 1),
      .of_lt (fun _ _ h _ => by lia) (fun _ j j' h => by
        obtain ⟨rfl, rfl⟩ : j = 0 ∧ j' = 1 := by lia
        exact F.property.1) (fun _ _ _ _ h _ => by lia)⟩
  let V : (cartesianBiNerve C E₁ E₂).obj (op ⦋1⦌, op ⦋0⦌) :=
    ⟨CategoryTheory.Prod.fst _ _ ⋙ mk₁ (F.val.map' 1 2),
      .of_lt (fun i i' h _ => by
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ i' = 1 := by lia
        exact F.property.2) (fun _ _ _ h => by lia) (fun _ _ _ _ _ h => by lia)⟩
  refine ⟨(H, V), ?_⟩
  apply (cartesianNerve.vertexEquiv (C := C) (E₁ := E₁) (E₂ := E₂)).injective
  erw [cartesianNerve.vertexEquiv_apply, cartesianNerve.vertexEquiv_apply]
  rfl

private lemma toPair_injective :
    Function.Injective (toPair (C := C) (E₁ := E₁) (E₂ := E₂)) := by
  intro F G h
  refine Subtype.ext (ext₂_of_arrow ?_ ?_)
  · exact congrArg (fun e : restrictedDiagonal.EdgePair (cartesianBiNerve C E₁ E₂) =>
      Arrow.mk (ComposableArrows.hom (CategoryTheory.Prod.sectR (0 : Fin 1) (Fin 2) ⋙
      e.val.1.val))) h
  · exact congrArg (fun e : restrictedDiagonal.EdgePair (cartesianBiNerve C E₁ E₂) =>
      Arrow.mk (ComposableArrows.hom (CategoryTheory.Prod.sectL (Fin 2) (0 : Fin 1) ⋙
      e.val.2.val))) h

private lemma toPair_surjective :
    Function.Surjective (toPair (C := C) (E₁ := E₁) (E₂ := E₂)) := by
  intro e
  let H : ComposableArrows C 1 := CategoryTheory.Prod.sectR (0 : Fin 1) (Fin 2) ⋙ e.val.1.val
  let V : ComposableArrows C 1 := CategoryTheory.Prod.sectL (Fin 2) (0 : Fin 1) ⋙ e.val.2.val
  have h : H.right = V.left := congrArg (fun F => F.val.obj (0, 0)) e.property
  have hH : E₂ H.hom := e.val.1.property.snd_mem 0 (by decide : (0 : Fin 2) ≤ 1)
  have hV : E₁ V.hom := e.val.2.property.fst_mem (by decide : (0 : Fin 2) ≤ 1) 0
  have h' : E₁ (eqToHom h ≫ V.hom) :=
    E₁.of_eq hV h.symm rfl (by simp)
  refine ⟨⟨mk₂ H.hom (eqToHom h ≫ V.hom), hH, h'⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact Subtype.ext (row_eq e.val.1.val)
  · apply Subtype.ext
    change CategoryTheory.Prod.fst _ _ ⋙ mk₁ (eqToHom h ≫ V.hom) = e.val.2.val
    rw [mk₁_eqToHom_comp]
    exact column_eq e.val.2.val

variable (C E₁ E₂)

/-- An edge of the restricted cartesian nerve amounts to two composable arrows,
the first in `E₂` and the second in `E₁`. -/
public noncomputable def edgeEquiv :
    (restrictedDiagonal (cartesianBiNerve C E₁ E₂)) _⦋1⦌ ≃
      {F : ComposableArrows C 2 // E₂ (F.map' 0 1) ∧ E₁ (F.map' 1 2)} :=
  (restrictedDiagonal.edgeEquiv _).trans
    (Equiv.ofBijective toPair ⟨toPair_injective, toPair_surjective⟩).symm

private lemma toPair_edgeEquiv (τ : (restrictedDiagonal (cartesianBiNerve C E₁ E₂)) _⦋1⦌) :
    toPair (edgeEquiv C E₁ E₂ τ) = restrictedDiagonal.edgeEquiv _ τ :=
  (Equiv.ofBijective (toPair (C := C) (E₁ := E₁) (E₂ := E₂))
    ⟨toPair_injective, toPair_surjective⟩).apply_symm_apply _

/-- The first arrow recovers the horizontal edge of the upper triangle. -/
public lemma edgeEquiv_fst (τ : (restrictedDiagonal (cartesianBiNerve C E₁ E₂)) _⦋1⦌) :
    mk₁ ((edgeEquiv C E₁ E₂ τ).val.map' 0 1) =
      CategoryTheory.Prod.sectR (0 : Fin 1) (Fin 2) ⋙
        (restrictedDiagonal.edgeEquiv _ τ).val.1.val := by
  rw [← toPair_edgeEquiv]
  rfl

/-- The second arrow recovers the vertical edge of the upper triangle. -/
public lemma edgeEquiv_snd (τ : (restrictedDiagonal (cartesianBiNerve C E₁ E₂)) _⦋1⦌) :
    mk₁ ((edgeEquiv C E₁ E₂ τ).val.map' 1 2) =
      CategoryTheory.Prod.sectL (Fin 2) (0 : Fin 1) ⋙
        (restrictedDiagonal.edgeEquiv _ τ).val.2.val := by
  rw [← toPair_edgeEquiv]
  rfl

/-- Restriction of a cartesian square retains its top and right sides. -/
@[simp]
public lemma edgeEquiv_restrict_coe (F : (cartesianNerve C E₁ E₂) _⦋1⦌) :
    (edgeEquiv C E₁ E₂ ((cartesianNerveToRestrictedDiagonal C E₁ E₂).app (op ⦋1⦌) F)).val =
      mk₂ (cartesianNerve.square F).f₁₂ (cartesianNerve.square F).f₂₄ := by
  have h : (restrictedDiagonal.edgeEquiv _
      ((cartesianNerveToRestrictedDiagonal C E₁ E₂).app (op ⦋1⦌) F)).val =
      ((cartesianBiNerve C E₁ E₂).map ((SimplexCategory.δ 1).op ×ₘ 𝟙 (op ⦋1⦌)) F,
       (cartesianBiNerve C E₁ E₂).map (𝟙 (op ⦋1⦌) ×ₘ (SimplexCategory.δ 0).op) F) := by
    rw [cartesianNerveToRestrictedDiagonal_app_apply,
      ← restrictedDiagonalMap_app_apply _ (n := op ⦋1⦌),
      restrictedDiagonal.edgeEquiv_restrictedDiagonalMap_app,
      cartesianNerveIsoDiagonal_hom_app_apply]
    erw [Equiv.apply_symm_apply]
  rw [← toPair_edgeEquiv] at h
  apply ext₂_of_arrow
  · exact congrArg (fun H : (cartesianBiNerve C E₁ E₂).obj (op ⦋0⦌, op ⦋1⦌) =>
      Arrow.mk (ComposableArrows.hom (CategoryTheory.Prod.sectR (0 : Fin 1) (Fin 2) ⋙ H.val)))
      (congrArg Prod.fst h)
  · exact congrArg (fun V : (cartesianBiNerve C E₁ E₂).obj (op ⦋1⦌, op ⦋0⦌) =>
      Arrow.mk (ComposableArrows.hom (CategoryTheory.Prod.sectL (Fin 2) (0 : Fin 1) ⋙ V.val)))
      (congrArg Prod.snd h)

end TauCeti.cartesianBiNerve
