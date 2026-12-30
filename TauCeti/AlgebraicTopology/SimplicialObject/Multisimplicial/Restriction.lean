/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialObject.Multisimplicial.Diagonal

/-!
# Restriction of a multisimplicial diagonal

For a set of directions `J` with decidable membership, `insertZeroDegrees` extends tuples
on its complement by zero. The map `diagonalDegreeMap` inserts degeneracies in `J`.
For diagrams in any category, `restrictedDiagonalToDiagonal` thus lets us restrict a map
out of the full diagonal to the directions outside `J`, as in the partial adjoint construction.

The comparison preserves vertices. With decidable equality on directions it also preserves
direction edges outside `J`. For the empty set it is the identity after reindexing.

## References

* Y. Liu and W. Zheng, *Enhanced six operations and base change theorem for higher
  Artin stacks*, arXiv:1211.5948v4, Proposition 2.2.4 and Remark 2.2.5(1).
* Mathlib's `CategoryTheory.NatTrans.pi'` and `Functor.isInitialConst` for the degree maps.
* Mathlib's `CategoryTheory.Functor.whiskeringLeft` for the comparison.
* `CategoryTheory.SimplicialObject.multisimplicialDiagonal` and `directionEdgeMap`.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v w

namespace CategoryTheory.SimplicialObject

variable {I : Type u} (J : Set I) [DecidablePred (· ∈ J)]

/-- Extend degrees on the complement of `J` by the zero simplex in each direction in `J`. -/
-- The empty-set comparison has the constant tuple as its source by definition.
@[expose]
def insertZeroDegrees : (↥(Jᶜ) → SimplexCategoryᵒᵖ) ⥤ (I → SimplexCategoryᵒᵖ) :=
  Functor.pi' fun i => if h : i ∈ J then (Functor.const _).obj (op ⦋0⦌)
    else Pi.eval _ (⟨i, h⟩ : ↥(Jᶜ))

variable {J} {i : I} (a : ↥(Jᶜ) → SimplexCategoryᵒᵖ)

/-- The degree in a selected coordinate is zero. -/
@[simp]
lemma insertZeroDegrees_obj_of_mem (h : i ∈ J) :
    (insertZeroDegrees J).obj a i = op ⦋0⦌ := by
  simp [insertZeroDegrees, h]

/-- A retained coordinate keeps its degree. -/
@[simp]
lemma insertZeroDegrees_obj_of_notMem (h : i ∉ J) :
    (insertZeroDegrees J).obj a i = a ⟨i, h⟩ := by
  simp [insertZeroDegrees, h]

variable {a} {b : ↥(Jᶜ) → SimplexCategoryᵒᵖ} (f : a ⟶ b)

/-- A selected coordinate carries the identity between the two zero degrees. -/
@[simp]
lemma insertZeroDegrees_map_of_mem (h : i ∈ J) :
    (insertZeroDegrees J).map f i =
      eqToHom ((insertZeroDegrees_obj_of_mem a h).trans
        (insertZeroDegrees_obj_of_mem b h).symm) := by
  exact (SimplexCategory.isTerminalZero.op.ofIso
    (CategoryTheory.eqToIso (insertZeroDegrees_obj_of_mem a h).symm)).hom_ext _ _

/-- A retained coordinate carries the original map. -/
@[simp]
lemma insertZeroDegrees_map_of_notMem (h : i ∉ J) :
    (insertZeroDegrees J).map f i =
      eqToHom (insertZeroDegrees_obj_of_notMem a h) ≫ f ⟨i, h⟩ ≫
        eqToHom (insertZeroDegrees_obj_of_notMem b h).symm := by
  have e : insertZeroDegrees J ⋙ Pi.eval _ i = Pi.eval _ (⟨i, h⟩ : ↥(Jᶜ)) := by
    rw [insertZeroDegrees, Functor.pi'_eval, dite_eq_right h]
  exact Functor.congr_hom e f

variable (J)

/-- The natural transformation inserting degeneracies in the selected directions. -/
private def diagonalDegreeNatTrans :
    (Functor.pi' fun _ : ↥(Jᶜ) => 𝟭 SimplexCategoryᵒᵖ) ⋙ insertZeroDegrees J ⟶
      Functor.pi' (fun _ : I => 𝟭 SimplexCategoryᵒᵖ) :=
  NatTrans.pi' fun i =>
    if h : i ∈ J then
      eqToHom (by
        rw [Functor.assoc, insertZeroDegrees, Functor.pi'_eval, dite_eq_left h]
        -- Precomposition leaves both the object and map of a constant functor unchanged.
        rfl) ≫
        (Functor.isInitialConst _ SimplexCategory.isTerminalZero.op).to (𝟭 _)
    else
      eqToHom (by
        simp only [Functor.assoc, insertZeroDegrees, Functor.pi'_eval, dite_eq_right h])

/-- The unique degeneracy in the directions of `J` and the identity elsewhere. -/
def diagonalDegreeMap (n : SimplexCategoryᵒᵖ) :
    (insertZeroDegrees J).obj (fun _ => n) ⟶ (fun _ => n) :=
  (diagonalDegreeNatTrans J).app n

variable {J}

/-- The selected component is the degeneracy from degree zero. -/
@[simp]
lemma diagonalDegreeMap_of_mem (n : SimplexCategoryᵒᵖ) (h : i ∈ J) :
    diagonalDegreeMap J n i =
      eqToHom (insertZeroDegrees_obj_of_mem _ h) ≫
        (SimplexCategory.isTerminalZero.from n.unop).op := by
  exact (SimplexCategory.isTerminalZero.op.ofIso
    (CategoryTheory.eqToIso (insertZeroDegrees_obj_of_mem (fun _ => n) h).symm)).hom_ext _ _

/-- The retained component identifies the same degree on both sides. -/
@[simp]
lemma diagonalDegreeMap_of_notMem (n : SimplexCategoryᵒᵖ) (h : i ∉ J) :
    diagonalDegreeMap J n i = eqToHom (insertZeroDegrees_obj_of_notMem _ h) := by
  simp only [diagonalDegreeMap, diagonalDegreeNatTrans, NatTrans.pi'_app,
    dite_eq_right h, eqToHom_app]

variable (J)

/-- The degree maps commute with all simplicial operators. -/
@[reassoc (attr := simp)]
lemma diagonalDegreeMap_naturality {m n : SimplexCategoryᵒᵖ} (g : m ⟶ n) :
    (insertZeroDegrees J).map (fun _ => g) ≫ diagonalDegreeMap J n =
      diagonalDegreeMap J m ≫ (fun _ => g) := by
  exact (diagonalDegreeNatTrans J).naturality g

variable {C : Type v} [Category.{w} C] (X : (I → SimplexCategoryᵒᵖ) ⥤ C)

/-- Compare the diagonal after fixing the directions of `J` at zero with the full diagonal. -/
def restrictedDiagonalToDiagonal :
    (multisimplicialDiagonal ↥(Jᶜ) C).obj (insertZeroDegrees J ⋙ X) ⟶
      (multisimplicialDiagonal I C).obj X :=
  ((Functor.whiskeringLeft _ _ C).map (diagonalDegreeNatTrans J)).app X

/-- In each degree the comparison acts by the corresponding tuple of degeneracies. -/
@[simp]
lemma restrictedDiagonalToDiagonal_app (n : SimplexCategoryᵒᵖ) :
    (restrictedDiagonalToDiagonal J X).app n = X.map (diagonalDegreeMap J n) := (rfl)

/-- The comparison commutes with morphisms of multisimplicial objects. -/
@[reassoc (attr := simp)]
lemma restrictedDiagonalToDiagonal_naturality {X Y : (I → SimplexCategoryᵒᵖ) ⥤ C}
    (φ : X ⟶ Y) :
    (multisimplicialDiagonal ↥(Jᶜ) C).map (Functor.whiskerLeft (insertZeroDegrees J) φ) ≫
      restrictedDiagonalToDiagonal J Y =
    restrictedDiagonalToDiagonal J X ≫ (multisimplicialDiagonal I C).map φ := by
  exact ((Functor.whiskeringLeft _ _ C).map (diagonalDegreeNatTrans J)).naturality φ

/-- Insertion preserves the tuple of vertex degrees. -/
@[simp]
lemma insertZeroDegrees_obj_zero :
    (insertZeroDegrees J).obj (fun _ => op ⦋0⦌) = fun _ => op ⦋0⦌ := by
  funext i
  by_cases h : i ∈ J <;> simp [h]

/-- The comparison identifies the two vertex degrees. -/
@[simp]
lemma diagonalDegreeMap_zero :
    diagonalDegreeMap J (op ⦋0⦌) = eqToHom (insertZeroDegrees_obj_zero J) := by
  apply Pi.ext
  intro i
  exact (SimplexCategory.isTerminalZero.op.ofIso
    (CategoryTheory.eqToIso (congrFun (insertZeroDegrees_obj_zero J) i).symm)).hom_ext _ _

/-- With no selected directions, insertion just reindexes along the canonical lift. -/
@[simp]
lemma insertZeroDegrees_empty :
    insertZeroDegrees (∅ : Set I) =
      Pi.comap (fun _ : ↥((∅ : Set I)ᶜ) => SimplexCategoryᵒᵖ)
        (fun i : I => ⟨i, Set.notMem_empty i⟩) := by
  apply Functor.pi_ext
  intro i
  rw [insertZeroDegrees, Functor.pi'_eval, dite_eq_right (Set.notMem_empty i)]
  -- Evaluation after reindexing is definitionally evaluation at the lifted index.
  rfl

/-- With no selected directions, the degree map is the identity. -/
@[simp]
lemma diagonalDegreeMap_empty (n : SimplexCategoryᵒᵖ) :
    diagonalDegreeMap (∅ : Set I) n = 𝟙 (fun _ : I => n) := by
  apply Pi.ext
  intro i
  rw [diagonalDegreeMap_of_notMem _ (Set.notMem_empty i), Pi.id_apply]
  exact eqToHom_refl n rfl

variable [DecidableEq I]

/-- A retained direction has degree one at the same index after insertion. -/
@[simp]
lemma insertZeroDegrees_obj_directionDegree (i : ↥(Jᶜ)) :
    (insertZeroDegrees J).obj (directionDegree i) = directionDegree i.val := by
  funext j
  by_cases h : j ∈ J
  · have hj : j ≠ i.val := fun e => i.property (e ▸ h)
    rw [insertZeroDegrees_obj_of_mem _ h, directionDegree_of_ne hj]
  · rw [insertZeroDegrees_obj_of_notMem _ h]
    by_cases hj : (⟨j, h⟩ : ↥(Jᶜ)) = i
    · subst i
      rw [directionDegree_self, directionDegree_self]
    · rw [directionDegree_of_ne hj, directionDegree_of_ne (mt Subtype.ext hj)]

/-- A direction edge outside `J` maps to the corresponding edge of the full diagonal. -/
@[reassoc (attr := simp)]
lemma insertZeroDegrees_map_directionEdgeMap_comp_diagonalDegreeMap (i : ↥(Jᶜ)) :
    (insertZeroDegrees J).map (directionEdgeMap i) ≫ diagonalDegreeMap J (op ⦋1⦌) =
      eqToHom (insertZeroDegrees_obj_directionDegree J i) ≫ directionEdgeMap i.val := by
  apply Pi.ext
  intro j
  rw [Pi.comp_apply, Pi.comp_apply, Functor.eqToHom_proj]
  by_cases h : j ∈ J
  · exact (SimplexCategory.isTerminalZero.op.ofIso
      (CategoryTheory.eqToIso
        (insertZeroDegrees_obj_of_mem (directionDegree i) h).symm)).hom_ext _ _
  · rw [insertZeroDegrees_map_of_notMem _ h, diagonalDegreeMap_of_notMem _ h]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    by_cases hj : (⟨j, h⟩ : ↥(Jᶜ)) = i
    · subst i
      rw [directionEdgeMap_self, directionEdgeMap_self, eqToHom_trans, eqToHom_trans]
    · rw [directionEdgeMap_of_ne hj, directionEdgeMap_of_ne (mt Subtype.ext hj),
        eqToHom_trans_assoc, eqToHom_trans_assoc]

end CategoryTheory.SimplicialObject
