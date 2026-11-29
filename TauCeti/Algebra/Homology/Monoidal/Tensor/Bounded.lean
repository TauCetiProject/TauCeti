/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Monoidal
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Boundedness of tensor products of cochain complexes

When `E` and `F` are `ℤ`-indexed cochain complexes in a preadditive monoidal category, the
degree-`n` term of the total tensor product `HomologicalComplex.tensorObj E F` is a coproduct of
the objects `E.X i ⊗ F.X j` with `i + j = n`.

Consequently:
* If every summand `E.X i ⊗ F.X j` with `i + j = n` is zero, then `(tensorObj E F).X n` is zero
  (`CochainComplex.isZero_tensorObj_X_of_forall`).
* Strict lower and upper bounds add under tensor product (`CochainComplex.isStrictlyGE_tensorObj`,
  `CochainComplex.isStrictlyLE_tensorObj`), so the tensor product of bounded complexes is bounded
  (`CochainComplex.bounded_tensorObj`).
* When `E` is bounded in `[a₁, b₁]` and the finite coproduct of `E.X p ⊗ F.X (n - p)` over
  `p ∈ [a₁, b₁]` exists, `(tensorObj E F).X n` is isomorphic to that finite coproduct
  (`CochainComplex.tensorObjXIsoCoproduct`), identifying the coproduct inclusions with the canonical
  tensor summand inclusions (`CochainComplex.ι_tensorObjXIsoCoproduct_inv`).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

private lemma eq_sub_of_π {i j n : ℤ}
    (hij : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (i, j) = n) :
    j = n - i :=
  eq_sub_of_add_eq' hij

/-- A term `(E ⊗ F)^n` of the total tensor product is zero when every summand `E^i ⊗ F^j` with
`i + j = n` is zero. -/
theorem isZero_tensorObj_X_of_forall {E F : CochainComplex C ℤ} [HasTensor E F] (n : ℤ)
    (h : ∀ i j : ℤ, i + j = n → IsZero (E.X i ⊗ F.X j)) :
    IsZero ((tensorObj E F).X n) := by
  rw [IsZero.iff_id_eq_zero]
  refine mapBifunctor.hom_ext fun i j hij ↦ ?_
  exact (h i j hij).eq_of_src _ _

/-- If `E` is strictly bounded below by `a₁` and `F` by `a₂`, then `E ⊗ F` is strictly bounded
below by `a₁ + a₂`. -/
lemma isStrictlyGE_tensorObj (E F : CochainComplex C ℤ) [HasTensor E F] (a₁ a₂ : ℤ)
    [E.IsStrictlyGE a₁] [F.IsStrictlyGE a₂] :
    CochainComplex.IsStrictlyGE (tensorObj E F) (a₁ + a₂) := by
  rw [isStrictlyGE_iff]
  intro n hn
  refine isZero_tensorObj_X_of_forall n fun i j hij ↦ ?_
  rcases lt_or_ge i a₁ with hi | hi
  · exact (tensorRight (F.X j)).map_isZero (E.isZero_of_isStrictlyGE a₁ i hi)
  · exact (tensorLeft (E.X i)).map_isZero (F.isZero_of_isStrictlyGE a₂ j (by omega))

/-- If `E` is strictly bounded above by `b₁` and `F` by `b₂`, then `E ⊗ F` is strictly bounded
above by `b₁ + b₂`. -/
lemma isStrictlyLE_tensorObj (E F : CochainComplex C ℤ) [HasTensor E F] (b₁ b₂ : ℤ)
    [E.IsStrictlyLE b₁] [F.IsStrictlyLE b₂] :
    CochainComplex.IsStrictlyLE (tensorObj E F) (b₁ + b₂) := by
  rw [isStrictlyLE_iff]
  intro n hn
  refine isZero_tensorObj_X_of_forall n fun i j hij ↦ ?_
  rcases lt_or_ge b₁ i with hi | hi
  · exact (tensorRight (F.X j)).map_isZero (E.isZero_of_isStrictlyLE b₁ i hi)
  · exact (tensorLeft (E.X i)).map_isZero (F.isZero_of_isStrictlyLE b₂ j (by omega))

/-- The total tensor product of two bounded cochain complexes is bounded. -/
theorem bounded_tensorObj {E F : CochainComplex C ℤ} [HasTensor E F]
    (hE : bounded C E) (hF : bounded C F) :
    bounded C (tensorObj E F) := by
  obtain ⟨a₁, b₁, ha₁, hb₁⟩ := (bounded_iff C E).mp hE
  obtain ⟨a₂, b₂, ha₂, hb₂⟩ := (bounded_iff C F).mp hF
  exact (bounded_iff C _).mpr ⟨a₁ + a₂, b₁ + b₂,
    isStrictlyGE_tensorObj E F a₁ a₂, isStrictlyLE_tensorObj E F b₁ b₂⟩

/-- When `E` is bounded in `[a₁, b₁]`, the degree-`n` term of `tensorObj E F` is isomorphic to the
finite coproduct `∐_{p ∈ [a₁, b₁]} E^p ⊗ F^{n - p}`. -/
def tensorObjXIsoCoproduct (E F : CochainComplex C ℤ) [HasTensor E F]
    (a₁ b₁ n : ℤ) [E.IsStrictlyGE a₁] [E.IsStrictlyLE b₁]
    [HasCoproduct (fun p : Finset.Icc a₁ b₁ ↦ E.X p.val ⊗ F.X (n - p.val))] :
    (tensorObj E F).X n ≅ ∐ (fun p : Finset.Icc a₁ b₁ ↦ E.X p.val ⊗ F.X (n - p.val)) where
  hom := mapBifunctorDesc fun i j hij ↦
    if hi : i ∈ Finset.Icc a₁ b₁ then
      (𝟙 (E.X i) ⊗ₘ (F.XIsoOfEq (eq_sub_of_π hij)).hom) ≫
        Sigma.ι (fun p : Finset.Icc a₁ b₁ ↦ E.X p.val ⊗ F.X (n - p.val)) ⟨i, hi⟩
    else 0
  inv := Sigma.desc fun p : Finset.Icc a₁ b₁ ↦ ιTensorObj E F p.val (n - p.val) n (by omega)
  hom_inv_id := by
    refine mapBifunctor.hom_ext fun i j hij ↦ ?_
    rw [Category.comp_id, ← Category.assoc, ι_mapBifunctorDesc]
    by_cases hi : i ∈ Finset.Icc a₁ b₁
    · simp only [dite_eq_left hi, Category.assoc, Sigma.ι_comp_desc]
      have hj : j = n - i := eq_sub_of_π hij
      subst hj
      simp [XIsoOfEq]
    · simp only [dite_eq_right hi, zero_comp]
      exact ((tensorRight (F.X j)).map_isZero (E.isZero_X_of_notMem_Icc a₁ b₁ hi)).eq_of_src _ _
  inv_hom_id := by
    refine Sigma.hom_ext _ _ fun p ↦ ?_
    simp only [Category.comp_id, Sigma.ι_comp_desc_assoc]
    rw [ιTensorObj, ι_mapBifunctorDesc]
    simp [XIsoOfEq]

/-- Under `tensorObjXIsoCoproduct`, each coproduct inclusion corresponds to the canonical tensor
summand inclusion `ιTensorObj`. -/
@[reassoc (attr := simp)]
lemma ι_tensorObjXIsoCoproduct_inv (E F : CochainComplex C ℤ) [HasTensor E F]
    (a₁ b₁ n : ℤ) [E.IsStrictlyGE a₁] [E.IsStrictlyLE b₁]
    [HasCoproduct (fun p : Finset.Icc a₁ b₁ ↦ E.X p.val ⊗ F.X (n - p.val))]
    (p : Finset.Icc a₁ b₁) :
    Sigma.ι (fun p : Finset.Icc a₁ b₁ ↦ E.X p.val ⊗ F.X (n - p.val)) p ≫
        (tensorObjXIsoCoproduct E F a₁ b₁ n).inv =
      ιTensorObj E F p.val (n - p.val) n (by omega) :=
  Sigma.ι_comp_desc _ p

end CochainComplex
