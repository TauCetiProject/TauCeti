/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic

/-!
# Restriction of Čech cochains along maps of vertices

Let `U : ι → C` be a family of objects and `F` a presheaf with values in a preadditive category with
products. A map `σ : {0, …, m} → {0, …, n}` of vertices and a tuple `k = (k 0, …, k n)` give a map
from the Čech `m`-cochains to `F (U (k 0) × ⋯ × U (k n))`: take the factor indexed by `k ∘ σ` and
restrict it. The Čech differential is the alternating sum of these maps for the coface maps
`Fin.succAbove`.

## Main definitions

* `TauCeti.CategoryTheory.cechFaceMap`: the restriction along a map of vertices.

## Main results

* `TauCeti.CategoryTheory.cechFaceMap_map`: restrictions along composable maps compose.
* `TauCeti.CategoryTheory.cech_d_comp_π`, `TauCeti.CategoryTheory.cech_d_comp_cechFaceMap`: the Čech
  differential in terms of the restrictions.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w v u

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {ι : Type w}
variable {B : Type*} [Category* B] [HasProducts.{w} B] [Preadditive B] {U : ι → C}
  (F : Cᵒᵖ ⥤ B)

/-- The restriction of Čech `m`-cochains along a map `σ` of vertices, at `k : Fin (n + 1) → ι`: the
factor indexed by `k ∘ σ`, restricted to `U (k 0) × ⋯ × U (k n)`. For presheaves of algebras this is
the morphism behind `TauCeti.CategoryTheory.cechFace`. -/
def cechFaceMap {m n : ℕ} (k : Fin (n + 1) → ι) (σ : Fin (m + 1) → Fin (n + 1)) :
    ((cechComplexFunctor U).obj F).X m ⟶ F.obj (op (∏ᶜ fun j ↦ U (k j))) :=
  (cechXIso U F m).hom ≫ Pi.π _ (k ∘ σ) ≫
    F.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (σ x)).op

/-- The definition of `cechFaceMap`. -/
theorem cechFaceMap_def {m n : ℕ} (k : Fin (n + 1) → ι) (σ : Fin (m + 1) → Fin (n + 1)) :
    cechFaceMap F k σ = (cechXIso U F m).hom ≫ Pi.π _ (k ∘ σ) ≫
      F.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (σ x)).op :=
  (rfl)

/-- Restrictions along composable maps of vertices compose. -/
@[reassoc]
theorem cechFaceMap_map {l m n : ℕ} (k : Fin (n + 1) → ι) (τ : Fin (m + 1) → Fin (n + 1))
    (σ : Fin (l + 1) → Fin (m + 1)) :
    cechFaceMap F (k ∘ τ) σ ≫ F.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (τ x)).op =
      cechFaceMap F k (τ ∘ σ) := by
  have h : (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (τ x)) ≫
      (Pi.lift fun x ↦ Pi.π (fun j ↦ U ((k ∘ τ) j)) (σ x)) =
      Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) ((τ ∘ σ) x) :=
    Pi.hom_ext _ _ fun _ ↦ by simp
  rw [cechFaceMap_def, cechFaceMap_def, Category.assoc, Category.assoc, ← F.map_comp, ← op_comp]
  exact congrArg (fun g ↦ (cechXIso U F l).hom ≫ Pi.π _ (k ∘ τ ∘ σ) ≫ F.map g.op) h

/-- The factors of the Čech differential are the alternating sums of the restrictions along the
coface maps of vertices. -/
@[reassoc]
theorem cech_d_comp_π {n : ℕ} (k : Fin (n + 2) → ι) :
    ((cechComplexFunctor U).obj F).d n (n + 1) ≫ (cechXIso U F (n + 1)).hom ≫ Pi.π _ k =
      ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) • cechFaceMap F k m.succAbove :=
  cechComplexFunctor_obj_d_comp_cechXIso_hom_π U F n k

/-- The restrictions of a Čech differential are alternating sums of restrictions. -/
@[reassoc]
theorem cech_d_comp_cechFaceMap {m n : ℕ} (k : Fin (n + 1) → ι) (σ : Fin (m + 2) → Fin (n + 1)) :
    ((cechComplexFunctor U).obj F).d m (m + 1) ≫ cechFaceMap F k σ =
      ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) • cechFaceMap F k (σ ∘ j.succAbove) := by
  rw [cechFaceMap_def, cech_d_comp_π_assoc, Preadditive.sum_comp]
  simp [cechFaceMap_map]

end TauCeti.CategoryTheory
