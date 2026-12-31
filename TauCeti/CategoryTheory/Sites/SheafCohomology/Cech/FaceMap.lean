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

* `CategoryTheory.Functor.cechFaceMap`: the restriction along a map of vertices.

## Main results

* `CategoryTheory.Functor.cechFaceMap_id`: restricting along the identity is the
  product-coordinate projection.
* `CategoryTheory.Functor.cechFaceMap_map`: restrictions along composable maps compose.
* `CategoryTheory.Functor.cech_d_comp_cechFaceMap`: the Čech differential in terms of the
  restrictions.
* `CategoryTheory.Functor.cechComplexFunctor_map_f_comp_cechFaceMap`: naturality in the presheaf.
* `CategoryTheory.Functor.cechComplexMap_f_comp_cechFaceMap`: naturality under morphisms of
  families.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TauCeti.CategoryTheory

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {ι : Type w}
variable {B : Type*} [Category* B] [HasProducts.{w} B] [Preadditive B] {U : ι → C}
  (F : Cᵒᵖ ⥤ B)

/-- The restriction of Čech `m`-cochains along a map `σ` of vertices, at `k : Fin (n + 1) → ι`: the
factor indexed by `k ∘ σ`, restricted to `U (k 0) × ⋯ × U (k n)`. For presheaves of algebras this is
the morphism behind `TauCeti.CategoryTheory.cechFace`. -/
def cechFaceMap {m n : ℕ} (k : Fin (n + 1) → ι) (σ : Fin (m + 1) → Fin (n + 1)) :
    ((cechComplexFunctor U).obj F).X m ⟶ F.obj (op (∏ᶜ fun j ↦ U (k j))) :=
  (cechXIso U F m).hom ≫ Pi.π _ (k ∘ σ) ≫
    F.map (((FormalCoproduct.mk _ U).mapPower σ).φ k).op

/-- The definition of `cechFaceMap`. -/
theorem cechFaceMap_def {m n : ℕ} (k : Fin (n + 1) → ι) (σ : Fin (m + 1) → Fin (n + 1)) :
    F.cechFaceMap (U := U) k σ = (cechXIso U F m).hom ≫ Pi.π _ (k ∘ σ) ≫
      F.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (σ x)).op := by
  rw [cechFaceMap, FormalCoproduct.mapPower_φ]
  -- The product indexed by k ∘ σ has factors U (k (σ x)) by definition.
  rfl

/-- Restricting along the identity of the vertices is the product-coordinate projection. -/
@[simp]
theorem cechFaceMap_id {n : ℕ} (k : Fin (n + 1) → ι) :
    F.cechFaceMap (U := U) k id = (cechXIso U F n).hom ≫ Pi.π _ k := by
  rw [cechFaceMap_def]
  simp

-- The target of a component depends on the index map. At definitionally equal indices
-- we can recover an ordinary equality with eq_of_heq without transporting the product.
omit [HasFiniteProducts C] in
private lemma component_heq {X Y : FormalCoproduct.{w} C} {f g : X ⟶ Y} (h : f = g) (i : X.I) :
    HEq (f.φ i) (g.φ i) := by
  subst g
  rfl

/-- Restrictions along composable maps of vertices compose. -/
@[reassoc]
theorem cechFaceMap_map {l m n : ℕ} (k : Fin (n + 1) → ι) (τ : Fin (m + 1) → Fin (n + 1))
    (σ : Fin (l + 1) → Fin (m + 1)) :
    F.cechFaceMap (U := U) (k ∘ τ) σ ≫
        F.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (τ x)).op =
      F.cechFaceMap (U := U) k (τ ∘ σ) := by
  have h : (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (τ x)) ≫
      (Pi.lift fun x ↦ Pi.π (fun j ↦ U ((k ∘ τ) j)) (σ x)) =
      Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) ((τ ∘ σ) x) :=
    -- The components of mapPower and powerMap are Pi.lift and Pi.map, respectively.
    eq_of_heq (component_heq
      (FormalCoproduct.mapPower_comp (FormalCoproduct.mk _ U) σ τ).symm k)
  rw [cechFaceMap_def, cechFaceMap_def, Category.assoc, Category.assoc, ← F.map_comp, ← op_comp]
  -- Both associations of k ∘ τ ∘ σ index the same product.
  exact congrArg (fun g ↦ (cechXIso U F l).hom ≫ Pi.π _ (k ∘ τ ∘ σ) ≫ F.map g.op) h

/-- The restrictions of a Čech differential are alternating sums of restrictions. -/
@[reassoc]
theorem cech_d_comp_cechFaceMap {m n : ℕ} (k : Fin (n + 1) → ι) (σ : Fin (m + 2) → Fin (n + 1)) :
    ((cechComplexFunctor U).obj F).d m (m + 1) ≫ F.cechFaceMap (U := U) k σ =
      ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) • F.cechFaceMap (U := U) k (σ ∘ j.succAbove) := by
  rw [cechFaceMap_def, cechComplexFunctor_obj_d_comp_cechXIso_hom_π_assoc, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Preadditive.zsmul_comp, ← cechFaceMap_def, cechFaceMap_map]

/-- Naturality of `cechFaceMap` in the presheaf. -/
@[reassoc]
theorem cechComplexFunctor_map_f_comp_cechFaceMap {G : Cᵒᵖ ⥤ B} (α : F ⟶ G)
    {m n : ℕ} (k : Fin (n + 1) → ι)
    (σ : Fin (m + 1) → Fin (n + 1)) :
    ((cechComplexFunctor U).map α).f m ≫ G.cechFaceMap (U := U) k σ =
      F.cechFaceMap (U := U) k σ ≫ α.app (op (∏ᶜ fun j ↦ U (k j))) := by
  simp only [cechFaceMap_def, cechComplexFunctor_map_f_comp_cechXIso_hom_π_assoc,
    ← α.naturality, Category.assoc]

/-- Naturality of `cechFaceMap` under morphisms of families. -/
@[reassoc]
theorem cechComplexMap_f_comp_cechFaceMap {κ : Type w} {V : κ → C}
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) {m n : ℕ} (k : Fin (n + 1) → ι)
    (σ : Fin (m + 1) → Fin (n + 1)) :
    (cechComplexMap F φ).f m ≫ F.cechFaceMap (U := U) k σ =
      F.cechFaceMap (U := V) (φ.f ∘ k) σ ≫ F.map (Limits.Pi.map fun j ↦ φ.φ (k j)).op := by
  have h : (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (σ x)) ≫
      Limits.Pi.map (fun j ↦ φ.φ ((k ∘ σ) j)) =
      Limits.Pi.map (fun j ↦ φ.φ (k j)) ≫
        Pi.lift fun x ↦ Pi.π (fun j ↦ V ((φ.f ∘ k) j)) (σ x) :=
    -- The components of mapPower and powerMap are Pi.lift and Pi.map, respectively.
    eq_of_heq (component_heq
      (FormalCoproduct.mapPower_powerMap φ σ) k)
  simp only [cechFaceMap_def, cechComplexMap_f_comp_cechXIso_hom_π_assoc,
    Category.assoc, ← F.map_comp, ← op_comp, h]
  -- the tuples φ.f ∘ k ∘ σ and (φ.f ∘ k) ∘ σ are the same function
  rfl

end CategoryTheory.Functor
