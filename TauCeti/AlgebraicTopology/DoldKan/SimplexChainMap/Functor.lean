/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.SimplexChainMap.Basic

/-!
# Functoriality of the normalized-chain model

A cochain map induces a map of the normalized-simplex-chain models by
postcomposition. This operation commutes with simplicial pullback, so the models
form the functor `CochainComplex.simplexChainMapsFunctor`. It allows chain-level
constructions, such as signed vertex reversal, to be natural in the coefficient
complex without passing through the abstract Dold–Kan equivalence.
-/

public noncomputable section

open CategoryTheory Finset Simplicial

universe v u

namespace CochainComplex

variable {R : Type u} [Ring R]
variable {K L M : CochainComplex (ModuleCat.{v} R) ℤ}

namespace SimplexChainMap

variable {n m : ℕ}

/-- Postcompose a normalized simplex chain map with a cochain map. -/
def postcomp (g : K.SimplexChainMap n) (f : K ⟶ L) : L.SimplexChainMap n where
  val J d := (f.f d).hom (g.val J d)
  val_eq_zero_of_ne J d h := by rw [g.val_eq_zero_of_ne _ _ h, map_zero]
  val_empty := by rw [g.val_empty, map_zero]
  d_val J d := by
    calc
      _ = (f.f (d + 1)).hom ((K.d d (d + 1)).hom (g.val J d)) :=
        ConcreteCategory.congr_hom (f.comm d (d + 1)) _
      _ = _ := by simp [g.d_val, Units.smul_def]

/-- Postcomposition applies the cochain map to each face value. -/
@[simp]
lemma postcomp_val (g : K.SimplexChainMap n) (f : K ⟶ L)
    (J : Finset (Fin (n + 1))) (d : ℤ) :
    (g.postcomp f).val J d = (f.f d).hom (g.val J d) :=
  (rfl)

/-- Postcomposition with the identity fixes a simplex chain map. -/
@[simp]
lemma postcomp_id (g : K.SimplexChainMap n) : g.postcomp (𝟙 K) = g := by
  ext J d
  simp

/-- Successive postcompositions compose. -/
@[simp]
lemma postcomp_postcomp (g : K.SimplexChainMap n) (f : K ⟶ L) (f' : L ⟶ M) :
    (g.postcomp f).postcomp f' = g.postcomp (f ≫ f') := by
  ext J d
  simp

/-- Postcomposition commutes with all simplicial pullbacks. -/
@[simp]
lemma postcomp_map (g : K.SimplexChainMap n) (α : Fin (m + 1) →o Fin (n + 1)) (f : K ⟶ L) :
    (g.map α).postcomp f = (g.postcomp f).map α := by
  ext J d
  simp only [postcomp_val, map_val]
  split_ifs <;> simp

end SimplexChainMap

/-- The map of normalized simplex-chain models induced by a cochain map. -/
def simplexChainMapsMap (f : K ⟶ L) : K.simplexChainMaps ⟶ L.simplexChainMaps where
  app _ := ↾fun g ↦ g.postcomp f
  naturality _ _ θ := by
    apply ConcreteCategory.hom_ext
    intro g
    simp only [types_comp_apply, simplexChainMaps_map_apply]
    exact g.postcomp_map θ.unop.toOrderHom f

/-- The induced map applies the coefficient cochain map to every value of a simplex chain map. -/
@[simp]
lemma simplexChainMapsMap_app (f : K ⟶ L) (Δ : SimplexCategoryᵒᵖ)
    (g : K.simplexChainMaps.obj Δ) : (simplexChainMapsMap f).app Δ g = g.postcomp f :=
  (rfl)

variable (R) in
/-- The normalized-simplex-chain model of the connective Dold–Kan construction,
functorial in cochain complexes. -/
def simplexChainMapsFunctor : CochainComplex (ModuleCat.{v} R) ℤ ⥤ SSet.{v} where
  obj K := K.simplexChainMaps
  map f := simplexChainMapsMap f
  map_id _ := by ext Δ g; exact g.postcomp_id
  map_comp _ _ := by ext Δ g; exact (g.postcomp_postcomp _ _).symm

/-- The functor has the prescribed normalized-chain model as its value. -/
@[simp]
lemma simplexChainMapsFunctor_obj (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    (simplexChainMapsFunctor R).obj K = K.simplexChainMaps :=
  (rfl)

/-- The object identifications of the normalized chain model intertwine the functor map
and the map of simplex-chain models. -/
@[reassoc]
lemma simplexChainMapsFunctor_map_comp_eqToHom (f : K ⟶ L) :
    (simplexChainMapsFunctor R).map f ≫ eqToHom (simplexChainMapsFunctor_obj L) =
      eqToHom (simplexChainMapsFunctor_obj K) ≫ simplexChainMapsMap f := by
  -- Both object comparisons are reflexive in the defining module of the functor.
  change simplexChainMapsMap f ≫ 𝟙 _ = 𝟙 _ ≫ simplexChainMapsMap f
  rw [Category.comp_id, Category.id_comp]

/-- The simplices of a value of the functor are normalized simplex chain maps. Transport along
this equality is the canonical identification used in the simplex-level formulas. -/
lemma simplexChainMapsFunctor_obj_obj (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (Δ : SimplexCategoryᵒᵖ) :
    ((simplexChainMapsFunctor R).obj K).obj Δ = K.SimplexChainMap Δ.unop.len :=
  (rfl)

/-- After the canonical identification of simplices, simplicial operators on a value of the
functor act by `CochainComplex.SimplexChainMap.map`. -/
@[simp]
lemma simplexChainMapsFunctor_obj_map_apply {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ')
    (g : ((simplexChainMapsFunctor R).obj K).obj Δ) :
    ((simplexChainMapsFunctor R).obj K).map θ g =
      cast (simplexChainMapsFunctor_obj_obj K Δ').symm
        ((cast (simplexChainMapsFunctor_obj_obj K Δ) g).map θ.unop.toOrderHom) :=
  (rfl)

/-- After the canonical identification of simplices, the functor acts by postcomposition. -/
@[simp]
lemma simplexChainMapsFunctor_map_app_apply (f : K ⟶ L) (Δ : SimplexCategoryᵒᵖ)
    (g : ((simplexChainMapsFunctor R).obj K).obj Δ) :
    ((simplexChainMapsFunctor R).map f).app Δ g =
      cast (simplexChainMapsFunctor_obj_obj L Δ).symm
        ((cast (simplexChainMapsFunctor_obj_obj K Δ) g).postcomp f) :=
  (rfl)

end CochainComplex
