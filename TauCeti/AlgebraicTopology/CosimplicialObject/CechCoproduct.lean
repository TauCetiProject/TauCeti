/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import TauCeti.AlgebraicTopology.CosimplicialObject.Homotopy

import TauCeti.Data.Fin.SuccAbove

/-!
# Čech complexes of chosen coproducts

Let `U` be an object for which the nonempty finite coproducts of copies of `U` exist. Any
choice of these coproducts defines a cosimplicial object. Maps out of it are computed by
restriction to its vertices. Two parallel morphisms induce homotopic maps on Čech complexes
with coefficients in any functor to a preadditive category.

This is the coproduct version of the homotopy for morphisms of arrows in
`CategoryTheory.Arrow.mapCechNerveHomotopy`. We require neither an initial object nor
coproducts of arbitrary objects. In particular it applies to weakly initial objects in the
ring direction of an affine site.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial

universe v u v' u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Chosen nonempty finite coproducts of copies of `U`. -/
structure CechCoproduct (U : C) where
  /-- The coproduct of `n + 1` copies of `U`. -/
  obj (n : ℕ) : C
  /-- The inclusion of a vertex. -/
  ι {n : ℕ} (i : Fin (n + 1)) : U ⟶ obj n
  /-- The universal property of the coproduct. -/
  isColimit (n : ℕ) : IsColimit (Cofan.mk (obj n) (fun i : Fin (n + 1) ↦ ι i))

namespace CechCoproduct

variable {U V W : C} (X : CechCoproduct U) (Y : CechCoproduct V) (Z : CechCoproduct W)

/-- Assemble a family of morphisms into a morphism from the coproduct. -/
@[expose] def desc {n : ℕ} {T : C} (f : Fin (n + 1) → (U ⟶ T)) : X.obj n ⟶ T :=
  Cofan.IsColimit.desc (X.isColimit n) f

@[reassoc (attr := simp)]
theorem ι_desc {n : ℕ} {T : C} (f : Fin (n + 1) → (U ⟶ T)) (i : Fin (n + 1)) :
    X.ι i ≫ X.desc f = f i :=
  Cofan.IsColimit.fac (X.isColimit n) f i

/-- Equality can be checked vertex by vertex. -/
theorem hom_ext {n : ℕ} {T : C} {f g : X.obj n ⟶ T}
    (h : ∀ i, X.ι i ≫ f = X.ι i ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (X.isColimit n) f g h

/-- Chosen coproducts descend to a full subcategory containing all the terms. -/
@[expose] def fullSubcategory (P : ObjectProperty C) (hU : P U) (h : ∀ n, P (X.obj n)) :
    CechCoproduct (⟨U, hU⟩ : P.FullSubcategory) where
  obj n := ⟨X.obj n, h n⟩
  ι i := ObjectProperty.homMk (X.ι i)
  isColimit _ := Cofan.IsColimit.mk _
    (fun s ↦ ObjectProperty.homMk (X.desc fun i ↦ (s.inj i).hom))
    (fun s i ↦ ObjectProperty.hom_ext _ (X.ι_desc (fun k ↦ (s.inj k).hom) i))
    (fun s _ hm ↦ ObjectProperty.hom_ext _ (X.hom_ext fun i ↦
      (congrArg (fun f ↦ f.hom) (hm i)).trans (X.ι_desc (fun k ↦ (s.inj k).hom) i).symm))

/-- Maps from a term of the nerve are tuples of maps from the original object. -/
@[expose] def homEquiv (n : ℕ) (T : C) : (X.obj n ⟶ T) ≃ (Fin (n + 1) → (U ⟶ T)) where
  toFun f i := X.ι i ≫ f
  invFun := X.desc
  left_inv _ := X.hom_ext (fun i ↦ X.ι_desc _ i)
  right_inv f := funext (X.ι_desc f)

/-- Degree zero recovers the original object. -/
@[expose] def zeroIso : X.obj 0 ≅ U where
  hom := X.desc fun _ ↦ 𝟙 U
  inv := X.ι 0
  hom_inv_id := X.hom_ext fun i ↦ by simp [show i = 0 by omega]

/-- The cosimplicial object obtained by reindexing the chosen coproducts. -/
abbrev cosimplicial : CosimplicialObject C where
  obj n := X.obj n.len
  map f := X.desc fun i ↦ X.ι (f.toOrderHom i)
  map_id _ := X.hom_ext fun i ↦ by rw [ι_desc, Category.comp_id]; rfl
  map_comp f g := X.hom_ext fun i ↦ by rw [ι_desc, ι_desc_assoc, ι_desc]; rfl

@[reassoc]
theorem ι_map {m n : SimplexCategory} (α : m ⟶ n) (i : Fin (m.len + 1)) :
    X.ι i ≫ X.cosimplicial.map α = X.ι (α.toOrderHom i) :=
  X.ι_desc _ i

/-- Under the tuple description, all cosimplicial operators act by precomposition. -/
theorem homEquiv_map {m n : SimplexCategory} (α : m ⟶ n) {T : C} (f : X.obj n.len ⟶ T) :
    X.homEquiv m.len T (X.cosimplicial.map α ≫ f) = X.homEquiv n.len T f ∘ α.toOrderHom :=
  funext fun i ↦ X.ι_map_assoc α i f

/-- The comparison between the two cosimplicial objects induced by `f`. -/
@[expose] def map (f : U ⟶ V) : X.cosimplicial ⟶ Y.cosimplicial where
  app _ := X.desc fun i ↦ f ≫ Y.ι i
  naturality _ _ _ := X.hom_ext fun i ↦ by
    rw [ι_map_assoc, ι_desc, ι_desc_assoc, Category.assoc, ι_map]

@[reassoc (attr := simp)]
theorem ι_map_app (f : U ⟶ V) (n : SimplexCategory) (i : Fin (n.len + 1)) :
    X.ι i ≫ (X.map Y f).app n = f ≫ Y.ι i :=
  X.ι_desc _ i

@[simp]
theorem map_id : X.map X (𝟙 U) = 𝟙 X.cosimplicial := by
  ext n
  exact X.hom_ext fun i ↦ by simp

theorem map_comp (f : U ⟶ V) (g : V ⟶ W) :
    X.map Z (f ≫ g) = X.map Y f ≫ Y.map Z g := by
  ext n
  exact X.hom_ext fun i ↦ by simp

private def step (f g : U ⟶ V) {n : ℕ} (i : Fin (n + 1)) : X.obj (n + 1) ⟶ Y.obj n :=
  X.desc fun j ↦ (if j ≤ i.castSucc then f else g) ≫ Y.ι (i.predAbove j)

@[reassoc]
private theorem ι_step (f g : U ⟶ V) {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    X.ι j ≫ X.step Y f g i = (if j ≤ i.castSucc then f else g) ≫ Y.ι (i.predAbove j) :=
  X.ι_desc _ j

private theorem vertex_congr (f g : U ⟶ V) {n : ℕ} {a b : Fin (n + 1)}
    {p q : Prop} [Decidable p] [Decidable q] (hpq : p ↔ q) (hab : a = b) :
    (if p then f else g) ≫ Y.ι a = (if q then f else g) ≫ Y.ι b := by
  simp only [hpq, hab]

/-- Reduce the simplicial relations to the two choices at each vertex, namely the
comparison map and the index of the target summand. -/
local macro "compare_vertices" : tactic => `(tactic| (
  apply Quiver.Hom.unop_inj
  simp only [unop_comp, SimplicialObject.δ, SimplicialObject.σ, Functor.op_map,
    Quiver.Hom.unop_op]
  apply CechCoproduct.hom_ext
  intro k
  simp only [ι_desc_assoc, ι_step, ι_step_assoc, Category.assoc, ι_desc,
    SimplexCategory.δ, SimplexCategory.σ, SimplexCategory.mkHom,
    SimplexCategory.Hom.toOrderHom_mk, OrderEmbedding.toOrderHom_coe,
    Fin.succAboveOrderEmb_apply, Fin.predAboveOrderHom_coe]
  refine vertex_congr _ _ _ ?_ ?_ <;>
    simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_succAbove, Fin.val_predAbove,
      Fin.val_castSucc, Fin.val_succ] at * <;>
    split_ifs at * <;> omega))

/-- A homotopy between any two comparison maps. At the repeated vertex one copy uses
`f` and the other uses `g`. -/
def mapHomotopy (f g : U ⟶ V) :
    SimplicialObject.Homotopy (NatTrans.op (X.map Y f)) (NatTrans.op (X.map Y g)) where
  h i := (X.step Y f g i).op
  h_zero_comp_δ_zero n := by
    apply Quiver.Hom.unop_inj
    apply X.hom_ext
    intro i
    simp [SimplicialObject.δ, SimplexCategory.δ, ι_step]
  h_last_comp_δ_last n := by
    apply Quiver.Hom.unop_inj
    apply X.hom_ext
    intro i
    simp [SimplicialObject.δ, SimplexCategory.δ, ι_step, Fin.le_last]
  h_succ_comp_δ_castSucc_of_lt i j hij := by compare_vertices
  h_succ_comp_δ_castSucc_succ j := by compare_vertices
  h_castSucc_comp_δ_succ_of_lt i j hji := by compare_vertices
  h_comp_σ_castSucc_of_le i j hij := by compare_vertices
  h_comp_σ_succ_of_lt i j hji := by compare_vertices

section Complex
open CategoryTheory.Functor

variable {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D)

/-- The alternating Čech complex, functorial in the coefficient system. -/
@[expose] def complex : (C ⥤ D) ⥤ CochainComplex D ℕ :=
  (whiskeringLeft _ _ _).obj X.cosimplicial ⋙ alternatingCofaceMapComplex D

/-- A comparison of Čech complexes induced by a map of the original objects. -/
@[expose] def complexMap (f : U ⟶ V) : X.complex.obj F ⟶ Y.complex.obj F :=
  (alternatingCofaceMapComplex D).map (whiskerRight (X.map Y f) F)

@[simp]
theorem complexMap_id : X.complexMap X F (𝟙 U) = 𝟙 (X.complex.obj F) := by
  rw [complexMap, map_id, whiskerRight_id']
  exact (alternatingCofaceMapComplex D).map_id (X.cosimplicial ⋙ F)

theorem complexMap_comp (f : U ⟶ V) (g : V ⟶ W) :
    X.complexMap Z F (f ≫ g) = X.complexMap Y F f ≫ Y.complexMap Z F g := by
  rw [complexMap, map_comp X Y Z, whiskerRight_comp]
  exact (alternatingCofaceMapComplex D).map_comp (whiskerRight (X.map Y f) F)
    (whiskerRight (Y.map Z g) F)

/-- Changing coefficients commutes with comparison. -/
@[reassoc]
theorem complexMap_naturality {F G : C ⥤ D} (τ : F ⟶ G) (f : U ⟶ V) :
    X.complexMap Y F f ≫ Y.complex.map τ = X.complex.map τ ≫ X.complexMap Y G f := by
  ext n
  exact τ.naturality ((X.map Y f).app ⦋n⦌)

/-- Parallel comparison maps induce homotopic cochain maps. -/
def complexMapHomotopy (f g : U ⟶ V) :
    Homotopy (X.complexMap Y F f) (X.complexMap Y F g) :=
  SimplicialObject.Homotopy.toCochainHomotopy
    (f := whiskerRight (X.map Y f) F) (g := whiskerRight (X.map Y g) F)
    ((X.mapHomotopy Y f g).whiskerRight F.op)

/-- For maps in both directions, the induced maps are homotopy inverses. This applies
in particular to any pair of weakly initial objects with the requisite coproducts. -/
@[expose] def homotopyEquiv (f : U ⟶ V) (g : V ⟶ U) :
    HomotopyEquiv (X.complex.obj F) (Y.complex.obj F) where
  hom := X.complexMap Y F f
  inv := Y.complexMap X F g
  homotopyHomInvId := by
    rw [← complexMap_comp, ← complexMap_id]
    exact X.complexMapHomotopy X F _ _
  homotopyInvHomId := by
    rw [← complexMap_comp, ← complexMap_id]
    exact Y.complexMapHomotopy Y F _ _

/-- On cohomology the comparison is independent of the chosen map. -/
theorem homologyMap_eq (f g : U ⟶ V) (n : ℕ) [(X.complex.obj F).HasHomology n]
    [(Y.complex.obj F).HasHomology n] :
    HomologicalComplex.homologyMap (X.complexMap Y F f) n =
      HomologicalComplex.homologyMap (X.complexMap Y F g) n :=
  (X.complexMapHomotopy Y F f g).homologyMap_eq n

end Complex

end CechCoproduct

end CategoryTheory
