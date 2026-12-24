/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import TauCeti.CategoryTheory.Subfunctor.Basic
public import TauCeti.CategoryTheory.Limits.FunctorCategory.Shapes.FiberPower
public import TauCeti.Logic.Function.BijectiveUpTo

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import TauCeti.Algebra.Category.Grp.Preadditive
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.AlgebraicTopology.ExtraDegeneracy
import TauCeti.Algebra.Homology.Ext.SignComm

/-!
# Witnessed chains and cocycle classes in functor cohomology

For functors `V, L : C ⥤ Type w` and a relation `R : Subfunctor (V ⊗ L)`,
`CategoryTheory.Witnessed.functor R m` is the functor of points of `V` equipped with `m` witnesses
`(x, l₁, …, lₘ)` with each `(x, lⱼ) ∈ R`. Reindexing witnesses assembles the positive-degree
functors into an augmented simplicial object `CategoryTheory.Witnessed.augmented R` over `V`,
whose alternating face map complex defines the boundary maps
`CategoryTheory.Witnessed.boundary R m`. Pointwise over each object `A : C`, choosing a witness
for each point in the image of `R` gives a pointwise extra degeneracy on the witnessed simplicial
set, yielding exactness of the witnessed chain complex in positive degrees
(`CategoryTheory.Witnessed.shortExact_boundaryFromCoker`).

When every point of `U : Subfunctor V` admits a witness, splicing these short exact sequences
gives a universal class `CategoryTheory.Witnessed.universalClass` in
`Extⁿ(ℤ[V] / ℤ[U], coker(∂_n))` and assigns to every cocycle `y : coker(∂_n) ⟶ F` its class
`CategoryTheory.Witnessed.cocycleClass`. Given an exact additive functor `Φ`, comparison maps on
witnessed chains commuting with reindexing, and a map `α` compatible with `fromRelative`,
`CategoryTheory.Witnessed.map_cocycleClass` identifies the transported class with the cocycle class
of the induced morphism on `coker(∂'_n)`. The connecting map of a short exact sequence of
coefficients sends the class of a cocycle to the class of the boundary of a lift
(`CategoryTheory.Witnessed.cocycleClass_comp_extClass`), and cocycle classes of degree `n` commute
with connecting classes of objectwise short exact sequences of exact functors up to the sign
`(-1)^n` (`CategoryTheory.Witnessed.extClass_sign_comm_cocycleClass`).

For graph relations `CategoryTheory.Subfunctor.graph q`, this file also provides:

* the base-point projection `CategoryTheory.Witnessed.fst`, the identification of one-witness
  points with `L` (`CategoryTheory.Witnessed.functorOneGraphIso`), and the degree-0 isomorphism
  `CategoryTheory.Witnessed.isIso_boundaryFromCoker_zero`;
* for `q : L ⟶ V`, the identification of the points of the image of `q` with `m + 1` witnesses
  for the graph of `L ⟶ im q` with the fibre power `TauCeti.CategoryTheory.Limits.fiberPower q`
  (`CategoryTheory.Witnessed.functorGraphToRangeIso`); and
* the comparison map `CategoryTheory.Functor.witnessedComparison` between witnessed functors along
  relation-preserving maps, together with its pullback property for graph relations
  (`CategoryTheory.Functor.isPullback_witnessedComparison_graph`).

Finally, *Čech descent*: the witnessed chains resolve `ℤ[V]`, so a graded family of maps on
`C ⥤ AddCommGrpCat` with the four-lemma step on short exact sequences climbs their cokernels one
level at a time.

* `CategoryTheory.Subfunctor.bijectiveUpTo_free_of_witnessed`: for a relation `R ⊆ V × L` in
  which every point of `V` has a witness, a graded family with the four-lemma step that is
  bijective up to level `r + 1` at the free abelian functor on the points of `V` with one witness,
  and up to level `r` at those with `m + 2` witnesses for every `m`, is bijective up to level
  `r + 1` at `ℤ[V]`.
* `CategoryTheory.Subfunctor.bijective_free_of_witnessed`: the all-degree form. For
  `p : E ⟶ Y`, `V` the image of `p` and `R` the graph of `E ⟶ V`, the points with `m + 1`
  witnesses are the fibre powers `E ×_Y ⋯ ×_Y E` with `m + 1` factors.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Etale/BijectiveComparisons.lean` (declarations `New.Variety.witnessed`,
  `New.Variety.witnessed.reindexWitness`, `New.Variety.witnessed.boundary`,
  `New.Variety.witnessed.boundary_comp_boundary`, `New.Variety.witnessed.boundaryFromCoker`,
  `New.Variety.witnessed.noWitness`, `New.Variety.witnessed.shortExact_boundaryFromCoker`,
  `New.Variety.witnessed.universalClass`, `New.Variety.witnessed.cocycleClass`,
  `New.Variety.witnessed.map_cocycleClass`); Apache 2.0, Copyright 2026 Anthropic, PBC.
  Adapted to Mathlib's `SimplicialObject.Augmented`, `ExtraDegeneracy`, `cokernel`,
  `ShortComplex.ShortExact`, and `Abelian.Ext`. The Čech descent theorems are adapted from
  `New.Variety.cech_descent_step` and `New.Variety.Devissage.allBijective_freeAb_range_of_cech`
  in the same file (commit `72fead102f663d5c7a407964a13dc0cf9d977207`), stated for the witnessed
  chains `CategoryTheory.Witnessed`, for any graded family with the four-lemma step, and up to a
  level.
-/

public section

open CategoryTheory Limits MonoidalCategory Abelian Opposite AlgebraicTopology
open scoped Simplicial

universe t t' w w' v v' u u' u₁ u₂

namespace CategoryTheory.Witnessed

variable {C : Type u} [Category.{v} C] {V L : C ⥤ Type w} (R : Subfunctor (V ⊗ L))

/-- The functor of points of `V` together with `m` witnesses in `L` satisfying `R`. -/
@[expose] def functor (m : ℕ) : C ⥤ Type w where
  obj A := { t : V.obj A × (Fin m → L.obj A) // ∀ i : Fin m, (t.fst, t.snd i) ∈ R.obj A }
  map f := TypeCat.ofHom fun t ↦
    ⟨(V.map f t.val.fst, fun i ↦ L.map f (t.val.snd i)), fun i ↦ R.map f (t.property i)⟩

/-- Mapping a witnessed point along `f : A ⟶ B` maps its underlying point of `V`. -/
@[simp]
lemma functor_map_apply_fst {m : ℕ} {A B : C} (f : A ⟶ B) (t : (functor R m).obj A) :
    ((functor R m).map f t).val.fst = V.map f t.val.fst :=
  (rfl)

/-- Mapping a witnessed point along `f : A ⟶ B` maps each witness in `L`. -/
@[simp]
lemma functor_map_apply_snd {m : ℕ} {A B : C} (f : A ⟶ B) (t : (functor R m).obj A) (i : Fin m) :
    ((functor R m).map f t).val.snd i = L.map f (t.val.snd i) :=
  (rfl)

/-- Reindex the witnesses of a point along `g : Fin m → Fin n`. -/
def reindex {m n : ℕ} (g : Fin m → Fin n) : functor R n ⟶ functor R m where
  app _ := TypeCat.ofHom fun t ↦ ⟨(t.val.fst, t.val.snd ∘ g), fun i ↦ t.property (g i)⟩

/-- Reindexing preserves the underlying point of `V`. -/
@[simp]
lemma reindex_app_fst {m n : ℕ} (g : Fin m → Fin n) (A : C) (t : (functor R n).obj A) :
    ((reindex R g).app A t).val.fst = t.val.fst :=
  (rfl)

/-- Reindexing composes the witness tuple with `g`. -/
@[simp]
lemma reindex_app_snd {m n : ℕ} (g : Fin m → Fin n) (A : C) (t : (functor R n).obj A)
    (i : Fin m) :
    ((reindex R g).app A t).val.snd i = t.val.snd (g i) :=
  (rfl)

/-- Reindexing along the identity map is the identity natural transformation. -/
@[simp]
lemma reindex_id (m : ℕ) : reindex R (id : Fin m → Fin m) = 𝟙 (functor R m) :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Prod.ext rfl rfl))

/-- Reindexing is contravariantly functorial in the indexing map. -/
@[reassoc (attr := simp)]
lemma reindex_comp {k m n : ℕ} (f : Fin k → Fin m) (g : Fin m → Fin n) :
    reindex R g ≫ reindex R f = reindex R (g ∘ f) :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Prod.ext rfl rfl))

/-- The natural isomorphism from points with `0` witnesses to `V` forgetting the empty tuple. -/
def functorZeroIso : functor R 0 ≅ V :=
  NatIso.ofComponents fun A ↦
    ((Equiv.subtypeUnivEquiv fun _ ↦ nofun).trans
      (Equiv.prodUnique (V.obj A) (Fin 0 → L.obj A))).toIso

/-- The forward map of `functorZeroIso` projects to the underlying point of `V`. -/
@[simp]
lemma functorZeroIso_hom_app (A : C) (t : (functor R 0).obj A) :
    (functorZeroIso R).hom.app A t = t.val.fst :=
  (rfl)

/-- The inverse map of `functorZeroIso` preserves the underlying point of `V`. -/
@[simp]
lemma functorZeroIso_inv_app_fst (A : C) (x : V.obj A) :
    ((functorZeroIso R).inv.app A x).val.fst = x :=
  (rfl)

/-- The projection `functor R m ⟶ V` forgetting the `m` witnesses and keeping the base point. -/
def fst (m : ℕ) : functor R m ⟶ V where
  app _ := TypeCat.ofHom fun t ↦ t.val.fst

/-- Evaluating `Witnessed.fst R m` at `t` returns the underlying point `t.val.fst`. -/
@[simp]
lemma fst_app (m : ℕ) (A : C) (t : (functor R m).obj A) :
    (fst R m).app A t = t.val.fst :=
  (rfl)

/-- Forgetting the witnesses in two steps, through the points with `0` witnesses, is the projection
to `V`. -/
@[reassoc]
lemma reindex_elim0_comp_functorZeroIso_hom (m : ℕ) :
    reindex R (Fin.elim0 : Fin 0 → Fin m) ≫ (functorZeroIso R).hom = fst R m :=
  (rfl)

/-- For the graph relation `Subfunctor.graph q` of `q : L ⟶ V`, points with one witness are
naturally isomorphic to `L`. -/
def functorOneGraphIso {V L : C ⥤ Type w} (q : L ⟶ V) :
    functor (Subfunctor.graph q) 1 ≅ L :=
  NatIso.ofComponents (fun A ↦ Equiv.toIso
    { toFun := fun s ↦ s.val.snd 0
      invFun := fun l ↦ ⟨(q.app A l, fun _ ↦ l), fun _ ↦ (Subfunctor.mem_graph_obj q _).mpr rfl⟩
      left_inv := fun s ↦ Subtype.ext (Prod.ext ((Subfunctor.mem_graph_obj q _).mp (s.property 0))
        (funext fun i ↦ by fin_cases i; rfl))
      right_inv := fun _ ↦ rfl }) fun _ ↦ by
    ext s
    rfl

/-- The forward map of `functorOneGraphIso q` extracts the unique witness. -/
@[simp]
lemma functorOneGraphIso_hom_app {V L : C ⥤ Type w} (q : L ⟶ V) (A : C)
    (s : (functor (Subfunctor.graph q) 1).obj A) :
    (functorOneGraphIso q).hom.app A s = s.val.snd 0 :=
  (rfl)

/-- The inverse map of `functorOneGraphIso q` has base point `q.app A l`. -/
@[simp]
lemma functorOneGraphIso_inv_app_val_fst {V L : C ⥤ Type w} (q : L ⟶ V) (A : C) (l : L.obj A) :
    ((functorOneGraphIso q).inv.app A l).val.fst = q.app A l :=
  (rfl)

/-- The inverse map of `functorOneGraphIso q` puts `l` in every witness slot. -/
@[simp]
lemma functorOneGraphIso_inv_app_val_snd {V L : C ⥤ Type w} (q : L ⟶ V) (A : C) (l : L.obj A)
    (i : Fin 1) :
    ((functorOneGraphIso q).inv.app A l).val.snd i = l :=
  (rfl)

/-- A witness of a point for the graph of the corestriction `L ⟶ im q` of `q : L ⟶ V` maps under
`q` to the base point. -/
private lemma app_snd_eq_fst_of_graph_toRange {V L : C ⥤ Type w} {q : L ⟶ V} {A : C} {m : ℕ}
    (x : (functor (Subfunctor.graph (Subfunctor.toRange q)) m).obj A) (i : Fin m) :
    q.app A (x.val.snd i) = x.val.fst.val :=
  (Subfunctor.toRange_app_val _ _).symm.trans
    (congrArg Subtype.val ((Subfunctor.mem_graph_obj _ _).1 (x.property i)))

/-- Pointwise, a point of the image of `q : L ⟶ V` with `m + 1` witnesses for the graph of
`L ⟶ im q` is a family of `m + 1` points of `L` with a common image under `q`. -/
private def graphToRangeEquiv {V L : C ⥤ Type w} (q : L ⟶ V) (m : ℕ) (A : C) :
    (functor (Subfunctor.graph (Subfunctor.toRange q)) (m + 1)).obj A ≃
      { e : Fin (m + 1) → L.obj A // ∀ i k, q.app A (e i) = q.app A (e k) } where
  toFun x := ⟨x.val.snd, fun i k ↦ (app_snd_eq_fst_of_graph_toRange x i).trans
    (app_snd_eq_fst_of_graph_toRange x k).symm⟩
  invFun e := ⟨(⟨q.app A (e.val 0), e.val 0, rfl⟩, e.val), fun i ↦
    (Subfunctor.mem_graph_obj _ _).2 (Subtype.ext ((Subfunctor.toRange_app_val _ _).trans
      (e.property i 0)))⟩
  left_inv x := Subtype.ext (Prod.ext (Subtype.ext (app_snd_eq_fst_of_graph_toRange x 0)) rfl)
  right_inv _ := rfl

open TauCeti.CategoryTheory.Limits in
/-- For `q : L ⟶ V`, the points of the image of `q` with `m + 1` witnesses for the graph of the
corestriction `L ⟶ im q` form the `(m + 1)`-fold fibre power `L ×_V ⋯ ×_V L`: forget the base
point, which is the common image of the witnesses. -/
noncomputable def functorGraphToRangeIso {V L : C ⥤ Type w} (q : L ⟶ V) (m : ℕ) :
    functor (Subfunctor.graph (Subfunctor.toRange q)) (m + 1) ≅ fiberPower q (Fin (m + 1)) :=
  NatIso.ofComponents
    (fun A ↦ ((graphToRangeEquiv q m A).trans (fiberPowerObjEquiv q (Fin (m + 1)) A).symm).toIso)
    fun {A B} f ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      (fiberPowerObjEquiv q (Fin (m + 1)) B).injective (Subtype.ext (funext fun i ↦ by
        have hfamily (A : C)
            (x : (functor (Subfunctor.graph (Subfunctor.toRange q)) (m + 1)).obj A) :
            fiberPowerObjEquiv q (Fin (m + 1)) A (((graphToRangeEquiv q m A).trans
              (fiberPowerObjEquiv q (Fin (m + 1)) A).symm).toIso.hom x) =
              graphToRangeEquiv q m A x :=
          Equiv.apply_symm_apply _ _
        -- both sides are `L.map f` of the `i`-th witness of `x`
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, fiberPowerObjEquiv_map_val,
          hfamily, hfamily]
        exact functor_map_apply_snd _ f x i))

open TauCeti.CategoryTheory.Limits in
/-- The `i`-th projection of the fibre-power point `functorGraphToRangeIso q m` attaches to a
witnessed point is its `i`-th witness. -/
@[simp]
theorem ι_functorGraphToRangeIso_hom_app {V L : C ⥤ Type w} (q : L ⟶ V) (m : ℕ) (A : C)
    (x : (functor (Subfunctor.graph (Subfunctor.toRange q)) (m + 1)).obj A) (i : Fin (m + 1)) :
    ((Multiequalizer.ι (fiberPowerIndex q (Fin (m + 1))) i).app A
      ((functorGraphToRangeIso q m).hom.app A x)).down = x.val.snd i :=
  (fiberPowerObjEquiv_apply_val q (Fin (m + 1)) A _ i).symm.trans
    (congrArg (fun e ↦ e.val i)
      ((fiberPowerObjEquiv q (Fin (m + 1)) A).apply_symm_apply (graphToRangeEquiv q m A x)))

open TauCeti.CategoryTheory.Limits in
/-- The base point of the point `(functorGraphToRangeIso q m).inv` attaches to a point of the fibre
power is the common image of its family, written as the image of the member with index `0`. -/
@[simp]
theorem functorGraphToRangeIso_inv_app_val_fst {V L : C ⥤ Type w} (q : L ⟶ V) (m : ℕ) (A : C)
    (y : (fiberPower q (Fin (m + 1))).obj A) :
    ((functorGraphToRangeIso q m).inv.app A y).val.fst.val =
      q.app A ((fiberPowerObjEquiv q (Fin (m + 1)) A y).val 0) :=
  (rfl)

open TauCeti.CategoryTheory.Limits in
/-- The witnesses of the point `(functorGraphToRangeIso q m).inv` attaches to a point of the fibre
power are the members of its family. -/
@[simp]
theorem functorGraphToRangeIso_inv_app_val_snd {V L : C ⥤ Type w} (q : L ⟶ V) (m : ℕ) (A : C)
    (y : (fiberPower q (Fin (m + 1))).obj A) (i : Fin (m + 1)) :
    ((functorGraphToRangeIso q m).inv.app A y).val.snd i =
      (fiberPowerObjEquiv q (Fin (m + 1)) A y).val i :=
  (rfl)

/-- The augmented simplicial object of witnessed points `⦋k⦌ ↦ functor R (k + 1)` augmented over
`V` via `functorZeroIso`. Marked `@[expose]` so that under `module`, the public morphism lemmas
(`augmented_left_map`, `augmented_left_δ`, `augmented_left_σ`, `augmented_hom_app_zero`) typecheck
without `eqToHom` casts. -/
@[expose] def augmented : SimplicialObject.Augmented (C ⥤ Type w) :=
  SimplicialObject.augment
    { obj := fun k ↦ functor R (k.unop.len + 1)
      map := fun f ↦ reindex R f.unop.toOrderHom
      map_id := fun _ ↦ reindex_id R _
      map_comp := fun f g ↦ (reindex_comp R g.unop.toOrderHom f.unop.toOrderHom).symm }
    V
    (reindex R Fin.elim0 ≫ (functorZeroIso R).hom)
    (fun _ _ _ ↦ by
      simp only [reindex_comp_assoc]
      congr 2
      funext i
      exact Fin.elim0 i)

/-- The object of `(augmented R).left` in simplicial degree `k` is `functor R (k.unop.len + 1)`. -/
@[simp]
lemma augmented_left_obj (k : SimplexCategoryᵒᵖ) :
    (augmented R).left.obj k = functor R (k.unop.len + 1) :=
  (rfl)

/-- Morphisms in `(augmented R).left` are given by `reindex`. -/
@[simp]
lemma augmented_left_map {k₁ k₂ : SimplexCategoryᵒᵖ} (f : k₁ ⟶ k₂) :
    (augmented R).left.map f = reindex R f.unop.toOrderHom :=
  (rfl)

/-- The augmentation target of `augmented R` is `V`. -/
@[simp]
lemma augmented_right : (augmented R).right = V :=
  (rfl)

/-- The degree-`0` augmentation map of `augmented R` forgets the single witness via
`functorZeroIso`. -/
@[simp]
lemma augmented_hom_app_zero :
    (augmented R).hom.app (op ⦋0⦌) = reindex R Fin.elim0 ≫ (functorZeroIso R).hom :=
  (rfl)

/-- Face maps of `(augmented R).left` are given by `reindex` along `Fin.succAbove`. -/
@[simp]
lemma augmented_left_δ {n : ℕ} (j : Fin (n + 2)) :
    (augmented R).left.δ j = reindex R j.succAbove :=
  (rfl)

/-- Degeneracy maps of `(augmented R).left` are given by `reindex` along `Fin.predAbove`. -/
@[simp]
lemma augmented_left_σ {n : ℕ} (i : Fin (n + 1)) :
    (augmented R).left.σ i = reindex R i.predAbove :=
  (rfl)

/-- The augmented simplicial object of free abelian groups on witnessed points. Marked `@[expose]`
so that under `module`, its public morphism lemmas typecheck without `eqToHom` casts. -/
@[expose] noncomputable def augmentedFree : SimplicialObject.Augmented (C ⥤ AddCommGrpCat.{w}) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj
    ((Functor.whiskeringRight C (Type w) AddCommGrpCat.{w}).obj AddCommGrpCat.free)).obj
      (augmented R)

/-- The object of `(augmentedFree R).left` in simplicial degree `k`. -/
@[simp]
lemma augmentedFree_left_obj (k : SimplexCategoryᵒᵖ) :
    (augmentedFree R).left.obj k = functor R (k.unop.len + 1) ⋙ AddCommGrpCat.free :=
  (rfl)

/-- Morphisms in `(augmentedFree R).left` are given by whiskering `reindex` with
`AddCommGrpCat.free`. -/
@[simp]
lemma augmentedFree_left_map {k₁ k₂ : SimplexCategoryᵒᵖ} (f : k₁ ⟶ k₂) :
    (augmentedFree R).left.map f =
      Functor.whiskerRight (reindex R f.unop.toOrderHom) AddCommGrpCat.free :=
  (rfl)

/-- The augmentation target of `augmentedFree R` is `V ⋙ AddCommGrpCat.free`. -/
@[simp]
lemma augmentedFree_right : (augmentedFree R).right = V ⋙ AddCommGrpCat.free :=
  (rfl)

/-- The degree-`0` augmentation map of `augmentedFree R`. -/
@[simp]
lemma augmentedFree_hom_app_zero :
    (augmentedFree R).hom.app (op ⦋0⦌) =
      Functor.whiskerRight (reindex R Fin.elim0 ≫ (functorZeroIso R).hom) AddCommGrpCat.free := by
  dsimp [augmentedFree]
  exact Category.comp_id _

/-- Face maps of `(augmentedFree R).left` are given by whiskering `reindex R j.succAbove`. -/
@[simp]
lemma augmentedFree_left_δ {n : ℕ} (j : Fin (n + 2)) :
    (augmentedFree R).left.δ j =
      Functor.whiskerRight (reindex R j.succAbove) AddCommGrpCat.free :=
  (rfl)

/-- Degeneracy maps of `(augmentedFree R).left` are given by whiskering
`reindex R i.predAbove`. -/
@[simp]
lemma augmentedFree_left_σ {n : ℕ} (i : Fin (n + 1)) :
    (augmentedFree R).left.σ i =
      Functor.whiskerRight (reindex R i.predAbove) AddCommGrpCat.free :=
  (rfl)

/-- The alternating-sum boundary map from chains with `m + 1` witnesses to chains with `m`
witnesses, defined from the augmentation in degree `0` and the alternating face map complex of
`augmentedFree R` in positive degrees. -/
noncomputable def boundary : (m : ℕ) →
    functor R (m + 1) ⋙ AddCommGrpCat.free ⟶ functor R m ⋙ AddCommGrpCat.free
  | 0 => Functor.whiskerRight (reindex R Fin.elim0) AddCommGrpCat.free
  | m + 1 => AlternatingFaceMapComplex.objD (augmentedFree R).left m

/-- In degree `0`, `boundary R 0` is whiskering `reindex R Fin.elim0` along `AddCommGrpCat.free`. -/
@[simp]
lemma boundary_zero :
    boundary R 0 = Functor.whiskerRight (reindex R Fin.elim0) AddCommGrpCat.free :=
  (rfl)

/-- In positive degrees, `boundary R (m + 1)` is `AlternatingFaceMapComplex.objD` of
`(augmentedFree R).left`. -/
lemma boundary_succ (m : ℕ) :
    boundary R (m + 1) = AlternatingFaceMapComplex.objD (augmentedFree R).left m :=
  (rfl)

/-- In positive degrees, `boundary R (m + 1)` agrees with the differential `d (m + 1) m` of
`AlternatingFaceMapComplex.obj (augmentedFree R).left`. -/
lemma boundary_succ_eq_alternatingFaceMapComplex_d (m : ℕ) :
    boundary R (m + 1) = (AlternatingFaceMapComplex.obj (augmentedFree R).left).d (m + 1) m := by
  rw [boundary_succ, AlternatingFaceMapComplex.obj_d_eq, AlternatingFaceMapComplex.objD]

/-- Explicit alternating-sum formula for `boundary R m` in all degrees. -/
lemma boundary_eq_sum (m : ℕ) :
    boundary R m = ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.val •
      Functor.whiskerRight (reindex R j.succAbove) AddCommGrpCat.free := by
  cases m with
  | zero =>
    rw [boundary_zero, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    congr 2
    funext i
    exact Fin.elim0 i
  | succ m =>
    rw [boundary_succ, AlternatingFaceMapComplex.objD]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg ((-1 : ℤ) ^ j.val • ·) (augmentedFree_left_δ R j)

/-- Consecutive boundary maps compose to zero. -/
@[reassoc (attr := simp)]
lemma boundary_comp_boundary (m : ℕ) : boundary R (m + 1) ≫ boundary R m = 0 := by
  cases m with
  | zero =>
    rw [boundary_eq_sum, boundary_eq_sum, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Preadditive.add_comp, Preadditive.neg_comp, ← Functor.whiskerRight_comp, reindex_comp]
    have h01 : (0 : Fin 2).succAbove ∘ (0 : Fin 1).succAbove =
        (1 : Fin 2).succAbove ∘ (0 : Fin 1).succAbove := by
      funext i
      exact Fin.elim0 i
    rw [h01, add_neg_cancel]
  | succ m =>
    exact AlternatingFaceMapComplex.d_squared (augmentedFree R).left m

/-- The boundary map induced on the cokernel of the next boundary map. -/
noncomputable def boundaryFromCoker (m : ℕ) :
    cokernel (boundary R (m + 1)) ⟶ functor R m ⋙ AddCommGrpCat.free :=
  cokernel.desc (boundary R (m + 1)) (boundary R m) (boundary_comp_boundary R m)

/-- Composing `cokernel.π (boundary R (m + 1))` with `boundaryFromCoker R m` recovers
`boundary R m`. -/
@[reassoc (attr := simp)]
lemma cokernel_π_boundaryFromCoker (m : ℕ) :
    cokernel.π (boundary R (m + 1)) ≫ boundaryFromCoker R m = boundary R m :=
  cokernel.π_desc _ _ _

/-- Composing `boundaryFromCoker R m` with `cokernel.π (boundary R m)` is zero. -/
@[reassoc (attr := simp)]
lemma boundaryFromCoker_comp_cokernel_π (m : ℕ) :
    boundaryFromCoker R m ≫ cokernel.π (boundary R m) = 0 :=
  (cancel_epi (cokernel.π (boundary R (m + 1)))).mp (by simp [cokernel.condition])

/-- Pointwise over `A : C`, the augmented simplicial set of witnessed points augmented over the
subtype of points of `V.obj A` that have a witness in `L.obj A`. -/
private def augmentedPointwise (A : C) : SimplicialObject.Augmented (Type w) :=
  SimplicialObject.augment
    { obj := fun k ↦ (functor R (k.unop.len + 1)).obj A
      map := fun f ↦ (reindex R f.unop.toOrderHom).app A
      map_id := fun _ ↦ by simp [NatTrans.id_app]
      map_comp := fun _ _ ↦ by simp [← NatTrans.comp_app] }
    { x : V.obj A // ∃ l : L.obj A, (x, l) ∈ R.obj A }
    (TypeCat.ofHom fun t ↦ ⟨t.val.fst, _, t.property 0⟩)
    (fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (by simp))

/-- The object of `(augmentedPointwise R A).left` in simplicial degree `k`. -/
@[simp]
private lemma augmentedPointwise_left_obj (A : C) (k : SimplexCategoryᵒᵖ) :
    (augmentedPointwise R A).left.obj k = (functor R (k.unop.len + 1)).obj A :=
  (rfl)

/-- The augmentation target of `augmentedPointwise R A` is the subtype of points of `V.obj A`
admitting a witness. -/
@[simp]
private lemma augmentedPointwise_right (A : C) :
    (augmentedPointwise R A).right = { x : V.obj A // ∃ l : L.obj A, (x, l) ∈ R.obj A } :=
  (rfl)

/-- The degree-`0` augmentation of `augmentedPointwise R A` forgets the witness while remembering
its existence. -/
@[simp]
private lemma augmentedPointwise_hom_app_zero (A : C) :
    (augmentedPointwise R A).hom.app (op ⦋0⦌) =
      TypeCat.ofHom fun t : (functor R 1).obj A ↦
        (⟨t.val.fst, _, t.property 0⟩ : { x : V.obj A // ∃ l : L.obj A, (x, l) ∈ R.obj A }) :=
  (rfl)

/-- Face maps of `augmentedPointwise R A` are given by `reindex` along `Fin.succAbove`. -/
@[simp]
private lemma augmentedPointwise_left_δ (A : C) {n : ℕ} (i : Fin (n + 2)) :
    (augmentedPointwise R A).left.δ i = (reindex R i.succAbove).app A :=
  (rfl)

/-- Degeneracy maps of `augmentedPointwise R A` are given by `reindex` along `Fin.predAbove`. -/
@[simp]
private lemma augmentedPointwise_left_σ (A : C) {n : ℕ} (i : Fin (n + 1)) :
    (augmentedPointwise R A).left.σ i = (reindex R i.predAbove).app A :=
  (rfl)

/-- Prepend the chosen witness for `t.val.fst` to a witnessed tuple `t`. -/
private noncomputable def consWitness (A : C) {n : ℕ} (t : (functor R (n + 1)).obj A) :
    (functor R (n + 2)).obj A :=
  let h : ∃ l, (t.val.fst, l) ∈ R.obj A := ⟨_, t.property 0⟩
  ⟨(t.val.fst, Fin.cons h.choose t.val.snd), Fin.cases h.choose_spec t.property⟩

@[simp]
private lemma consWitness_fst (A : C) {n : ℕ} (t : (functor R (n + 1)).obj A) :
    (consWitness R A t).val.fst = t.val.fst :=
  rfl

@[simp]
private lemma consWitness_snd_zero (A : C) {n : ℕ} (t : (functor R (n + 1)).obj A) :
    (consWitness R A t).val.snd 0 =
      (⟨_, t.property 0⟩ : ∃ l, (t.val.fst, l) ∈ R.obj A).choose := by
  simp [consWitness]

@[simp]
private lemma consWitness_snd_succ (A : C) {n : ℕ} (t : (functor R (n + 1)).obj A)
    (j : Fin (n + 1)) :
    (consWitness R A t).val.snd j.succ = t.val.snd j := by
  simp [consWitness]

private lemma consWitness_comp_reindex_succAbove_zero (A : C) {n : ℕ}
    (t : (functor R (n + 1)).obj A) :
    (reindex R (0 : Fin (n + 2)).succAbove).app A (consWitness R A t) = t :=
  Subtype.ext (Prod.ext rfl (funext fun i ↦ by simp [Fin.succAbove_zero]))

private lemma consWitness_comp_reindex_succAbove_succ (A : C) {n : ℕ}
    (i : Fin (n + 2)) (t : (functor R (n + 2)).obj A) :
    (reindex R i.succ.succAbove).app A (consWitness R A t) =
      consWitness R A ((reindex R i.succAbove).app A t) :=
  Subtype.ext (Prod.ext rfl (funext fun j ↦ by
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.succ_succAbove_succ]))

private lemma consWitness_comp_reindex_predAbove_succ (A : C) {n : ℕ}
    (i : Fin (n + 1)) (t : (functor R (n + 1)).obj A) :
    (reindex R i.succ.predAbove).app A (consWitness R A t) =
      consWitness R A ((reindex R i.predAbove).app A t) :=
  Subtype.ext (Prod.ext rfl (funext fun j ↦ by
    induction j using Fin.cases with
    | zero => simp [Fin.predAbove]
    | succ j => simp [Fin.succ_predAbove_succ]))

/-- Choosing a witness for each point of `V.obj A` admitting one gives an extra degeneracy on
`augmentedPointwise R A`. -/
private noncomputable def extraDegeneracyPointwise (A : C) :
    SimplicialObject.Augmented.ExtraDegeneracy (augmentedPointwise R A) where
  s' := TypeCat.ofHom fun x ↦ ⟨(x.val, fun _ ↦ x.property.choose), fun _ ↦ x.property.choose_spec⟩
  s _ := TypeCat.ofHom (consWitness R A)
  s'_comp_ε := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl
  s₀_comp_δ₁ := ConcreteCategory.hom_ext _ _ fun t ↦ by
    refine Subtype.ext (Prod.ext rfl (funext fun i ↦ ?_))
    fin_cases i
    rfl
  s_comp_δ₀ _ := ConcreteCategory.hom_ext _ _ (consWitness_comp_reindex_succAbove_zero R A)
  s_comp_δ _ i := ConcreteCategory.hom_ext _ _ (consWitness_comp_reindex_succAbove_succ R A i)
  s_comp_σ _ i := ConcreteCategory.hom_ext _ _ (consWitness_comp_reindex_predAbove_succ R A i)

open scoped Classical in
/-- Pointwise contracting homotopy map `ℤ[functor R m](A) ⟶ ℤ[functor R (m + 1)](A)` induced by
`extraDegeneracyPointwise R A`. -/
private noncomputable def pointwiseContraction (A : C) : (m : ℕ) →
    (functor R m ⋙ AddCommGrpCat.free).obj A ⟶ (functor R (m + 1) ⋙ AddCommGrpCat.free).obj A
  | 0 => AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun t ↦
      if h : ∃ l, (t.val.fst, l) ∈ R.obj A then
        ((extraDegeneracyPointwise R A).map AddCommGrpCat.free).s'
          (FreeAddCommGroup.of ⟨t.val.fst, h⟩)
      else 0
  | m + 1 => ((extraDegeneracyPointwise R A).map AddCommGrpCat.free).s m

/-- Defining equation of `pointwiseContraction` in positive degrees. -/
private lemma pointwiseContraction_succ (A : C) (k : ℕ) :
    pointwiseContraction R A (k + 1) =
      ((extraDegeneracyPointwise R A).map AddCommGrpCat.free).s k :=
  rfl

/-- The differential of the pointwise alternating face map complex agrees with
`(boundary R (k + 1)).app A`. -/
private lemma alternatingFaceMapComplex_pointwise_d (A : C) (k : ℕ) :
    (AlternatingFaceMapComplex.obj
      ((((SimplicialObject.Augmented.whiskering (Type w) AddCommGrpCat.{w}).obj
        AddCommGrpCat.free).obj (augmentedPointwise R A)).left)).d (k + 1) k =
      (boundary R (k + 1)).app A := by
  rw [AlternatingFaceMapComplex.obj_d_eq, boundary_eq_sum, NatTrans.app_sum]
  simp only [NatTrans.app_zsmul, Functor.whiskerRight_app]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hδ : ((((SimplicialObject.Augmented.whiskering (Type w) AddCommGrpCat.{w}).obj
        AddCommGrpCat.free).obj (augmentedPointwise R A)).left).δ j =
      AddCommGrpCat.free.map ((augmentedPointwise R A).left.δ j) := by
    simp [SimplicialObject.Augmented.whiskering, SimplicialObject.whiskering_obj_obj_δ]
  exact congrArg ((-1 : ℤ) ^ j.val • ·) (hδ.trans (congrArg AddCommGrpCat.free.map
    (augmentedPointwise_left_δ R A j)))

variable {R}

/-- Evaluating the boundary map on a generator `FreeAddCommGroup.of t`. -/
lemma boundary_app_of {m : ℕ} {A : C} (t : (functor R (m + 1)).obj A) :
    (boundary R m).app A (FreeAddCommGroup.of t) =
      ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.val •
        FreeAddCommGroup.of ((reindex R j.succAbove).app A t) := by
  rw [boundary_eq_sum, NatTrans.app_sum]
  refine (AddCommGrpCat.sum_apply Finset.univ _ _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [NatTrans.app_zsmul, Functor.whiskerRight_app]
  exact congrArg ((-1 : ℤ) ^ j.val • ·) (FreeAddCommGroup.map_of_apply t)

/-- A point of `V` admitting a witness maps to zero in `cokernel (boundary R 0)`. -/
lemma cokernel_π_boundary_zero_of_exists {A : C} {t : (functor R 0).obj A}
    (h : ∃ l : L.obj A, (t.val.fst, l) ∈ R.obj A) :
    (cokernel.π (boundary R 0)).app A (FreeAddCommGroup.of t) = 0 := by
  obtain ⟨l, hl⟩ := h
  let t' : (functor R 1).obj A := ⟨(t.val.fst, fun _ ↦ l), fun _ ↦ hl⟩
  have h0 : (boundary R 0).app A (FreeAddCommGroup.of t') = FreeAddCommGroup.of t := by
    rw [boundary_app_of, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg FreeAddCommGroup.of
      (Subtype.ext (Prod.ext rfl (Subsingleton.elim (α := Fin 0 → L.obj A) _ _)))
  have hcond : ((boundary R 0).app A ≫ (cokernel.π (boundary R 0)).app A)
      (FreeAddCommGroup.of t') = 0 := by
    rw [← NatTrans.comp_app, cokernel.condition, NatTrans.app_zero]
    exact AddCommGrpCat.zero_apply _ _ _
  exact (congrArg ((cokernel.π (boundary R 0)).app A) h0.symm).trans hcond

/-- In degree `0`, composing the augmentation of `augmentedPointwise R A` with the extra
degeneracy section agrees with `(boundary R 0).app A ≫ pointwiseContraction R A 0`. -/
private lemma boundary_zero_app_comp_pointwiseContraction (A : C) :
    (((SimplicialObject.Augmented.whiskering _ _).obj AddCommGrpCat.free).obj
      (augmentedPointwise R A)).hom.app (op ⦋0⦌) ≫
      ((extraDegeneracyPointwise R A).map AddCommGrpCat.free).s' =
      (boundary R 0).app A ≫ pointwiseContraction R A 0 := by
  have hhom : (((SimplicialObject.Augmented.whiskering _ _).obj AddCommGrpCat.free).obj
      (augmentedPointwise R A)).hom.app (op ⦋0⦌) =
      AddCommGrpCat.free.map ((augmentedPointwise R A).hom.app (op ⦋0⦌)) := by
    dsimp
    exact Category.comp_id _
  rw [hhom]
  refine AddCommGrpCat.hom_ext (FreeAddCommGroup.lift_ext _ _ fun t ↦ ?_)
  have h_wit : ∃ l, (t.val.fst, l) ∈ R.obj A := ⟨_, t.property 0⟩
  have hL : (AddCommGrpCat.free.map ((augmentedPointwise R A).hom.app (op ⦋0⦌)) ≫
      ((extraDegeneracyPointwise R A).map AddCommGrpCat.free).s') (FreeAddCommGroup.of t) =
      ((extraDegeneracyPointwise R A).map AddCommGrpCat.free).s'
        (FreeAddCommGroup.of ⟨t.val.fst, h_wit⟩) := by
    simp only [AddCommGrpCat.free_map]
    exact congrArg (((extraDegeneracyPointwise R A).map AddCommGrpCat.free).s' ·)
      (FreeAddCommGroup.map_of_apply t)
  have hR : ((boundary R 0).app A ≫ pointwiseContraction R A 0) (FreeAddCommGroup.of t) =
      ((extraDegeneracyPointwise R A).map AddCommGrpCat.free).s'
        (FreeAddCommGroup.of ⟨t.val.fst, h_wit⟩) := by
    rw [boundary, Functor.whiskerRight_app, AddCommGrpCat.free_map]
    refine (congrArg (pointwiseContraction R A 0 ·) (FreeAddCommGroup.map_of_apply t)).trans ?_
    rw [pointwiseContraction]
    exact (FreeAddCommGroup.lift_apply_of _ _).trans (dite_eq_left h_wit)
  exact hL.trans hR.symm

/-- `pointwiseContraction R A` is a contracting homotopy of the witnessed chain complex at `A`:
`∂_m ≫ s_m + s_{m+1} ≫ ∂_{m+1} = 𝟙`. -/
private lemma boundary_app_comp_pointwiseContraction_add (A : C) (m : ℕ) :
    (boundary R m).app A ≫ pointwiseContraction R A m +
      pointwiseContraction R A (m + 1) ≫ (boundary R (m + 1)).app A = 𝟙 _ := by
  let ed := (extraDegeneracyPointwise R A).map AddCommGrpCat.free
  cases m with
  | zero =>
    have h := ed.homotopy_zero
    rwa [alternatingFaceMapComplex_pointwise_d R A 0, ← pointwiseContraction_succ R A 0,
      boundary_zero_app_comp_pointwiseContraction A] at h
  | succ m =>
    have h := ed.homotopy_succ m
    rwa [alternatingFaceMapComplex_pointwise_d R A m,
      alternatingFaceMapComplex_pointwise_d R A (m + 1),
      ← pointwiseContraction_succ R A m, ← pointwiseContraction_succ R A (m + 1)] at h

/-- The induced boundary map `boundaryFromCoker R m` is a monomorphism. -/
instance mono_boundaryFromCoker (m : ℕ) : Mono (boundaryFromCoker R m) := by
  have (A : C) : Mono ((boundaryFromCoker R m).app A) := by
    have h_fac : (boundaryFromCoker R m).app A ≫ pointwiseContraction R A m ≫
        (cokernel.π (boundary R (m + 1))).app A = 𝟙 _ := by
      refine (cancel_epi ((cokernel.π (boundary R (m + 1))).app A)).mp ?_
      calc
        (cokernel.π (boundary R (m + 1))).app A ≫
            (boundaryFromCoker R m).app A ≫ pointwiseContraction R A m ≫
              (cokernel.π (boundary R (m + 1))).app A
          = (boundary R m).app A ≫ pointwiseContraction R A m ≫
              (cokernel.π (boundary R (m + 1))).app A := by
            rw [← Category.assoc, ← NatTrans.comp_app, cokernel_π_boundaryFromCoker]
        _ = ((boundary R m).app A ≫ pointwiseContraction R A m +
              pointwiseContraction R A (m + 1) ≫ (boundary R (m + 1)).app A) ≫
              (cokernel.π (boundary R (m + 1))).app A := by
            rw [Preadditive.add_comp, Category.assoc, Category.assoc, ← NatTrans.comp_app,
              cokernel.condition]
            simp
        _ = (cokernel.π (boundary R (m + 1))).app A ≫ 𝟙 _ := by
            rw [boundary_app_comp_pointwiseContraction_add]; simp
    exact mono_of_mono_fac h_fac
  exact NatTrans.mono_of_mono_app _

/-- For every `m`, the sequence `0 ⟶ coker(∂_{m+1}) ⟶ ℤ[functor R m] ⟶ coker(∂_m) ⟶ 0`
is short exact. -/
lemma shortExact_boundaryFromCoker (m : ℕ) :
    (ShortComplex.mk (boundaryFromCoker R m) (cokernel.π (boundary R m))
      (boundaryFromCoker_comp_cokernel_π R m)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  let S₁ := ShortComplex.mk (boundary R m) (cokernel.π (boundary R m)) (cokernel.condition _)
  let S₂ := ShortComplex.mk (boundaryFromCoker R m) (cokernel.π (boundary R m))
    (boundaryFromCoker_comp_cokernel_π R m)
  let φ : S₁ ⟶ S₂ := ShortComplex.homMk (cokernel.π (boundary R (m + 1))) (𝟙 _) (𝟙 _)
    (by simp [S₁, S₂]) (by simp [S₁, S₂])
  have : Epi φ.τ₁ := inferInstanceAs (Epi (cokernel.π (boundary R (m + 1))))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp (ShortComplex.exact_cokernel _)

section CocycleClass

variable {U : Subfunctor V}

/-- When every point of `V` admits a witness in `R`, `boundaryFromCoker R 0` is an isomorphism. -/
lemma isIso_boundaryFromCoker_zero (R : Subfunctor (V ⊗ L))
    (hR : ∀ (A : C) (v : V.obj A), ∃ l : L.obj A, (v, l) ∈ R.obj A) :
    IsIso (boundaryFromCoker R 0) :=
  (shortExact_boundaryFromCoker (R := R) 0).isIso_f_iff.mpr
    (IsZero.of_epi_eq_zero (cokernel.π (boundary R 0)) (by
      ext A : 2; apply AddCommGrpCat.hom_ext; refine FreeAddCommGroup.lift_ext _ _ fun t ↦ ?_
      simp only [NatTrans.app_zero, AddCommGrpCat.hom_zero]
      exact cokernel_π_boundary_zero_of_exists (R := R) (hR A t.val.fst)))

/-- The canonical map `ℤ[V] / ℤ[U] ⟶ coker(∂_0)` when every point of `U` admits a witness. -/
noncomputable def fromRelative
    (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A) :
    cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) ⟶ cokernel (boundary R 0) :=
  cokernel.desc _ (Functor.whiskerRight (functorZeroIso R).inv AddCommGrpCat.free ≫
    cokernel.π (boundary R 0)) <| by
    refine NatTrans.ext (funext fun A ↦
      AddCommGrpCat.hom_ext (FreeAddCommGroup.lift_ext _ _ fun x ↦ ?_))
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, NatTrans.app_zero,
      AddCommGrpCat.free_map]
    exact cokernel_π_boundary_zero_of_exists (R := R) (hU A x.val x.property)

/-- Composing `cokernel.π` with `fromRelative` factors through `(functorZeroIso R).inv` and
`cokernel.π (boundary R 0)`. -/
@[reassoc (attr := simp)]
lemma cokernel_π_fromRelative (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A) :
    cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free) ≫ fromRelative hU =
      Functor.whiskerRight (functorZeroIso R).inv AddCommGrpCat.free ≫
        cokernel.π (boundary R 0) :=
  cokernel.π_desc _ _ _

/-- Comparison maps `q` on witnessed chains commuting with reindexing commute with the boundary
maps. -/
lemma boundary_comp_of_reindex {C' : Type u'} [Category.{v'} C']
    {V' L' : C' ⥤ Type w'} {R' : Subfunctor (V' ⊗ L')}
    (Φ : (C ⥤ AddCommGrpCat.{w}) ⥤ (C' ⥤ AddCommGrpCat.{w'})) [Φ.Additive]
    (q : ∀ m : ℕ, functor R' m ⋙ AddCommGrpCat.free ⟶
      Φ.obj (functor R m ⋙ AddCommGrpCat.free))
    (h_reindex : ∀ {m n : ℕ} (g : Fin m → Fin n),
      Functor.whiskerRight (reindex R' g) AddCommGrpCat.free ≫ q m =
        q n ≫ Φ.map (Functor.whiskerRight (reindex R g) AddCommGrpCat.free))
    (m : ℕ) :
    boundary R' m ≫ q m = q (m + 1) ≫ Φ.map (boundary R m) := by
  simp only [boundary_eq_sum, Preadditive.sum_comp, Functor.map_sum, Preadditive.comp_sum,
    Preadditive.zsmul_comp, Functor.map_zsmul, Preadditive.comp_zsmul, h_reindex]

/-- The map `coker(∂'_m) ⟶ Φ(coker(∂_m))` induced by comparison maps `q` on witnessed chains
that commute with reindexing. -/
noncomputable def cokernelMap {C' : Type u'} [Category.{v'} C']
    {V' L' : C' ⥤ Type w'} {R' : Subfunctor (V' ⊗ L')}
    (Φ : (C ⥤ AddCommGrpCat.{w}) ⥤ (C' ⥤ AddCommGrpCat.{w'})) [Φ.Additive]
    (q : ∀ m : ℕ, functor R' m ⋙ AddCommGrpCat.free ⟶
      Φ.obj (functor R m ⋙ AddCommGrpCat.free))
    (h_reindex : ∀ {m n : ℕ} (g : Fin m → Fin n),
      Functor.whiskerRight (reindex R' g) AddCommGrpCat.free ≫ q m =
        q n ≫ Φ.map (Functor.whiskerRight (reindex R g) AddCommGrpCat.free))
    (m : ℕ) :
    cokernel (boundary R' m) ⟶ Φ.obj (cokernel (boundary R m)) :=
  cokernel.desc _ (q m ≫ Φ.map (cokernel.π (boundary R m))) <| by
    rw [← Category.assoc, boundary_comp_of_reindex Φ q h_reindex m, Category.assoc, ← Φ.map_comp,
      cokernel.condition, Φ.map_zero, comp_zero]

/-- Composing `cokernel.π` with `cokernelMap` recovers `q m ≫ Φ.map (cokernel.π (boundary R m))`.
-/
@[reassoc (attr := simp)]
lemma cokernel_π_cokernelMap {C' : Type u'} [Category.{v'} C']
    {V' L' : C' ⥤ Type w'} {R' : Subfunctor (V' ⊗ L')}
    (Φ : (C ⥤ AddCommGrpCat.{w}) ⥤ (C' ⥤ AddCommGrpCat.{w'})) [Φ.Additive]
    (q : ∀ m : ℕ, functor R' m ⋙ AddCommGrpCat.free ⟶
      Φ.obj (functor R m ⋙ AddCommGrpCat.free))
    (h_reindex : ∀ {m n : ℕ} (g : Fin m → Fin n),
      Functor.whiskerRight (reindex R' g) AddCommGrpCat.free ≫ q m =
        q n ≫ Φ.map (Functor.whiskerRight (reindex R g) AddCommGrpCat.free))
    (m : ℕ) :
    cokernel.π (boundary R' m) ≫ cokernelMap Φ q h_reindex m =
      q m ≫ Φ.map (cokernel.π (boundary R m)) :=
  cokernel.π_desc _ _ _

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- The universal cohomology class in `Extⁿ(ℤ[V] / ℤ[U], coker(∂_n))` obtained by splicing the
short exact sequences `shortExact_boundaryFromCoker`. -/
noncomputable def universalClass (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A) :
    ∀ n : ℕ, Ext.{t} (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))
      (cokernel (boundary R n)) n
  | 0 => Ext.mk₀ (fromRelative hU)
  | n + 1 => (universalClass hU n).comp (shortExact_boundaryFromCoker (R := R) n).extClass rfl

/-- In degree `0`, `universalClass hU 0` is `Ext.mk₀ (fromRelative hU)`. -/
@[simp]
lemma universalClass_zero (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A) :
    universalClass hU 0 = Ext.mk₀ (fromRelative hU) :=
  (rfl)

/-- In degree `n + 1`, `universalClass hU (n + 1)` splices `universalClass hU n` with the
extension class of `shortExact_boundaryFromCoker n`. -/
@[simp]
lemma universalClass_succ (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A) (n : ℕ) :
    universalClass hU (n + 1) =
      (universalClass hU n).comp (shortExact_boundaryFromCoker (R := R) n).extClass rfl :=
  (rfl)

/-- The cohomology class in `Extⁿ(ℤ[V] / ℤ[U], F)` of a cocycle `y : coker(∂_n) ⟶ F`. -/
noncomputable def cocycleClass (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A)
    (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    (cokernel (boundary R n) ⟶ F) →+
      Ext.{t} (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)) F n :=
  AddMonoidHom.mk' (fun y ↦ (universalClass hU n).comp (Ext.mk₀ y) (add_zero n)) fun y₁ y₂ ↦ by
    rw [Ext.mk₀_add, Ext.comp_add]

/-- The cocycle class of `y : coker(∂_n) ⟶ F` is the push-forward of `universalClass hU n` along
`Ext.mk₀ y`. -/
@[simp]
lemma cocycleClass_apply (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A)
    (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) (y : cokernel (boundary R n) ⟶ F) :
    cocycleClass hU F n y = (universalClass hU n).comp (Ext.mk₀ y) (add_zero n) :=
  (rfl)

/-- Compatibility of `universalClass` with an exact additive functor `Φ` and comparison maps `q`
commuting with reindexing. -/
lemma map_universalClass {C' : Type u'} [Category.{v'} C']
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w'})]
    {V' L' : C' ⥤ Type w'} {R' : Subfunctor (V' ⊗ L')} {U' : Subfunctor V'}
    (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A)
    (hU' : ∀ A : C', ∀ x ∈ U'.obj A, ∃ l : L'.obj A, (x, l) ∈ R'.obj A)
    (Φ : (C ⥤ AddCommGrpCat.{w}) ⥤ (C' ⥤ AddCommGrpCat.{w'}))
    [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    {α : cokernel (Functor.whiskerRight U'.ι AddCommGrpCat.free) ⟶
      Φ.obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))}
    (q : ∀ m : ℕ, functor R' m ⋙ AddCommGrpCat.free ⟶
      Φ.obj (functor R m ⋙ AddCommGrpCat.free))
    (h₀ : cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free) ≫ α ≫
      Φ.map (fromRelative hU) =
      Functor.whiskerRight (functorZeroIso R').inv AddCommGrpCat.free ≫
        q 0 ≫ Φ.map (cokernel.π (boundary R 0)))
    (h_reindex : ∀ {m n : ℕ} (g : Fin m → Fin n),
      Functor.whiskerRight (reindex R' g) AddCommGrpCat.free ≫ q m =
        q n ≫ Φ.map (Functor.whiskerRight (reindex R g) AddCommGrpCat.free))
    (m : ℕ) :
    (Ext.mk₀ α).comp ((universalClass hU m).mapExactFunctor Φ) (zero_add m) =
      (universalClass hU' m).comp (Ext.mk₀ (cokernelMap Φ q h_reindex m)) (add_zero m) := by
  induction m with
  | zero =>
    simp only [universalClass_zero, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
    congr 1
    refine (cancel_epi (cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free))).mp ?_
    rw [h₀, cokernel_π_fromRelative_assoc, cokernel_π_cokernelMap]
  | succ m ih =>
    have hS := shortExact_boundaryFromCoker (R := R) m
    have hS' := shortExact_boundaryFromCoker (R := R') m
    have h_nat : hS'.extClass.comp (Ext.mk₀ (cokernelMap Φ q h_reindex (m + 1))) rfl =
        (Ext.mk₀ (cokernelMap Φ q h_reindex m)).comp (hS.map_of_exact Φ).extClass rfl :=
      hS'.extClass_naturality (hS.map_of_exact Φ)
        ⟨cokernelMap Φ q h_reindex (m + 1), q m, cokernelMap Φ q h_reindex m,
          (cancel_epi (cokernel.π _)).mp (by
            simp [boundary_comp_of_reindex Φ q h_reindex m, ← Φ.map_comp]),
          (cokernel_π_cokernelMap Φ q h_reindex m).symm⟩
    simp only [universalClass_succ, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
    rw [← Ext.comp_assoc _ _ _ (zero_add m) rfl (zero_add (m + 1)), ih,
      Ext.comp_assoc_of_second_deg_zero, ← h_nat, ← Ext.comp_assoc_of_third_deg_zero]

/-- Given an exact additive functor `Φ`, comparison maps `q` on witnessed chains commuting with
reindexing, a map `α` with `α ≫ Φ.map (fromRelative hU)` matching `q 0` (`h₀`), and any
`β : Φ.obj F ⟶ F'`, transporting `cocycleClass hU F n y` along `Φ`, `α`, and `β` yields
`cocycleClass hU' F' n (cokernelMap Φ q h_reindex n ≫ Φ.map y ≫ β)`, where
`cokernelMap Φ q h_reindex n ≫ Φ.map y ≫ β` is the map induced on `coker(∂'_n)` by
`q n ≫ Φ.map (cokernel.π (boundary R n) ≫ y) ≫ β`. -/
lemma map_cocycleClass {C' : Type u'} [Category.{v'} C'] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w'})]
    {V' L' : C' ⥤ Type w'} {R' : Subfunctor (V' ⊗ L')} {U' : Subfunctor V'}
    (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A)
    (hU' : ∀ A : C', ∀ x ∈ U'.obj A, ∃ l : L'.obj A, (x, l) ∈ R'.obj A)
    (Φ : (C ⥤ AddCommGrpCat.{w}) ⥤ (C' ⥤ AddCommGrpCat.{w'}))
    [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    {F : C ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w'}} (β : Φ.obj F ⟶ F')
    {α : cokernel (Functor.whiskerRight U'.ι AddCommGrpCat.free) ⟶
      Φ.obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))}
    (q : ∀ m : ℕ, functor R' m ⋙ AddCommGrpCat.free ⟶
      Φ.obj (functor R m ⋙ AddCommGrpCat.free))
    (h₀ : cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free) ≫ α ≫
      Φ.map (fromRelative hU) =
      Functor.whiskerRight (functorZeroIso R').inv AddCommGrpCat.free ≫
        q 0 ≫ Φ.map (cokernel.π (boundary R 0)))
    (h_reindex : ∀ {m n : ℕ} (g : Fin m → Fin n),
      Functor.whiskerRight (reindex R' g) AddCommGrpCat.free ≫ q m =
        q n ≫ Φ.map (Functor.whiskerRight (reindex R g) AddCommGrpCat.free))
    {n : ℕ} (y : cokernel (boundary R n) ⟶ F) :
    (Ext.mk₀ α).comp (((cocycleClass hU F n y).mapExactFunctor Φ).comp (Ext.mk₀ β)
      (add_zero n)) (zero_add n) =
      cocycleClass hU' F' n (cokernelMap Φ q h_reindex n ≫ Φ.map y ≫ β) := by
  simp only [cocycleClass_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  rw [← Ext.comp_assoc_of_third_deg_zero, map_universalClass hU hU' Φ q h₀ h_reindex n,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

/-- **The connecting map on cocycle classes.** Let `0 → S.X₁ → S.X₂ → S.X₃ → 0` be a short exact
sequence of coefficients, and let the cocycle `y : coker(∂_n) ⟶ S.X₃` lift to a cochain
`c : ℤ[functor R n] ⟶ S.X₂`. If `z : coker(∂_{n+1}) ⟶ S.X₁` is the cocycle with `z ≫ S.f` induced
by `∂_n ≫ c`, then the connecting map of the sequence sends the class of `y` to the class of
`z`. -/
lemma cocycleClass_comp_extClass
    (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A)
    {S : ShortComplex (C ⥤ AddCommGrpCat.{w})} (hS : S.ShortExact) {n : ℕ}
    (y : cokernel (boundary R n) ⟶ S.X₃) (c : functor R n ⋙ AddCommGrpCat.free ⟶ S.X₂)
    (hc : cokernel.π (boundary R n) ≫ y = c ≫ S.g) (z : cokernel (boundary R (n + 1)) ⟶ S.X₁)
    (hz : cokernel.π (boundary R (n + 1)) ≫ z ≫ S.f = boundary R n ≫ c) :
    (cocycleClass hU S.X₃ n y).comp hS.extClass rfl = cocycleClass hU S.X₁ (n + 1) z := by
  -- `(z, c, y)` is a map from the sequence `coker(∂_{n+1}) → ℤ[functor R n] → coker(∂_n)` to `S`.
  have h_nat : (shortExact_boundaryFromCoker (R := R) n).extClass.comp (Ext.mk₀ z) (add_zero 1) =
      (Ext.mk₀ y).comp hS.extClass (zero_add 1) :=
    (shortExact_boundaryFromCoker (R := R) n).extClass_naturality hS
      (ShortComplex.homMk z c y ((cancel_epi (cokernel.π (boundary R (n + 1)))).mp
        (hz.trans (cokernel_π_boundaryFromCoker_assoc R n c).symm)) hc.symm)
  rw [cocycleClass_apply, cocycleClass_apply, universalClass_succ,
    Ext.comp_assoc_of_second_deg_zero, ← h_nat, Ext.comp_assoc_of_third_deg_zero]

/-- The universal class `universalClass hU n` commutes with the connecting classes of an
objectwise short exact sequence of exact functors `S` up to the sign `(-1)^n`: it is a Yoneda
product of a class of degree `0` and `n` connecting classes. -/
lemma extClass_sign_comm_universalClass {ℬ : Type*} [Category* ℬ] [Abelian ℬ] [HasExt.{t'} ℬ]
    (S : ShortComplex ((C ⥤ AddCommGrpCat.{w}) ⥤ ℬ))
    [S.X₁.Additive] [PreservesFiniteLimits S.X₁] [PreservesFiniteColimits S.X₁]
    [S.X₃.Additive] [PreservesFiniteLimits S.X₃] [PreservesFiniteColimits S.X₃]
    (hS : ∀ K, (S.map ((evaluation _ ℬ).obj K)).ShortExact)
    (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A) (n : ℕ) :
    ((universalClass hU n).mapExactFunctor S.X₃).comp (hS _).extClass rfl =
      (-1 : ℤ) ^ n • (hS _).extClass.comp ((universalClass hU n).mapExactFunctor S.X₁)
        (add_comm 1 n) := by
  induction n with
  | zero =>
    rw [pow_zero, one_zsmul]
    exact Ext.extClass_sign_comm_mk₀ S hS _
  | succ n ih =>
    exact Ext.extClass_sign_comm_comp S hS _ _ rfl ih (Ext.extClass_sign_comm_extClass S hS _)

/-- The cocycle class `cocycleClass hU F n y` commutes with the connecting classes of an
objectwise short exact sequence of exact functors `S` up to the sign `(-1)^n`. -/
lemma extClass_sign_comm_cocycleClass {ℬ : Type*} [Category* ℬ] [Abelian ℬ] [HasExt.{t'} ℬ]
    (S : ShortComplex ((C ⥤ AddCommGrpCat.{w}) ⥤ ℬ))
    [S.X₁.Additive] [PreservesFiniteLimits S.X₁] [PreservesFiniteColimits S.X₁]
    [S.X₃.Additive] [PreservesFiniteLimits S.X₃] [PreservesFiniteColimits S.X₃]
    (hS : ∀ K, (S.map ((evaluation _ ℬ).obj K)).ShortExact)
    (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A)
    (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) (y : cokernel (boundary R n) ⟶ F) :
    ((cocycleClass hU F n y).mapExactFunctor S.X₃).comp (hS F).extClass rfl =
      (-1 : ℤ) ^ n • (hS _).extClass.comp ((cocycleClass hU F n y).mapExactFunctor S.X₁)
        (add_comm 1 n) := by
  have hy := Ext.extClass_sign_comm_mk₀ S hS y
  rw [← one_zsmul (Ext.comp _ _ (add_zero 1)), ← pow_zero (-1 : ℤ)] at hy
  rw [cocycleClass_apply]
  exact Ext.extClass_sign_comm_comp S hS _ _ (add_zero n)
    (extClass_sign_comm_universalClass S hS hU n) hy

end CocycleClass

end CategoryTheory.Witnessed

namespace CategoryTheory.Functor


variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

/-- The map on `m`-witnessed points induced by `(v, v₁)` preserving the witness relations
`R' ⊆ E' ⊗ L'` and `R ⊆ E ⊗ L`. -/
def witnessedComparison (φ : C' ⥤ C) {E L : C ⥤ Type w} {E' L' : C' ⥤ Type w}
    (R : Subfunctor (E ⊗ L)) (R' : Subfunctor (E' ⊗ L'))
    (v : E' ⟶ φ ⋙ E) (v₁ : L' ⟶ φ ⋙ L)
    (hrel : ∀ (D : C') (e' : E'.obj D) (l' : L'.obj D),
      (e', l') ∈ R'.obj D → (v.app D e', v₁.app D l') ∈ R.obj (φ.obj D)) (m : ℕ) :
    Witnessed.functor R' m ⟶ φ ⋙ Witnessed.functor R m where
  app D := TypeCat.ofHom fun t ↦
    ⟨(v.app D t.val.fst, fun i ↦ v₁.app D (t.val.snd i)),
      fun i ↦ hrel D t.val.fst (t.val.snd i) (t.property i)⟩
  naturality D₁ D₂ g := by
    ext t
    refine Subtype.ext (Prod.ext ?_ (funext fun i ↦ ?_))
    · exact NatTrans.naturality_apply v g t.val.fst
    · exact NatTrans.naturality_apply v₁ g (t.val.snd i)

/-- Evaluating `witnessedComparison` on a witnessed point maps the base point by `v`. -/
lemma witnessedComparison_app_val_fst (φ : C' ⥤ C) {E L : C ⥤ Type w} {E' L' : C' ⥤ Type w}
    (R : Subfunctor (E ⊗ L)) (R' : Subfunctor (E' ⊗ L'))
    (v : E' ⟶ φ ⋙ E) (v₁ : L' ⟶ φ ⋙ L)
    (hrel : ∀ (D : C') (e' : E'.obj D) (l' : L'.obj D),
      (e', l') ∈ R'.obj D → (v.app D e', v₁.app D l') ∈ R.obj (φ.obj D))
    (m : ℕ) (D : C') (s : (Witnessed.functor R' m).obj D) :
    ((witnessedComparison φ R R' v v₁ hrel m).app D s).val.fst = v.app D s.val.fst :=
  (rfl)

/-- Evaluating `witnessedComparison` on a witnessed point maps the `i`-th witness by `v₁`. -/
lemma witnessedComparison_app_val_snd (φ : C' ⥤ C) {E L : C ⥤ Type w} {E' L' : C' ⥤ Type w}
    (R : Subfunctor (E ⊗ L)) (R' : Subfunctor (E' ⊗ L'))
    (v : E' ⟶ φ ⋙ E) (v₁ : L' ⟶ φ ⋙ L)
    (hrel : ∀ (D : C') (e' : E'.obj D) (l' : L'.obj D),
      (e', l') ∈ R'.obj D → (v.app D e', v₁.app D l') ∈ R.obj (φ.obj D))
    (m : ℕ) (D : C') (s : (Witnessed.functor R' m).obj D) (i : Fin m) :
    ((witnessedComparison φ R R' v v₁ hrel m).app D s).val.snd i = v₁.app D (s.val.snd i) :=
  (rfl)

/-- If `v₁ : L' ⟶ φ ⋙ L` is the pullback of `v : E' ⟶ φ ⋙ E` along `q : L ⟶ E` with
projection `q' : L' ⟶ E'`, then for every `m` the comparison on `m`-witnessed points for
`Subfunctor.graph q` and `Subfunctor.graph q'` is the pullback of `v` along the base-point
projections `Witnessed.fst`. -/
lemma isPullback_witnessedComparison_graph (φ : C' ⥤ C)
    {E L : C ⥤ Type w} {E' L' : C' ⥤ Type w} {v : E' ⟶ φ ⋙ E}
    {q : L ⟶ E} {q' : L' ⟶ E'} {v₁ : L' ⟶ φ ⋙ L}
    (hpbL : IsPullback v₁ q' (φ.whiskerLeft q) v) (m : ℕ) :
    IsPullback (witnessedComparison φ (Subfunctor.graph q) (Subfunctor.graph q') v v₁
        (Subfunctor.mem_graph_of_comm φ hpbL.w) m)
      (Witnessed.fst (Subfunctor.graph q') m)
      (φ.whiskerLeft (Witnessed.fst (Subfunctor.graph q) m)) v := by
  refine IsPullback.of_forall_isPullback_app fun D ↦ (Types.isPullback_iff _ _ _ _).mpr ?_
  refine ⟨ConcreteCategory.hom_ext _ _ fun s ↦ by
      simp only [types_comp_apply, Functor.whiskerLeft_app]
      rw [Witnessed.fst_app, Witnessed.fst_app, witnessedComparison_app_val_fst],
    fun s₁ s₂ ⟨h₁, h₂⟩ ↦ ?_, fun s e' hse' ↦ ?_⟩
  · simp only [Witnessed.fst_app] at h₂
    refine Subtype.ext (Prod.ext h₂ (funext fun i ↦ ?_))
    have hi : v₁.app D (s₁.val.snd i) = v₁.app D (s₂.val.snd i) := by
      have := congrArg (fun x : (Witnessed.functor (Subfunctor.graph q) m).obj
        (φ.obj D) ↦ x.val.snd i) h₁
      simpa only [witnessedComparison_app_val_snd] using this
    exact Types.ext_of_isPullback (hpbL.app D) hi
      (((Subfunctor.mem_graph_obj q' _).mp (s₁.property i)).trans
        (h₂.trans ((Subfunctor.mem_graph_obj q' _).mp (s₂.property i)).symm))
  · have hse : s.val.fst = v.app D e' :=
      (Witnessed.fst_app (Subfunctor.graph q) m (φ.obj D) s).symm.trans hse'
    choose l' hl'1 hl'2 using fun i : Fin m ↦
      Types.exists_of_isPullback (hpbL.app D) (s.val.snd i) e'
        (((Subfunctor.mem_graph_obj q _).mp (s.property i)).trans hse)
    refine ⟨⟨(e', l'), fun i ↦ (Subfunctor.mem_graph_obj q' _).mpr (hl'2 i)⟩, ?_,
      Witnessed.fst_app _ _ _ _⟩
    exact Subtype.ext (Prod.ext hse.symm (funext hl'1))

end CategoryTheory.Functor

namespace CategoryTheory.Subfunctor

open Abelian Limits MonoidalCategory TauCeti

/-- **Čech descent, up to a level.** Let `R ⊆ V × L` be a relation of functors `C ⥤ Type w` in
which every point of `V` has a witness, and let `f` be a graded family of maps on
`C ⥤ AddCommGrpCat` with the four-lemma step on short exact sequences. If `f` is bijective up to
level `r + 1` at the free abelian functor on the points of `V` with one witness, and up to level
`r` at the free abelian functor on the points with `m + 2` witnesses for every `m`, then it is
bijective up to level `r + 1` at `ℤ[V]`. The witnessed chains resolve `ℤ[V]`
(`CategoryTheory.Witnessed.shortExact_boundaryFromCoker`), and the four-lemma step climbs their
cokernels one level at a time. -/
theorem bijectiveUpTo_free_of_witnessed {C : Type u} [Category.{v} C] {V L : C ⥤ Type w}
    (R : Subfunctor (V ⊗ L)) (hR : ∀ (A : C) (x : V.obj A), ∃ l : L.obj A, (x, l) ∈ R.obj A)
    {A : (C ⥤ AddCommGrpCat.{w}) → ℕ → Type u₁} {B : (C ⥤ AddCommGrpCat.{w}) → ℕ → Type u₂}
    {f : ∀ N n, A N n → B N n}
    (hstep : ∀ {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}, S.ShortExact → ∀ {r : ℕ},
      BijectiveUpTo (f S.X₂) (r + 1) → BijectiveUpTo (f S.X₁) r → BijectiveUpTo (f S.X₃) (r + 1))
    {r : ℕ} (hW₀ : BijectiveUpTo (f (Witnessed.functor R 1 ⋙ AddCommGrpCat.free)) (r + 1))
    (hW : ∀ m, BijectiveUpTo (f (Witnessed.functor R (m + 2) ⋙ AddCommGrpCat.free)) r) :
    BijectiveUpTo (f (V ⋙ AddCommGrpCat.free)) (r + 1) := by
  -- up to every level `k ≤ r`, `f` is bijective at the cokernels of the boundaries out of `m + 2`
  -- witnesses
  have hcok (k : ℕ) (hk : k ≤ r) :
      ∀ m : ℕ, BijectiveUpTo (f (cokernel (Witnessed.boundary R (m + 2)))) k := by
    induction k with
    | zero => exact fun _ ↦ bijectiveUpTo_zero _
    | succ k ih =>
      exact fun m ↦ hstep (Witnessed.shortExact_boundaryFromCoker (R := R) (m + 2))
        ((hW m).mono hk) (ih (by omega) (m + 1))
  -- every point of `V` has a witness, so the cokernel of the boundary from two witnesses to one
  -- witness is `ℤ[V]`
  have : IsIso (Witnessed.boundaryFromCoker R 0) := Witnessed.isIso_boundaryFromCoker_zero R hR
  let e : cokernel (Witnessed.boundary R 1) ≅ V ⋙ AddCommGrpCat.free :=
    asIso (Witnessed.boundaryFromCoker R 0) ≪≫
      Functor.isoWhiskerRight (Witnessed.functorZeroIso R) AddCommGrpCat.free
  let T : ShortComplex (C ⥤ AddCommGrpCat.{w}) := ShortComplex.mk (Witnessed.boundaryFromCoker R 1)
    (cokernel.π (Witnessed.boundary R 1) ≫ e.hom) (by simp)
  have hT : T.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := ShortComplex.mk (Witnessed.boundaryFromCoker R 1)
      (cokernel.π (Witnessed.boundary R 1)) (Witnessed.boundaryFromCoker_comp_cokernel_π R 1))
      (S₂ := T) (Iso.refl _) (Iso.refl _) e (by simp [T]) (by simp [T]))
    (Witnessed.shortExact_boundaryFromCoker (R := R) 1)
  exact hstep hT hW₀ (hcok r le_rfl 0)

/-- **Čech descent.** Let `R ⊆ V × L` be a relation of functors `C ⥤ Type w` in which every point
of `V` has a witness. If a graded family of maps `f` on `C ⥤ AddCommGrpCat` satisfies the
four-lemma step on short exact sequences and is bijective in all degrees at the free abelian
functor on the points of `V` with `m + 1` witnesses (`CategoryTheory.Witnessed.functor R (m + 1)`)
for every `m`, then it is bijective in all degrees at `ℤ[V]`. -/
theorem bijective_free_of_witnessed {C : Type u} [Category.{v} C] {V L : C ⥤ Type w}
    (R : Subfunctor (V ⊗ L)) (hR : ∀ (A : C) (x : V.obj A), ∃ l : L.obj A, (x, l) ∈ R.obj A)
    {A : (C ⥤ AddCommGrpCat.{w}) → ℕ → Type u₁} {B : (C ⥤ AddCommGrpCat.{w}) → ℕ → Type u₂}
    {f : ∀ N n, A N n → B N n}
    (hstep : ∀ {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}, S.ShortExact → ∀ {r : ℕ},
      BijectiveUpTo (f S.X₂) (r + 1) → BijectiveUpTo (f S.X₁) r → BijectiveUpTo (f S.X₃) (r + 1))
    (hW : ∀ m n, Function.Bijective (f (Witnessed.functor R (m + 1) ⋙ AddCommGrpCat.free) n))
    (n : ℕ) : Function.Bijective (f (V ⋙ AddCommGrpCat.free) n) := by
  refine (forall_bijective_iff_forall_bijectiveUpTo.mpr fun r ↦ ?_) n
  cases r with
  | zero => exact bijectiveUpTo_zero _
  | succ r =>
    exact R.bijectiveUpTo_free_of_witnessed hR hstep
      (forall_bijective_iff_forall_bijectiveUpTo.mp (hW 0) (r + 1))
      fun m ↦ forall_bijective_iff_forall_bijectiveUpTo.mp (hW (m + 1)) r

end CategoryTheory.Subfunctor
