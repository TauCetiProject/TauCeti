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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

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
of the induced morphism on `coker(∂'_n)`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Etale/BijectiveComparisons.lean` (declarations `New.Variety.witnessed`,
  `New.Variety.witnessed.reindexWitness`, `New.Variety.witnessed.boundary`,
  `New.Variety.witnessed.boundary_comp_boundary`, `New.Variety.witnessed.boundaryFromCoker`,
  `New.Variety.witnessed.noWitness`, `New.Variety.witnessed.shortExact_boundaryFromCoker`,
  `New.Variety.witnessed.universalClass`, `New.Variety.witnessed.cocycleClass`,
  `New.Variety.witnessed.map_cocycleClass`); Apache 2.0, Copyright 2026 Anthropic, PBC.
  Adapted to Mathlib's `SimplicialObject.Augmented`, `ExtraDegeneracy`, `cokernel`,
  `ShortComplex.ShortExact`, and `Abelian.Ext`.
-/

public section

open CategoryTheory Limits MonoidalCategory Abelian Opposite AlgebraicTopology
open scoped Simplicial

universe t t' w w' v v' u u'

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
@[simp]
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
subtype of points of `V.obj A` that admit a witness in `L.obj A`. -/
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
    (AlternatingFaceMapComplex.obj (SimplicialObject.Augmented.drop.obj
      (((SimplicialObject.Augmented.whiskering (Type w) AddCommGrpCat.{w}).obj
        AddCommGrpCat.free).obj (augmentedPointwise R A)))).d (k + 1) k =
      (boundary R (k + 1)).app A := by
  rw [AlternatingFaceMapComplex.obj_d_eq, boundary_eq_sum, NatTrans.app_sum]
  simp only [NatTrans.app_zsmul, Functor.whiskerRight_app]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  -- `drop.obj ((whiskering free).obj X)` is `X.left ⋙ free`, so `δ j` is `free.map (X.left.δ j)`.
  have hδ : (SimplicialObject.Augmented.drop.obj
      (((SimplicialObject.Augmented.whiskering (Type w) AddCommGrpCat.{w}).obj
        AddCommGrpCat.free).obj (augmentedPointwise R A))).δ j =
      AddCommGrpCat.free.map ((augmentedPointwise R A).left.δ j) := by
    simp [SimplicialObject.Augmented.drop_obj, SimplicialObject.Augmented.whiskering,
      SimplicialObject.whiskering_obj_obj_δ]
  exact congrArg ((-1 : ℤ) ^ j.val • ·) (hδ.trans (congrArg AddCommGrpCat.free.map
    (augmentedPointwise_left_δ R A j)))

variable {R}

/-- Evaluating the boundary map on a generator `FreeAddCommGroup.of t`. -/
lemma boundary_app_of {m : ℕ} {A : C} (t : (functor R (m + 1)).obj A) :
    (boundary R m).app A (FreeAddCommGroup.of t) =
      ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.val •
        FreeAddCommGroup.of ((reindex R j.succAbove).app A t) := by
  rw [boundary_eq_sum, NatTrans.app_sum]
  have hsum := map_sum
    ((AddMonoidHom.eval (M := (functor R (m + 1) ⋙ AddCommGrpCat.free).obj A)
        (N := (functor R m ⋙ AddCommGrpCat.free).obj A) (FreeAddCommGroup.of t)).comp
      AddCommGrpCat.homAddEquiv.toAddMonoidHom)
    (fun j : Fin (m + 1) ↦ ((-1 : ℤ) ^ j.val •
      Functor.whiskerRight (reindex R j.succAbove) AddCommGrpCat.free).app A) Finset.univ
  refine hsum.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, AddMonoidHom.eval,
    AddCommGrpCat.homAddEquiv_apply, NatTrans.app_zsmul, Functor.whiskerRight_app,
    AddCommGrpCat.free_map]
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
  refine AddCommGrpCat.hom_ext (FreeAddCommGroup.lift.symm.injective (funext fun t ↦ ?_))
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

/-- Degree-`0` homotopy identity extracted from `ExtraDegeneracy.homotopyEquiv`. -/
private lemma extraDegeneracy_homotopy_zero {X : SimplicialObject.Augmented AddCommGrpCat.{w}}
    (ed : SimplicialObject.Augmented.ExtraDegeneracy X) :
    let K := AlternatingFaceMapComplex.obj (SimplicialObject.Augmented.drop.obj X)
    (X.hom.app (op ⦋0⦌) ≫ ed.s' : K.X 0 ⟶ K.X 0) =
      -((ed.s 0 ≫ K.d 1 0 : K.X 0 ⟶ K.X 0)) + 𝟙 (K.X 0) := by
  have hcomm := ed.homotopyEquiv.homotopyHomInvId.comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add] at hcomm
  simpa only [HomologicalComplex.comp_f, SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv,
    AlternatingFaceMapComplex.ε_app_f_zero, ChainComplex.fromSingle₀Equiv_symm_apply_f_zero,
    Pi.single_eq_same, Preadditive.neg_comp, HomologicalComplex.id_f] using hcomm

/-- Positive-degree homotopy identity extracted from `ExtraDegeneracy.homotopyEquiv`. -/
private lemma extraDegeneracy_homotopy_succ {X : SimplicialObject.Augmented AddCommGrpCat.{w}}
    (ed : SimplicialObject.Augmented.ExtraDegeneracy X) (m : ℕ) :
    let K := AlternatingFaceMapComplex.obj (SimplicialObject.Augmented.drop.obj X)
    (0 : K.X (m + 1) ⟶ K.X (m + 1)) =
      -((K.d (m + 1) m ≫ ed.s m : K.X (m + 1) ⟶ K.X (m + 1))) +
        -((ed.s (m + 1) ≫ K.d (m + 2) (m + 1) : K.X (m + 1) ⟶ K.X (m + 1))) +
        𝟙 (K.X (m + 1)) := by
  have hcomm := ed.homotopyEquiv.homotopyHomInvId.comm (m + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hcomm
  simpa only [HomologicalComplex.comp_f, SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv,
    AlternatingFaceMapComplex.ε_app_f_succ, zero_comp, Pi.single_eq_same,
    Preadditive.comp_neg, Preadditive.neg_comp, HomologicalComplex.id_f] using hcomm

/-- `pointwiseContraction R A` is a contracting homotopy of the witnessed chain complex at `A`:
`∂_m ≫ s_m + s_{m+1} ≫ ∂_{m+1} = 𝟙`. -/
private lemma boundary_app_comp_pointwiseContraction_add (A : C) (m : ℕ) :
    (boundary R m).app A ≫ pointwiseContraction R A m +
      pointwiseContraction R A (m + 1) ≫ (boundary R (m + 1)).app A = 𝟙 _ := by
  let ed := (extraDegeneracyPointwise R A).map AddCommGrpCat.free
  cases m with
  | zero =>
    have hcomm : ((boundary R 0).app A ≫ pointwiseContraction R A 0 :
        (functor R (0 + 1) ⋙ AddCommGrpCat.free).obj A ⟶ _) =
        -(pointwiseContraction R A 1 ≫ (boundary R 1).app A) + 𝟙 _ := by
      have h := extraDegeneracy_homotopy_zero ed
      dsimp only at h
      rwa [alternatingFaceMapComplex_pointwise_d R A 0, ← pointwiseContraction_succ R A 0,
        boundary_zero_app_comp_pointwiseContraction A] at h
    rw [hcomm]
    abel
  | succ m =>
    have hcomm : (0 : (functor R (m + 1 + 1) ⋙ AddCommGrpCat.free).obj A ⟶ _) =
        -((boundary R (m + 1)).app A ≫ pointwiseContraction R A (m + 1)) +
          -(pointwiseContraction R A (m + 2) ≫ (boundary R (m + 2)).app A) + 𝟙 _ := by
      have h := extraDegeneracy_homotopy_succ ed m
      dsimp only at h
      rwa [alternatingFaceMapComplex_pointwise_d R A m,
        alternatingFaceMapComplex_pointwise_d R A (m + 1),
        ← pointwiseContraction_succ R A m, ← pointwiseContraction_succ R A (m + 1)] at h
    calc
      (boundary R (m + 1)).app A ≫ pointwiseContraction R A (m + 1) +
          pointwiseContraction R A (m + 2) ≫ (boundary R (m + 2)).app A
        = (boundary R (m + 1)).app A ≫ pointwiseContraction R A (m + 1) +
            pointwiseContraction R A (m + 2) ≫ (boundary R (m + 2)).app A + 0 := by abel
      _ = 𝟙 _ := by rw [hcomm]; abel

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

/-- The canonical map `ℤ[V] / ℤ[U] ⟶ coker(∂_0)` when every point of `U` admits a witness. -/
noncomputable def fromRelative
    (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A) :
    cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) ⟶ cokernel (boundary R 0) :=
  cokernel.desc _ (Functor.whiskerRight (functorZeroIso R).inv AddCommGrpCat.free ≫
    cokernel.π (boundary R 0)) <| by
    refine NatTrans.ext (funext fun A ↦
      AddCommGrpCat.hom_ext (FreeAddCommGroup.lift.symm.injective (funext fun x ↦ ?_)))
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

end CocycleClass

end CategoryTheory.Witnessed
