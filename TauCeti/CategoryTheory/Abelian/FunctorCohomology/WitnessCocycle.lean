/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

import Mathlib.Algebra.BigOperators.Fin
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
for each point in the image of `R` equips `CategoryTheory.Witnessed.augmentedPointwise R A` with
an extra degeneracy (`CategoryTheory.Witnessed.extraDegeneracyPointwise`), yielding exactness of
the witnessed chain complex in positive degrees
(`CategoryTheory.Witnessed.shortExact_boundaryFromCoker`).

When every point of `U : Subfunctor V` admits a witness, splicing these short exact sequences
gives a universal class `CategoryTheory.Witnessed.universalClass` in
`Extⁿ(ℤ[V] / ℤ[U], coker(∂_n))` and assigns to every cocycle `y : coker(∂_n) ⟶ F` its class
`CategoryTheory.Witnessed.cocycleClass`, which is compatible with exact additive functors once
comparison maps on witnessed chains commuting with reindexing are given
(`CategoryTheory.Witnessed.map_cocycleClass`).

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
`V` via `functorZeroIso`. -/
def augmented : SimplicialObject.Augmented (C ⥤ Type w) :=
  SimplicialObject.augment
    { obj := fun k ↦ functor R (k.unop.len + 1)
      map := fun f ↦ reindex R f.unop.toOrderHom
      map_id := fun _ ↦ reindex_id R _
      map_comp := fun _ _ ↦ (reindex_comp R _ _).symm }
    V
    (reindex R Fin.elim0 ≫ (functorZeroIso R).hom)
    (fun _ _ _ ↦ by
      simp only [reindex_comp_assoc]
      congr 2
      funext i
      exact Fin.elim0 i)

/-- The augmented simplicial object of free abelian groups on witnessed points. -/
noncomputable def augmentedFree : SimplicialObject.Augmented (C ⥤ AddCommGrpCat.{w}) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj
    ((Functor.whiskeringRight C (Type w) AddCommGrpCat.{w}).obj AddCommGrpCat.free)).obj
      (augmented R)

/-- The alternating-sum boundary map from chains with `m + 1` witnesses to chains with `m`
witnesses, defined from the augmentation in degree `0` and the alternating face map complex of
`augmentedFree R` in positive degrees. -/
noncomputable def boundary : (m : ℕ) →
    functor R (m + 1) ⋙ AddCommGrpCat.free ⟶ functor R m ⋙ AddCommGrpCat.free
  | 0 => Functor.whiskerRight (reindex R Fin.elim0) AddCommGrpCat.free
  | m + 1 => AlternatingFaceMapComplex.objD (augmentedFree R).left m

/-- Explicit alternating-sum formula for `boundary R m` in all degrees. -/
lemma boundary_eq_sum (m : ℕ) :
    boundary R m = ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.val •
      Functor.whiskerRight (reindex R j.succAbove) AddCommGrpCat.free := by
  cases m with
  | zero =>
    rw [boundary, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    congr 2
    funext i
    exact Fin.elim0 i
  | succ m =>
    rfl

/-- Consecutive boundary maps compose to zero. -/
@[reassoc (attr := simp)]
lemma boundary_comp_boundary (m : ℕ) : boundary R (m + 1) ≫ boundary R m = 0 := by
  cases m with
  | zero =>
    have hcomm := (AlternatingFaceMapComplex.ε.app (augmentedFree R)).comm 1 0
    simp only [AlternatingFaceMapComplex.ε_app_f_zero, AlternatingFaceMapComplex.ε_app_f_succ,
      zero_comp] at hcomm
    have hd1 : ((SimplicialObject.Augmented.drop ⋙
        alternatingFaceMapComplex (C ⥤ AddCommGrpCat.{w})).obj (augmentedFree R)).d 1 0 =
        boundary R 1 :=
      alternatingFaceMapComplex_obj_d (augmentedFree R).left 0
    have hε : (augmentedFree R).hom.app (op ⦋0⦌) =
        boundary R 0 ≫ Functor.whiskerRight (functorZeroIso R).hom AddCommGrpCat.free := by
      simp only [augmentedFree, augmented, SimplicialObject.Augmented.whiskering,
        SimplicialObject.Augmented.whiskeringObj, NatTrans.comp_app, Functor.whiskerRight_app,
        Functor.constComp_hom_app, Category.comp_id, SimplicialObject.augment_hom_zero,
        boundary]
      exact Functor.whiskerRight_comp (reindex R Fin.elim0) (functorZeroIso R).hom
        AddCommGrpCat.free
    rw [hd1, hε] at hcomm
    have hzero : boundary R 1 ≫ boundary R 0 ≫
        Functor.whiskerRight (functorZeroIso R).hom AddCommGrpCat.free = 0 := hcomm.symm
    exact (cancel_mono (Functor.whiskerRight (functorZeroIso R).hom AddCommGrpCat.free)).mp
      (by simpa only [Category.assoc, zero_comp] using hzero)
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
@[expose] def augmentedPointwise (A : C) : SimplicialObject.Augmented (Type w) :=
  SimplicialObject.augment
    { obj := fun k ↦ (functor R (k.unop.len + 1)).obj A
      map := fun f ↦ (reindex R f.unop.toOrderHom).app A
      map_id := fun k ↦ by rw [← NatTrans.id_app, ← reindex_id R]; rfl
      map_comp := fun f g ↦ by rw [← NatTrans.comp_app, reindex_comp]; rfl }
    { x : V.obj A // ∃ l : L.obj A, (x, l) ∈ R.obj A }
    (TypeCat.ofHom fun t ↦ ⟨t.val.fst, _, t.property 0⟩)
    (fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (by simp))

/-- Face maps of `augmentedPointwise R A` are given by `reindex` along `Fin.succAbove`. -/
@[simp]
lemma augmentedPointwise_left_δ (A : C) {n : ℕ} (i : Fin (n + 2)) :
    (augmentedPointwise R A).left.δ i = (reindex R i.succAbove).app A :=
  (rfl)

/-- Degeneracy maps of `augmentedPointwise R A` are given by `reindex` along `Fin.predAbove`. -/
@[simp]
lemma augmentedPointwise_left_σ (A : C) {n : ℕ} (i : Fin (n + 1)) :
    (augmentedPointwise R A).left.σ i = (reindex R i.predAbove).app A :=
  (rfl)

/-- Choosing a witness for each point of `V.obj A` admitting one gives an extra degeneracy on
`augmentedPointwise R A`. -/
noncomputable def extraDegeneracyPointwise (A : C) :
    SimplicialObject.Augmented.ExtraDegeneracy (augmentedPointwise R A) where
  s' := TypeCat.ofHom fun x ↦ ⟨(x.val, fun _ ↦ x.property.choose), fun _ ↦ x.property.choose_spec⟩
  s n := TypeCat.ofHom fun t ↦
    let h : ∃ l, (t.val.fst, l) ∈ R.obj A := ⟨_, t.property 0⟩
    ⟨(t.val.fst, Fin.cons h.choose t.val.snd), Fin.cases h.choose_spec t.property⟩
  s'_comp_ε := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl
  s₀_comp_δ₁ := ConcreteCategory.hom_ext _ _ fun t ↦ by
    refine Subtype.ext (Prod.ext rfl (funext fun i ↦ ?_))
    fin_cases i
    rfl
  s_comp_δ₀ n := ConcreteCategory.hom_ext _ _ fun t ↦ by
    rw [augmentedPointwise_left_δ]
    refine Subtype.ext (Prod.ext rfl (funext fun i ↦ ?_))
    let h : ∃ l, (t.val.fst, l) ∈ R.obj A := ⟨_, t.property 0⟩
    have h0 : (0 : Fin (n + 2)).succAbove i = i.succ := congrFun Fin.succAbove_zero i
    exact (congrArg (Fin.cons (α := fun _ ↦ L.obj A) h.choose t.val.snd) h0).trans
      (Fin.cons_succ _ _ i)
  s_comp_δ n i := ConcreteCategory.hom_ext _ _ fun t ↦ by
    rw [augmentedPointwise_left_δ, augmentedPointwise_left_δ]
    refine Subtype.ext (Prod.ext rfl (funext fun j ↦ ?_))
    let h : ∃ l, (t.val.fst, l) ∈ R.obj A := ⟨_, t.property 0⟩
    induction j using Fin.cases with
    | zero =>
      have h0 : i.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos i)
      exact (congrArg (Fin.cons (α := fun _ ↦ L.obj A) h.choose t.val.snd) h0).trans
        ((Fin.cons_zero (α := fun _ ↦ L.obj A) h.choose t.val.snd).trans
          (Fin.cons_zero (α := fun _ ↦ L.obj A) h.choose
            ((reindex R i.succAbove).app A t).val.snd).symm)
    | succ j =>
      have hs : i.succ.succAbove j.succ = (i.succAbove j).succ := Fin.succ_succAbove_succ i j
      exact (congrArg (Fin.cons (α := fun _ ↦ L.obj A) h.choose t.val.snd) hs).trans
        ((Fin.cons_succ (α := fun _ ↦ L.obj A) h.choose t.val.snd (i.succAbove j)).trans
          ((reindex_app_snd R i.succAbove A t j).symm.trans
            (Fin.cons_succ (α := fun _ ↦ L.obj A) h.choose
              ((reindex R i.succAbove).app A t).val.snd j).symm))
  s_comp_σ n i := ConcreteCategory.hom_ext _ _ fun t ↦ by
    rw [augmentedPointwise_left_σ, augmentedPointwise_left_σ]
    refine Subtype.ext (Prod.ext rfl (funext fun j ↦ ?_))
    let h : ∃ l, (t.val.fst, l) ∈ R.obj A := ⟨_, t.property 0⟩
    induction j using Fin.cases with
    | zero =>
      have h0 : i.succ.predAbove 0 = 0 := by simp [Fin.predAbove]
      exact (congrArg (Fin.cons (α := fun _ ↦ L.obj A) h.choose t.val.snd) h0).trans
        ((Fin.cons_zero (α := fun _ ↦ L.obj A) h.choose t.val.snd).trans
          (Fin.cons_zero (α := fun _ ↦ L.obj A) h.choose
            ((reindex R i.predAbove).app A t).val.snd).symm)
    | succ j =>
      have hs : i.succ.predAbove j.succ = (i.predAbove j).succ := by
        simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, add_lt_add_iff_right]
        split_ifs <;> apply Fin.ext <;> simp
      exact (congrArg (Fin.cons (α := fun _ ↦ L.obj A) h.choose t.val.snd) hs).trans
        ((Fin.cons_succ (α := fun _ ↦ L.obj A) h.choose t.val.snd (i.predAbove j)).trans
          ((reindex_app_snd R i.predAbove A t j).symm.trans
            (Fin.cons_succ (α := fun _ ↦ L.obj A) h.choose
              ((reindex R i.predAbove).app A t).val.snd j).symm))

open scoped Classical in
/-- Pointwise contracting homotopy map `ℤ[functor R m](A) ⟶ ℤ[functor R (m + 1)](A)` induced by
`extraDegeneracyPointwise R A`. -/
noncomputable def pointwiseContraction (A : C) : (m : ℕ) →
    (functor R m ⋙ AddCommGrpCat.free).obj A ⟶ (functor R (m + 1) ⋙ AddCommGrpCat.free).obj A
  | 0 => AddCommGrpCat.ofHom <| FreeAddCommGroup.lift fun t ↦
      if h : ∃ l, (t.val.fst, l) ∈ R.obj A then
        ((extraDegeneracyPointwise R A).map AddCommGrpCat.free).s'
          (FreeAddCommGroup.of ⟨t.val.fst, h⟩)
      else 0
  | m + 1 => ((extraDegeneracyPointwise R A).map AddCommGrpCat.free).s m

variable {R}

/-- Evaluating the boundary map on a generator `FreeAddCommGroup.of t`. -/
lemma boundary_app_of {m : ℕ} {A : C} (t : (functor R (m + 1)).obj A) :
    (boundary R m).app A (FreeAddCommGroup.of t) =
      ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.val •
        FreeAddCommGroup.of ((reindex R j.succAbove).app A t) := by
  rw [boundary_eq_sum, NatTrans.app_sum]
  let x : (functor R (m + 1) ⋙ AddCommGrpCat.free).obj A := FreeAddCommGroup.of t
  let ev : ((functor R (m + 1) ⋙ AddCommGrpCat.free).obj A ⟶
      (functor R m ⋙ AddCommGrpCat.free).obj A) →+
      (functor R m ⋙ AddCommGrpCat.free).obj A :=
    AddMonoidHom.mk' (fun f ↦ f x) (fun _ _ ↦ rfl)
  have h := map_sum ev (fun j : Fin (m + 1) ↦ ((-1 : ℤ) ^ j.val •
    Functor.whiskerRight (reindex R j.succAbove) AddCommGrpCat.free).app A) Finset.univ
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [ev, x, AddMonoidHom.mk'_apply, NatTrans.app_zsmul,
    Functor.whiskerRight_app, AddCommGrpCat.free_map]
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
  let x' : (functor R 1 ⋙ AddCommGrpCat.free).obj A := FreeAddCommGroup.of t'
  have hcond := ConcreteCategory.congr_hom
    (NatTrans.congr_app (cokernel.condition (boundary R 0)) A) x'
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hcond
  have h1 : ((cokernel.π (boundary R 0)).app A) (FreeAddCommGroup.of t) =
      (0 : (functor R 1 ⋙ AddCommGrpCat.free).obj A ⟶ (cokernel (boundary R 0)).obj A) x' := by
    simpa only [x', h0, NatTrans.app_zero] using hcond
  exact h1.trans (AddMonoidHom.zero_apply _)

/-- In degree `0`, composing the augmentation of `augmentedPointwise R A` with the extra
degeneracy section agrees with `(boundary R 0).app A ≫ pointwiseContraction R A 0`. -/
lemma boundary_zero_app_comp_pointwiseContraction (A : C) :
    (((SimplicialObject.Augmented.whiskering _ _).obj AddCommGrpCat.free).obj
      (augmentedPointwise R A)).hom.app (op ⦋0⦌) ≫
      ((extraDegeneracyPointwise R A).map AddCommGrpCat.free).s' =
      (boundary R 0).app A ≫ pointwiseContraction R A 0 := by
  let ed := (extraDegeneracyPointwise R A).map AddCommGrpCat.free
  have hhom : (((SimplicialObject.Augmented.whiskering _ _).obj AddCommGrpCat.free).obj
      (augmentedPointwise R A)).hom.app (op ⦋0⦌) =
      AddCommGrpCat.free.map ((augmentedPointwise R A).hom.app (op ⦋0⦌)) := by
    simp only [SimplicialObject.Augmented.whiskering, SimplicialObject.Augmented.whiskeringObj,
      NatTrans.comp_app, Functor.whiskerRight_app, Functor.constComp_hom_app, Category.comp_id]
  rw [hhom]
  refine AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift.symm.injective (funext fun t ↦ ?_)
  let t' : (functor R 1).obj A := t
  let x : (((SimplicialObject.Augmented.whiskering _ _).obj AddCommGrpCat.free).obj
      (augmentedPointwise R A)).left _⦋0⦌ := FreeAddCommGroup.of t
  let x' : (functor R 1 ⋙ AddCommGrpCat.free).obj A := FreeAddCommGroup.of t'
  have h_wit : ∃ l, (t'.val.fst, l) ∈ R.obj A := ⟨_, t'.property 0⟩
  have hL : (AddCommGrpCat.free.map ((augmentedPointwise R A).hom.app (op ⦋0⦌)) ≫ ed.s') x =
      ed.s' (FreeAddCommGroup.of ⟨t'.val.fst, h_wit⟩) := by
    have hmap : AddCommGrpCat.free.map ((augmentedPointwise R A).hom.app (op ⦋0⦌)) x =
        FreeAddCommGroup.of ⟨t'.val.fst, h_wit⟩ := by
      rw [AddCommGrpCat.free_map]
      exact FreeAddCommGroup.map_of_apply t
    exact (ConcreteCategory.comp_apply
      (X := AddCommGrpCat.free.obj ((augmentedPointwise R A).left _⦋0⦌))
      (Y := AddCommGrpCat.free.obj (augmentedPointwise R A).right)
      (Z := AddCommGrpCat.free.obj ((augmentedPointwise R A).left _⦋0⦌))
      (AddCommGrpCat.free.map ((augmentedPointwise R A).hom.app (op ⦋0⦌))) ed.s' x).trans
      (congrArg ed.s' hmap)
  have hR : ((boundary R 0).app A ≫ pointwiseContraction R A 0) x' =
      ed.s' (FreeAddCommGroup.of ⟨t'.val.fst, h_wit⟩) := by
    rw [ConcreteCategory.comp_apply]
    have hb0 : (boundary R 0).app A x' =
        FreeAddCommGroup.of ((reindex R Fin.elim0).app A t') := by
      rw [boundary, Functor.whiskerRight_app, AddCommGrpCat.free_map]
      exact FreeAddCommGroup.map_of_apply t'
    rw [hb0, pointwiseContraction]
    exact (FreeAddCommGroup.lift_apply_of _ _).trans (dite_eq_left h_wit)
  exact hL.trans hR.symm

/-- Pointwise contracting homotopy identity `∂_m ≫ s_m + s_{m+1} ≫ ∂_{m+1} = 𝟙` derived from
`ExtraDegeneracy.homotopyEquiv` on `extraDegeneracyPointwise R A`. -/
lemma boundary_app_comp_pointwiseContraction_add (A : C) (m : ℕ) :
    (boundary R m).app A ≫ pointwiseContraction R A m +
      pointwiseContraction R A (m + 1) ≫ (boundary R (m + 1)).app A = 𝟙 _ := by
  let ed := (extraDegeneracyPointwise R A).map AddCommGrpCat.free
  have hcomm := ed.homotopyEquiv.homotopyHomInvId.comm m
  have hd (k : ℕ) : (AlternatingFaceMapComplex.obj (SimplicialObject.Augmented.drop.obj
      (((SimplicialObject.Augmented.whiskering _ _).obj AddCommGrpCat.free).obj
        (augmentedPointwise R A)))).d (k + 1) k = (boundary R (k + 1)).app A := by
    rw [AlternatingFaceMapComplex.obj_d_eq, boundary_eq_sum, NatTrans.app_sum]
    simp only [NatTrans.app_zsmul]
    rfl
  cases m with
  | zero =>
    rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add] at hcomm
    simp only [HomologicalComplex.comp_f, SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv,
      AlternatingFaceMapComplex.ε_app_f_zero, ChainComplex.fromSingle₀Equiv_symm_apply_f_zero,
      Pi.single_eq_same, Preadditive.neg_comp, HomologicalComplex.id_f] at hcomm
    rw [hd 0, boundary_zero_app_comp_pointwiseContraction A] at hcomm
    have hcomm' : (boundary R 0).app A ≫ pointwiseContraction R A 0 =
        -(pointwiseContraction R A 1 ≫ (boundary R 1).app A) + 𝟙 _ := hcomm
    rw [hcomm']
    abel
  | succ m =>
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hcomm
    simp only [HomologicalComplex.comp_f, SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv,
      AlternatingFaceMapComplex.ε_app_f_succ, zero_comp, Pi.single_eq_same,
      Preadditive.comp_neg, Preadditive.neg_comp, HomologicalComplex.id_f] at hcomm
    rw [hd m, hd (m + 1)] at hcomm
    have hcomm' : 0 = -((boundary R (m + 1)).app A ≫ pointwiseContraction R A (m + 1)) +
        -(pointwiseContraction R A (m + 2) ≫ (boundary R (m + 2)).app A) + 𝟙 _ := hcomm
    calc
      (boundary R (m + 1)).app A ≫ pointwiseContraction R A (m + 1) +
          pointwiseContraction R A (m + 2) ≫ (boundary R (m + 2)).app A
        = (boundary R (m + 1)).app A ≫ pointwiseContraction R A (m + 1) +
            pointwiseContraction R A (m + 2) ≫ (boundary R (m + 2)).app A + 0 := (add_zero _).symm
      _ = 𝟙 _ := by rw [hcomm']; abel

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
      AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift.symm.injective (funext fun x ↦ ?_))
    have hx : (((Functor.whiskerRight U.ι AddCommGrpCat.free ≫
        Functor.whiskerRight (functorZeroIso R).inv AddCommGrpCat.free ≫
          cokernel.π (boundary R 0)).app A).hom) (FreeAddCommGroup.of x) = 0 := by
      simp only [Nat.reduceAdd, Functor.comp_obj, Subfunctor.toFunctor_obj,
        AddCommGrpCat.free_obj_coe, NatTrans.comp_app, Functor.whiskerRight_app, Subfunctor.ι_app,
        AddCommGrpCat.free_map, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
      exact cokernel_π_boundary_zero_of_exists (R := R) (hU A x.val x.property)
    exact hx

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
    simp only [universalClass, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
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
    simp only [universalClass, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
    rw [← Ext.comp_assoc _ _ _ (zero_add m) rfl (zero_add (m + 1)), ih,
      Ext.comp_assoc_of_second_deg_zero, ← h_nat, ← Ext.comp_assoc_of_third_deg_zero]

/-- Given an exact additive functor `Φ`, comparison maps `q` on witnessed chains compatible with
reindexing, and maps `α`, `β` compatible with `fromRelative`, every cocycle `y` for `R` has a
cocycle `y'` for `R'` lifting `q n ≫ Φ.map (cokernel.π (boundary R n) ≫ y) ≫ β` such that
`α ∘ Φ(cocycleClass y) ∘ β = cocycleClass y'`. -/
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
    ∃ y' : cokernel (boundary R' n) ⟶ F',
      cokernel.π (boundary R' n) ≫ y' = q n ≫ Φ.map (cokernel.π (boundary R n) ≫ y) ≫ β ∧
      (Ext.mk₀ α).comp (((cocycleClass hU F n y).mapExactFunctor Φ).comp (Ext.mk₀ β)
        (add_zero n)) (zero_add n) = cocycleClass hU' F' n y' := by
  refine ⟨cokernelMap Φ q h_reindex n ≫ Φ.map y ≫ β, ?_, ?_⟩
  · simp [Φ.map_comp]
  · simp only [cocycleClass_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    rw [← Ext.comp_assoc_of_third_deg_zero, map_universalClass hU hU' Φ q h₀ h_reindex n,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

end CocycleClass

end CategoryTheory.Witnessed
