/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Witnessed chains and cocycle classes in functor cohomology

For functors `V, L : C ⥤ Type w` and a relation `R : Subfunctor (V ⊗ L)`,
`CategoryTheory.Witnessed.functor R m` is the functor of points of `V` equipped with `m` witnesses
`(x, l₁, …, lₘ)` with each `(x, lⱼ) ∈ R`. The alternating-sum boundary maps
`CategoryTheory.Witnessed.boundary R m` form a chain complex of free abelian functors that is exact
in positive degrees (`CategoryTheory.Witnessed.shortExact_boundaryFromCoker`). When every point of
`U : Subfunctor V` admits a witness, splicing these short exact sequences gives a universal class
`CategoryTheory.Witnessed.universalClass` in `Extⁿ(ℤ[V] / ℤ[U], coker(∂_n))` and assigns to every
cocycle `y : coker(∂_n) ⟶ F` its class `CategoryTheory.Witnessed.cocycleClass`, which is natural
along exact functors (`CategoryTheory.Witnessed.map_cocycleClass`).

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Etale/BijectiveComparisons.lean` (declarations `New.Variety.witnessed`,
  `New.Variety.witnessed.reindexWitness`, `New.Variety.witnessed.boundary`,
  `New.Variety.witnessed.boundary_comp_boundary`, `New.Variety.witnessed.boundaryFromCoker`,
  `New.Variety.witnessed.noWitness`, `New.Variety.witnessed.shortExact_boundaryFromCoker`,
  `New.Variety.witnessed.universalClass`, `New.Variety.witnessed.cocycleClass`,
  `New.Variety.witnessed.map_cocycleClass`); Apache 2.0, Copyright 2026 Anthropic, PBC.
  Adapted to Mathlib's `cokernel`, `ShortComplex.ShortExact`, and `Abelian.Ext`.
-/

public section

open CategoryTheory Limits MonoidalCategory Abelian

universe t t' w w' v v' u u'

namespace CategoryTheory.Witnessed

variable {C : Type u} [Category.{v} C] {V L : C ⥤ Type w} (R : Subfunctor (V ⊗ L))

/-- The functor of points of `V` together with `m` witnesses in `L` satisfying `R`. -/
@[expose] def functor (m : ℕ) : C ⥤ Type w where
  obj A := { t : V.obj A × (Fin m → L.obj A) // ∀ i : Fin m, (t.fst, t.snd i) ∈ R.obj A }
  map f := TypeCat.ofHom fun t ↦
    ⟨(V.map f t.val.fst, fun i ↦ L.map f (t.val.snd i)), fun i ↦ R.map f (t.property i)⟩

/-- Reindex the witnesses of a point along `g : Fin m → Fin n`. -/
def reindex {m n : ℕ} (g : Fin m → Fin n) : functor R n ⟶ functor R m where
  app _ := TypeCat.ofHom fun t ↦ ⟨(t.val.fst, t.val.snd ∘ g), fun i ↦ t.property (g i)⟩

/-- The alternating-sum boundary map from chains with `m + 1` witnesses to chains with `m`
witnesses. -/
noncomputable def boundary (m : ℕ) :
    functor R (m + 1) ⋙ AddCommGrpCat.free ⟶ functor R m ⋙ AddCommGrpCat.free :=
  ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.val •
    Functor.whiskerRight (reindex R j.succAbove) AddCommGrpCat.free

/-- Consecutive boundary maps compose to zero. -/
lemma boundary_comp_boundary (m : ℕ) : boundary R (m + 1) ≫ boundary R m = 0 := by
  cases m with
  | zero =>
    rw [boundary, boundary, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_zsmul,
      Preadditive.add_comp, Preadditive.neg_comp, add_neg_eq_zero, ← Functor.whiskerRight_comp]
    congr 1
  | succ m =>
    let X : SimplicialObject (C ⥤ AddCommGrpCat.{w}) :=
      { obj := fun k ↦ functor R (k.unop.len + 1) ⋙ AddCommGrpCat.free
        map := fun f ↦ Functor.whiskerRight (reindex R f.unop.toOrderHom) AddCommGrpCat.free
        map_id := fun _ ↦ by rw [← Functor.whiskerRight_id']; congr 1
        map_comp := fun _ _ ↦ by rw [← Functor.whiskerRight_comp]; congr 1 }
    exact AlgebraicTopology.AlternatingFaceMapComplex.d_squared X m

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

/-- The natural isomorphism from points with `0` witnesses to `V` forgetting the empty tuple. -/
def noWitness : functor R 0 ≅ V :=
  NatIso.ofComponents fun A ↦
    ((Equiv.subtypeUnivEquiv fun _ ↦ nofun).trans
      (Equiv.prodUnique (V.obj A) (Fin 0 → L.obj A))).toIso

variable {R}

/-- Evaluating the boundary map on a generator `FreeAddCommGroup.of t`. -/
lemma boundary_app_of {m : ℕ} {A : C} (t : (functor R (m + 1)).obj A) :
    (boundary R m).app A (FreeAddCommGroup.of t) =
      ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.val •
        FreeAddCommGroup.of ((reindex R j.succAbove).app A t) := by
  let x : (functor R (m + 1) ⋙ AddCommGrpCat.free).obj A := FreeAddCommGroup.of t
  have hsum (s : Finset (Fin (m + 1))) :
      (∑ j ∈ s, (-1 : ℤ) ^ j.val •
        (Functor.whiskerRight (reindex R j.succAbove) AddCommGrpCat.free).app A).hom x =
        ∑ j ∈ s, (-1 : ℤ) ^ j.val •
          ((Functor.whiskerRight (reindex R j.succAbove) AddCommGrpCat.free).app A).hom x := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddCommGrpCat.hom_add,
        AddMonoidHom.add_apply, ih, AddCommGrpCat.hom_zsmul, AddMonoidHom.zsmul_apply]
  rw [boundary, NatTrans.app_sum]
  simp_rw [NatTrans.app_zsmul]
  exact (hsum Finset.univ).trans (Finset.sum_congr rfl fun _ _ ↦ rfl)

/-- A point of `V` admitting a witness maps to zero in `cokernel (boundary R 0)`. -/
lemma cokernel_π_boundary_zero_of_exists {A : C} {t : (functor R 0).obj A}
    (h : ∃ l : L.obj A, (t.val.fst, l) ∈ R.obj A) :
    (cokernel.π (boundary R 0)).app A (FreeAddCommGroup.of t) = 0 := by
  obtain ⟨l, hl⟩ := h
  let t' : (functor R 1).obj A := ⟨(t.val.fst, fun _ ↦ l), fun _ ↦ hl⟩
  let x' : (functor R 1 ⋙ AddCommGrpCat.free).obj A := FreeAddCommGroup.of t'
  have h0 : ((boundary R 0).app A).hom x' =
      (FreeAddCommGroup.of t : (functor R 0 ⋙ AddCommGrpCat.free).obj A) := by
    rw [boundary_app_of, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg FreeAddCommGroup.of
      (Subtype.ext (Prod.ext rfl (Subsingleton.elim (α := Fin 0 → L.obj A) _ _)))
  have hcond := ConcreteCategory.congr_hom
    (NatTrans.congr_app (cokernel.condition (boundary R 0)) A) x'
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, h0, NatTrans.app_zero] at hcond
  exact hcond.trans rfl

/-- The induced boundary map `boundaryFromCoker R m` is a monomorphism. -/
instance mono_boundaryFromCoker (m : ℕ) : Mono (boundaryFromCoker R m) := by
  have (A : C) : Mono ((boundaryFromCoker R m).app A) := by
    classical
    let prepend (k : ℕ) (t : (functor R k).obj A) (h : ∃ l, (t.val.fst, l) ∈ R.obj A) :
        (functor R (k + 1)).obj A :=
      ⟨(t.val.fst, Fin.cons h.choose t.val.snd), Fin.cases h.choose_spec t.property⟩
    let cHom (k : ℕ) : FreeAddCommGroup ((functor R k).obj A) →+
        FreeAddCommGroup ((functor R (k + 1)).obj A) :=
      FreeAddCommGroup.lift fun t ↦
        if h : ∃ l, (t.val.fst, l) ∈ R.obj A then FreeAddCommGroup.of (prepend k t h) else 0
    let c (k : ℕ) : (functor R k ⋙ AddCommGrpCat.free).obj A ⟶
        (functor R (k + 1) ⋙ AddCommGrpCat.free).obj A := AddCommGrpCat.ofHom (cHom k)
    have h_contr :
        (boundary R m).app A ≫ c m + c (m + 1) ≫ (boundary R (m + 1)).app A = 𝟙 _ := by
      refine AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift.symm.injective (funext fun t ↦ ?_)
      have h_wit : ∃ l, (t.val.fst, l) ∈ R.obj A := ⟨_, t.property 0⟩
      have h_zero :
          (reindex R (0 : Fin (m + 2)).succAbove).app A (prepend (m + 1) t h_wit) = t := by
        refine Subtype.ext (Prod.ext rfl (funext fun i ↦ ?_))
        have h_eq : ((reindex R (0 : Fin (m + 2)).succAbove).app A
            (prepend (m + 1) t h_wit)).val.snd i =
            Fin.cons (α := fun _ ↦ L.obj A) h_wit.choose t.val.snd
              ((0 : Fin (m + 2)).succAbove i) := rfl
        rw [h_eq, Fin.succAbove_zero, Fin.cons_succ]
      have h_succ (j : Fin (m + 1)) :
          (reindex R j.succ.succAbove).app A (prepend (m + 1) t h_wit) =
            prepend m ((reindex R j.succAbove).app A t) h_wit := by
        refine Subtype.ext (Prod.ext rfl (funext fun i ↦ ?_))
        have h_lhs : ((reindex R j.succ.succAbove).app A (prepend (m + 1) t h_wit)).val.snd i =
            Fin.cons (α := fun _ ↦ L.obj A) h_wit.choose t.val.snd (j.succ.succAbove i) := rfl
        have h_rhs : (prepend m ((reindex R j.succAbove).app A t) h_wit).val.snd i =
            Fin.cons (α := fun _ ↦ L.obj A) h_wit.choose (t.val.snd ∘ j.succAbove) i := rfl
        rw [h_lhs, h_rhs]
        refine Fin.cases (by simp) (fun a ↦ by simp) i
      have h_c1 : cHom (m + 1) (FreeAddCommGroup.of t) =
          FreeAddCommGroup.of (prepend (m + 1) t h_wit) :=
        (FreeAddCommGroup.lift_apply_of _ _).trans (dite_eq_left h_wit)
      have h_cm (j : Fin (m + 1)) :
          cHom m (FreeAddCommGroup.of ((reindex R j.succAbove).app A t)) =
            FreeAddCommGroup.of (prepend m ((reindex R j.succAbove).app A t) h_wit) :=
        (FreeAddCommGroup.lift_apply_of _ _).trans (dite_eq_left h_wit)
      let y₁ : FreeAddCommGroup ((functor R (m + 1)).obj A) :=
        cHom m ((boundary R m).app A (FreeAddCommGroup.of t))
      let y₂ : FreeAddCommGroup ((functor R (m + 1)).obj A) :=
        (boundary R (m + 1)).app A (cHom (m + 1) (FreeAddCommGroup.of t))
      have h_apply : y₁ + y₂ = FreeAddCommGroup.of t := by
        rw [add_comm y₁ y₂]
        dsimp only [y₁, y₂]
        rw [h_c1, boundary_app_of, boundary_app_of, map_sum, Fin.sum_univ_succ]
        simp only [map_zsmul, h_cm, h_zero, h_succ, Fin.val_zero, pow_zero, one_smul,
          Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul, Finset.sum_neg_distrib]
        abel
      exact h_apply
    have h_fac :
        (boundaryFromCoker R m).app A ≫ c m ≫ (cokernel.π (boundary R (m + 1))).app A = 𝟙 _ := by
      refine (cancel_epi ((cokernel.π (boundary R (m + 1))).app A)).mp ?_
      calc
        (cokernel.π (boundary R (m + 1))).app A ≫
            (boundaryFromCoker R m).app A ≫ c m ≫ (cokernel.π (boundary R (m + 1))).app A
          = (boundary R m).app A ≫ c m ≫ (cokernel.π (boundary R (m + 1))).app A := by
            rw [← Category.assoc, ← NatTrans.comp_app, cokernel_π_boundaryFromCoker]
        _ = ((boundary R m).app A ≫ c m + c (m + 1) ≫ (boundary R (m + 1)).app A) ≫
              (cokernel.π (boundary R (m + 1))).app A := by
            rw [Preadditive.add_comp, Category.assoc, Category.assoc, ← NatTrans.comp_app,
              cokernel.condition]
            simp
        _ = (cokernel.π (boundary R (m + 1))).app A ≫ 𝟙 _ := by rw [h_contr]; simp
    exact mono_of_mono_fac h_fac
  exact NatTrans.mono_of_mono_app _

/-- For every `m`, the sequence `0 ⟶ coker(∂_{m+1}) ⟶ ℤ[V_m] ⟶ coker(∂_m) ⟶ 0` is short exact. -/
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

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {U : Subfunctor V}

/-- The canonical map `ℤ[V] / ℤ[U] ⟶ coker(∂_0)` when every point of `U` admits a witness. -/
noncomputable def fromRel (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A) :
    cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) ⟶ cokernel (boundary R 0) :=
  cokernel.desc _ (Functor.whiskerRight (noWitness R).inv AddCommGrpCat.free ≫
    cokernel.π (boundary R 0)) <| by
    refine NatTrans.ext (funext fun A ↦
      AddCommGrpCat.hom_ext <| FreeAddCommGroup.lift.symm.injective (funext fun x ↦ ?_))
    let gx : (U.toFunctor ⋙ AddCommGrpCat.free).obj A := FreeAddCommGroup.of x
    have hx : ((Functor.whiskerRight U.ι AddCommGrpCat.free ≫
        Functor.whiskerRight (noWitness R).inv AddCommGrpCat.free ≫
          cokernel.π (boundary R 0)).app A).hom gx = 0 := by
      rw [NatTrans.comp_app, NatTrans.comp_app, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_comp,
        AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
      have h1 : ((Functor.whiskerRight U.ι AddCommGrpCat.free).app A).hom gx =
          (FreeAddCommGroup.of x.val : (V ⋙ AddCommGrpCat.free).obj A) := rfl
      have h2 : ((Functor.whiskerRight (noWitness R).inv AddCommGrpCat.free).app A).hom
          (FreeAddCommGroup.of x.val : (V ⋙ AddCommGrpCat.free).obj A) =
            (FreeAddCommGroup.of ((noWitness R).inv.app A x.val) :
              (functor R 0 ⋙ AddCommGrpCat.free).obj A) := rfl
      rw [h1, h2]
      exact cokernel_π_boundary_zero_of_exists (R := R) (hU A x.val x.property)
    exact hx

/-- The universal cohomology class in `Extⁿ(ℤ[V] / ℤ[U], coker(∂_n))` obtained by splicing the
short exact sequences `shortExact_boundaryFromCoker`. -/
noncomputable def universalClass (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A) :
    ∀ n : ℕ, Ext.{t} (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))
      (cokernel (boundary R n)) n
  | 0 => Ext.mk₀ (fromRel hU)
  | n + 1 => (universalClass hU n).comp (shortExact_boundaryFromCoker (R := R) n).extClass rfl

/-- The cohomology class in `Extⁿ(ℤ[V] / ℤ[U], F)` of a cocycle `y : coker(∂_n) ⟶ F`. -/
noncomputable def cocycleClass (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A)
    (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    (cokernel (boundary R n) ⟶ F) →+
      Ext.{t} (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)) F n :=
  AddMonoidHom.mk' (fun y ↦ (universalClass hU n).comp (Ext.mk₀ y) (add_zero n)) fun y₁ y₂ ↦ by
    rw [Ext.mk₀_add, Ext.comp_add]

/-- Cocycle classes are carried along exact functors. -/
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
    (h₀ : cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free) ≫ α ≫ Φ.map (fromRel hU) =
      Functor.whiskerRight (noWitness R').inv AddCommGrpCat.free ≫
        q 0 ≫ Φ.map (cokernel.π (boundary R 0)))
    (h_reindex : ∀ {m n : ℕ} (g : Fin m → Fin n),
      Functor.whiskerRight (reindex R' g) AddCommGrpCat.free ≫ q m =
        q n ≫ Φ.map (Functor.whiskerRight (reindex R g) AddCommGrpCat.free))
    {n : ℕ} (y : cokernel (boundary R n) ⟶ F) :
    ∃ y' : cokernel (boundary R' n) ⟶ F',
      cokernel.π (boundary R' n) ≫ y' = q n ≫ Φ.map (cokernel.π (boundary R n) ≫ y) ≫ β ∧
      (Ext.mk₀ α).comp (((cocycleClass hU F n y).mapExactFunctor Φ).comp (Ext.mk₀ β)
        (add_zero n)) (zero_add n) = cocycleClass hU' F' n y' := by
  have h_bd (m : ℕ) : boundary R' m ≫ q m =
      q (m + 1) ≫ Φ.map (cokernel.π (boundary R (m + 1))) ≫ Φ.map (boundaryFromCoker R m) := by
    calc
      boundary R' m ≫ q m = q (m + 1) ≫ Φ.map (boundary R m) := by
        simp only [boundary, Preadditive.sum_comp, Functor.map_sum, Preadditive.comp_sum,
          Preadditive.zsmul_comp, Functor.map_zsmul, Preadditive.comp_zsmul, h_reindex]
      _ = q (m + 1) ≫ Φ.map (cokernel.π (boundary R (m + 1))) ≫ Φ.map (boundaryFromCoker R m) := by
        rw [← Φ.map_comp, cokernel_π_boundaryFromCoker]
  let k (m : ℕ) : cokernel (boundary R' m) ⟶ Φ.obj (cokernel (boundary R m)) :=
    cokernel.desc _ (q m ≫ Φ.map (cokernel.π (boundary R m))) <| by
      rw [← Category.assoc, h_bd, Category.assoc, Category.assoc, ← Φ.map_comp,
        boundaryFromCoker_comp_cokernel_π, Φ.map_zero, comp_zero, comp_zero]
  have h_cl (m : ℕ) :
      (Ext.mk₀ α).comp ((universalClass hU m).mapExactFunctor Φ) (zero_add m) =
        (universalClass hU' m).comp (Ext.mk₀ (k m)) (add_zero m) := by
    induction m with
    | zero =>
      simp only [universalClass, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
      congr 1
      refine (cancel_epi (cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free))).mp ?_
      rw [h₀, fromRel, cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc]
    | succ m ih =>
      have hS := shortExact_boundaryFromCoker (R := R) m
      have hS' := shortExact_boundaryFromCoker (R := R') m
      have h_nat : hS'.extClass.comp (Ext.mk₀ (k (m + 1))) rfl =
          (Ext.mk₀ (k m)).comp (hS.map_of_exact Φ).extClass rfl :=
        hS'.extClass_naturality (hS.map_of_exact Φ)
          ⟨k (m + 1), q m, k m, (cancel_epi (cokernel.π _)).mp (by simp [k, h_bd]),
            (cokernel.π_desc _ _ _).symm⟩
      simp only [universalClass, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
      rw [← Ext.comp_assoc _ _ _ (zero_add m) rfl (zero_add (m + 1)), ih,
        Ext.comp_assoc_of_second_deg_zero, ← h_nat, ← Ext.comp_assoc_of_third_deg_zero]
  refine ⟨k n ≫ Φ.map y ≫ β, ?_, ?_⟩
  · simp [k, Φ.map_comp]
  · simp only [cocycleClass, AddMonoidHom.mk'_apply, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    rw [← Ext.comp_assoc_of_third_deg_zero, h_cl n, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀]

end CocycleClass

end CategoryTheory.Witnessed
