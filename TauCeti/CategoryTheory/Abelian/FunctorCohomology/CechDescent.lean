/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.Logic.Function.BijectiveUpTo

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Subfunctor.Equalizer
import TauCeti.Algebra.Exact.LongSequence
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.Corepresentable
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle

/-!
# Čech descent, fibre criteria and universal points for functor cohomology

This file proves Čech descent for graded families of maps on functor categories and deduces
fibrewise and universal-point criteria for `Ext` comparison maps between functor cohomology
theories to be bijective in every degree.

## Main definitions

* `CategoryTheory.cechPower`: the `(m + 1)`-fold fibre power of a morphism `p : E ⟶ Y` of
  `Type`-valued functors, with projections `CategoryTheory.cechPowerProj`
  (`CategoryTheory.cechPowerProj_app`), degree-`0` identification
  `CategoryTheory.cechPowerZeroIso`, and functoriality `CategoryTheory.cechPowerMap`
  (`CategoryTheory.cechPowerMap_app_val`).
* `CategoryTheory.Functor.IsUniversalPoint` and `CategoryTheory.Functor.HasUniversalPoints`:
  universal points over `Y` for a morphism `u : Y' ⟶ φ ⋙ Y` and a comparison `(φ, β)` from `F`
  to `F'`, representing the fibres of `u` with matching coefficients.
* `CategoryTheory.Functor.Subfunctor.whiskerLeft` and
  `CategoryTheory.Functor.Subfunctor.fromPreimageWhiskerLeft`: restriction of a subfunctor along
  `φ` and restriction of `u : Y' ⟶ φ ⋙ Y` over a subfunctor of `Y`.

## Main results

* `CategoryTheory.Abelian.bijectiveUpTo_free_range_of_cech` and
  `CategoryTheory.Abelian.bijective_free_range_of_cech`: Čech descent for any graded family of
  maps on `D ⥤ AddCommGrpCat` satisfying the four-lemma step on short exact sequences.
* `CategoryTheory.Functor.extComparison_bijectiveUpTo_of_shortExact` and
  `CategoryTheory.Functor.bijectiveUpTo_extComparison_of_cech`: the four-lemma step and Čech
  descent step for `extComparison` along covers.
* `CategoryTheory.Functor.isExtComparisonBijective_of_fibres`: bijectivity of a comparison along
  a pull-back of `u : Y' ⟶ φ ⋙ Y` along `t : E ⟶ Y` follows from bijectivity on the fibres of
  `u` over all points `t(x)` of `Y`.
* `CategoryTheory.Functor.HasUniversalPoints.isExtComparisonBijective_of_isPullback`,
  `CategoryTheory.Functor.HasUniversalPoints.isExtComparisonBijective`,
  `CategoryTheory.Functor.HasUniversalPoints.isExtComparisonBijective_subfunctor`, and
  `CategoryTheory.Functor.HasUniversalPoints.isExtEquivFor_subfunctor_iff`: universal points
  imply bijectivity of the comparison along `u`, along every pull-back of `u`, and over every
  subfunctor of `Y`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/Etale/BijectiveComparisons.lean` (`New.Variety.cech_descent_step`,
`New.Variety.Devissage.allBijective_freeAb_range_of_cech`,
`New.Variety.Comparison.bijectiveUpTo_of_cech_pred`,
`New.Variety.Comparison.isBijective_of_fibers`, `New.Variety.Comparison.IsUnivPoint`,
`New.Variety.Comparison.HasUniversalPoints`,
`New.Variety.Comparison.HasUniversalPoints.isBijective_of_isPullback`,
`New.Variety.Comparison.HasUniversalPoints.isBijective`,
`New.Variety.Comparison.HasUniversalPoints.isBijective_subfunctor`,
`New.Variety.Comparison.HasUniversalPoints.isCohomEquiv_incl_iff`), generalized to arbitrary
universes and expressed via Mathlib's `Abelian.Ext`, `Limits.pullback`, `uliftCoyoneda`, and
`CategoryTheory.Witnessed`.
-/

public section

open CategoryTheory Limits Abelian MonoidalCategory TauCeti

universe t t' w v u v' u' u₁ u₂

namespace CategoryTheory

/-! ### Fibre powers -/

section CechPower

variable {D : Type u} [Category.{v} D] {D' : Type u'} [Category.{v'} D']
  {E Y : D ⥤ Type w} {E' Y' : D' ⥤ Type w}

/-- The `(m + 1)`-fold fibre power of a morphism `p : E ⟶ Y` of `Type`-valued functors. -/
@[expose]
def cechPower (p : E ⟶ Y) (m : ℕ) : D ⥤ Type w where
  obj A := { x : Fin (m + 1) → E.obj A // ∀ i j : Fin (m + 1), p.app A (x i) = p.app A (x j) }
  map f := TypeCat.ofHom fun x ↦
    ⟨fun i ↦ E.map f (x.val i), fun i j ↦ by
      rw [NatTrans.naturality_apply p f (x.val i), NatTrans.naturality_apply p f (x.val j),
        x.property i j]⟩

/-- The `i`-th projection from the `(m + 1)`-fold fibre power `cechPower p m` to `E`. -/
def cechPowerProj (p : E ⟶ Y) (m : ℕ) (i : Fin (m + 1)) : cechPower p m ⟶ E where
  app _ := TypeCat.ofHom fun x ↦ x.val i

@[simp]
lemma cechPowerProj_app (p : E ⟶ Y) (m : ℕ) (i : Fin (m + 1)) (A : D)
    (x : (cechPower p m).obj A) :
    (cechPowerProj p m i).app A x = x.val i := by
  rfl

/-- The `1`-fold fibre power `cechPower p 0` is isomorphic to `E` via its unique projection. -/
def cechPowerZeroIso (p : E ⟶ Y) : cechPower p 0 ≅ E :=
  NatIso.ofComponents fun A ↦ Equiv.toIso
    { toFun := fun x ↦ x.val 0
      invFun := fun y ↦ ⟨fun _ ↦ y, fun _ _ ↦ rfl⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
      right_inv := fun _ ↦ rfl }

/-- Induced map on `(m + 1)`-fold fibre powers from a commuting square
`p' ≫ u = v ≫ φ.whiskerLeft p`. -/
def cechPowerMap {φ : D' ⥤ D} {p : E ⟶ Y} {p' : E' ⟶ Y'} {u : Y' ⟶ φ ⋙ Y} {v : E' ⟶ φ ⋙ E}
    (w : p' ≫ u = v ≫ φ.whiskerLeft p) (m : ℕ) :
    cechPower p' m ⟶ φ ⋙ cechPower p m where
  app B := TypeCat.ofHom fun x ↦
    ⟨fun i ↦ v.app B (x.val i), fun i j ↦ by
      have hi := congrArg (fun g ↦ g.app B (x.val i)) w
      have hj := congrArg (fun g ↦ g.app B (x.val j)) w
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app, ConcreteCategory.comp_apply] at hi hj
      rw [← hi, ← hj, x.property i j]⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (funext fun i ↦
    NatTrans.naturality_apply v f (x.val i))

@[simp]
lemma cechPowerMap_app_val {φ : D' ⥤ D} {p : E ⟶ Y} {p' : E' ⟶ Y'} {u : Y' ⟶ φ ⋙ Y}
    {v : E' ⟶ φ ⋙ E} (w : p' ≫ u = v ≫ φ.whiskerLeft p) (m : ℕ) (B : D')
    (x : (cechPower p' m).obj B) (i : Fin (m + 1)) :
    ((cechPowerMap w m).app B x).val i = v.app B (x.val i) := by
  rfl

/-- Helper for commuting squares of `AddCommGrpCat.free`-whiskered comparison maps. -/
private lemma whiskerRight_free_comm {φ : D' ⥤ D} {M N : D ⥤ Type w} {M' N' : D' ⥤ Type w}
    {a : N' ⟶ φ ⋙ N} {b : M' ⟶ φ ⋙ M} {γ : M ⟶ N} {a' : M' ⟶ N'}
    (h : a' ≫ a = b ≫ φ.whiskerLeft γ) :
    Functor.whiskerRight a' AddCommGrpCat.free ≫
        (Functor.whiskerRight a AddCommGrpCat.free ≫
          (Functor.associator φ N AddCommGrpCat.free).hom) =
      (Functor.whiskerRight b AddCommGrpCat.free ≫
          (Functor.associator φ M AddCommGrpCat.free).hom) ≫
        φ.whiskerLeft (Functor.whiskerRight γ AddCommGrpCat.free) := by
  rw [← Category.assoc, ← Functor.whiskerRight_comp, h, Functor.whiskerRight_comp, Category.assoc]
  rfl

/-- The relation on `range p × E` pairing a point in the image of `p` with its preimages in `E`. -/
private def cechRelation (p : E ⟶ Y) : Subfunctor ((Subfunctor.range p).toFunctor ⊗ E) where
  obj A := { pair : (Subfunctor.range p).obj A × E.obj A | p.app A pair.snd = pair.fst.val }
  map f pair h := by
    suffices p.app _ (E.map f pair.snd) = Y.map f pair.fst.val from this
    exact (NatTrans.naturality_apply p f pair.snd).trans (congrArg (Y.map f) h)

/-- Points of `range p` with `m + 1` witnesses in `E` form the `(m + 1)`-fold fibre power
`cechPower p m`. -/
private def witnessedCechIso (p : E ⟶ Y) (m : ℕ) :
    Witnessed.functor (cechRelation p) (m + 1) ≅ cechPower p m :=
  NatIso.ofComponents fun A ↦ Equiv.toIso
    { toFun := fun t ↦ ⟨t.val.snd, fun i j ↦ (t.property i).trans (t.property j).symm⟩
      invFun := fun x ↦ ⟨(⟨p.app A (x.val 0), x.val 0, rfl⟩, x.val), fun i ↦ x.property i 0⟩
      left_inv := fun t ↦ Subtype.ext (Prod.ext (Subtype.ext (t.property 0)) rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Every point of `range p` has a witness in `E`, so `cokernel.π (boundary (cechRelation p) 0)`
is zero. -/
private lemma cokernel_π_boundary_zero_cechRelation (p : E ⟶ Y) :
    cokernel.π (Witnessed.boundary (cechRelation p) 0) = 0 := by
  refine NatTrans.ext (funext fun A ↦
    AddCommGrpCat.hom_ext (FreeAddCommGroup.lift_ext _ _ fun t ↦ ?_))
  obtain ⟨x, hx⟩ := t.val.fst.property
  exact Witnessed.cokernel_π_boundary_zero_of_exists (R := cechRelation p) ⟨x, hx⟩

/-- Since `cokernel (boundary (cechRelation p) 0)` is zero, `boundaryFromCoker (cechRelation p) 0`
is an isomorphism onto `ℤ[Witnessed.functor (cechRelation p) 0]`. -/
private lemma isIso_boundaryFromCoker_zero_cechRelation (p : E ⟶ Y) :
    IsIso (Witnessed.boundaryFromCoker (cechRelation p) 0) :=
  (Witnessed.shortExact_boundaryFromCoker (R := cechRelation p) 0).isIso_f_iff.mpr
    (IsZero.of_epi_eq_zero _ (cokernel_π_boundary_zero_cechRelation p))

/-- The map of witnessed functors induced by a commuting square `p' ≫ u = v ≫ φ.whiskerLeft p`. -/
private def cechWitnessedMap {φ : D' ⥤ D} {p : E ⟶ Y} {p' : E' ⟶ Y'}
    {u : Y' ⟶ φ ⋙ Y} {v : E' ⟶ φ ⋙ E} (w : p' ≫ u = v ≫ φ.whiskerLeft p) (m : ℕ) :
    Witnessed.functor (cechRelation p') m ⟶ φ ⋙ Witnessed.functor (cechRelation p) m where
  app B := TypeCat.ofHom fun t ↦
    ⟨(⟨u.app B t.val.fst.val, by
        obtain ⟨x, hx⟩ := t.val.fst.property
        refine ⟨v.app B x, ?_⟩
        have h := congrArg (fun g ↦ g.app B x) w
        simp only [NatTrans.comp_app, Functor.whiskerLeft_app, ConcreteCategory.comp_apply] at h
        rw [← h, hx]⟩,
      fun i ↦ v.app B (t.val.snd i)),
      fun i ↦ by
        have h := congrArg (fun g ↦ g.app B (t.val.snd i)) w
        simp only [NatTrans.comp_app, Functor.whiskerLeft_app, ConcreteCategory.comp_apply] at h
        exact h.symm.trans (congrArg (u.app B) (t.property i))⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun t ↦
    Subtype.ext (Prod.ext (Subtype.ext (NatTrans.naturality_apply u f t.val.fst.val))
      (funext fun i ↦ NatTrans.naturality_apply v f (t.val.snd i)))

@[simp]
private lemma cechWitnessedMap_app_fst_val {φ : D' ⥤ D} {p : E ⟶ Y} {p' : E' ⟶ Y'}
    {u : Y' ⟶ φ ⋙ Y} {v : E' ⟶ φ ⋙ E} (w : p' ≫ u = v ≫ φ.whiskerLeft p) (m : ℕ) (B : D')
    (t : (Witnessed.functor (cechRelation p') m).obj B) :
    (((cechWitnessedMap w m).app B t).val.fst).val = u.app B t.val.fst.val :=
  rfl

@[simp]
private lemma cechWitnessedMap_app_snd {φ : D' ⥤ D} {p : E ⟶ Y} {p' : E' ⟶ Y'}
    {u : Y' ⟶ φ ⋙ Y} {v : E' ⟶ φ ⋙ E} (w : p' ≫ u = v ≫ φ.whiskerLeft p) (m : ℕ) (B : D')
    (t : (Witnessed.functor (cechRelation p') m).obj B) (i : Fin m) :
    ((cechWitnessedMap w m).app B t).val.snd i = v.app B (t.val.snd i) :=
  rfl

/-- Free-abelian comparison map on witnessed chains induced by `p' ≫ u = v ≫ φ.whiskerLeft p`. -/
private def cechWitnessedFreeMap {φ : D' ⥤ D} {p : E ⟶ Y} {p' : E' ⟶ Y'}
    {u : Y' ⟶ φ ⋙ Y} {v : E' ⟶ φ ⋙ E} (w : p' ≫ u = v ≫ φ.whiskerLeft p) (m : ℕ) :
    Witnessed.functor (cechRelation p') m ⋙ AddCommGrpCat.free ⟶
      φ ⋙ (Witnessed.functor (cechRelation p) m ⋙ AddCommGrpCat.free) :=
  Functor.whiskerRight (cechWitnessedMap w m) AddCommGrpCat.free ≫
    (Functor.associator φ (Witnessed.functor (cechRelation p) m) AddCommGrpCat.free).hom

private lemma boundary_comp_cechWitnessedFreeMap {φ : D' ⥤ D} {p : E ⟶ Y} {p' : E' ⟶ Y'}
    {u : Y' ⟶ φ ⋙ Y} {v : E' ⟶ φ ⋙ E} (w : p' ≫ u = v ≫ φ.whiskerLeft p) (m : ℕ) :
    Witnessed.boundary (cechRelation p') m ≫ cechWitnessedFreeMap w m =
      cechWitnessedFreeMap w (m + 1) ≫
        φ.whiskerLeft (Witnessed.boundary (cechRelation p) m) :=
  Witnessed.boundary_comp_of_reindex ((Functor.whiskeringLeft D' D AddCommGrpCat.{w}).obj φ)
    (cechWitnessedFreeMap w) (fun g ↦ whiskerRight_free_comm <|
      NatTrans.ext (funext fun B ↦ ConcreteCategory.hom_ext _ _ fun t ↦
        Subtype.ext (Prod.ext
          (Subtype.ext (by
            simp only [NatTrans.comp_app, Functor.whiskerLeft_app, ConcreteCategory.comp_apply]
            rw [cechWitnessedMap_app_fst_val, Witnessed.reindex_app_fst, Witnessed.reindex_app_fst,
              cechWitnessedMap_app_fst_val]))
          (funext fun i ↦ by
            simp only [NatTrans.comp_app, Functor.whiskerLeft_app, ConcreteCategory.comp_apply]
            rw [cechWitnessedMap_app_snd, Witnessed.reindex_app_snd, Witnessed.reindex_app_snd,
              cechWitnessedMap_app_snd])))) m

end CechPower

/-! ### Abstract Čech descent -/

namespace Abelian

variable {D : Type u} [Category.{v} D] {E Y : D ⥤ Type w}
  {A : (D ⥤ AddCommGrpCat.{w}) → ℕ → Type u₁} {B : (D ⥤ AddCommGrpCat.{w}) → ℕ → Type u₂}
  {f : ∀ N n, A N n → B N n}

/-- Transporting the four-lemma step across isomorphisms on the middle and right terms of
`Witnessed.shortExact_boundaryFromCoker`. -/
private lemma bijectiveUpTo_of_iso_witnessed_shortExact
    (hstep : ∀ {S : ShortComplex (D ⥤ AddCommGrpCat.{w})}, S.ShortExact → ∀ {r : ℕ},
      BijectiveUpTo (f S.X₂) r → BijectiveUpTo (f S.X₁) (r - 1) → BijectiveUpTo (f S.X₃) r)
    {V L : D ⥤ Type w} {R : Subfunctor (V ⊗ L)} {m k : ℕ} {P K : D ⥤ AddCommGrpCat.{w}}
    (eP : Witnessed.functor R m ⋙ AddCommGrpCat.free ≅ P)
    (eK : cokernel (Witnessed.boundary R m) ≅ K)
    (hP : BijectiveUpTo (f P) k)
    (hker : BijectiveUpTo (f (cokernel (Witnessed.boundary R (m + 1)))) (k - 1)) :
    BijectiveUpTo (f K) k := by
  have hw : (Witnessed.boundaryFromCoker R m ≫ eP.hom) ≫
      (eP.inv ≫ cokernel.π (Witnessed.boundary R m) ≫ eK.hom) = 0 := by
    simp [Witnessed.boundaryFromCoker_comp_cokernel_π_assoc]
  let S₀ := ShortComplex.mk (Witnessed.boundaryFromCoker R m) (cokernel.π (Witnessed.boundary R m))
    (Witnessed.boundaryFromCoker_comp_cokernel_π R m)
  let S' := ShortComplex.mk (Witnessed.boundaryFromCoker R m ≫ eP.hom)
    (eP.inv ≫ cokernel.π (Witnessed.boundary R m) ≫ eK.hom) hw
  have hS' : S'.ShortExact :=
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := S₀) (S₂ := S') (Iso.refl _) eP eK (by simp [S₀, S'])
        (by simp [S₀, S']))
      (Witnessed.shortExact_boundaryFromCoker (R := R) m)
  exact hstep hS' hP hker

/-- **Čech descent step.** Let `f` be a graded family of maps on `D ⥤ AddCommGrpCat` satisfying
the four-lemma step on short exact sequences. If `f` satisfies `BijectiveUpTo · r` on `ℤ[E]` and
`BijectiveUpTo · (r - 1)` on `ℤ[cechPower p m]` for every `m : ℕ`, then `f` satisfies
`BijectiveUpTo · r` on `ℤ[Subfunctor.range p]`. -/
theorem bijectiveUpTo_free_range_of_cech (p : E ⟶ Y)
    (hstep : ∀ {S : ShortComplex (D ⥤ AddCommGrpCat.{w})}, S.ShortExact → ∀ {r : ℕ},
      BijectiveUpTo (f S.X₂) r → BijectiveUpTo (f S.X₁) (r - 1) → BijectiveUpTo (f S.X₃) r)
    {r : ℕ} (hE : BijectiveUpTo (f (E ⋙ AddCommGrpCat.free)) r)
    (hcech : ∀ m : ℕ, BijectiveUpTo (f (cechPower p m ⋙ AddCommGrpCat.free)) (r - 1)) :
    BijectiveUpTo (f ((Subfunctor.range p).toFunctor ⋙ AddCommGrpCat.free)) r := by
  let R := cechRelation p
  have h_cok (k : ℕ) (hk : ∀ m : ℕ, BijectiveUpTo (f (cechPower p m ⋙ AddCommGrpCat.free)) k)
      (m : ℕ) : BijectiveUpTo (f (cokernel (Witnessed.boundary R (m + 2)))) k := by
    induction k generalizing m with
    | zero => exact bijectiveUpTo_zero _
    | succ k ih =>
      exact bijectiveUpTo_of_iso_witnessed_shortExact hstep
        (Functor.isoWhiskerRight (witnessedCechIso p (m + 1)) AddCommGrpCat.free) (Iso.refl _)
        (hk (m + 1)) (ih (fun j ↦ (hk j).mono (Nat.le_succ k)) (m + 1))
  have : IsIso (Witnessed.boundaryFromCoker R 0) := isIso_boundaryFromCoker_zero_cechRelation p
  exact bijectiveUpTo_of_iso_witnessed_shortExact hstep
    (Functor.isoWhiskerRight (witnessedCechIso p 0 ≪≫ cechPowerZeroIso p) AddCommGrpCat.free)
    (asIso (Witnessed.boundaryFromCoker R 0) ≪≫
      Functor.isoWhiskerRight (Witnessed.functorZeroIso R) AddCommGrpCat.free)
    hE (h_cok (r - 1) hcech 0)

/-- **Čech descent.** Let `f` be a graded family of maps on `D ⥤ AddCommGrpCat` satisfying the
four-lemma step on short exact sequences. If `f` is bijective in all degrees on `ℤ[cechPower p m]`
for every `m : ℕ`, then `f` is bijective in all degrees on `ℤ[Subfunctor.range p]`. -/
theorem bijective_free_range_of_cech (p : E ⟶ Y)
    (hstep : ∀ {S : ShortComplex (D ⥤ AddCommGrpCat.{w})}, S.ShortExact → ∀ {r : ℕ},
      BijectiveUpTo (f S.X₂) r → BijectiveUpTo (f S.X₁) (r - 1) → BijectiveUpTo (f S.X₃) r)
    (hcech : ∀ (m n : ℕ), Function.Bijective (f (cechPower p m ⋙ AddCommGrpCat.free) n)) :
    ∀ n : ℕ, Function.Bijective (f ((Subfunctor.range p).toFunctor ⋙ AddCommGrpCat.free) n) := by
  refine forall_bijective_iff_forall_bijectiveUpTo.mpr fun r ↦ ?_
  let R := cechRelation p
  have hcech' (k m : ℕ) : BijectiveUpTo (f (cechPower p m ⋙ AddCommGrpCat.free)) k :=
    forall_bijective_iff_forall_bijectiveUpTo.mp (hcech m) k
  have h_cok (k m : ℕ) : BijectiveUpTo (f (cokernel (Witnessed.boundary R (m + 2)))) k := by
    induction k generalizing m with
    | zero => exact bijectiveUpTo_zero _
    | succ k ih =>
      exact bijectiveUpTo_of_iso_witnessed_shortExact hstep
        (Functor.isoWhiskerRight (witnessedCechIso p (m + 1)) AddCommGrpCat.free) (Iso.refl _)
        (hcech' (k + 1) (m + 1)) (ih (m + 1))
  have : IsIso (Witnessed.boundaryFromCoker R 0) := isIso_boundaryFromCoker_zero_cechRelation p
  exact bijectiveUpTo_of_iso_witnessed_shortExact hstep
    (Functor.isoWhiskerRight (witnessedCechIso p 0) AddCommGrpCat.free)
    (asIso (Witnessed.boundaryFromCoker R 0) ≪≫
      Functor.isoWhiskerRight (Witnessed.functorZeroIso R) AddCommGrpCat.free)
    (hcech' r 0) (h_cok (r - 1) 0)

end Abelian

/-! ### Four lemma and Čech descent for `extComparison` -/

namespace Functor

section ComparisonFourLemma

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F : C ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}}

/-- The contravariant long exact sequence of `Ext(-, F)` attached to a short exact sequence `S`. -/
private noncomputable def contravariantExtLongExactSeq {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (F : C ⥤ AddCommGrpCat.{w}) : LongExactSeq.{t} where
  A n := Ext.{t} S.X₃ F n
  B n := Ext.{t} S.X₂ F n
  C n := Ext.{t} S.X₁ F n
  f n := (Ext.mk₀ S.g).precomp F (zero_add n)
  g n := (Ext.mk₀ S.f).precomp F (zero_add n)
  δ n := hS.extClass.precomp F (Nat.add_comm 1 n)
  injective_f := hS.precomp_mk₀_g_injective F (fun _ h ↦ absurd h (Nat.succ_ne_zero _))
  exact_f_g n :=
    (ShortComplex.ab_exact_iff_function_exact _).mp (Ext.contravariant_sequence_exact₂' hS F n)
  exact_g_delta n :=
    (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.contravariant_sequence_exact₁' hS F n (n + 1) (Nat.add_comm 1 n))
  exact_delta_f n :=
    (ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.contravariant_sequence_exact₃' hS F n (n + 1) (Nat.add_comm 1 n))

/-- Comparison maps along a morphism of short exact sequences commute with the contravariant
connecting homomorphisms. -/
private lemma extComparison_extClass_comp {φ : C' ⥤ C} (β : φ ⋙ F ⟶ F')
    {S : ShortComplex (C ⥤ AddCommGrpCat.{w})} {S' : ShortComplex (C' ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (hS' : S'.ShortExact)
    (α : S' ⟶ S.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ))
    {n : ℕ} (x : Ext.{t} S.X₁ F n) :
    extComparison.{t, t'} φ β α.τ₃ (n + 1) (hS.extClass.comp x (Nat.add_comm 1 n)) =
      hS'.extClass.comp (extComparison.{t, t'} φ β α.τ₁ n x) (Nat.add_comm 1 n) := by
  let Φ := (whiskeringLeft C' C AddCommGrpCat.{w}).obj φ
  have hnat : hS'.extClass.comp (Ext.mk₀ α.τ₁) (add_zero 1) =
      (Ext.mk₀ α.τ₃).comp (hS.map_of_exact Φ).extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality hS' (hS.map_of_exact Φ) α
  have hext : hS.extClass.mapExactFunctor Φ = (hS.map_of_exact Φ).extClass :=
    Ext.mapExactFunctor_extClass Φ hS
  rw [extComparison_apply, extComparison_apply, Ext.mapExactFunctor_comp, hext,
    Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_assoc_of_first_deg_zero, ← hnat,
    Ext.comp_assoc_of_second_deg_zero]

/-- **Four-lemma step for `extComparison`.** Given short exact sequences `S` and `S'` related by
`α : S' ⟶ S.map (whiskeringLeft φ)`, if `extComparison` along `α.τ₂` satisfies `BijectiveUpTo · r`
and along `α.τ₁` satisfies `BijectiveUpTo · (r - 1)`, then along `α.τ₃` it satisfies
`BijectiveUpTo · r`. -/
theorem extComparison_bijectiveUpTo_of_shortExact {φ : C' ⥤ C} (β : φ ⋙ F ⟶ F')
    {S : ShortComplex (C ⥤ AddCommGrpCat.{w})} {S' : ShortComplex (C' ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (hS' : S'.ShortExact)
    (α : S' ⟶ S.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)) {r : ℕ}
    (h₂ : BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ β α.τ₂ n) r)
    (h₁ : BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ β α.τ₁ n) (r - 1)) :
    BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ β α.τ₃ n) r := by
  have hhom : LongExactSeq.IsHom (contravariantExtLongExactSeq hS F)
      (contravariantExtLongExactSeq hS' F')
      (extComparison.{t, t'} φ β α.τ₃) (extComparison.{t, t'} φ β α.τ₂)
      (extComparison.{t, t'} φ β α.τ₁) :=
    { comm_f_apply := fun n x ↦ (mk₀_comp_extComparison φ β α.comm₂₃.symm x).symm
      comm_g_apply := fun n x ↦ (mk₀_comp_extComparison φ β α.comm₁₂.symm x).symm
      comm_delta_apply := fun n x ↦ extComparison_extClass_comp β hS hS' α x }
  exact hhom.four_lemma h₂ h₁

/-- Transporting `BijectiveUpTo` for `extComparison` across a commuting square whose vertical maps
induce equivalences for `F` and `F'`. -/
private lemma bijectiveUpTo_extComparison_congr {φ : C' ⥤ C} {β : φ ⋙ F ⟶ F'}
    {M N : C ⥤ AddCommGrpCat.{w}} {M' N' : C' ⥤ AddCommGrpCat.{w}}
    {a : N' ⟶ φ ⋙ N} {b : M' ⟶ φ ⋙ M} {γ : M ⟶ N} {a' : M' ⟶ N'}
    (h : a' ≫ a = b ≫ φ.whiskerLeft γ)
    (hγ : IsExtEquivFor.{t} F γ) (ha' : IsExtEquivFor.{t'} F' a') {r : ℕ} :
    BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ β a n) r ↔
      BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ β b n) r := by
  rw [bijectiveUpTo_def, bijectiveUpTo_def]
  have hsq (n : ℕ) : (Ext.mk₀ a').precomp F' (zero_add n) ∘ extComparison.{t, t'} φ β a n =
      extComparison.{t, t'} φ β b n ∘ (Ext.mk₀ γ).precomp F (zero_add n) :=
    funext fun x ↦ mk₀_comp_extComparison φ β h x
  refine forall_congr' fun n ↦ and_congr (imp_congr_right fun _ ↦ ?_) (imp_congr_right fun _ ↦ ?_)
  · have h1 := ((isExtEquivFor_iff _).mp hγ n)
    have h2 := ((isExtEquivFor_iff _).mp ha' n)
    rw [← h2.injective.of_comp_iff, hsq n, Function.Injective.of_comp_iff' _ h1]
  · have h1 := ((isExtEquivFor_iff _).mp hγ n)
    have h2 := ((isExtEquivFor_iff _).mp ha' n)
    rw [← Function.Surjective.of_comp_iff' h2, hsq n, h1.surjective.of_comp_iff]

/-- Transporting `BijectiveUpTo` for `extComparison` across a commuting square of isomorphisms. -/
private lemma bijectiveUpTo_extComparison_of_iso {φ : C' ⥤ C} {β : φ ⋙ F ⟶ F'}
    {M N : C ⥤ AddCommGrpCat.{w}} {M' N' : C' ⥤ AddCommGrpCat.{w}}
    {a : N' ⟶ φ ⋙ N} {b : M' ⟶ φ ⋙ M} (e : M ≅ N) (e' : M' ≅ N')
    (h : e'.hom ≫ a = b ≫ φ.whiskerLeft e.hom) {r : ℕ} :
    BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ β a n) r ↔
      BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ β b n) r :=
  bijectiveUpTo_extComparison_congr h (isExtEquivFor_of_isIso e.hom) (isExtEquivFor_of_isIso e'.hom)

/-- Induced map on cokernels of the witnessed boundary maps from `p' ≫ u = v ≫ φ.whiskerLeft p`. -/
private noncomputable def cechWitnessedCokerMap {φ : C' ⥤ C} {E Y : C ⥤ Type w}
    {E' Y' : C' ⥤ Type w} {p : E ⟶ Y} {p' : E' ⟶ Y'} {u : Y' ⟶ φ ⋙ Y} {v : E' ⟶ φ ⋙ E}
    (w : p' ≫ u = v ≫ φ.whiskerLeft p) (m : ℕ) :
    cokernel (Witnessed.boundary (cechRelation p') m) ⟶
      φ ⋙ cokernel (Witnessed.boundary (cechRelation p) m) :=
  cokernel.desc _
    (cechWitnessedFreeMap w m ≫
      φ.whiskerLeft (cokernel.π (Witnessed.boundary (cechRelation p) m))) <| by
    rw [← Category.assoc, boundary_comp_cechWitnessedFreeMap w m, Category.assoc,
      ← Functor.whiskerLeft_comp, cokernel.condition]
    have hzero : φ.whiskerLeft (0 : Witnessed.functor (cechRelation p) (m + 1) ⋙
        AddCommGrpCat.free ⟶ cokernel (Witnessed.boundary (cechRelation p) m)) = 0 :=
      ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ).map_zero _ _
    rw [hzero, comp_zero]

/-- Morphism between the witnessed short exact sequences induced by
`p' ≫ u = v ≫ φ.whiskerLeft p`. -/
private noncomputable def cechWitnessedShortComplexHom {φ : C' ⥤ C} {E Y : C ⥤ Type w}
    {E' Y' : C' ⥤ Type w} {p : E ⟶ Y} {p' : E' ⟶ Y'} {u : Y' ⟶ φ ⋙ Y} {v : E' ⟶ φ ⋙ E}
    (w : p' ≫ u = v ≫ φ.whiskerLeft p) (m : ℕ) :
    ShortComplex.mk (Witnessed.boundaryFromCoker (cechRelation p') m)
        (cokernel.π (Witnessed.boundary (cechRelation p') m))
        (Witnessed.boundaryFromCoker_comp_cokernel_π (cechRelation p') m) ⟶
      (ShortComplex.mk (Witnessed.boundaryFromCoker (cechRelation p) m)
        (cokernel.π (Witnessed.boundary (cechRelation p) m))
        (Witnessed.boundaryFromCoker_comp_cokernel_π (cechRelation p) m)).map
          ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) :=
  ShortComplex.homMk (cechWitnessedCokerMap w (m + 1)) (cechWitnessedFreeMap w m)
    (cechWitnessedCokerMap w m)
    ((cancel_epi (cokernel.π (Witnessed.boundary (cechRelation p') (m + 1)))).mp <| by
      simp only [cechWitnessedCokerMap, cokernel.π_desc_assoc,
        Witnessed.cokernel_π_boundaryFromCoker_assoc, ShortComplex.map_f,
        Functor.whiskeringLeft_obj_map]
      rw [Category.assoc, ← Functor.whiskerLeft_comp, Witnessed.cokernel_π_boundaryFromCoker,
        boundary_comp_cechWitnessedFreeMap])
    (by simp [cechWitnessedCokerMap])

/-- Induction step on `k` for `cechWitnessedCokerMap` in degrees `m + 2`. -/
private lemma bijectiveUpTo_cechWitnessedCokerMap {φ : C' ⥤ C} (β : φ ⋙ F ⟶ F')
    {E Y : C ⥤ Type w} {E' Y' : C' ⥤ Type w}
    {p : E ⟶ Y} {p' : E' ⟶ Y'} {u : Y' ⟶ φ ⋙ Y} {v : E' ⟶ φ ⋙ E}
    (w : p' ≫ u = v ≫ φ.whiskerLeft p) {k : ℕ}
    (hk : ∀ m : ℕ, BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ β
      (Functor.whiskerRight (cechPowerMap w m) AddCommGrpCat.free ≫
        (Functor.associator φ (cechPower p m) AddCommGrpCat.free).hom) n) k)
    (m : ℕ) :
    BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ β (cechWitnessedCokerMap w (m + 2)) n) k := by
  induction k generalizing m with
  | zero => exact bijectiveUpTo_zero _
  | succ k ih =>
    have hq : BijectiveUpTo
        (fun n ↦ extComparison.{t, t'} φ β (cechWitnessedFreeMap w (m + 2)) n) (k + 1) :=
      (bijectiveUpTo_extComparison_of_iso
        (Functor.isoWhiskerRight (witnessedCechIso p (m + 1)) AddCommGrpCat.free)
        (Functor.isoWhiskerRight (witnessedCechIso p' (m + 1)) AddCommGrpCat.free)
        (whiskerRight_free_comm (by ext B x; rfl))).mp (hk (m + 1))
    exact extComparison_bijectiveUpTo_of_shortExact β
      (Witnessed.shortExact_boundaryFromCoker (R := cechRelation p) (m + 2))
      (Witnessed.shortExact_boundaryFromCoker (R := cechRelation p') (m + 2))
      (cechWitnessedShortComplexHom w (m + 2)) hq
      (ih (fun j ↦ (hk j).mono (Nat.le_succ k)) (m + 1))

/-- **Čech descent step for `extComparison`.** Let `p : E ⟶ Y` and `p' : E' ⟶ Y'` be covers for
`F` and `F'` (meaning `ℤ[im p] ⟶ ℤ[Y]` and `ℤ[im p'] ⟶ ℤ[Y']` are equivalences), and let
`v : E' ⟶ φ ⋙ E` lift `u : Y' ⟶ φ ⋙ Y` (`p' ≫ u = v ≫ φ.whiskerLeft p`). If the comparison along
`v` is bijective in all degrees and on every fibre power `cechPower p m` the comparison satisfies
`BijectiveUpTo · (r - 1)`, then the comparison along `u` satisfies `BijectiveUpTo · r`. -/
theorem bijectiveUpTo_extComparison_of_cech {φ : C' ⥤ C} (β : φ ⋙ F ⟶ F')
    {E Y : C ⥤ Type w} {E' Y' : C' ⥤ Type w}
    {p : E ⟶ Y} {p' : E' ⟶ Y'} {u : Y' ⟶ φ ⋙ Y} {v : E' ⟶ φ ⋙ E}
    (w : p' ≫ u = v ≫ φ.whiskerLeft p)
    (hp : IsExtEquivFor.{t} F (Functor.whiskerRight (Subfunctor.range p).ι AddCommGrpCat.free))
    (hp' : IsExtEquivFor.{t'} F'
      (Functor.whiskerRight (Subfunctor.range p').ι AddCommGrpCat.free))
    (hv : IsExtComparisonBijective.{t, t'} φ β
      (Functor.whiskerRight v AddCommGrpCat.free ≫
        (Functor.associator φ E AddCommGrpCat.free).hom))
    {r : ℕ}
    (hcech : ∀ m : ℕ, BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ β
      (Functor.whiskerRight (cechPowerMap w m) AddCommGrpCat.free ≫
        (Functor.associator φ (cechPower p m) AddCommGrpCat.free).hom) n) (r - 1)) :
    BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ β
      (Functor.whiskerRight u AddCommGrpCat.free ≫
        (Functor.associator φ Y AddCommGrpCat.free).hom) n) r := by
  let R := cechRelation p
  let R' := cechRelation p'
  have hq1 : BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ β (cechWitnessedFreeMap w 1) n) r :=
    (bijectiveUpTo_extComparison_of_iso
      (Functor.isoWhiskerRight (witnessedCechIso p 0 ≪≫ cechPowerZeroIso p) AddCommGrpCat.free)
      (Functor.isoWhiskerRight (witnessedCechIso p' 0 ≪≫ cechPowerZeroIso p') AddCommGrpCat.free)
      (whiskerRight_free_comm (by ext B x; rfl))).mp
        (forall_bijective_iff_forall_bijectiveUpTo.mp hv.bijective r)
  have hqCoker1 : BijectiveUpTo
      (fun n ↦ extComparison.{t, t'} φ β (cechWitnessedCokerMap w 1) n) r :=
    extComparison_bijectiveUpTo_of_shortExact β
      (Witnessed.shortExact_boundaryFromCoker (R := R) 1)
      (Witnessed.shortExact_boundaryFromCoker (R := R') 1)
      (cechWitnessedShortComplexHom w 1) hq1 (bijectiveUpTo_cechWitnessedCokerMap β w hcech 0)
  have : IsIso (Witnessed.boundaryFromCoker R 0) := isIso_boundaryFromCoker_zero_cechRelation p
  have : IsIso (Witnessed.boundaryFromCoker R' 0) := isIso_boundaryFromCoker_zero_cechRelation p'
  have hrange : BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ β
      (Functor.whiskerRight ((Witnessed.functorZeroIso R').inv ≫ cechWitnessedMap w 0 ≫
          φ.whiskerLeft (Witnessed.functorZeroIso R).hom) AddCommGrpCat.free ≫
        (Functor.associator φ (Subfunctor.range p).toFunctor AddCommGrpCat.free).hom) n) r := by
    refine (bijectiveUpTo_extComparison_of_iso
      (asIso (Witnessed.boundaryFromCoker R 0) ≪≫
        Functor.isoWhiskerRight (Witnessed.functorZeroIso R) AddCommGrpCat.free)
      (asIso (Witnessed.boundaryFromCoker R' 0) ≪≫
        Functor.isoWhiskerRight (Witnessed.functorZeroIso R') AddCommGrpCat.free) ?_).mpr hqCoker1
    have hcomm : cechWitnessedCokerMap w 1 ≫ φ.whiskerLeft (Witnessed.boundaryFromCoker R 0) =
        Witnessed.boundaryFromCoker R' 0 ≫ cechWitnessedFreeMap w 0 :=
      (cechWitnessedShortComplexHom w 0).comm₁₂
    simp only [Iso.trans_hom, asIso_hom, Functor.isoWhiskerRight_hom, Category.assoc,
      Functor.whiskerRight_comp]
    rw [← Functor.whiskerRight_comp_assoc, Iso.hom_inv_id, Functor.whiskerRight_id',
      Category.id_comp, Functor.whiskerLeft_comp, reassoc_of% hcomm]
    rfl
  refine (bijectiveUpTo_extComparison_congr (a' := Functor.whiskerRight (Subfunctor.range p').ι
      AddCommGrpCat.free) (γ := Functor.whiskerRight (Subfunctor.range p).ι AddCommGrpCat.free)
      (whiskerRight_free_comm <| NatTrans.ext (funext fun B ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        by
          simp only [NatTrans.comp_app, Functor.whiskerLeft_app, ConcreteCategory.comp_apply,
            Subfunctor.ι_app, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
          rw [Witnessed.functorZeroIso_hom_app, cechWitnessedMap_app_fst_val,
            Witnessed.functorZeroIso_inv_app_fst]))
      hp hp').mpr hrange

end ComparisonFourLemma

/-! ### Fibre criterion -/

section Fibres

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
  [HasExt.{t'} (C' ⥤ AddCommGrpCat.{max u v w})]
  {F : C ⥤ AddCommGrpCat.{max u v w}} {F' : C' ⥤ AddCommGrpCat.{max u v w}}

/-- The classifying morphism `h_A ⟶ Z` of a point `x : Z.obj A`. -/
private def pointMap {Z : C ⥤ Type (max u v w)} {A : C} (x : Z.obj A) :
    uliftCoyoneda.{max u w}.obj (Opposite.op A) ⟶ Z :=
  (uliftCoyonedaEquiv.{max u w} (X := Opposite.op A)).symm x

/-- Explicit disjoint union of a family of `Type`-valued functors. -/
private def sigmaFunctor {D : Type*} [Category* D] {J : Type w} (X : J → D ⥤ Type w) :
    D ⥤ Type w where
  obj A := Σ i : J, (X i).obj A
  map f := TypeCat.ofHom fun p ↦ ⟨p.fst, (X p.fst).map f p.snd⟩

/-- The `i`-th inclusion into `sigmaFunctor X`. -/
private def sigmaFunctorIncl {D : Type*} [Category* D] {J : Type w} (X : J → D ⥤ Type w) (i : J) :
    X i ⟶ sigmaFunctor X where
  app _ := TypeCat.ofHom fun x ↦ ⟨i, x⟩

/-- The cocone presenting `sigmaFunctor X` as the coproduct of `X`. -/
private abbrev sigmaFunctorCofan {D : Type*} [Category* D] {J : Type w} (X : J → D ⥤ Type w) :
    Cofan X :=
  Cofan.mk (sigmaFunctor X) (sigmaFunctorIncl X)

/-- Morphism out of `sigmaFunctor X` induced by a family of morphisms. -/
private def sigmaFunctorDesc {D : Type*} [Category* D] {J : Type w} {X : J → D ⥤ Type w}
    {Z : D ⥤ Type w} (f : ∀ i : J, X i ⟶ Z) : sigmaFunctor X ⟶ Z where
  app A := TypeCat.ofHom fun p ↦ (f p.fst).app A p.snd
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun p ↦
    NatTrans.naturality_apply (f p.fst) g p.snd

/-- `sigmaFunctorCofan X` is a colimit cocone. -/
private def isColimitSigmaFunctorCofan {D : Type*} [Category* D] {J : Type w}
    (X : J → D ⥤ Type w) : IsColimit (sigmaFunctorCofan X) :=
  Cofan.IsColimit.mk (sigmaFunctorCofan X)
    (fun s ↦ sigmaFunctorDesc s.inj)
    (fun _ _ ↦ rfl)
    (fun _ _ hm ↦ NatTrans.ext (funext fun A ↦ ConcreteCategory.hom_ext _ _ fun p ↦
      congrArg (fun g ↦ g.app A p.snd) (hm p.fst)))

/-- Precomposing a bijective comparison along `u : Y' ⟶ φ ⋙ Y` with an isomorphism `e : E' ≅ Y'`
gives a bijective comparison along `e.hom ≫ u`. -/
private lemma isExtComparisonBijective_precomp_iso {φ : C' ⥤ C} {β : φ ⋙ F ⟶ F'}
    {Y : C ⥤ Type (max u v w)} {Y' E' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {v : E' ⟶ φ ⋙ Y} (e : E' ≅ Y') (hw : e.hom ≫ u = v)
    (hu : IsExtComparisonBijective.{t, t'} φ β
      (Functor.whiskerRight u AddCommGrpCat.free ≫
        (Functor.associator φ Y AddCommGrpCat.free).hom)) :
    IsExtComparisonBijective.{t, t'} φ β
      (Functor.whiskerRight v AddCommGrpCat.free ≫
        (Functor.associator φ Y AddCommGrpCat.free).hom) := by
  subst hw
  refine (isExtComparisonBijective_iff _ _ _).mpr fun n ↦ ?_
  have hsq : extComparison.{t, t'} φ β
      (Functor.whiskerRight (e.hom ≫ u) AddCommGrpCat.free ≫
        (Functor.associator φ Y AddCommGrpCat.free).hom) n =
      ((Ext.mk₀ (Functor.whiskerRight e.hom AddCommGrpCat.free)).precomp F' (zero_add n)).comp
        (extComparison.{t, t'} φ β
          (Functor.whiskerRight u AddCommGrpCat.free ≫
            (Functor.associator φ Y AddCommGrpCat.free).hom) n) := by
    ext x
    simpa [Functor.whiskerRight_id, Ext.mk₀_id_comp] using
      (mk₀_comp_extComparison φ β
        (whiskerRight_free_comm (a' := e.hom) (a := u) (b := e.hom ≫ u) (γ := 𝟙 Y) (by simp))
        x).symm
  rw [hsq]
  exact ((isExtEquivFor_iff _).mp
    (isExtEquivFor_of_isIso (F := F') (Functor.whiskerRight e.hom AddCommGrpCat.free)) n).comp
    (hu.bijective n)

/-- Pasting pull-backs shows that if the comparison is bijective on the fibres of `u` over all
points `t(x)`, then it is bijective on the fibres of the pull-back `v` of `u` along `t` over all
points `x`. -/
private lemma isExtComparisonBijective_pullback_snd_of_isPullback {φ : C' ⥤ C} {β : φ ⋙ F ⟶ F'}
    {Y E : C ⥤ Type (max u v w)} {Y' E' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'} (t : E ⟶ Y)
    (hpb : IsPullback v p' (φ.whiskerLeft t) u)
    (hfibre : ∀ (A : C) (x : E.obj A),
      IsExtComparisonBijective.{t, t'} φ β
        (Functor.whiskerRight
          (pullback.snd u (φ.whiskerLeft (pointMap (t.app A x)))) AddCommGrpCat.free ≫
          (Functor.associator φ (uliftCoyoneda.{max u w}.obj (Opposite.op A))
            AddCommGrpCat.free).hom))
    (A : C) (x : E.obj A) :
    IsExtComparisonBijective.{t, t'} φ β
      (Functor.whiskerRight
        (pullback.snd v (φ.whiskerLeft (pointMap x))) AddCommGrpCat.free ≫
        (Functor.associator φ (uliftCoyoneda.{max u w}.obj (Opposite.op A))
          AddCommGrpCat.free).hom) := by
  have hcomp : pointMap x ≫ t = pointMap (t.app A x) := by
    apply (uliftCoyonedaEquiv.{max u w} (X := Opposite.op A)).injective
    simp [pointMap, uliftCoyonedaEquiv]
  let i : φ ⋙ uliftCoyoneda.{max u w}.obj (Opposite.op A) ⟶ φ ⋙ E :=
    φ.whiskerLeft (pointMap x)
  have hpasted : IsPullback (pullback.fst v i ≫ p') (pullback.snd v i) u
      (φ.whiskerLeft (pointMap (t.app A x))) := by
    rw [← hcomp, Functor.whiskerLeft_comp]
    exact (IsPullback.of_hasPullback v i).paste_horiz hpb.flip
  exact isExtComparisonBijective_precomp_iso hpasted.isoPullback
    hpasted.isoPullback_hom_snd (hfibre A x)

/-- The comparison on a disjoint union of functors is bijective when it is bijective on each
summand. -/
private lemma isExtComparisonBijective_sigmaFunctor
    [EnoughInjectives (C ⥤ AddCommGrpCat.{max u v w})]
    [EnoughInjectives (C' ⥤ AddCommGrpCat.{max u v w})]
    {φ : C' ⥤ C} (β : φ ⋙ F ⟶ F') {J : Type (max u v w)}
    (R : J → C ⥤ Type (max u v w)) (fib : J → C' ⥤ Type (max u v w))
    (f : ∀ i : J, fib i ⟶ φ ⋙ R i)
    (hf : ∀ i : J, IsExtComparisonBijective.{t, t'} φ β
      (Functor.whiskerRight (f i) AddCommGrpCat.free ≫
        (Functor.associator φ (R i) AddCommGrpCat.free).hom)) :
    IsExtComparisonBijective.{t, t'} φ β
      (Functor.whiskerRight (sigmaFunctorDesc fun i ↦ f i ≫ φ.whiskerLeft (sigmaFunctorIncl R i))
          AddCommGrpCat.free ≫
        (Functor.associator φ (sigmaFunctor R) AddCommGrpCat.free).hom) := by
  rw [isExtComparisonBijective_iff]
  intro n
  have hcomm : ⇑(extFreeCoproductAddEquiv (isColimitSigmaFunctorCofan fib) F' n) ∘
      ⇑(extComparison.{t, t'} φ β
        (Functor.whiskerRight
            (sigmaFunctorDesc fun i ↦ f i ≫ φ.whiskerLeft (sigmaFunctorIncl R i))
            AddCommGrpCat.free ≫
          (Functor.associator φ (sigmaFunctor R) AddCommGrpCat.free).hom) n) =
      Pi.map (fun i ↦ extComparison.{t, t'} φ β
        (Functor.whiskerRight (f i) AddCommGrpCat.free ≫
          (Functor.associator φ (R i) AddCommGrpCat.free).hom) n) ∘
        ⇑(extFreeCoproductAddEquiv (isColimitSigmaFunctorCofan R) F n) := by
    funext z
    ext i
    rw [Function.comp_apply, Function.comp_apply, Pi.map_apply, extFreeCoproductAddEquiv_apply,
      extFreeCoproductAddEquiv_apply]
    have hinc : sigmaFunctorIncl fib i ≫
          sigmaFunctorDesc (fun j ↦ f j ≫ φ.whiskerLeft (sigmaFunctorIncl R j)) =
        f i ≫ φ.whiskerLeft (sigmaFunctorIncl R i) := rfl
    exact mk₀_comp_extComparison φ β (whiskerRight_free_comm hinc) z
  rw [← (extFreeCoproductAddEquiv (isColimitSigmaFunctorCofan fib) F' n).bijective.of_comp_iff' _,
    hcomm, (extFreeCoproductAddEquiv (isColimitSigmaFunctorCofan R) F n).bijective.of_comp_iff _]
  exact Function.Bijective.piMap fun i ↦ (hf i).bijective n

omit [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
  [HasExt.{t'} (C' ⥤ AddCommGrpCat.{max u v w})] in
/-- The map of Čech fibre powers for the cover of `E` by all of its points is a pull-back of
`v : E' ⟶ φ ⋙ E`. -/
private lemma isPullback_cechPowerMap_sigmaFib {φ : C' ⥤ C}
    {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)} (v : E' ⟶ φ ⋙ E)
    (m : ℕ) :
    let ι := Σ A : C, E.obj A
    let R : ι → C ⥤ Type (max u v w) := fun x ↦ uliftCoyoneda.{max u w}.obj (Opposite.op x.fst)
    let fib : ι → C' ⥤ Type (max u v w) := fun x ↦ pullback v (φ.whiskerLeft (pointMap x.snd))
    let q : sigmaFunctor R ⟶ E := sigmaFunctorDesc fun x ↦ pointMap x.snd
    let q' : sigmaFunctor fib ⟶ E' :=
      sigmaFunctorDesc fun x ↦ pullback.fst v (φ.whiskerLeft (pointMap x.snd))
    let v₁ : sigmaFunctor fib ⟶ φ ⋙ sigmaFunctor R :=
      sigmaFunctorDesc fun x ↦
        pullback.snd v (φ.whiskerLeft (pointMap x.snd)) ≫ φ.whiskerLeft (sigmaFunctorIncl R x)
    ∀ (hsq : q' ≫ v = v₁ ≫ φ.whiskerLeft q),
      IsPullback (cechPowerMap hsq m) (cechPowerProj q' m 0 ≫ q')
        (φ.whiskerLeft (cechPowerProj q m 0 ≫ q)) v := by
  intro ι R fib q q' v₁ hsq
  refine IsPullback.of_forall_isPullback_app fun B ↦ (Types.isPullback_iff _ _ _ _).mpr ?_
  have hpbFib (x : ι) := (Types.isPullback_iff _ _ _ _).mp
    ((IsPullback.of_hasPullback v (φ.whiskerLeft (pointMap x.snd))).map
      ((evaluation C' (Type (max u v w))).obj B))
  refine ⟨?_, ?_, ?_⟩
  · ext z
    obtain ⟨hcomm, _, _⟩ := hpbFib (z.val 0).fst
    exact (ConcreteCategory.congr_hom hcomm (z.val 0).snd).symm
  · intro z₁ z₂ ⟨h1, h2⟩
    refine Subtype.ext (funext fun i ↦ ?_)
    have hq'i :
        (pullback.fst v (φ.whiskerLeft (pointMap (z₁.val i).fst.snd))).app B (z₁.val i).snd =
        (pullback.fst v (φ.whiskerLeft (pointMap (z₂.val i).fst.snd))).app B (z₂.val i).snd :=
      (z₁.property i 0).trans (h2.trans (z₂.property i 0).symm)
    have hv1i := congrFun (congrArg Subtype.val h1) i
    simp only [cechPowerMap_app_val] at hv1i
    rcases hzi₁ : z₁.val i with ⟨x₁, w₁⟩
    rcases hzi₂ : z₂.val i with ⟨x₂, w₂⟩
    rw [hzi₁, hzi₂] at hv1i hq'i
    have hx : x₁ = x₂ := congrArg Sigma.fst hv1i
    subst hx
    obtain ⟨_, hinj, _⟩ := hpbFib x₁
    have hw₂ : (pullback.snd v (φ.whiskerLeft (pointMap x₁.snd))).app B w₁ =
        (pullback.snd v (φ.whiskerLeft (pointMap x₁.snd))).app B w₂ := by
      obtain ⟨_, hheq⟩ := Sigma.mk.inj_iff.mp hv1i
      exact eq_of_heq hheq
    exact Sigma.ext rfl (heq_of_eq (hinj w₁ w₂ ⟨hq'i, hw₂⟩))
  · intro g y hg
    have hlift (i : Fin (m + 1)) : ∃ w,
        (pullback.fst v (φ.whiskerLeft (pointMap (g.val i).fst.snd))).app B w = y ∧
        (pullback.snd v (φ.whiskerLeft (pointMap (g.val i).fst.snd))).app B w = (g.val i).snd := by
      obtain ⟨_, _, hsurj⟩ := hpbFib (g.val i).fst
      exact hsurj y (g.val i).snd (hg.symm.trans (g.property 0 i))
    choose w hw₁ hw₂ using hlift
    refine ⟨⟨fun i ↦ ⟨(g.val i).fst, w i⟩, fun i j ↦ (hw₁ i).trans (hw₁ j).symm⟩, ?_, ?_⟩
    · exact Subtype.ext (funext fun i ↦ Sigma.ext rfl (heq_of_eq (hw₂ i)))
    · exact hw₁ 0

/-- An epimorphism of `Type`-valued functors induces an `Ext` equivalence on its range inclusion. -/
private lemma isExtEquivFor_range_of_epi {D : Type*} [Category* D]
    [HasExt.{t} (D ⥤ AddCommGrpCat.{w})] {G : D ⥤ AddCommGrpCat.{w}}
    {A B : D ⥤ Type w} (p : A ⟶ B) [Epi p] :
    IsExtEquivFor.{t} G (Functor.whiskerRight (Subfunctor.range p).ι AddCommGrpCat.free) := by
  have : IsIso (Subfunctor.range p).ι :=
    (Subfunctor.eq_top_iff_isIso _).mp (Subfunctor.range_eq_top p)
  exact isExtEquivFor_of_isIso _

/-- **Fibre criterion for bijective `Ext` comparisons.** Let `u : Y' ⟶ φ ⋙ Y` and `t : E ⟶ Y`,
and let `v : E' ⟶ φ ⋙ E` with `p' : E' ⟶ Y'` be the pull-back of `u` along `t`. If for every
point `x : E.obj A` the comparison is bijective along the second projection of the fibre product
of `u` with `t(x) : h_A ⟶ Y`, then the comparison is bijective along `v`. -/
theorem isExtComparisonBijective_of_fibres
    [EnoughInjectives (C ⥤ AddCommGrpCat.{max u v w})]
    [EnoughInjectives (C' ⥤ AddCommGrpCat.{max u v w})]
    {φ : C' ⥤ C} (β : φ ⋙ F ⟶ F')
    {Y E : C ⥤ Type (max u v w)} {Y' E' : C' ⥤ Type (max u v w)}
    {u : Y' ⟶ φ ⋙ Y} {v : E' ⟶ φ ⋙ E} {p' : E' ⟶ Y'} (t : E ⟶ Y)
    (hpb : IsPullback v p' (φ.whiskerLeft t) u)
    (hfibre : ∀ (A : C) (x : E.obj A),
      IsExtComparisonBijective.{t, t'} φ β
        (Functor.whiskerRight
          (pullback.snd u (φ.whiskerLeft
            ((uliftCoyonedaEquiv.{max u w} (X := Opposite.op A)).symm (t.app A x))))
          AddCommGrpCat.free ≫
          (Functor.associator φ (uliftCoyoneda.{max u w}.obj (Opposite.op A))
            AddCommGrpCat.free).hom)) :
    IsExtComparisonBijective.{t, t'} φ β
      (Functor.whiskerRight v AddCommGrpCat.free ≫
        (Functor.associator φ E AddCommGrpCat.free).hom) := by
  refine (isExtComparisonBijective_iff _ _ _).mpr
    (forall_bijective_iff_forall_bijectiveUpTo.mpr fun r ↦ ?_)
  induction r generalizing Y Y' E E' with
  | zero => exact bijectiveUpTo_zero _
  | succ r ih =>
    have hfib := isExtComparisonBijective_pullback_snd_of_isPullback t hpb hfibre
    let ι := Σ A : C, E.obj A
    let R (x : ι) : C ⥤ Type (max u v w) := uliftCoyoneda.{max u w}.obj (Opposite.op x.fst)
    let fib (x : ι) : C' ⥤ Type (max u v w) := pullback v (φ.whiskerLeft (pointMap x.snd))
    let q : sigmaFunctor R ⟶ E := sigmaFunctorDesc fun x ↦ pointMap x.snd
    let q' : sigmaFunctor fib ⟶ E' := sigmaFunctorDesc fun x ↦
      pullback.fst v (φ.whiskerLeft (pointMap x.snd))
    have (A : C) : Epi (q.app A) := (epi_iff_surjective _).mpr fun y ↦
      ⟨⟨⟨A, y⟩, ⟨𝟙 A⟩⟩, by simp [q, sigmaFunctorDesc, pointMap, uliftCoyonedaEquiv]⟩
    have : Epi q := NatTrans.epi_of_epi_app q
    have (B : C') : Epi (q'.app B) := (epi_iff_surjective _).mpr fun y ↦ by
      let x : ι := ⟨φ.obj B, v.app B y⟩
      obtain ⟨_, _, hsurj⟩ := (Types.isPullback_iff _ _ _ _).mp
        ((IsPullback.of_hasPullback v (φ.whiskerLeft (pointMap x.snd))).map
          ((evaluation C' (Type (max u v w))).obj B))
      obtain ⟨z, hz₁, _⟩ := hsurj y ⟨𝟙 (φ.obj B)⟩ (by simp [x, pointMap, uliftCoyonedaEquiv])
      exact ⟨⟨x, z⟩, hz₁⟩
    have : Epi q' := NatTrans.epi_of_epi_app q'
    let v₁ : sigmaFunctor fib ⟶ φ ⋙ sigmaFunctor R :=
      sigmaFunctorDesc fun x ↦
        pullback.snd v (φ.whiskerLeft (pointMap x.snd)) ≫ φ.whiskerLeft (sigmaFunctorIncl R x)
    have hsq : q' ≫ v = v₁ ≫ φ.whiskerLeft q := by
      ext B ⟨x, z⟩
      obtain ⟨hcomm, _, _⟩ := (Types.isPullback_iff _ _ _ _).mp
        ((IsPullback.of_hasPullback v (φ.whiskerLeft (pointMap x.snd))).map
          ((evaluation C' (Type (max u v w))).obj B))
      exact ConcreteCategory.congr_hom hcomm z
    exact bijectiveUpTo_extComparison_of_cech β hsq
      (isExtEquivFor_range_of_epi q) (isExtEquivFor_range_of_epi q')
      (isExtComparisonBijective_sigmaFunctor β R fib
        (fun x ↦ pullback.snd v (φ.whiskerLeft (pointMap x.snd))) fun x ↦ hfib x.fst x.snd)
      fun m ↦ ih (cechPowerProj q m 0 ≫ q) (isPullback_cechPowerMap_sigmaFib v m hsq)
        fun A z ↦ hfib A _

end Fibres

/-! ### Universal points -/

section UniversalPoints

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ AddCommGrpCat.{max u v w}} {F' : C' ⥤ AddCommGrpCat.{max u v w}}
  {Y : C ⥤ Type (max u v w)} {Y' : C' ⥤ Type (max u v w)}

/-- A pair `(x, s)` with `x : Y'.obj B` and `s : A ⟶ φ.obj B` is a *universal point* over
`y : Y.obj A` for a comparison `(φ, β)` and `u : Y' ⟶ φ ⋙ Y` if `u(x) = Y(s)(y)`, every pair
`(z, f)` over `y` factors uniquely through `(x, s)`, and the induced map `F(A) → F'(B)` on
coefficients is bijective. -/
structure IsUniversalPoint (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y)
    {A : C} (y : Y.obj A) {B : C'} (x : Y'.obj B) (s : A ⟶ φ.obj B) : Prop where
  /-- The pair `(x, s)` lies over `y`. -/
  apply_eq_map : u.app B x = Y.map s y
  /-- Every pair `(z, f)` lying over `y` comes from `(x, s)` by a unique morphism `B ⟶ D`. -/
  existsUnique_hom (D : C') (z : Y'.obj D) (f : A ⟶ φ.obj D) (hz : u.app D z = Y.map f y) :
    ∃! g : B ⟶ D, Y'.map g x = z ∧ s ≫ φ.map g = f
  /-- The composite map `F(A) → F(φ B) → F'(B)` on coefficients is bijective. -/
  coeff_bijective : Function.Bijective fun a : F.obj A ↦ β.app B (F.map s a)

/-- A map `u : Y' ⟶ φ ⋙ Y` *has universal points* for a comparison `(φ, β)` if every point of `Y`
admits a universal point. -/
def HasUniversalPoints (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (u : Y' ⟶ φ ⋙ Y) : Prop :=
  ∀ (A : C) (y : Y.obj A),
    ∃ (B : C') (x : Y'.obj B) (s : A ⟶ φ.obj B), IsUniversalPoint φ β u y x s

/-- Restricting a subfunctor `U` of `Z : C ⥤ Type w` along a functor `φ : C' ⥤ C`. -/
@[expose]
def Subfunctor.whiskerLeft (φ : C' ⥤ C) {Z : C ⥤ Type w} (U : Subfunctor Z) :
    Subfunctor (φ ⋙ Z) where
  obj B := U.obj (φ.obj B)
  map f := U.map (φ.map f)

/-- Restriction of `u : Z' ⟶ φ ⋙ Z` over a subfunctor `U` of `Z`. -/
def Subfunctor.fromPreimageWhiskerLeft {φ : C' ⥤ C} {Z : C ⥤ Type w} {Z' : C' ⥤ Type w}
    (U : Subfunctor Z) (u : Z' ⟶ φ ⋙ Z) :
    ((Subfunctor.whiskerLeft φ U).preimage u).toFunctor ⟶ φ ⋙ U.toFunctor where
  app B := TypeCat.ofHom fun x ↦ ⟨u.app B x.val, x.property⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (NatTrans.naturality_apply u f x.val)

namespace HasUniversalPoints

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
  [HasExt.{t'} (C' ⥤ AddCommGrpCat.{max u v w})]
  [EnoughInjectives (C ⥤ AddCommGrpCat.{max u v w})]
  [EnoughInjectives (C' ⥤ AddCommGrpCat.{max u v w})]
  {φ : C' ⥤ C} {β : φ ⋙ F ⟶ F'} {u : Y' ⟶ φ ⋙ Y}

/-- If `u : Y' ⟶ φ ⋙ Y` has universal points for `(φ, β)`, then the comparison is bijective in
every degree along any pull-back `v : E' ⟶ φ ⋙ E` of `u` along a map `t : E ⟶ Y`. -/
theorem isExtComparisonBijective_of_isPullback (hu : HasUniversalPoints φ β u)
    {E : C ⥤ Type (max u v w)} {E' : C' ⥤ Type (max u v w)}
    {v : E' ⟶ φ ⋙ E} (p' : E' ⟶ Y') (t : E ⟶ Y)
    (hpb : IsPullback v p' (φ.whiskerLeft t) u) :
    IsExtComparisonBijective.{t, t'} φ β
      (Functor.whiskerRight v AddCommGrpCat.free ≫
        (Functor.associator φ E AddCommGrpCat.free).hom) := by
  refine isExtComparisonBijective_of_fibres β t hpb fun A y ↦ ?_
  obtain ⟨B, x, s, huniv⟩ := hu A (t.app A y)
  let R : C ⥤ Type (max u v w) := uliftCoyoneda.{max u w}.obj (Opposite.op A)
  let eR : R.CorepresentableBy A :=
    Functor.corepresentableByUliftFunctorEquiv.symm
      (Functor.CorepresentableBy.coyoneda (Opposite.op A))
  let pm : R ⟶ Y := (uliftCoyonedaEquiv.{max u w} (X := Opposite.op A)).symm (t.app A y)
  let P := pullback u (φ.whiskerLeft pm)
  let fstP : P ⟶ Y' := pullback.fst u (φ.whiskerLeft pm)
  let sndP : P ⟶ φ ⋙ R := pullback.snd u (φ.whiskerLeft pm)
  have hpbP (D : C') := (Types.isPullback_iff _ _ _ _).mp
    ((IsPullback.of_hasPullback u (φ.whiskerLeft pm)).map
      ((evaluation C' (Type (max u v w))).obj D))
  obtain ⟨_, _, hsurjB⟩ := hpbP B
  obtain ⟨p₀, hp₀₁, hp₀₂⟩ :=
    hsurjB x ⟨s⟩ (by simpa [pm, uliftCoyonedaEquiv] using huniv.apply_eq_map)
  dsimp only [evaluation_obj_map] at hp₀₁ hp₀₂
  let eP : P.CorepresentableBy B :=
    { homEquiv := fun {D} ↦ Equiv.ofBijective (fun g ↦ P.map g p₀)
        ((Function.bijective_iff_existsUnique _).mpr fun q ↦ by
          obtain ⟨_, hinjD, _⟩ := hpbP D
          have hq : u.app D (fstP.app D q) = Y.map (sndP.app D q).down (t.app A y) := by
            have h := ConcreteCategory.congr_hom
              (NatTrans.congr_app (pullback.condition (f := u) (g := φ.whiskerLeft pm)) D) q
            rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
              ConcreteCategory.comp_apply] at h
            exact h
          obtain ⟨g, ⟨hg₁, hg₂⟩, huniq⟩ := huniv.existsUnique_hom D
            (fstP.app D q) (sndP.app D q).down hq
          refine ⟨g, hinjD (P.map g p₀) q ⟨?_, ?_⟩, fun g' hg' ↦ huniq g' ⟨?_, ?_⟩⟩
          · dsimp only [evaluation_obj_map]
            rw [NatTrans.naturality_apply fstP g p₀, hp₀₁, hg₁]
          · dsimp only [evaluation_obj_map]
            rw [NatTrans.naturality_apply sndP g p₀, hp₀₂]
            exact ULift.ext hg₂
          · rw [← hg', NatTrans.naturality_apply fstP g' p₀, hp₀₁]
          · have h2 := congrArg (fun z ↦ (sndP.app D z).down) hg'
            rw [NatTrans.naturality_apply sndP g' p₀, hp₀₂] at h2
            exact h2)
      homEquiv_comp := fun g h ↦ by simp }
  refine (eR.isExtComparisonBijective_iff_of_corepresentable eP φ β sndP).mpr ?_
  have hs : eR.homEquiv.symm (sndP.app B (eP.homEquiv (𝟙 B))) = s := by
    simp [eP, eR, sndP, hp₀₂]
    rfl
  simpa [hs] using huniv.coeff_bijective

/-- If `u : Y' ⟶ φ ⋙ Y` has universal points for `(φ, β)`, then the comparison along `u` is
bijective in every degree. -/
theorem isExtComparisonBijective (hu : HasUniversalPoints φ β u) :
    IsExtComparisonBijective.{t, t'} φ β
      (Functor.whiskerRight u AddCommGrpCat.free ≫
        (Functor.associator φ Y AddCommGrpCat.free).hom) :=
  hu.isExtComparisonBijective_of_isPullback (𝟙 Y') (𝟙 Y)
    (by simpa using IsPullback.of_id_snd (f := u))

/-- If `u : Y' ⟶ φ ⋙ Y` has universal points for `(φ, β)`, then for every subfunctor `U` of `Y`
the comparison is bijective in every degree along the restriction of `u` over `U`. -/
theorem isExtComparisonBijective_subfunctor (hu : HasUniversalPoints φ β u) (U : Subfunctor Y) :
    IsExtComparisonBijective.{t, t'} φ β
      (Functor.whiskerRight (Subfunctor.fromPreimageWhiskerLeft U u) AddCommGrpCat.free ≫
        (Functor.associator φ U.toFunctor AddCommGrpCat.free).hom) := by
  refine hu.isExtComparisonBijective_of_isPullback
    ((Subfunctor.whiskerLeft φ U).preimage u).ι U.ι ?_
  refine IsPullback.of_forall_isPullback_app fun B ↦ (Types.isPullback_iff _ _ _ _).mpr ?_
  refine ⟨rfl, fun x y ⟨_, h₂⟩ ↦ Subtype.ext h₂, fun x y h ↦ ?_⟩
  have hy : u.app B y ∈ U.obj (φ.obj B) := by
    rw [← h]
    exact x.property
  exact ⟨⟨y, hy⟩, Subtype.ext h.symm, rfl⟩

/-- If `u : Y' ⟶ φ ⋙ Y` has universal points for `(φ, β)`, then a subfunctor `U` of `Y` induces
an equivalence `ℤ[U] ⟶ ℤ[Y]` for `F` if and only if its preimage under `u` induces an equivalence
for `F'`. -/
theorem isExtEquivFor_subfunctor_iff (hu : HasUniversalPoints φ β u) (U : Subfunctor Y) :
    IsExtEquivFor.{t} F (Functor.whiskerRight U.ι AddCommGrpCat.free) ↔
      IsExtEquivFor.{t'} F'
        (Functor.whiskerRight ((Subfunctor.whiskerLeft φ U).preimage u).ι AddCommGrpCat.free) := by
  rw [isExtEquivFor_iff, isExtEquivFor_iff]
  refine forall_congr' fun n ↦ ?_
  have hsq :
      (Ext.mk₀ (Functor.whiskerRight ((Subfunctor.whiskerLeft φ U).preimage u).ι
          AddCommGrpCat.free)).precomp F' (zero_add n) ∘
        extComparison.{t, t'} φ β
          (Functor.whiskerRight u AddCommGrpCat.free ≫
            (Functor.associator φ Y AddCommGrpCat.free).hom) n =
      extComparison.{t, t'} φ β
          (Functor.whiskerRight (Subfunctor.fromPreimageWhiskerLeft U u) AddCommGrpCat.free ≫
            (Functor.associator φ U.toFunctor AddCommGrpCat.free).hom) n ∘
        (Ext.mk₀ (Functor.whiskerRight U.ι AddCommGrpCat.free)).precomp F (zero_add n) :=
    funext fun x ↦ mk₀_comp_extComparison φ β (whiskerRight_free_comm (by ext B y; rfl)) x
  rw [← ((hu.isExtComparisonBijective_subfunctor U).bijective n).of_comp_iff', ← hsq,
    (hu.isExtComparisonBijective.bijective n).of_comp_iff]

end HasUniversalPoints

end UniversalPoints

end Functor

end CategoryTheory
