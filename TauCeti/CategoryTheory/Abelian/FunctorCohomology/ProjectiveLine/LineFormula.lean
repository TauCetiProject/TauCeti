/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.FunctorTensor.FreeProd
public import TauCeti.Algebra.Category.Grp.FunctorTensor.Point
public import TauCeti.Algebra.Homology.Ext.Line.Retract
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ExternalProduct
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ProjectiveLine.ChernClass
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.Class
public import TauCeti.CategoryTheory.Elements.TautologicalSection
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import TauCeti.CategoryTheory.Abelian.GrothendieckCategory.FunctorCategory

/-!
# The product with `η` and the projective line formula

Let `g : C ⥤ CommRingCat` be a ring-valued functor whose unit groups are `ℕ`-divisible, `ℤ[ℙ¹_g]`
the free abelian functor on the projective line `g ⋙ projLine`, `𝕋` the Tate module of the units and
`η = TauCeti.projLineEtaClass g ∈ Ext²(ℤ[ℙ¹_g], 𝕋)` the first Chern class of `𝒪(1)`. For a functor
`φ : D ⥤ C`, a coefficient `M : D ⥤ AddCommGrpCat` with an action `μ : M ⊗ φ^* 𝕋 ⟶ M` of the Tate
module and a point `β : ℤ[pt] ⟶ φ^* ℤ[ℙ¹_g]`, the product with `η` at `β` is the class
`TauCeti.projLineEtaAt g φ M μ β ∈ Ext²(M, M)` of the composite of `m ↦ m ⊗ β(pt)`, of `M ⊗ φ^* η`
and of `μ`. Since `M` need not have flat values, `M ⊗ φ^* η` is taken from a family of classes
`TauCeti.projLineEtaTensor g` extending `S ↦ S ⊗ φ^* η` from flat-valued `S` to all `S`
(`CategoryTheory.Abelian.exists_isTensorClass`).

On the category of elements `π : ∫ℙ¹_g ⥤ C` of the line, the product with `η` at the tautological
point is `TauCeti.projLineCupClass g M μ ∈ Ext²(M ∘ π, M ∘ π)`, and `M` satisfies the projective
line formula `TauCeti.HasProjLineFormula g M μ` when `1` and this class form a Leray–Hirsch basis
at every `S : C ⥤ AddCommGrpCat`.

To keep the categories of elements in the universe of `C`, as `exists_isTensorClass` requires,
`C` lives in `Type (max u v)` with morphisms in `Type v`, and the rings in `CommRingCat.{max u v}`.

## Main definitions

* `TauCeti.projLineEtaTensor`, `TauCeti.projLineEtaTensorAt`: the classes `S ⊗ φ^* η`.
* `TauCeti.projLineEtaAt`: the product with `η` at a point.
* `TauCeti.projLineCupClass`, `TauCeti.projLineBasis`, `TauCeti.HasProjLineFormula`: the product
  with `η` on the category of elements, the basis `(1, η)` and the projective line formula.

## Main results

* `TauCeti.comp_projLineEtaAt`: the product of a class `y ∈ Extⁿ(S, M)` with `η` at `β`.
* `TauCeti.projLineEtaAt_comp_eq_comp_projLineEtaAt`: classes commuting with the Tate actions
  commute with the products with `η`.
* `TauCeti.mapExactFunctor_projLineEtaAt`, `TauCeti.projLineEtaAt_add`: restriction and
  additivity in the point.
* `TauCeti.comp_projLineEtaAt_eq_zero`, `TauCeti.comp_projLineEtaAt_basePt`: for flat-valued `S`,
  the product with `η` vanishes at points where `η` pulls back to zero, in particular at the base
  point `TauCeti.projLine.basePt`.
* `TauCeti.mk₀_comp_externalProduct_eq_comp_projLineEtaAt`: for flat-valued `S` and
  `y ∈ Extⁿ(S, M)`, the external product (`CategoryTheory.Abelian.Ext.externalProduct`) of `y` with
  a class `ξ ∈ Ext²(P, φ^* 𝕋)` that pulls back along a point `ρ` of `P` to `η` at `β`, pulled back
  along `s ↦ s ⊗ ρ(pt)`, is the product of `y` with `η` at `β`.
* `TauCeti.hasProjLineFormula_iff_bijective_lineMap`,
  `TauCeti.hasProjLineFormula_iff_existsUnique`: the projective line formula in terms of
  `CategoryTheory.Abelian.TotalExt.lineMap`, and as the unique decomposition `π^* a + π^* b · η`.
* `TauCeti.mapExactFunctor_projLineCupClass`,
  `TauCeti.projLineCupClass_comp_eq_comp_projLineCupClass`: restriction of `projLineCupClass` along
  a functor into the category of elements, and its commutation with classes respecting the Tate
  actions.
* `TauCeti.HasProjLineFormula.map_comp_projLineCupClass_injective`: under the projective line
  formula, the product `b ↦ π^* b · η` with `η` is injective.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), as in
leanprover-community/riemann-hypothesis at `bc0e48a9c6`, file
`src/Lib/Cohomology/ProjectiveLine/ChernClass.lean` (`New.Variety.TorsionCoeff.etaTensor`,
`New.Variety.etaTensorClass`, `New.Variety.etaTensorClass_naturality`,
`New.Variety.map_restrictAlong_etaTensorClass`, `New.Variety.etaTensorClass_of_hasFlatValues`,
`New.Variety.TorsionCoeff.etaAt`, `New.Variety.TorsionCoeff.comp_etaAt`,
`New.Variety.TorsionCoeff.etaAt_naturality`,
`New.Variety.TorsionCoeff.comp_etaAt_basePt`,
`New.Variety.TorsionCoeff.map_etaAt_onElements`, `New.Variety.TorsionCoeff.cupClass`,
`New.Variety.TorsionCoeff.lineBasis`, `New.Variety.TorsionCoeff.HasLineFormula`,
`New.Variety.TorsionCoeff.mulClass`, `New.Variety.TorsionCoeff.mulClass_eq_comp_etaAt`),
generalized from torsion coefficients along functors to tests over a ring to coefficients with a
given Tate action along ring-valued functors, and from `ℤ[pt] ⟶ ℤ[ℙ¹]` points on `C` to points
along any `φ : D ⥤ C`.
-/

public section

open CategoryTheory Abelian

universe t u v

namespace TauCeti

variable {C : Type (max u v)} [Category.{v} C] (g : C ⥤ CommRingCat.{max u v})
  [hdiv : ∀ c, IsDivisibleBy (CommRingCat.additiveUnits.obj (g.obj c)) ℕ]
  [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v})]

/-- A choice of classes `S ⊗ φ^* η ∈ Ext²(S ⊗ φ^* ℤ[g ⋙ projLine], S ⊗ φ^* 𝕋)` for all
categories `D`, functors `φ : D ⥤ C` and coefficients `S : D ⥤ AddCommGrpCat`, extending the
exact-functor tensor products for flat-valued `S` (`TauCeti.isTensorClass_projLineEtaTensor`). -/
noncomputable def projLineEtaTensor :
    TensorClassFamily.{t} (g ⋙ projLine ⋙ AddCommGrpCat.free)
      (g ⋙ CommRingCat.additiveUnits).tateFunctor :=
  (exists_isTensorClass (projLineEtaClass.{t} g)).choose

/-- `projLineEtaTensor g` is a tensor-class family for `η = projLineEtaClass g`. -/
theorem isTensorClass_projLineEtaTensor :
    IsTensorClass (projLineEtaClass.{t} g) (projLineEtaTensor.{t} g) :=
  (exists_isTensorClass (projLineEtaClass.{t} g)).choose_spec

variable {D : Type (max u v)} [Category.{v} D] [HasExt.{t} (D ⥤ AddCommGrpCat.{max u v})]
  (φ : D ⥤ C)

/-- The class `M ⊗ φ^* η` in `Ext²(M ⊗ φ^* ℤ[g ⋙ projLine], M ⊗ φ^* 𝕋)`. -/
noncomputable def projLineEtaTensorAt (M : D ⥤ AddCommGrpCat.{max u v}) :
    Ext.{t} (((objectwiseTensor D).flip.obj (φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free)).obj M)
      (((objectwiseTensor D).flip.obj (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M)
      2 :=
  projLineEtaTensor.{t, u, v} g D φ M

/-- Defining equation of `TauCeti.projLineEtaTensorAt`. -/
theorem projLineEtaTensorAt_def (M : D ⥤ AddCommGrpCat.{max u v}) :
    projLineEtaTensorAt.{t, u, v} g φ M = projLineEtaTensor.{t, u, v} g D φ M := by
  rfl

/-- For `S` with flat values, `projLineEtaTensorAt g φ S` is `S ⊗ φ^* η`. -/
theorem projLineEtaTensorAt_eq_of_flat (S : D ⥤ AddCommGrpCat.{max u v}) [S.HasFlatValues] :
    projLineEtaTensorAt.{t, u, v} g φ S =
      ((projLineEtaClass.{t} g).mapExactFunctor
        ((Functor.whiskeringLeft D C AddCommGrpCat.{max u v}).obj φ)).mapExactFunctor
        ((objectwiseTensor D).obj S) :=
  (isTensorClass_projLineEtaTensor.{t, u, v} g).eq_of_flat D φ S

/-- `projLineEtaTensorAt` is compatible with restriction along `ψ : E ⥤ D`. -/
@[simp]
theorem mapExactFunctor_projLineEtaTensorAt {E : Type (max u v)} [Category.{v} E]
    [HasExt.{t} (E ⥤ AddCommGrpCat.{max u v})] (ψ : E ⥤ D) (S : D ⥤ AddCommGrpCat.{max u v}) :
    (projLineEtaTensorAt.{t, u, v} g φ S).mapExactFunctor
        ((Functor.whiskeringLeft E D AddCommGrpCat.{max u v}).obj ψ) =
      projLineEtaTensorAt.{t, u, v} g (ψ ⋙ φ) (ψ ⋙ S) :=
  (isTensorClass_projLineEtaTensor.{t, u, v} g).restrict D φ S E ψ

/-- `projLineEtaTensorAt` is natural in the coefficient, for classes of every degree. -/
theorem mapExactFunctor_comp_projLineEtaTensorAt
    {S S' : D ⥤ AddCommGrpCat.{max u v}} {n m : ℕ} (y : Ext.{t} S S' n) (h : n + 2 = m)
    (h' : 2 + n = m) :
    (y.mapExactFunctor ((objectwiseTensor D).flip.obj
        (φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free))).comp
        (projLineEtaTensorAt.{t, u, v} g φ S') h =
      (projLineEtaTensorAt.{t, u, v} g φ S).comp (y.mapExactFunctor ((objectwiseTensor D).flip.obj
        (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor))) h' := by
  have : EssentiallySmall.{max u v} D := essentiallySmallSelf.{max u v} D
  have : EnoughInjectives (D ⥤ AddCommGrpCat.{max u v}) :=
    IsGrothendieckAbelian.enoughInjectives.{max u v}
  have hc := (isTensorClass_projLineEtaTensor.{t, u, v} g).comm D φ S S' (DirectSum.of _ n y)
  rw [TotalExt.map_of, TotalExt.map_of, TotalExt.comp_of_of _ _ h,
    TotalExt.comp_of_of _ _ h'] at hc
  exact DirectSum.of_injective m hc

/-- The product with `η` at a point `β` of `φ ⋙ ℤ[g ⋙ projLine]`, for a coefficient `M` with an
action `μ : M ⊗ φ^* 𝕋 ⟶ M` of the Tate module: the class in `Ext²(M, M)` of the composite of
`m ↦ m ⊗ β(pt)`, of `M ⊗ φ^* η` and of `μ`. -/
noncomputable def projLineEtaAt (M : D ⥤ AddCommGrpCat.{max u v})
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M)
    (β : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶
      φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free) :
    Ext.{t} M M 2 :=
  Ext.comp (Ext.mk₀ ((tensorPointNatTrans β).app M : M ⟶
      ((objectwiseTensor D).flip.obj (φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free)).obj M))
    ((projLineEtaTensorAt.{t, u, v} g φ M).comp (Ext.mk₀ μ) (add_zero 2)) (zero_add 2)

/-- Defining equation of `TauCeti.projLineEtaAt`. -/
theorem projLineEtaAt_def (M : D ⥤ AddCommGrpCat.{max u v})
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M)
    (β : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶
      φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free) :
    projLineEtaAt.{t, u, v} g φ M μ β =
      (Ext.mk₀ ((tensorPointNatTrans β).app M : M ⟶
        ((objectwiseTensor D).flip.obj (φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free)).obj M)).comp
        ((projLineEtaTensorAt.{t, u, v} g φ M).comp (Ext.mk₀ μ) (add_zero 2)) (zero_add 2) := by
  rfl

variable {g φ}

/-- The product of a class `y ∈ Extⁿ(S, M)` with `projLineEtaAt g φ M μ β`: the composite of
`s ↦ s ⊗ β(pt)`, of `S ⊗ φ^* η`, of `y ⊗ φ^* 𝕋` and of `μ`. -/
theorem comp_projLineEtaAt
    {S M : D ⥤ AddCommGrpCat.{max u v}}
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M)
    (β : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶
      φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free) {n m : ℕ} (y : Ext.{t} S M n) (h : n + 2 = m)
    (h' : 2 + n = m) :
    y.comp (projLineEtaAt.{t, u, v} g φ M μ β) h =
      (Ext.mk₀ ((tensorPointNatTrans β).app S : S ⟶
        ((objectwiseTensor D).flip.obj (φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free)).obj S)).comp
        ((projLineEtaTensorAt.{t, u, v} g φ S).comp
        ((y.mapExactFunctor ((objectwiseTensor D).flip.obj
          (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor))).comp (Ext.mk₀ μ) (add_zero n)) h')
        (zero_add m) := by
  -- move `y` past `m ↦ m ⊗ β(pt)` by naturality of `tensorPointNatTrans β`
  have hnat := Ext.mapExactFunctor_comp_mk₀_comp (tensorPointNatTrans β) y
    ((projLineEtaTensorAt.{t, u, v} g φ M).comp (Ext.mk₀ μ) (add_zero 2)) h
  rw [Ext.id_mapExactFunctor] at hnat
  rw [projLineEtaAt_def, hnat, ← Ext.comp_assoc_of_third_deg_zero,
    mapExactFunctor_comp_projLineEtaTensorAt g φ y h h', Ext.comp_assoc_of_third_deg_zero]

/-- A class `T ∈ Extⁿ(K, M)` commuting with actions `μK`, `μM` of the Tate module commutes with the
products with `η` at `β`. -/
theorem projLineEtaAt_comp_eq_comp_projLineEtaAt
    {K M : D ⥤ AddCommGrpCat.{max u v}}
    {μK : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj K ⟶ K}
    {μM : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M}
    {n : ℕ} (T : Ext.{t} K M n)
    (hT : (Ext.mk₀ μK).comp T (zero_add n) = (T.mapExactFunctor ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor))).comp (Ext.mk₀ μM) (add_zero n))
    (β : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶
      φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free) {m : ℕ} (h : 2 + n = m) (h' : n + 2 = m) :
    (projLineEtaAt.{t, u, v} g φ K μK β).comp T h =
      T.comp (projLineEtaAt.{t, u, v} g φ M μM β) h' := by
  rw [comp_projLineEtaAt μM β T h' h, ← hT, projLineEtaAt_def, Ext.comp_assoc_of_first_deg_zero,
    Ext.comp_assoc_of_second_deg_zero]

variable (g φ) in
/-- `projLineEtaAt` is additive in the point. -/
theorem projLineEtaAt_add (M : D ⥤ AddCommGrpCat.{max u v})
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M)
    (β β' : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶
      φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free) :
    projLineEtaAt.{t, u, v} g φ M μ (β + β') =
      projLineEtaAt.{t, u, v} g φ M μ β + projLineEtaAt.{t, u, v} g φ M μ β' := by
  rw [projLineEtaAt_def, projLineEtaAt_def, projLineEtaAt_def, tensorPointNatTrans_add, Ext.mk₀_add,
    Ext.add_comp]

variable (g φ) in
/-- `projLineEtaAt` is compatible with restriction along `ψ : E ⥤ D`. -/
@[simp]
theorem mapExactFunctor_projLineEtaAt {E : Type (max u v)} [Category.{v} E]
    [HasExt.{t} (E ⥤ AddCommGrpCat.{max u v})] (ψ : E ⥤ D) (M : D ⥤ AddCommGrpCat.{max u v})
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M)
    (β : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶
      φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free) :
    (projLineEtaAt.{t, u, v} g φ M μ β).mapExactFunctor
        ((Functor.whiskeringLeft E D AddCommGrpCat.{max u v}).obj ψ) =
      projLineEtaAt.{t, u, v} g (ψ ⋙ φ) (ψ ⋙ M) (ψ.whiskerLeft μ) (ψ.whiskerLeft β) := by
  refine Eq.trans ?_ (projLineEtaAt_def.{t, u, v} g (ψ ⋙ φ) (ψ ⋙ M) (ψ.whiskerLeft μ)
    (ψ.whiskerLeft β)).symm
  rw [projLineEtaAt_def, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, mapExactFunctor_projLineEtaTensorAt,
    Functor.whiskeringLeft_obj_map, Functor.whiskeringLeft_obj_map,
    whiskerLeft_tensorPointNatTrans_app]
  -- the sides differ only in implicit objects, `ψ ⋙ (M ⊗ φ^* 𝕋)` against `(ψ ⋙ M) ⊗ (ψ ⋙ φ)^* 𝕋`
  rfl

/-- Let `S` have flat values. If `ξ` pulled back along `ρ` is `φ^* η` pulled back along `β`, then
the external product (`Ext.externalProduct`, along the action `μ`) of `y` and `ξ`, pulled back along
`s ↦ s ⊗ ρ(pt)`, is the product of `y` with `η` at `β`. -/
theorem mk₀_comp_externalProduct_eq_comp_projLineEtaAt
    {S M P : D ⥤ AddCommGrpCat.{max u v}} [S.HasFlatValues]
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M)
    {ξ : Ext.{t} P (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor) 2}
    (ρ : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶ P)
    {β : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶
      φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free}
    (hξ : (Ext.mk₀ ρ).comp ξ (zero_add 2) =
      (Ext.mk₀ β).comp ((projLineEtaClass.{t} g).mapExactFunctor
        ((Functor.whiskeringLeft D C AddCommGrpCat.{max u v}).obj φ)) (zero_add 2))
    {n m : ℕ} (y : Ext.{t} S M n) (h : n + 2 = m) :
    (Ext.mk₀ ((tensorPointNatTrans ρ).app S)).comp (Ext.externalProduct μ y ξ h) (zero_add m) =
      y.comp (projLineEtaAt.{t, u, v} g φ M μ β) h := by
  -- pulling back along `s ↦ s ⊗ ν(pt)` is pulling `ζ` back along `ν`
  have key {Q : D ⥤ AddCommGrpCat.{max u v}}
      (ν : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶ Q)
      (ζ : Ext.{t} Q (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor) 2) :
      (Ext.mk₀ ((tensorPointNatTrans ν).app S)).comp (Ext.externalProduct μ y ζ h) (zero_add m) =
        (Ext.mk₀ ((tensorPointNatTrans (𝟙 _)).app S)).comp
          (Ext.externalProduct μ y ((Ext.mk₀ ν).comp ζ (zero_add 2)) h) (zero_add m) := by
    rw [Ext.mk₀_comp_externalProduct μ y ζ h (𝟙 S) ν (γ' := (tensorPointNatTrans (𝟙 _)).app S)
      (by rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
        ← tensorPointNatTrans_app_eq_comp]), Ext.mk₀_id_comp]
  rw [key ρ ξ, hξ, ← key β, comp_projLineEtaAt μ β y h (by omega), projLineEtaTensorAt_eq_of_flat,
    Ext.externalProduct_def, Ext.comp_assoc_of_third_deg_zero]

/-- For `S` with flat values, the product of a class `y ∈ Extⁿ(S, M)` with `η` at `β` vanishes
when `η` pulls back to zero along `β`. -/
theorem comp_projLineEtaAt_eq_zero
    {S M : D ⥤ AddCommGrpCat.{max u v}} [S.HasFlatValues]
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M)
    {β : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶
      φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free}
    (hβ : (Ext.mk₀ β).comp ((projLineEtaClass.{t} g).mapExactFunctor
      ((Functor.whiskeringLeft D C AddCommGrpCat.{max u v}).obj φ)) (zero_add 2) = 0)
    {n m : ℕ} (y : Ext.{t} S M n) (h : n + 2 = m) :
    y.comp (projLineEtaAt.{t, u, v} g φ M μ β) h = 0 := by
  -- `η` at `β` is the external product with the class `0` on `ℤ[pt]`
  rw [← mk₀_comp_externalProduct_eq_comp_projLineEtaAt μ (ξ := 0) (𝟙 _)
    (by rw [Ext.comp_zero, hβ]) y h, Ext.externalProduct_zero, Ext.comp_zero]

/-- For `S` with flat values, the product of every class `y ∈ Extⁿ(S, M)` with `η` at the base
point of the line is zero. -/
theorem comp_projLineEtaAt_basePt
    {S M : D ⥤ AddCommGrpCat.{max u v}} [S.HasFlatValues]
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M)
    {n m : ℕ} (y : Ext.{t} S M n) (h : n + 2 = m) :
    y.comp (projLineEtaAt.{t, u, v} g φ M μ
      (Functor.whiskerRight (projLine.basePt (φ ⋙ g)) AddCommGrpCat.free ≫
        (Functor.associator (φ ⋙ g) projLine AddCommGrpCat.free).hom)) h = 0 := by
  refine comp_projLineEtaAt_eq_zero μ ?_ y h
  rw [mapExactFunctor_projLineEtaClass_whiskeringLeft]
  have : ∀ d : D, IsDivisibleBy (CommRingCat.additiveUnits.obj ((φ ⋙ g).obj d)) ℕ :=
    fun d ↦ hdiv (φ.obj d)
  refine mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_fst _ fun d x ↦ ?_
  have hx := projLine.basePt_app_apply (φ ⋙ g) d x
  dsimp only at hx
  rw [hx, ← projLine.mem_affineChart_iff]
  exact projLine.affinePt_mem_affineChart 0

section LineFormula

variable (g) (M : C ⥤ AddCommGrpCat.{max u v})
  (μ : ((objectwiseTensor C).flip.obj (g ⋙ CommRingCat.additiveUnits).tateFunctor).obj M ⟶ M)
  [HasExt.{t} ((g ⋙ projLine).Elements ⥤ AddCommGrpCat.{max u v})]

/-- The product with `η` on the category of elements of the line: `projLineEtaAt` at the
tautological point. -/
noncomputable def projLineCupClass :
    Ext.{t} (Functor.Elements.π (g ⋙ projLine) ⋙ M) (Functor.Elements.π (g ⋙ projLine) ⋙ M) 2 :=
  projLineEtaAt.{t, u, v} g (Functor.Elements.π (g ⋙ projLine))
    (Functor.Elements.π (g ⋙ projLine) ⋙ M) ((Functor.Elements.π (g ⋙ projLine)).whiskerLeft μ)
    (Functor.whiskerRight (Functor.tautologicalSection (g ⋙ projLine)) AddCommGrpCat.free ≫
      (Functor.associator _ _ _).hom)

/-- Defining equation of `TauCeti.projLineCupClass`. -/
theorem projLineCupClass_def :
    projLineCupClass.{t, u, v} g M μ =
      projLineEtaAt.{t, u, v} g (Functor.Elements.π (g ⋙ projLine))
        (Functor.Elements.π (g ⋙ projLine) ⋙ M) ((Functor.Elements.π (g ⋙ projLine)).whiskerLeft μ)
        (Functor.whiskerRight (Functor.tautologicalSection (g ⋙ projLine)) AddCommGrpCat.free ≫
          (Functor.associator _ _ _).hom) := by
  rfl

/-- Restricting `projLineCupClass` along a functor `ψ` into the category of elements of the line
gives the product with `η` along `ψ ⋙ π` at the restricted tautological point. -/
theorem mapExactFunctor_projLineCupClass (ψ : D ⥤ (g ⋙ projLine).Elements) :
    (projLineCupClass.{t, u, v} g M μ).mapExactFunctor
        ((Functor.whiskeringLeft D _ AddCommGrpCat.{max u v}).obj ψ) =
      projLineEtaAt.{t, u, v} g (ψ ⋙ Functor.Elements.π (g ⋙ projLine))
        (ψ ⋙ Functor.Elements.π (g ⋙ projLine) ⋙ M)
        (ψ.whiskerLeft ((Functor.Elements.π (g ⋙ projLine)).whiskerLeft μ))
        (ψ.whiskerLeft (Functor.whiskerRight (Functor.tautologicalSection (g ⋙ projLine))
          AddCommGrpCat.free ≫ (Functor.associator _ _ _).hom)) := by
  rw [projLineCupClass_def]
  -- `mapExactFunctor_projLineEtaAt`, up to the implicit objects `π ⋙ (M ⊗ 𝕋)` against
  -- `(π ⋙ M) ⊗ π^* 𝕋` in the type of the action
  exact mapExactFunctor_projLineEtaAt.{t, u, v} g _ ψ _ _ _

/-- A class `T ∈ Extⁿ(K, M)` commuting with actions `μK`, `μM` of the Tate module commutes, after
restriction to the category of elements of the line, with `projLineCupClass`. -/
theorem projLineCupClass_comp_eq_comp_projLineCupClass {K : C ⥤ AddCommGrpCat.{max u v}}
    {μK : ((objectwiseTensor C).flip.obj (g ⋙ CommRingCat.additiveUnits).tateFunctor).obj K ⟶ K}
    {μM : ((objectwiseTensor C).flip.obj (g ⋙ CommRingCat.additiveUnits).tateFunctor).obj M ⟶ M}
    {n : ℕ} (T : Ext.{t} K M n)
    (hT : (Ext.mk₀ μK).comp T (zero_add n) = (T.mapExactFunctor ((objectwiseTensor C).flip.obj
      (g ⋙ CommRingCat.additiveUnits).tateFunctor)).comp (Ext.mk₀ μM) (add_zero n))
    {m : ℕ} (h : 2 + n = m) (h' : n + 2 = m) :
    (projLineCupClass.{t, u, v} g K μK).comp (T.mapExactFunctor
        ((Functor.whiskeringLeft _ C AddCommGrpCat.{max u v}).obj
          (Functor.Elements.π (g ⋙ projLine)))) h =
      (T.mapExactFunctor ((Functor.whiskeringLeft _ C AddCommGrpCat.{max u v}).obj
        (Functor.Elements.π (g ⋙ projLine)))).comp (projLineCupClass.{t, u, v} g M μM) h' := by
  have hT' := congrArg (fun z ↦ z.mapExactFunctor ((Functor.whiskeringLeft _ C
    AddCommGrpCat.{max u v}).obj (Functor.Elements.π (g ⋙ projLine)))) hT
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Functor.whiskeringLeft_obj_map,
    ← Ext.comp_mapExactFunctor] at hT'
  rw [projLineCupClass_def, projLineCupClass_def]
  refine projLineEtaAt_comp_eq_comp_projLineEtaAt _ ?_ _ h h'
  rw [← Ext.comp_mapExactFunctor]
  -- restricting along `π` commutes with tensoring by `𝕋`: the composites
  -- `(– ⊗ 𝕋) ⋙ π^*` and `π^* ⋙ (– ⊗ π^* 𝕋)` agree (`objectwiseTensor.flip_obj_comp_whiskeringLeft`)
  exact hT'

/-- The basis `1` (index `true`) and `η` (index `false`) of the projective line formula, on the
category of elements of the line. -/
noncomputable def projLineBasis : Bool →
    TotalExt.{t} (Functor.Elements.π (g ⋙ projLine) ⋙ M) (Functor.Elements.π (g ⋙ projLine) ⋙ M)
  | true => TotalExt.mk₀ (𝟙 _)
  | false => DirectSum.of _ 2 (projLineCupClass.{t, u, v} g M μ)

/-- The index `true` of `TauCeti.projLineBasis` is the class `1`. -/
@[simp]
theorem projLineBasis_true :
    projLineBasis.{t, u, v} g M μ true = TotalExt.mk₀ (𝟙 _) := by
  rfl

/-- The index `false` of `TauCeti.projLineBasis` is `TauCeti.projLineCupClass`. -/
@[simp]
theorem projLineBasis_false :
    projLineBasis.{t, u, v} g M μ false = DirectSum.of _ 2 (projLineCupClass.{t, u, v} g M μ) := by
  rfl

/-- The projective line formula `H(ℙ¹ × S) = H(S) ⊕ η · H(S)` for the coefficient `M` with the
Tate action `μ`: the classes `1` and `η` form a Leray–Hirsch basis at every `S`. -/
def HasProjLineFormula : Prop :=
  ∀ S : C ⥤ AddCommGrpCat.{max u v}, Function.Bijective
    (TotalExt.lerayHirsch ((Functor.whiskeringLeft _ C AddCommGrpCat.{max u v}).obj
      (Functor.Elements.π (g ⋙ projLine))) (projLineBasis.{t, u, v} g M μ) S)

/-- Unfolding characterization of `TauCeti.HasProjLineFormula`. -/
theorem hasProjLineFormula_iff :
    HasProjLineFormula.{t, u, v} g M μ ↔ ∀ S : C ⥤ AddCommGrpCat.{max u v}, Function.Bijective
      (TotalExt.lerayHirsch ((Functor.whiskeringLeft _ C AddCommGrpCat.{max u v}).obj
        (Functor.Elements.π (g ⋙ projLine))) (projLineBasis.{t, u, v} g M μ) S) := by
  rfl

/-- The projective line formula in terms of `TotalExt.lineMap`: for every `S`, the map
`(a, b) ↦ π^* a + π^* b · η` is bijective. -/
theorem hasProjLineFormula_iff_bijective_lineMap :
    HasProjLineFormula.{t, u, v} g M μ ↔ ∀ S : C ⥤ AddCommGrpCat.{max u v}, Function.Bijective
      (TotalExt.lineMap ((Functor.whiskeringLeft _ C AddCommGrpCat.{max u v}).obj
        (Functor.Elements.π (g ⋙ projLine))) (DirectSum.of _ 2 (projLineCupClass.{t, u, v} g M μ))
        S) := by
  rw [hasProjLineFormula_iff]
  exact forall_congr' fun S ↦ (TotalExt.bijective_lerayHirsch_iff_bijective_lineMap _
    (projLineBasis_true g M μ) S).trans (by
      rw [projLineBasis_false]
      -- the sides differ only in implicit objects, `π ⋙ M` against its form as the value at `M` of
      -- the restriction functor `(Functor.whiskeringLeft _ _ _).obj π`
      rfl)

/-- The projective line formula as a unique decomposition: for every `S`, every class in
`TotalExt(π^* S, π^* M)` is `π^* a + π^* b · η` for a unique pair `(a, b)` of classes in
`TotalExt(S, M)`. -/
theorem hasProjLineFormula_iff_existsUnique :
    HasProjLineFormula.{t, u, v} g M μ ↔ ∀ (S : C ⥤ AddCommGrpCat.{max u v})
      (x : TotalExt.{t} (Functor.Elements.π (g ⋙ projLine) ⋙ S)
        (Functor.Elements.π (g ⋙ projLine) ⋙ M)),
      ∃! p : TotalExt.{t} S M × TotalExt.{t} S M,
        TotalExt.map ((Functor.whiskeringLeft _ C AddCommGrpCat.{max u v}).obj
            (Functor.Elements.π (g ⋙ projLine))) p.1 +
          TotalExt.comp (Z := ((Functor.whiskeringLeft _ C AddCommGrpCat.{max u v}).obj
            (Functor.Elements.π (g ⋙ projLine))).obj M)
            (TotalExt.map ((Functor.whiskeringLeft _ C AddCommGrpCat.{max u v}).obj
              (Functor.Elements.π (g ⋙ projLine))) p.2)
            (DirectSum.of _ 2 (projLineCupClass.{t, u, v} g M μ)) = x := by
  simp only [hasProjLineFormula_iff_bijective_lineMap, Function.bijective_iff_existsUnique,
    TotalExt.lineMap_apply]
  -- the sides differ only in implicit objects: `π ⋙ S` and `π ⋙ M` against their forms as values
  -- of the restriction functor `(Functor.whiskeringLeft _ _ _).obj π`
  -- (`Functor.whiskeringLeft_obj_obj`)
  rfl

variable {g M μ} in
/-- Under the projective line formula, the product with `η` is injective: for every `S`, the map
`TotalExt(S, M) → TotalExt(π^* S, π^* M)`, `b ↦ π^* b · η`, is injective. See
`CategoryTheory.Abelian.TotalExt.lineIntegrate_comp_right` for a left inverse. -/
theorem HasProjLineFormula.map_comp_projLineCupClass_injective
    (h : HasProjLineFormula.{t, u, v} g M μ) (S : C ⥤ AddCommGrpCat.{max u v}) :
    Function.Injective fun b : TotalExt.{t} S M ↦ TotalExt.comp
      (TotalExt.map ((Functor.whiskeringLeft _ C AddCommGrpCat.{max u v}).obj
        (Functor.Elements.π (g ⋙ projLine))) b)
      (DirectSum.of _ 2 (projLineCupClass.{t, u, v} g M μ)) :=
  Function.LeftInverse.injective (TotalExt.lineIntegrate_comp_right
    ((hasProjLineFormula_iff_bijective_lineMap g M μ).mp h S))

end LineFormula

end TauCeti
