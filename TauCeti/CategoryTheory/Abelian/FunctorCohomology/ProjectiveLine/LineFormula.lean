/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.FunctorTensor.FreeProd
public import TauCeti.Algebra.Homology.Ext.FiniteLerayHirsch
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ProjectiveLine.ChernClass
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.Class
public import TauCeti.CategoryTheory.Elements.TautologicalSection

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

* `CategoryTheory.tensorPointNatTrans`: the natural map `S ⟶ S ⊗ T`, `s ↦ s ⊗ₜ β(pt)`, of a point
  `β : ℤ[pt] ⟶ T`.
* `TauCeti.projLineEtaTensor`, `TauCeti.projLineEtaTensorAt`: the classes `S ⊗ φ^* η`.
* `TauCeti.projLineEtaAt`: the product with `η` at a point.
* `TauCeti.tateMulClass`: the product of a class with a class valued in `φ^* 𝕋`.
* `TauCeti.projLine.basePt`: the base point `affinePt 0` of the line.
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
  point.
* `TauCeti.mk₀_comp_tateMulClass_eq_comp_projLineEtaAt`: the product `TauCeti.tateMulClass` with a
  class `ξ ∈ Ext²(P, φ^* 𝕋)` that pulls back along a point of `P` to `η` at `β` gives the product
  with `η` at `β`.
* `TauCeti.HasProjLineFormula.injective_comp_projLineCupClass`: under the projective line formula,
  the product `b ↦ π^* b · η` with `η` is injective.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), as in
leanprover-community/riemann-hypothesis at `bc0e48a9c6`, file
`src/Lib/Cohomology/ProjectiveLine/ChernClass.lean` (`New.Variety.TorsionCoeff.etaTensor`,
`New.Variety.etaTensorClass`, `New.Variety.etaTensorClass_naturality`,
`New.Variety.map_restrictAlong_etaTensorClass`, `New.Variety.etaTensorClass_of_hasFlatValues`,
`New.Variety.projLine.basePt`, `New.Variety.TorsionCoeff.etaAt`,
`New.Variety.TorsionCoeff.comp_etaAt`, `New.Variety.TorsionCoeff.etaAt_naturality`,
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
open scoped TensorProduct

universe t u v w u' v'

namespace TauCeti

section TensorPoint

variable {D : Type u'} [Category.{v'} D] {T : D ⥤ AddCommGrpCat.{w}}

/-- A point `β : ℤ[pt] ⟶ T` gives a compatible family of elements `β(pt) ∈ T.obj d`. -/
theorem tensorPoint_naturality (β : (Functor.const D).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free ⟶ T)
    {c d : D} (f : c ⟶ d) :
    T.map f (β.app c (AddCommGrpCat.freeMk PUnit.unit)) =
      β.app d (AddCommGrpCat.freeMk PUnit.unit) := by
  rw [← NatTrans.naturality_apply β f]
  simp only [Functor.comp_map, Functor.const_obj_map]
  rw [show AddCommGrpCat.free.map (𝟙 PUnit.{w + 1}) = 𝟙 _ from AddCommGrpCat.free.map_id _]
  -- `𝟙 _` applied to `freeMk PUnit.unit` is `freeMk PUnit.unit` by definition
  rfl

/-- Given a point `β : ℤ[pt] ⟶ T`, the natural transformation `S ⟶ S ⊗ T`, `s ↦ s ⊗ₜ β(pt)`. -/
noncomputable def tensorPointNatTrans
    (β : (Functor.const D).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free ⟶ T) :
    𝟭 (D ⥤ AddCommGrpCat.{w}) ⟶ (objectwiseTensor D).flip.obj T :=
  tensorSectionNatTrans (fun d ↦ β.app d (AddCommGrpCat.freeMk PUnit.unit))
    (tensorPoint_naturality β)

/-- Evaluation of `tensorPointNatTrans β` on an element `s : S.obj d`. -/
theorem tensorPointNatTrans_app_app_apply
    (β : (Functor.const D).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free ⟶ T)
    (S : D ⥤ AddCommGrpCat.{w}) (d : D) (s : S.obj d) :
    ((tensorPointNatTrans β).app S).app d s =
      (s ⊗ₜ[ℤ] β.app d (AddCommGrpCat.freeMk PUnit.unit) : S.obj d ⊗[ℤ] T.obj d) :=
  tensorSectionNatTrans_app_app_apply _ (tensorPoint_naturality β) S d s

/-- `tensorPointNatTrans` is additive in the point. -/
theorem tensorPointNatTrans_add
    (β β' : (Functor.const D).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free ⟶ T)
    (S : D ⥤ AddCommGrpCat.{w}) :
    (tensorPointNatTrans (β + β')).app S =
      (tensorPointNatTrans β).app S + (tensorPointNatTrans β').app S := by
  refine NatTrans.ext (funext fun d ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦ ?_))
  rw [NatTrans.app_add, AddCommGrpCat.hom_add_apply, tensorPointNatTrans_app_app_apply,
    tensorPointNatTrans_app_app_apply, tensorPointNatTrans_app_app_apply, NatTrans.app_add,
    AddCommGrpCat.hom_add_apply, TensorProduct.tmul_add]
  -- both sides are `s ⊗ₜ β(pt) + s ⊗ₜ β'(pt)`, with `s` read in `(𝟭 _).obj S` or `S`
  rfl

/-- `s ↦ s ⊗ₜ β(pt)` is `s ↦ s ⊗ₜ pt` followed by `S ⊗ β`. -/
theorem tensorPointNatTrans_app_eq_comp
    (β : (Functor.const D).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free ⟶ T)
    (S : D ⥤ AddCommGrpCat.{w}) :
    (tensorPointNatTrans β).app S =
      (tensorPointNatTrans (𝟙 ((Functor.const D).obj PUnit.{w + 1} ⋙
        AddCommGrpCat.free))).app S ≫ ((objectwiseTensor D).obj S).map β := by
  refine NatTrans.ext (funext fun d ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦ ?_))
  rw [NatTrans.comp_app, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
    tensorPointNatTrans_app_app_apply, tensorPointNatTrans_app_app_apply,
    objectwiseTensor.obj_map_app_tmul]
  -- `(𝟙 _).app d` applied to `freeMk PUnit.unit` is `freeMk PUnit.unit` by definition
  rfl

/-- Restricting `s ↦ s ⊗ₜ β(pt)` along `ψ` is `s ↦ s ⊗ₜ (ψ.whiskerLeft β)(pt)`. -/
theorem whiskerLeft_tensorPointNatTrans_app {E : Type*} [Category* E] (ψ : E ⥤ D)
    (β : (Functor.const D).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free ⟶ T)
    (S : D ⥤ AddCommGrpCat.{w}) :
    ψ.whiskerLeft ((tensorPointNatTrans β).app S) =
      (tensorPointNatTrans (ψ.whiskerLeft β)).app (ψ ⋙ S) := by
  refine NatTrans.ext (funext fun e ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦ ?_))
  rw [Functor.whiskerLeft_app]
  exact (tensorPointNatTrans_app_app_apply β S (ψ.obj e) s).trans
    (tensorPointNatTrans_app_app_apply (ψ.whiskerLeft β) (ψ ⋙ S) e s).symm

end TensorPoint

/-- The free abelian functor on the projective line along `g` has flat values. -/
instance hasFlatValues_comp_projLine_comp_free {C : Type*} [Category* C]
    (g : C ⥤ CommRingCat.{w}) : (g ⋙ projLine ⋙ AddCommGrpCat.free).HasFlatValues :=
  inferInstanceAs ((g ⋙ projLine) ⋙ AddCommGrpCat.free).HasFlatValues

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

/-- For `S` with flat values, `projLineEtaTensorAt g φ S` is `S ⊗ φ^* η`. -/
theorem projLineEtaTensorAt_eq_of_flat (S : D ⥤ AddCommGrpCat.{max u v}) [S.HasFlatValues] :
    projLineEtaTensorAt.{t, u, v} g φ S =
      ((projLineEtaClass.{t} g).mapExactFunctor
        ((Functor.whiskeringLeft D C AddCommGrpCat.{max u v}).obj φ)).mapExactFunctor
        ((objectwiseTensor D).obj S) :=
  (isTensorClass_projLineEtaTensor.{t, u, v} g).eq_of_flat D φ S

/-- `projLineEtaTensorAt` is compatible with restriction along `ψ : E ⥤ D`. -/
theorem mapExactFunctor_projLineEtaTensorAt {E : Type (max u v)} [Category.{v} E]
    [HasExt.{t} (E ⥤ AddCommGrpCat.{max u v})] (ψ : E ⥤ D) (S : D ⥤ AddCommGrpCat.{max u v}) :
    (projLineEtaTensorAt.{t, u, v} g φ S).mapExactFunctor
        ((Functor.whiskeringLeft E D AddCommGrpCat.{max u v}).obj ψ) =
      projLineEtaTensorAt.{t, u, v} g (ψ ⋙ φ) (ψ ⋙ S) :=
  (isTensorClass_projLineEtaTensor.{t, u, v} g).restrict D φ S E ψ

/-- `projLineEtaTensorAt` is natural in the coefficient, for classes of every degree. -/
theorem mapExactFunctor_comp_projLineEtaTensorAt [EnoughInjectives (D ⥤ AddCommGrpCat.{max u v})]
    {S S' : D ⥤ AddCommGrpCat.{max u v}} {n m : ℕ} (y : Ext.{t} S S' n) (h : n + 2 = m)
    (h' : 2 + n = m) :
    (y.mapExactFunctor ((objectwiseTensor D).flip.obj
        (φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free))).comp
        (projLineEtaTensorAt.{t, u, v} g φ S') h =
      (projLineEtaTensorAt.{t, u, v} g φ S).comp (y.mapExactFunctor ((objectwiseTensor D).flip.obj
        (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor))) h' := by
  have hc := (isTensorClass_projLineEtaTensor.{t, u, v} g).comm D φ S S' (DirectSum.of _ n y)
  rw [TotalExt.map_of, TotalExt.map_of, TotalExt.comp_of_of _ _ h,
    TotalExt.comp_of_of _ _ h'] at hc
  exact DirectSum.of_injective m hc

/-- `M ⊗ φ^* η` followed by an action `μ : M ⊗ φ^* 𝕋 ⟶ M` of the Tate module. -/
noncomputable def projLineEtaTensorAct (M : D ⥤ AddCommGrpCat.{max u v})
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M) :
    Ext.{t} (((objectwiseTensor D).flip.obj (φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free)).obj M)
      M 2 :=
  (projLineEtaTensorAt.{t, u, v} g φ M).comp (Ext.mk₀ μ : Ext.{t} _ _ 0) (add_zero 2)

/-- Defining equation of `TauCeti.projLineEtaTensorAct`. -/
theorem projLineEtaTensorAct_def (M : D ⥤ AddCommGrpCat.{max u v})
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M) :
    projLineEtaTensorAct.{t, u, v} g φ M μ =
      (projLineEtaTensorAt.{t, u, v} g φ M).comp (Ext.mk₀ μ) (add_zero 2) := by
  rfl

omit hdiv [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v})] in
/-- The map `M ⟶ M ⊗ φ^* ℤ[g ⋙ projLine]`, `m ↦ m ⊗ β(pt)`, as a class of degree `0`. -/
noncomputable def projLineTensorPoint (M : D ⥤ AddCommGrpCat.{max u v})
    (β : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶
      φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free) :
    Ext.{t} M (((objectwiseTensor D).flip.obj (φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free)).obj M) 0 :=
  Ext.mk₀ ((tensorPointNatTrans β).app M : M ⟶
    ((objectwiseTensor D).flip.obj (φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free)).obj M)

omit hdiv [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v})] in
/-- Defining equation of `TauCeti.projLineTensorPoint`. -/
theorem projLineTensorPoint_def (M : D ⥤ AddCommGrpCat.{max u v})
    (β : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶
      φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free) :
    projLineTensorPoint.{t, u, v} g φ M β = Ext.mk₀ ((tensorPointNatTrans β).app M) := by
  rfl

/-- The product with `η` at a point `β` of `φ ⋙ ℤ[g ⋙ projLine]`, for a coefficient `M` with an
action `μ : M ⊗ φ^* 𝕋 ⟶ M` of the Tate module: the class in `Ext²(M, M)` of the composite of
`m ↦ m ⊗ β(pt)`, of `M ⊗ φ^* η` and of `μ`. -/
noncomputable def projLineEtaAt (M : D ⥤ AddCommGrpCat.{max u v})
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M)
    (β : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶
      φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free) :
    Ext.{t} M M 2 :=
  Ext.comp (projLineTensorPoint.{t, u, v} g φ M β)
    (projLineEtaTensorAct.{t, u, v} g φ M μ) (zero_add 2)

/-- Defining equation of `TauCeti.projLineEtaAt`. -/
theorem projLineEtaAt_def (M : D ⥤ AddCommGrpCat.{max u v})
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M)
    (β : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶
      φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free) :
    projLineEtaAt.{t, u, v} g φ M μ β =
      (projLineTensorPoint.{t, u, v} g φ M β).comp
        (projLineEtaTensorAct.{t, u, v} g φ M μ) (zero_add 2) := by
  rfl

variable {g φ}

omit hdiv [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v})] in
/-- Pulling a class `y ∈ Extⁿ(S, M)` back along `m ↦ m ⊗ β(pt)` is pulling `y ⊗ φ^* ℤ[g ⋙ projLine]`
back along `s ↦ s ⊗ β(pt)`. -/
theorem comp_projLineTensorPoint {S M : D ⥤ AddCommGrpCat.{max u v}} {n : ℕ} (y : Ext.{t} S M n)
    (β : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶
      φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free) :
    y.comp (projLineTensorPoint.{t, u, v} g φ M β) (add_zero n) =
      (projLineTensorPoint.{t, u, v} g φ S β).comp (y.mapExactFunctor ((objectwiseTensor D).flip.obj
        (φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free))) (zero_add n) := by
  have hy := Ext.mapExactFunctor_comp_mk₀_natTransApp y (tensorPointNatTrans β)
  rw [Ext.id_mapExactFunctor] at hy
  -- `projLineTensorPoint` is by definition `Ext.mk₀` of `(tensorPointNatTrans β).app _`
  exact hy

/-- The product of a class `y ∈ Extⁿ(S, M)` with `projLineEtaAt g φ M μ β`: the composite of
`s ↦ s ⊗ β(pt)`, of `S ⊗ φ^* η`, of `y ⊗ φ^* 𝕋` and of `μ`. -/
theorem comp_projLineEtaAt [EnoughInjectives (D ⥤ AddCommGrpCat.{max u v})]
    {S M : D ⥤ AddCommGrpCat.{max u v}}
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M)
    (β : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶
      φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free) {n m : ℕ} (y : Ext.{t} S M n) (h : n + 2 = m)
    (h' : 2 + n = m) :
    y.comp (projLineEtaAt.{t, u, v} g φ M μ β) h =
      (projLineTensorPoint.{t, u, v} g φ S β).comp ((projLineEtaTensorAt.{t, u, v} g φ S).comp
        ((y.mapExactFunctor ((objectwiseTensor D).flip.obj
          (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor))).comp (Ext.mk₀ μ) (add_zero n)) h')
        (zero_add m) := by
  calc y.comp (projLineEtaAt.{t, u, v} g φ M μ β) h
      = (y.comp (projLineTensorPoint.{t, u, v} g φ M β) (add_zero n)).comp
          (projLineEtaTensorAct.{t, u, v} g φ M μ) h :=
        (Ext.comp_assoc _ _ _ (add_zero n) (zero_add 2) (by omega)).symm
    _ = (projLineTensorPoint.{t, u, v} g φ S β).comp
          (((y.mapExactFunctor ((objectwiseTensor D).flip.obj
            (φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free))).comp
            (projLineEtaTensorAt.{t, u, v} g φ M) h).comp (Ext.mk₀ μ) (add_zero m))
          (zero_add m) := by
        rw [comp_projLineTensorPoint, Ext.comp_assoc_of_first_deg_zero, projLineEtaTensorAct,
          ← Ext.comp_assoc_of_third_deg_zero]
    _ = _ := by
        rw [mapExactFunctor_comp_projLineEtaTensorAt g φ y h h', Ext.comp_assoc_of_third_deg_zero]

/-- A class `T ∈ Extⁿ(K, M)` commuting with actions `μK`, `μM` of the Tate module commutes with the
products with `η` at `β`. -/
theorem projLineEtaAt_comp_eq_comp_projLineEtaAt [EnoughInjectives (D ⥤ AddCommGrpCat.{max u v})]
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
  rw [comp_projLineEtaAt μM β T h' h, ← hT, projLineEtaAt, Ext.comp_assoc_of_first_deg_zero,
    projLineEtaTensorAct, Ext.comp_assoc_of_second_deg_zero]

variable (g φ) in
/-- `projLineEtaAt` is additive in the point. -/
theorem projLineEtaAt_add (M : D ⥤ AddCommGrpCat.{max u v})
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M)
    (β β' : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶
      φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free) :
    projLineEtaAt.{t, u, v} g φ M μ (β + β') =
      projLineEtaAt.{t, u, v} g φ M μ β + projLineEtaAt.{t, u, v} g φ M μ β' := by
  unfold projLineEtaAt projLineTensorPoint
  rw [tensorPointNatTrans_add, Ext.mk₀_add, Ext.add_comp]

variable (g φ) in
/-- `projLineEtaAt` is compatible with restriction along `ψ : E ⥤ D`. -/
theorem mapExactFunctor_projLineEtaAt {E : Type (max u v)} [Category.{v} E]
    [HasExt.{t} (E ⥤ AddCommGrpCat.{max u v})] (ψ : E ⥤ D) (M : D ⥤ AddCommGrpCat.{max u v})
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M)
    (β : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶
      φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free) :
    (projLineEtaAt.{t, u, v} g φ M μ β).mapExactFunctor
        ((Functor.whiskeringLeft E D AddCommGrpCat.{max u v}).obj ψ) =
      projLineEtaAt.{t, u, v} g (ψ ⋙ φ) (ψ ⋙ M) (ψ.whiskerLeft μ) (ψ.whiskerLeft β) := by
  unfold projLineEtaAt projLineEtaTensorAct projLineTensorPoint
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, mapExactFunctor_projLineEtaTensorAt,
    Functor.whiskeringLeft_obj_map, Functor.whiskeringLeft_obj_map,
    whiskerLeft_tensorPointNatTrans_app]
  -- the sides differ only in implicit objects, `ψ ⋙ (M ⊗ φ^* 𝕋)` against `(ψ ⋙ M) ⊗ (ψ ⋙ φ)^* 𝕋`
  rfl

/-- For `S` with flat values, the product of a class `y ∈ Extⁿ(S, M)` with `η` at `β` vanishes
when `η` pulls back to zero along `β`. -/
theorem comp_projLineEtaAt_eq_zero [EnoughInjectives (D ⥤ AddCommGrpCat.{max u v})]
    {S M : D ⥤ AddCommGrpCat.{max u v}} [S.HasFlatValues]
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M)
    {β : (Functor.const D).obj PUnit.{max u v + 1} ⋙ AddCommGrpCat.free ⟶
      φ ⋙ g ⋙ projLine ⋙ AddCommGrpCat.free}
    (hβ : (Ext.mk₀ β).comp ((projLineEtaClass.{t} g).mapExactFunctor
      ((Functor.whiskeringLeft D C AddCommGrpCat.{max u v}).obj φ)) (zero_add 2) = 0)
    {n m : ℕ} (y : Ext.{t} S M n) (h : n + 2 = m) :
    y.comp (projLineEtaAt.{t, u, v} g φ M μ β) h = 0 := by
  have key : (Ext.mk₀ (((objectwiseTensor D).obj S).map β)).comp
      (projLineEtaTensorAt.{t, u, v} g φ S) (zero_add 2) = 0 := by
    rw [projLineEtaTensorAt_eq_of_flat, ← Ext.mapExactFunctor_mk₀, ← Ext.mapExactFunctor_comp, hβ,
      Ext.mapExactFunctor_zero]
  rw [comp_projLineEtaAt μ β y h (by omega), projLineTensorPoint, tensorPointNatTrans_app_eq_comp,
    ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_first_deg_zero,
    ← Ext.comp_assoc_of_first_deg_zero (Ext.mk₀ (((objectwiseTensor D).obj S).map β)), key,
    Ext.zero_comp, Ext.comp_zero]

omit hdiv [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v})] in
/-- The product of `y ∈ Extⁿ(S, M)` with a class `ξ ∈ Extᵏ(P, φ^* 𝕋)`, for `S` with flat values and
an action `μ : M ⊗ φ^* 𝕋 ⟶ M` of the Tate module: `S ⊗ ξ`, followed by `y ⊗ φ^* 𝕋` and `μ`. -/
noncomputable def tateMulClass {S M P : D ⥤ AddCommGrpCat.{max u v}} [S.HasFlatValues]
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M)
    {k n m : ℕ} (ξ : Ext.{t} P (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor) k)
    (y : Ext.{t} S M n) (h : k + n = m) :
    Ext.{t} (((objectwiseTensor D).obj S).obj P) M m :=
  (ξ.mapExactFunctor ((objectwiseTensor D).obj S)).comp
    ((y.mapExactFunctor ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor))).comp (Ext.mk₀ μ) (add_zero n)) h

omit hdiv [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v})] in
/-- Pulling `tateMulClass μ ξ y` back along `S ⊗ ρ` is the product with `ρ^* ξ`. -/
theorem mk₀_map_comp_tateMulClass {S M P P' : D ⥤ AddCommGrpCat.{max u v}} [S.HasFlatValues]
    (μ : ((objectwiseTensor D).flip.obj
      (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor)).obj M ⟶ M)
    {k n m : ℕ} (ρ : P' ⟶ P) (ξ : Ext.{t} P (φ ⋙ (g ⋙ CommRingCat.additiveUnits).tateFunctor) k)
    (y : Ext.{t} S M n) (h : k + n = m) :
    (Ext.mk₀ (((objectwiseTensor D).obj S).map ρ)).comp (tateMulClass μ ξ y h) (zero_add m) =
      tateMulClass μ ((Ext.mk₀ ρ).comp ξ (zero_add k)) y h := by
  rw [tateMulClass, tateMulClass, ← Ext.comp_assoc_of_first_deg_zero, ← Ext.mapExactFunctor_mk₀,
    ← Ext.mapExactFunctor_comp]

/-- Let `S` have flat values. If `ξ` pulled back along `ρ` is `φ^* η` pulled back along `β`, then
the product of `y` with `ξ`, pulled back along `s ↦ s ⊗ ρ(pt)`, is the product of `y` with `η` at
`β`. -/
theorem mk₀_comp_tateMulClass_eq_comp_projLineEtaAt
    [EnoughInjectives (D ⥤ AddCommGrpCat.{max u v})]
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
    {n m : ℕ} (y : Ext.{t} S M n) (h : 2 + n = m) (h' : n + 2 = m) :
    (Ext.mk₀ ((tensorPointNatTrans ρ).app S)).comp (tateMulClass μ ξ y h) (zero_add m) =
      y.comp (projLineEtaAt.{t, u, v} g φ M μ β) h' := by
  rw [comp_projLineEtaAt μ β y h' h, projLineEtaTensorAt_eq_of_flat, projLineTensorPoint_def,
    tensorPointNatTrans_app_eq_comp β, tensorPointNatTrans_app_eq_comp ρ, ← Ext.mk₀_comp_mk₀,
    ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_first_deg_zero, Ext.comp_assoc_of_first_deg_zero,
    mk₀_map_comp_tateMulClass, hξ, tateMulClass, ← Ext.comp_assoc_of_first_deg_zero,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_first_deg_zero,
    Ext.comp_assoc_of_first_deg_zero]

/-- The constant base point `affinePt 0` of `projLine`, as a section of `h ⋙ projLine` for a
ring-valued functor `h : D ⥤ CommRingCat`. -/
def projLine.basePt {E : Type*} [Category* E] (h : E ⥤ CommRingCat.{w}) :
    (Functor.const E).obj PUnit.{w + 1} ⟶ h ⋙ projLine where
  app _ := TypeCat.ofHom fun _ ↦ projLine.affinePt 0
  naturality _ _ f := by
    ext
    -- both sides evaluate the constant map `_ ↦ affinePt 0`, the right one after `h.map f`
    change projLine.affinePt 0 = projLine.map (h.map f) (projLine.affinePt 0)
    exact ((projLine.map_affinePt _ _).trans (congrArg _ (map_zero _))).symm

/-- Evaluation of `TauCeti.projLine.basePt`. -/
theorem projLine.basePt_app_apply {E : Type*} [Category* E] (h : E ⥤ CommRingCat.{w}) (e : E)
    (x : PUnit.{w + 1}) :
    (show PUnit.{w + 1} ⟶ projLine.obj (h.obj e) from (projLine.basePt h).app e) x =
      projLine.affinePt 0 := by
  rfl

/-- For `S` with flat values, the product of every class `y ∈ Extⁿ(S, M)` with `η` at the base
point of the line is zero. -/
theorem comp_projLineEtaAt_basePt [EnoughInjectives (D ⥤ AddCommGrpCat.{max u v})]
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
  exact mk₀_comp_projLineEtaClass_eq_zero_of_isUnit_fst _ fun _ _ ↦
    (projLine.mem_affineChart_iff _).mp (projLine.affinePt_mem_affineChart 0)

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

/-- Under the projective line formula, the product with `η` is injective: for every `S`, the map
`TotalExt(S, M) → TotalExt(π^* S, π^* M)`, `b ↦ π^* b · η`, is injective, being the restriction of
the Leray–Hirsch map to the summand of `η`. -/
theorem HasProjLineFormula.injective_comp_projLineCupClass
    (h : HasProjLineFormula.{t, u, v} g M μ) (S : C ⥤ AddCommGrpCat.{max u v}) :
    Function.Injective fun b : TotalExt.{t} S M ↦ TotalExt.comp
      (TotalExt.map ((Functor.whiskeringLeft _ C AddCommGrpCat.{max u v}).obj
        (Functor.Elements.π (g ⋙ projLine))) b)
      (DirectSum.of _ 2 (projLineCupClass.{t, u, v} g M μ)) := by
  classical
  intro b b' hb
  refine DirectSum.of_injective (β := fun _ : Bool ↦ TotalExt.{t} S M) false ((h S).injective ?_)
  rw [TotalExt.lerayHirsch_of, TotalExt.lerayHirsch_of, projLineBasis_false]
  exact hb

end LineFormula

end TauCeti
