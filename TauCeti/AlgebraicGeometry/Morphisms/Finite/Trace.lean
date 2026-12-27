/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.RingTheory.Trace.Projective
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# The trace of a finite locally free morphism of schemes

Let `π : X ⟶ Y` be a finite, flat morphism of schemes which is locally of finite presentation.
Over an affine open `V` of `Y` the ring of functions on `π ⁻¹ᵁ V` is a finite projective algebra
over the ring of functions on `V`, so it has a trace `Algebra.projectiveTrace`. These traces
commute with restriction and glue to a morphism of `𝒪_Y`-modules `Tr_π : π_* 𝒪_X ⟶ 𝒪_Y`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.trace π`: the trace `π_* 𝒪_X ⟶ 𝒪_Y`.

## Main statements

* `AlgebraicGeometry.Scheme.Hom.trace_app_apply`: over an affine open `V`, the trace is the trace
  of the finite projective algebra `Γ(X, π ⁻¹ᵁ V)` over `Γ(Y, V)`.

## References

* The Stacks Project, Exercise 111.22.7 (02DV), the trace of a finite locally free morphism.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (π : X ⟶ Y) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]

/-- The trace over an affine open of the target. -/
private noncomputable def affineTrace {V : Y.Opens} (hV : IsAffineOpen V) :
    Γ(X, π ⁻¹ᵁ V) →+ Γ(Y, V) :=
  letI := (π.app V).hom.toAlgebra
  haveI : Module.Finite Γ(Y, V) Γ(X, π ⁻¹ᵁ V) := π.finite_app V hV
  haveI := π.projective_app ⟨V, hV⟩
  (Algebra.projectiveTrace Γ(Y, V) Γ(X, π ⁻¹ᵁ V)).toAddMonoidHom

private theorem affineTrace_mul {V : Y.Opens} (hV : IsAffineOpen V) (r : Γ(Y, V))
    (s : Γ(X, π ⁻¹ᵁ V)) : π.affineTrace hV (π.app V r * s) = r * π.affineTrace hV s := by
  let := (π.app V).hom.toAlgebra
  have : Module.Finite Γ(Y, V) Γ(X, π ⁻¹ᵁ V) := π.finite_app V hV
  have := π.projective_app ⟨V, hV⟩
  exact (Algebra.projectiveTrace Γ(Y, V) Γ(X, π ⁻¹ᵁ V)).map_smul r s

private theorem affineTrace_restrict {V V' : Y.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    (i : V' ⟶ V) (s : Γ(X, π ⁻¹ᵁ V)) :
    π.affineTrace hV' (X.presheaf.map ((Opens.map π.base).map i).op s) =
      Y.presheaf.map i.op (π.affineTrace hV s) := by
  have H : IsPullback (𝟙 X) π π (𝟙 Y) := .of_horiz_isIso ⟨by simp⟩
  have hUY : π ⁻¹ᵁ V' = (𝟙 X) ⁻¹ᵁ (π ⁻¹ᵁ V) ⊓ π ⁻¹ᵁ V' :=
    (inf_eq_right.mpr ((Opens.map π.base).map i).le).symm
  have P := (isIso_pushoutSection_iff H (US := V) (UT := V') (UX := π ⁻¹ᵁ V) i.le le_rfl hUY).mp
    (isIso_pushoutSection_of_isAffineOpen H i.le le_rfl hUY hV hV' (hV.preimage π))
  have e₁ : (𝟙 Y : Y ⟶ Y).appLE V V' i.le = Y.presheaf.map i.op := by
    simp [Scheme.Hom.appLE]
    rfl
  have e₂ : (𝟙 X : X ⟶ X).appLE (π ⁻¹ᵁ V) (π ⁻¹ᵁ V') (hUY.le.trans inf_le_left) =
      X.presheaf.map ((Opens.map π.base).map i).op := by
    simp [Scheme.Hom.appLE]
    rfl
  rw [e₁, e₂, ← Scheme.Hom.app_eq_appLE, ← Scheme.Hom.app_eq_appLE] at P
  let := (π.app V).hom.toAlgebra
  let := (π.app V').hom.toAlgebra
  let := (Y.presheaf.map i.op).hom.toAlgebra
  let := (X.presheaf.map ((Opens.map π.base).map i).op).hom.toAlgebra
  let := ((π.app V').hom.comp (Y.presheaf.map i.op).hom).toAlgebra
  have : IsScalarTower Γ(Y, V) Γ(Y, V') Γ(X, π ⁻¹ᵁ V') := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(Y, V) Γ(X, π ⁻¹ᵁ V) Γ(X, π ⁻¹ᵁ V') :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom P.w.symm)
  have : Algebra.IsPushout Γ(Y, V) Γ(Y, V') Γ(X, π ⁻¹ᵁ V) Γ(X, π ⁻¹ᵁ V') :=
    (CommRingCat.isPushout_iff_isPushout ..).mp P.flip
  have : Module.Finite Γ(Y, V) Γ(X, π ⁻¹ᵁ V) := π.finite_app V hV
  have := π.projective_app ⟨V, hV⟩
  have : Module.Finite Γ(Y, V') Γ(X, π ⁻¹ᵁ V') := π.finite_app V' hV'
  have := π.projective_app ⟨V', hV'⟩
  exact Algebra.projectiveTrace_algebraMap_of_isPushout Γ(Y, V') Γ(X, π ⁻¹ᵁ V') s

private theorem isBasis_range_affineOpens (Y : Scheme.{u}) :
    Opens.IsBasis (Set.range ((↑) : Y.affineOpens → Y.Opens)) := by
  simpa only [Subtype.range_coe] using Y.isBasis_affineOpens

/-- The glued trace, as a morphism of presheaves of abelian groups. -/
private noncomputable def tracePresheaf :
    ((Scheme.Modules.pushforward π).obj (SheafOfModules.unit X.ringCatSheaf)).presheaf ⟶
      Scheme.Modules.presheaf (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) :=
  TopCat.Sheaf.restrictHomEquivHom (B := ((↑) : Y.affineOpens → Y.Opens)) _
    ⟨_, Scheme.Modules.isSheaf (SheafOfModules.unit Y.ringCatSheaf : Y.Modules)⟩
    (isBasis_range_affineOpens Y)
    { app := fun V => AddCommGrpCat.ofHom (π.affineTrace V.unop.property)
      naturality := fun V V' f => by
        ext s
        exact π.affineTrace_restrict V.unop.property V'.unop.property f.unop.hom s }

/-- The sections of the glued trace over an open. -/
private noncomputable def traceSections (U : Y.Opens) : Γ(X, π ⁻¹ᵁ U) →+ Γ(Y, U) :=
  (π.tracePresheaf.app (op U)).hom

private theorem traceSections_affine {V : Y.Opens} (hV : IsAffineOpen V) (s : Γ(X, π ⁻¹ᵁ V)) :
    π.traceSections V s = π.affineTrace hV s :=
  ConcreteCategory.congr_hom (show π.tracePresheaf.app (op V) =
      AddCommGrpCat.ofHom (π.affineTrace hV) from
    TopCat.Sheaf.extend_hom_app (B := ((↑) : Y.affineOpens → Y.Opens)) _ _ _ _
      (⟨V, hV⟩ : Y.affineOpens)) s

private theorem traceSections_restrict {U V : Y.Opens} (i : V ⟶ U) (s : Γ(X, π ⁻¹ᵁ U)) :
    π.traceSections V (X.presheaf.map ((Opens.map π.base).map i).op s) =
      Y.presheaf.map i.op (π.traceSections U s) :=
  ConcreteCategory.congr_hom (π.tracePresheaf.naturality i.op) s

private theorem traceSections_mul (U : Y.Opens) (r : Γ(Y, U)) (s : Γ(X, π ⁻¹ᵁ U)) :
    π.traceSections U (π.app U r * s) = r * π.traceSections U s := by
  refine Y.sheaf.eq_of_locally_eq' (fun V : {V : Y.affineOpens // V.val ≤ U} => V.val.val) U
    (fun V => homOfLE V.property) (fun x hx => ?_) _ _ (fun V => ?_)
  · obtain ⟨W, hW, hxW, hWU⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hx
    exact Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, hWU⟩, hxW⟩
  · change Y.presheaf.map (homOfLE V.property).op (π.traceSections U (π.app U r * s)) =
      Y.presheaf.map (homOfLE V.property).op (r * π.traceSections U s)
    have hr : X.presheaf.map ((Opens.map π.base).map (homOfLE V.property)).op (π.app U r) =
        π.app V.val.val (Y.presheaf.map (homOfLE V.property).op r) :=
      (ConcreteCategory.congr_hom (π.naturality (homOfLE V.property).op) r).symm
    rw [map_mul (ConcreteCategory.hom (Y.presheaf.map (homOfLE V.property).op)),
      ← traceSections_restrict, ← traceSections_restrict,
      map_mul (ConcreteCategory.hom (X.presheaf.map ((Opens.map π.base).map
        (homOfLE V.property)).op)), hr,
      traceSections_affine π V.val.property, traceSections_affine π V.val.property]
    exact π.affineTrace_mul V.val.property _ _

/-- **The trace `π_* 𝒪_X ⟶ 𝒪_Y` of a finite locally free morphism `π : X ⟶ Y`**, the morphism of
`𝒪_Y`-modules which over every affine open `V` of `Y` is the trace of the finite projective algebra
`Γ(X, π ⁻¹ᵁ V)` over `Γ(Y, V)` (`AlgebraicGeometry.Scheme.Hom.trace_app_apply`). -/
noncomputable def trace :
    (Scheme.Modules.pushforward π).obj (SheafOfModules.unit X.ringCatSheaf) ⟶
      (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) :=
  ⟨PresheafOfModules.homMk π.tracePresheaf fun U r s => π.traceSections_mul U.unop r s⟩

/-- Over an affine open `V` of `Y`, the trace of a finite locally free morphism is the trace of the
finite projective algebra `Γ(X, π ⁻¹ᵁ V)` over `Γ(Y, V)`. -/
theorem trace_app_apply {V : Y.Opens} (hV : IsAffineOpen V) (s : Γ(X, π ⁻¹ᵁ V)) :
    letI := (π.app V).hom.toAlgebra
    haveI : Module.Finite Γ(Y, V) Γ(X, π ⁻¹ᵁ V) := π.finite_app V hV
    haveI := π.projective_app ⟨V, hV⟩
    Scheme.Modules.Hom.app π.trace V s = Algebra.projectiveTrace Γ(Y, V) Γ(X, π ⁻¹ᵁ V) s :=
  π.traceSections_affine hV s

end AlgebraicGeometry.Scheme.Hom
