/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.CategoryTheory.Linear.Yoneda
public import TauCeti.Algebra.Homology.ModuleCat.Basic

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Computing Ext from projective resolutions

Mathlib's `CategoryTheory.ProjectiveResolution.extMk` sends a cocycle `f : Pₙ ⟶ Y` of a projective
resolution `P` of `X` to its class in `Extⁿ(X, Y)`, and
`CategoryTheory.ProjectiveResolution.extMk_eq_zero_iff` characterizes coboundaries in every
positive degree `n = p + 1`. In degree zero there are no coboundaries, so the class of a
degree-zero cocycle vanishes only when the cocycle itself does
(`CategoryTheory.ProjectiveResolution.extMk_eq_zero_iff_eq_zero`).

Together these identify `Extⁿ(X, Y)` linearly with the cohomology of the complex `Hom(P, Y)` in
every degree (`CategoryTheory.ProjectiveResolution.homologyLinearYonedaEquiv`), naturally in
morphisms of resolutions and in `Y`. This is the projective counterpart of
`TauCeti/CategoryTheory/Abelian/Injective/Ext.lean`. We also record that `(linearYoneda k C).obj E`
preserves homology whenever `E` is injective (`TauCeti.preservesHomology_linearYoneda_obj`).
-/

public section

universe w v u

open CategoryTheory Limits CochainComplex HomComplex Abelian

namespace TauCeti

section LinearYonedaExact

variable {k : Type*} [Ring k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

/-- For an injective object `E` of a `k`-linear abelian category, the contravariant linear Hom
functor `Hom(-, E)` preserves homology. -/
instance preservesHomology_linearYoneda_obj (E : C) [Injective E] :
    ((linearYoneda k C).obj E).PreservesHomology := by
  have hcomp : ((linearYoneda k C).obj E) ⋙ forget (ModuleCat.{v} k) = yoneda.obj E :=
    congrArg (fun F ↦ F.obj E) (whiskering_linearYoneda k C)
  have : PreservesLimitsOfSize.{0, 0} (((linearYoneda k C).obj E) ⋙ forget (ModuleCat.{v} k)) := by
    rw [hcomp]
    infer_instance
  have : PreservesLimitsOfSize.{0, 0} ((linearYoneda k C).obj E) :=
    preservesLimits_of_reflects_of_preserves _ (forget (ModuleCat.{v} k))
  have : PreservesFiniteLimits ((linearYoneda k C).obj E) :=
    PreservesLimitsOfSize.preservesFiniteLimits _
  have : ((linearYoneda k C).obj E).PreservesEpimorphisms :=
    ⟨fun {X Y} f _ ↦ by
      have : Mono f.unop := unop_mono_of_epi f
      rw [ModuleCat.epi_iff_surjective]
      intro g
      exact ⟨Injective.factorThru g f.unop, Injective.comp_factorThru g f.unop⟩⟩
  exact ((linearYoneda k C).obj E).preservesHomology_of_preservesEpis_and_kernels

end LinearYonedaExact

end TauCeti

namespace CategoryTheory

namespace ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X Y : C}
  (R : ProjectiveResolution X)

/-- The class of a degree-zero cocycle `f : P₀ ⟶ Y` of a projective resolution in `Ext⁰` vanishes
only if `f` is zero. This is the degree-zero counterpart of
`CategoryTheory.ProjectiveResolution.extMk_eq_zero_iff`. -/
lemma extMk_eq_zero_iff_eq_zero (f : R.complex.X 0 ⟶ Y) (m : ℕ) (hm : 0 + 1 = m)
    (hf : R.complex.d m 0 ≫ f = 0) :
    R.extMk f m hm hf = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [← R.extEquivCohomologyClass.apply_eq_iff_eq, extEquivCohomologyClass_extMk,
    extEquivCohomologyClass_zero, CohomologyClass.mk_eq_zero_iff,
    Cocycle.toSingleMk_mem_coboundaries_iff _ _ _ _ _ 1 (by lia)] at h
  obtain ⟨g, hg⟩ := h
  -- The projective resolution has no term in cohomological degree `1`.
  obtain rfl : g = 0 := (R.cochainComplex.isZero_of_isStrictlyLE 0 1).eq_of_src _ _
  rw [comp_zero] at hg
  exact (cancel_epi (R.cochainComplexXIso 0 0 rfl).hom).1 (hg.symm.trans comp_zero.symm)

/-- The complex obtained by applying the linear contravariant Hom functor to the opposite of a
projective resolution. -/
abbrev linearYonedaComplex (k : Type*) [Ring k] [Linear k C] (Y : C) :=
  (((linearYoneda k C).obj Y).mapHomologicalComplex _).obj R.complex.op

variable {k : Type*} [Ring k] [Linear k C]

private lemma down_symm_next (n : ℕ) : (ComplexShape.down ℕ).symm.next n = n + 1 := by
  rw [ComplexShape.next_eq' (c := (ComplexShape.down ℕ).symm) (i := n) (j := n + 1)]
  rfl

private lemma down_symm_prev_succ (n : ℕ) : (ComplexShape.down ℕ).symm.prev (n + 1) = n :=
  ComplexShape.prev_eq' (c := (ComplexShape.down ℕ).symm) (i := n + 1) (j := n) rfl

/-- The Ext class of a cocycle in the contravariant Hom complex of a projective resolution. -/
private noncomputable def linearYonedaCycleExt (n : ℕ) :
    LinearMap.ker ((R.linearYonedaComplex k Y).d n (n + 1)).hom →ₗ[k] Ext.{w} X Y n where
  toFun z := R.extMk z.val (n + 1) rfl z.property
  map_add' z z' := (R.add_extMk z.val z'.val (n + 1) rfl z.property z'.property).symm
  map_smul' c z := (R.smul_extMk c z.val (n + 1) rfl z.property).symm

private lemma linearYonedaCycleExt_apply (n : ℕ)
    (z : LinearMap.ker ((R.linearYonedaComplex k Y).d n (n + 1)).hom) :
    R.linearYonedaCycleExt n z = R.extMk z.val (n + 1) rfl z.property :=
  (rfl)

private lemma linearYonedaCycleExt_surjective (n : ℕ) :
    Function.Surjective (R.linearYonedaCycleExt (k := k) (Y := Y) n) := by
  intro α
  obtain ⟨f, hf, hα⟩ := R.extMk_surjective α (n + 1) rfl
  exact ⟨⟨f, hf⟩, hα⟩

private lemma linearYonedaCycleExt_eq_zero_iff (n : ℕ)
    (z : LinearMap.ker ((R.linearYonedaComplex k Y).d n (n + 1)).hom) :
    R.linearYonedaCycleExt n z = 0 ↔
      (R.linearYonedaComplex k Y).moduleCatKerHomologyClass
        (n := n) (m := n + 1) (down_symm_next n) z = 0 := by
  rw [HomologicalComplex.moduleCatKerHomologyClass_eq_moduleCatHomologyClass,
    linearYonedaCycleExt_apply,
    (R.linearYonedaComplex k Y).moduleCatHomologyClass_eq_zero_iff
      (down_symm_next n) (Submodule.subtype _) (fun z ↦ z.property) rfl z]
  cases n with
  | zero =>
    have h := R.extMk_eq_zero_iff_eq_zero z.val 1 rfl z.property
    have hd : (R.linearYonedaComplex k Y).d ((ComplexShape.down ℕ).symm.prev 0) 0 = 0 :=
      (R.linearYonedaComplex k Y).shape _ _ (fun hrel ↦ by
        simp [ComplexShape.down_Rel] at hrel)
    rw [hd]
    refine h.trans ?_
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, exists_const, Submodule.subtype_apply]
    exact eq_comm
  | succ n =>
    rw [down_symm_prev_succ]
    exact R.extMk_eq_zero_iff z.val (n + 1 + 1) rfl z.property n rfl

/-- The cohomology of `Hom(P, Y)` for a projective resolution `P` of `X` is `Extⁿ(X, Y)`,
linearly over any ring making the category linear. -/
noncomputable def homologyLinearYonedaEquiv (n : ℕ) :
    (R.linearYonedaComplex k Y).homology n ≃ₗ[k] Ext.{w} X Y n := by
  let a := (R.linearYonedaComplex k Y).moduleCatKerHomologyClass
    (n := n) (m := n + 1) (down_symm_next n)
  let b := R.linearYonedaCycleExt (k := k) (Y := Y) n
  have ha : Function.Surjective a := by
    dsimp only [a]
    rw [HomologicalComplex.moduleCatKerHomologyClass_eq_moduleCatHomologyClass]
    exact (R.linearYonedaComplex k Y).moduleCatHomologyClass_surjective
      (down_symm_next n) (Submodule.subtype _) (fun z ↦ z.property) (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)
  have hab : LinearMap.ker a = LinearMap.ker b := by
    ext z
    exact (R.linearYonedaCycleExt_eq_zero_iff n z).symm
  exact (a.quotKerEquivOfSurjective ha).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hab ≪≫ₗ
      b.quotKerEquivOfSurjective (R.linearYonedaCycleExt_surjective n)

/-- The equivalence is characterized by sending a cocycle's homology class to `extMk`. -/
@[simp↓]
lemma homologyLinearYonedaEquiv_moduleCatKerHomologyClass (n : ℕ)
    (z : LinearMap.ker ((R.linearYonedaComplex k Y).d n (n + 1)).hom) :
    R.homologyLinearYonedaEquiv n
        ((R.linearYonedaComplex k Y).moduleCatKerHomologyClass
          (n := n) (m := n + 1)
          (ComplexShape.next_eq' (c := (ComplexShape.down ℕ).symm) (i := n) (j := n + 1) rfl) z) =
      R.extMk z.val (n + 1) rfl z.property := by
  dsimp only [homologyLinearYonedaEquiv, LinearEquiv.trans_apply]
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  simp only [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  exact linearYonedaCycleExt_apply R n z

/-- Computing Ext by projective resolutions commutes with a morphism of resolutions. -/
lemma homologyLinearYonedaEquiv_naturality {X' : C} (R' : ProjectiveResolution X')
    {g : X' ⟶ X} (φ : Hom R' R g) (n : ℕ)
    (x : (R.linearYonedaComplex k Y).homology n) :
    R'.homologyLinearYonedaEquiv n
        (HomologicalComplex.homologyMap
          ((((linearYoneda k C).obj Y).mapHomologicalComplex _).map
            ((HomologicalComplex.opFunctor _ _).map φ.hom.op)) n x) =
      (Ext.mk₀ g).comp (R.homologyLinearYonedaEquiv n x) (zero_add n) := by
  let ψ : R.linearYonedaComplex k Y ⟶ R'.linearYonedaComplex k Y :=
    (((linearYoneda k C).obj Y).mapHomologicalComplex _).map
      ((HomologicalComplex.opFunctor _ _).map φ.hom.op)
  obtain ⟨y, rfl⟩ := (R.linearYonedaComplex k Y).moduleCat_homologyπ_surjective n x
  rw [← (R.linearYonedaComplex k Y).moduleCatKerHomologyClass_moduleCatCyclesToKer
    (m := n + 1) (down_symm_next n) y]
  let z := (R.linearYonedaComplex k Y).moduleCatCyclesToKer n (n + 1) y
  -- Fold the local abbreviation `ψ` back into the goal so the homology-map rewrite matches.
  change R'.homologyLinearYonedaEquiv n (HomologicalComplex.homologyMap ψ n _) = _
  rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass,
    homologyLinearYonedaEquiv_moduleCatKerHomologyClass,
    homologyLinearYonedaEquiv_moduleCatKerHomologyClass]
  exact (R.mk₀_comp_extMk z.val (n + 1) rfl z.property φ).symm

/-- Computing Ext by a projective resolution commutes with postcomposition in its second
argument. -/
lemma homologyLinearYonedaEquiv_naturality_right {Y' : C} (g : Y ⟶ Y') (n : ℕ)
    (x : (R.linearYonedaComplex k Y).homology n) :
    R.homologyLinearYonedaEquiv n
        (HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex ((linearYoneda k C).map g) _).app
            R.complex.op) n x) =
      (R.homologyLinearYonedaEquiv n x).comp (Ext.mk₀ g) (add_zero n) := by
  obtain ⟨y, rfl⟩ := (R.linearYonedaComplex k Y).moduleCat_homologyπ_surjective n x
  rw [← (R.linearYonedaComplex k Y).moduleCatKerHomologyClass_moduleCatCyclesToKer
    (m := n + 1) (down_symm_next n) y]
  let z := (R.linearYonedaComplex k Y).moduleCatCyclesToKer n (n + 1) y
  rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass,
    homologyLinearYonedaEquiv_moduleCatKerHomologyClass,
    homologyLinearYonedaEquiv_moduleCatKerHomologyClass]
  exact (R.extMk_comp_mk₀ z.val (n + 1) rfl z.property g).symm

end ProjectiveResolution

end CategoryTheory
