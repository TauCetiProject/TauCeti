/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Linear.Yoneda
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Homology.Opposite

import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Injective.Basic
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
`TauCeti/CategoryTheory/Abelian/Injective/Ext.lean`.

For an injective object `E`, the contravariant linear Hom functor `Hom(-, E)` preserves homology
(`TauCeti.preservesHomology_linearYoneda_obj`), and so does its universe-lifted variant over
`ModuleCat R` (`TauCeti.preservesHomology_linearYoneda_comp_ulift`).

As a consequence, whenever `E` is an injective `R`-module and a functor `M : A ⥤ ModuleCat R`
satisfies `M.op ⋙ Hom_R(-, E) ⋙ ulift ≅ Hom_A(-, Y)`, applying `Hom_R(-, E)` to the homology
`Hₙ(M(P))` yields `Extⁿ(G, Y)` (`CategoryTheory.ProjectiveResolution.homologyDualEquiv`), naturally
in both variables, assembling into a bifunctorial natural isomorphism
(`CategoryTheory.ProjectiveResolution.homologyDualNatIso`).
-/

public section

universe u v w

open CategoryTheory Category Limits CochainComplex HomComplex Abelian Opposite

namespace TauCeti

/-- For an injective object `E` of a `k`-linear abelian category, the contravariant linear Hom
functor `Hom(-, E)` preserves homology. -/
instance preservesHomology_linearYoneda_obj {C : Type u} [Category.{v} C] [Abelian C]
    {k : Type*} [Ring k] [Linear k C] (E : C) [Injective E] :
    ((linearYoneda k C).obj E).PreservesHomology := by
  refine Functor.preservesHomology_of_map_exact _ fun S hS ↦
    (S.map ((linearYoneda k C).obj E)).exact_iff_exact_map_forget₂.2 ?_
  exact (hS.map (preadditiveYonedaObj E)).map (forget₂ (ModuleCat.{v} (End E)) AddCommGrpCat.{v})

/-- For an injective `R`-module `E`, the universe-lifted linear Hom functor
`Hom_R(-, E) ⋙ ulift` preserves homology. -/
instance preservesHomology_linearYoneda_comp_ulift {R : Type*} [CommRing R]
    (E : ModuleCat.{w} R) [Injective E] :
    ((linearYoneda R (ModuleCat.{w} R)).obj E ⋙
      ModuleCat.uliftFunctor.{u, w} R).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun _ hS ↦
    (hS.map ((linearYoneda R (ModuleCat.{w} R)).obj E)).map (ModuleCat.uliftFunctor.{u, w} R)

end TauCeti

namespace CategoryTheory

namespace ProjectiveResolution

section HomologyLinearYoneda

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
        (n := n) (m := n + 1) (CochainComplex.next ℕ n) z = 0 := by
  rw [HomologicalComplex.moduleCatKerHomologyClass_eq_moduleCatHomologyClass,
    linearYonedaCycleExt_apply,
    (R.linearYonedaComplex k Y).moduleCatHomologyClass_eq_zero_iff
      (CochainComplex.next ℕ n) (Submodule.subtype _) (fun z ↦ z.property) rfl z]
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
    have hprev : (ComplexShape.down ℕ).symm.prev (n + 1) = n := CochainComplex.prev_nat_succ n
    rw [hprev]
    exact R.extMk_eq_zero_iff z.val (n + 1 + 1) rfl z.property n rfl

/-- The cohomology of `Hom(P, Y)` for a projective resolution `P` of `X` is `Extⁿ(X, Y)`,
linearly over any ring making the category linear. -/
noncomputable def homologyLinearYonedaEquiv (n : ℕ) :
    (R.linearYonedaComplex k Y).homology n ≃ₗ[k] Ext.{w} X Y n := by
  let a := (R.linearYonedaComplex k Y).moduleCatKerHomologyClass
    (n := n) (m := n + 1) (CochainComplex.next ℕ n)
  let b := R.linearYonedaCycleExt (k := k) (Y := Y) n
  have ha : Function.Surjective a := by
    dsimp only [a]
    rw [HomologicalComplex.moduleCatKerHomologyClass_eq_moduleCatHomologyClass]
    exact (R.linearYonedaComplex k Y).moduleCatHomologyClass_surjective
      (CochainComplex.next ℕ n) (Submodule.subtype _) (fun z ↦ z.property)
      (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)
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
    (m := n + 1) (CochainComplex.next ℕ n) y]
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
    (m := n + 1) (CochainComplex.next ℕ n) y]
  let z := (R.linearYonedaComplex k Y).moduleCatCyclesToKer n (n + 1) y
  rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass,
    homologyLinearYonedaEquiv_moduleCatKerHomologyClass,
    homologyLinearYonedaEquiv_moduleCatKerHomologyClass]
  exact (R.extMk_comp_mk₀ z.val (n + 1) rfl z.property g).symm

end HomologyLinearYoneda

section HomologyDual

open HomologicalComplex

/-- For an injective `R`-module `E`, if a functor `M : A ⥤ ModuleCat R` satisfies
`M.op ⋙ Hom_R(-, E) ⋙ ulift ≅ Hom_A(-, Y)`, then applying `Hom_R(-, E)` to any `T_obj`
identified with `Hₙ(M(P))` for a projective resolution `P` of `G` yields `Extⁿ(G, Y)`. -/
noncomputable def homologyDualEquiv {R : Type*} [CommRing R] (E : ModuleCat.{w} R) [Injective E]
    {A : Type*} [Category.{max u w} A] [Abelian A] [Linear R A] [HasExt.{w} A]
    {G Y : A} (P : ProjectiveResolution G) (M : A ⥤ ModuleCat.{w} R) [M.Additive]
    (T_obj : ModuleCat.{w} R) (n : ℕ)
    (isoTor : T_obj ≅ ((M.mapHomologicalComplex (.down ℕ)).obj P.complex).homology n)
    (e : M.op ⋙ (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R A).obj Y) :
    (T_obj ⟶ E) ≃ₗ[R] Ext.{w} G Y n :=
  let H := (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R
  let i1 : ULift.{u} (T_obj ⟶ E) ≃ₗ[R] (T_obj ⟶ E) := ULift.moduleEquiv
  let i2 := (H.mapIso isoTor.op).symm
  let i3 := opHomologyCompIso e P.complex n
  let i4 := P.homologyLinearYonedaEquiv (k := R) (Y := Y) n
  i1.symm ≪≫ₗ (i2 ≪≫ i3).toLinearEquiv ≪≫ₗ i4

/-- Evaluation of `homologyDualEquiv`: apply `Hom_R(-, E)` to `isoTor.inv`, transport across
`opHomologyCompIso`, and pass to `Ext` via `homologyLinearYonedaEquiv`. -/
lemma homologyDualEquiv_apply {R : Type*} [CommRing R] (E : ModuleCat.{w} R) [Injective E]
    {A : Type*} [Category.{max u w} A] [Abelian A] [Linear R A] [HasExt.{w} A]
    {G Y : A} (P : ProjectiveResolution G) (M : A ⥤ ModuleCat.{w} R) [M.Additive]
    (T_obj : ModuleCat.{w} R) (n : ℕ)
    (isoTor : T_obj ≅ ((M.mapHomologicalComplex (.down ℕ)).obj P.complex).homology n)
    (e : M.op ⋙ (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R A).obj Y) (h : T_obj ⟶ E) :
    P.homologyDualEquiv E M T_obj n isoTor e h =
      P.homologyLinearYonedaEquiv (k := R) (Y := Y) n
        ((((linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R).map
            isoTor.inv.op ≫
          (opHomologyCompIso e P.complex n).hom) (ULift.up h)) :=
  (rfl)

private lemma homologyDualEquiv_precomp {R : Type*} [CommRing R] (E : ModuleCat.{w} R)
    [Injective E] {A : Type*} [Category.{max u w} A] [Abelian A] [Linear R A] [HasExt.{w} A]
    {G₁ G₂ Y₁ Y₂ : A} (P₁ : ProjectiveResolution G₁) (P₂ : ProjectiveResolution G₂)
    {M₁ M₂ : A ⥤ ModuleCat.{w} R} [M₁.Additive] [M₂.Additive]
    {T₁ T₂ : ModuleCat.{w} R} (n : ℕ)
    (iso₁ : T₁ ≅ ((M₁.mapHomologicalComplex (.down ℕ)).obj P₁.complex).homology n)
    (iso₂ : T₂ ≅ ((M₂.mapHomologicalComplex (.down ℕ)).obj P₂.complex).homology n)
    (e₁ : M₁.op ⋙ (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R A).obj Y₁)
    (e₂ : M₂.op ⋙ (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R A).obj Y₂)
    (t : T₁ ⟶ T₂)
    (ψM : (M₁.mapHomologicalComplex (.down ℕ)).obj P₁.complex ⟶
      (M₂.mapHomologicalComplex (.down ℕ)).obj P₂.complex)
    (ψL : P₂.linearYonedaComplex R Y₂ ⟶ P₁.linearYonedaComplex R Y₁)
    (ht : t ≫ iso₂.hom = iso₁.hom ≫ HomologicalComplex.homologyMap ψM n)
    (hop : ((linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R).map
          (HomologicalComplex.homologyMap ψM n).op ≫ (opHomologyCompIso e₁ P₁.complex n).hom =
      (opHomologyCompIso e₂ P₂.complex n).hom ≫ HomologicalComplex.homologyMap ψL n)
    (h : T₂ ⟶ E) :
    P₁.homologyDualEquiv E M₁ T₁ n iso₁ e₁ (t ≫ h) =
      P₁.homologyLinearYonedaEquiv (k := R) (Y := Y₁) n
        (HomologicalComplex.homologyMap ψL n
          ((((linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R).map
              iso₂.inv.op ≫
            (opHomologyCompIso e₂ P₂.complex n).hom) (ULift.up h))) := by
  let H := (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R
  have htorInv : iso₁.inv ≫ t = HomologicalComplex.homologyMap ψM n ≫ iso₂.inv := by
    rw [Iso.inv_comp_eq, ← assoc, Iso.eq_comp_inv, ht]
  have htor : H.map t.op ≫ H.map iso₁.inv.op =
      H.map iso₂.inv.op ≫ H.map (HomologicalComplex.homologyMap ψM n).op := by
    rw [← H.map_comp, ← H.map_comp, ← op_comp, ← op_comp, htorInv]
  have hcomp : H.map t.op ≫ H.map iso₁.inv.op ≫ (opHomologyCompIso e₁ P₁.complex n).hom =
      (H.map iso₂.inv.op ≫ (opHomologyCompIso e₂ P₂.complex n).hom) ≫
        HomologicalComplex.homologyMap ψL n := by
    rw [← assoc, htor, assoc, hop, assoc]
  have hpre : (ULift.up (t ≫ h) : H.obj (op T₁)) = H.map t.op (ULift.up h) := rfl
  have happ := ConcreteCategory.congr_hom hcomp (ULift.up h)
  dsimp only [H] at happ
  rw [homologyDualEquiv_apply, hpre]
  exact congrArg (P₁.homologyLinearYonedaEquiv (k := R) (Y := Y₁) n) happ

/-- Naturality of `homologyDualEquiv` in a compatible natural transformation `M₁ ⟶ M₂` and
morphism `Y₂ ⟶ Y₁`. -/
lemma homologyDualEquiv_naturality_left {R : Type*} [CommRing R] (E : ModuleCat.{w} R)
    [Injective E] {A : Type*} [Category.{max u w} A] [Abelian A] [Linear R A] [HasExt.{w} A]
    {G Y₁ Y₂ : A} (P : ProjectiveResolution G)
    {M₁ M₂ : A ⥤ ModuleCat.{w} R} [M₁.Additive] [M₂.Additive]
    {T₁ T₂ : ModuleCat.{w} R} (n : ℕ)
    (iso₁ : T₁ ≅ ((M₁.mapHomologicalComplex (.down ℕ)).obj P.complex).homology n)
    (iso₂ : T₂ ≅ ((M₂.mapHomologicalComplex (.down ℕ)).obj P.complex).homology n)
    (e₁ : M₁.op ⋙ (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R A).obj Y₁)
    (e₂ : M₂.op ⋙ (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R A).obj Y₂)
    (τ : M₁ ⟶ M₂) (t : T₁ ⟶ T₂) (d : Y₂ ⟶ Y₁)
    (ht : t ≫ iso₂.hom = iso₁.hom ≫
      HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ (.down ℕ)).app P.complex) n)
    (he : Functor.whiskerRight (NatTrans.op τ)
        ((linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R) ≫ e₁.hom =
      e₂.hom ≫ (linearYoneda R A).map d)
    (h : T₂ ⟶ E) :
    P.homologyDualEquiv E M₁ T₁ n iso₁ e₁ (t ≫ h) =
      (P.homologyDualEquiv E M₂ T₂ n iso₂ e₂ h).comp (Ext.mk₀ d) (add_zero n) := by
  rw [homologyDualEquiv_precomp E P P n iso₁ iso₂ e₁ e₂ t _ _ ht
    (opHomologyCompIso_naturality_functor e₁ e₂ τ ((linearYoneda R A).map d) he P.complex n) h,
    P.homologyLinearYonedaEquiv_naturality_right d n _, ← homologyDualEquiv_apply]

/-- Naturality of `homologyDualEquiv` in a morphism `G' ⟶ G` lifted to projective resolutions. -/
lemma homologyDualEquiv_naturality_right {R : Type*} [CommRing R] (E : ModuleCat.{w} R)
    [Injective E] {A : Type*} [Category.{max u w} A] [Abelian A] [Linear R A] [HasExt.{w} A]
    {G G' Y : A} (g : G' ⟶ G) (P' : ProjectiveResolution G') (P : ProjectiveResolution G)
    (M : A ⥤ ModuleCat.{w} R) [M.Additive] {T' T : ModuleCat.{w} R} (n : ℕ)
    (iso' : T' ≅ ((M.mapHomologicalComplex (.down ℕ)).obj P'.complex).homology n)
    (iso : T ≅ ((M.mapHomologicalComplex (.down ℕ)).obj P.complex).homology n)
    (e : M.op ⋙ (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R A).obj Y)
    (t : T' ⟶ T) (φ : P'.complex ⟶ P.complex) (hφ : φ.f 0 ≫ P.π.f 0 = P'.π.f 0 ≫ g)
    (ht : t ≫ iso.hom =
      iso'.hom ≫ HomologicalComplex.homologyMap ((M.mapHomologicalComplex (.down ℕ)).map φ) n)
    (h : T ⟶ E) :
    P'.homologyDualEquiv E M T' n iso' e (t ≫ h) =
      (Ext.mk₀ g).comp (P.homologyDualEquiv E M T n iso e h) (zero_add n) := by
  let φHom : ProjectiveResolution.Hom P' P g :=
    ⟨φ, by simpa only [ChainComplex.single₀_map_f_zero] using hφ⟩
  rw [homologyDualEquiv_precomp E P' P n iso' iso e e t _ _ ht
    (opHomologyCompIso_naturality_complex e φ n) h,
    P.homologyLinearYonedaEquiv_naturality P' φHom n _, ← homologyDualEquiv_apply]

/-- Bifunctorial duality from projective resolutions: given a bifunctor `T : A ⥤ B ⥤ ModuleCat R`
computed on projective resolutions of `A` as the degree-`n` homology of `M : B ⥤ A ⥤ ModuleCat R`,
together with a natural identification `Hom_R(M(F)(-), E) ≅ Hom_A(-, D(F))` for an injective
`R`-module `E`, applying `Hom_R(-, E)` to `T` is naturally isomorphic to `Extⁿ(-, D(-))`. -/
noncomputable def homologyDualNatIso {R : Type*} [CommRing R] (E : ModuleCat.{w} R) [Injective E]
    {A B : Type*} [Category.{max u w} A] [Abelian A] [HasProjectiveResolutions A] [Linear R A]
    [HasExt.{w} A] [Category* B]
    (T : A ⥤ B ⥤ ModuleCat.{w} R) (M : B ⥤ A ⥤ ModuleCat.{w} R) [∀ F, (M.obj F).Additive]
    (D : Bᵒᵖ ⥤ A) (n : ℕ)
    (isoTor : ∀ {G : A} (P : ProjectiveResolution G) (F : B),
      (T.obj G).obj F ≅ (((M.obj F).mapHomologicalComplex (.down ℕ)).obj P.complex).homology n)
    (isoTor_nat_left : ∀ {G : A} (P : ProjectiveResolution G) {F F' : B} (f : F ⟶ F'),
      ((T.obj G).map f) ≫ (isoTor P F').hom = (isoTor P F).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (M.map f) (.down ℕ)).app P.complex) n)
    (isoTor_nat_right : ∀ {G G' : A} (g : G' ⟶ G) (P' : ProjectiveResolution G')
      (P : ProjectiveResolution G) (φ : P'.complex ⟶ P.complex)
      (_ : φ.f 0 ≫ P.π.f 0 = P'.π.f 0 ≫ g) (F : B),
      ((T.map g).app F) ≫ (isoTor P F).hom = (isoTor P' F).hom ≫
        HomologicalComplex.homologyMap (((M.obj F).mapHomologicalComplex (.down ℕ)).map φ) n)
    (e : ∀ F : Bᵒᵖ, (M.obj F.unop).op ⋙ (linearYoneda R (ModuleCat.{w} R)).obj E ⋙
      ModuleCat.uliftFunctor.{u, w} R ≅ (linearYoneda R A).obj (D.obj F))
    (e_nat : ∀ {F F' : Bᵒᵖ} (f : F ⟶ F'),
      Functor.whiskerRight (NatTrans.op (M.map f.unop))
          ((linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R) ≫
          (e F').hom = (e F).hom ≫ (linearYoneda R A).map (D.map f)) :
    T.op ⋙ Functor.opHom B (ModuleCat.{w} R) ⋙
        (Functor.whiskeringRight _ _ _).obj ((linearYoneda R (ModuleCat.{w} R)).obj E) ≅
      Abelian.linearExtFunctor R A n ⋙ (Functor.whiskeringLeft _ _ _).obj D :=
  NatIso.ofComponents
    (fun G ↦
      let P := projectiveResolution G.unop
      NatIso.ofComponents
        (fun F ↦ (P.homologyDualEquiv E (M.obj F.unop) ((T.obj G.unop).obj F.unop) n
          (isoTor P F.unop) (e F)).toModuleIso)
        fun {F₁ F₂} f ↦ by
          ext h
          exact P.homologyDualEquiv_naturality_left E n (isoTor P F₂.unop) (isoTor P F₁.unop)
            (e F₂) (e F₁) (M.map f.unop) ((T.obj G.unop).map f.unop) (D.map f)
            (isoTor_nat_left P f.unop) (e_nat f) h)
    fun {G₁ G₂} g ↦ by
      let P₁ := projectiveResolution G₁.unop
      let P₂ := projectiveResolution G₂.unop
      apply NatTrans.ext
      funext F
      ext h
      exact homologyDualEquiv_naturality_right E g.unop P₂ P₁ (M.obj F.unop) n
        (isoTor P₂ F.unop) (isoTor P₁ F.unop) (e F) ((T.map g.unop).app F.unop)
        (lift g.unop P₂ P₁) (lift_commutes_zero g.unop P₂ P₁)
        (isoTor_nat_right g.unop P₂ P₁ _ (lift_commutes_zero g.unop P₂ P₁) F.unop) h

/-- On each pair `(G, F)`, `homologyDualNatIso` evaluates `homologyDualEquiv` on the chosen
projective resolution of `G`. -/
lemma homologyDualNatIso_hom_app_app_apply {R : Type*} [CommRing R] (E : ModuleCat.{w} R)
    [Injective E] {A B : Type*} [Category.{max u w} A] [Abelian A] [HasProjectiveResolutions A]
    [Linear R A] [HasExt.{w} A] [Category* B]
    (T : A ⥤ B ⥤ ModuleCat.{w} R) (M : B ⥤ A ⥤ ModuleCat.{w} R) [∀ F, (M.obj F).Additive]
    (D : Bᵒᵖ ⥤ A) (n : ℕ)
    (isoTor : ∀ {G : A} (P : ProjectiveResolution G) (F : B),
      (T.obj G).obj F ≅ (((M.obj F).mapHomologicalComplex (.down ℕ)).obj P.complex).homology n)
    (isoTor_nat_left : ∀ {G : A} (P : ProjectiveResolution G) {F F' : B} (f : F ⟶ F'),
      ((T.obj G).map f) ≫ (isoTor P F').hom = (isoTor P F).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (M.map f) (.down ℕ)).app P.complex) n)
    (isoTor_nat_right : ∀ {G G' : A} (g : G' ⟶ G) (P' : ProjectiveResolution G')
      (P : ProjectiveResolution G) (φ : P'.complex ⟶ P.complex)
      (_ : φ.f 0 ≫ P.π.f 0 = P'.π.f 0 ≫ g) (F : B),
      ((T.map g).app F) ≫ (isoTor P F).hom = (isoTor P' F).hom ≫
        HomologicalComplex.homologyMap (((M.obj F).mapHomologicalComplex (.down ℕ)).map φ) n)
    (e : ∀ F : Bᵒᵖ, (M.obj F.unop).op ⋙ (linearYoneda R (ModuleCat.{w} R)).obj E ⋙
      ModuleCat.uliftFunctor.{u, w} R ≅ (linearYoneda R A).obj (D.obj F))
    (e_nat : ∀ {F F' : Bᵒᵖ} (f : F ⟶ F'),
      Functor.whiskerRight (NatTrans.op (M.map f.unop))
          ((linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R) ≫
          (e F').hom = (e F).hom ≫ (linearYoneda R A).map (D.map f))
    (G : A) (F : B) (h : (T.obj G).obj F ⟶ E) :
    ((homologyDualNatIso E T M D n isoTor isoTor_nat_left isoTor_nat_right e e_nat).hom.app
        (op G)).app (op F) h =
      (projectiveResolution G).homologyDualEquiv E (M.obj F) ((T.obj G).obj F) n
        (isoTor (projectiveResolution G) F) (e (op F)) h :=
  (rfl)

end HomologyDual

end ProjectiveResolution

end CategoryTheory
