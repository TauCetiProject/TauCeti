/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Defect.Functor
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.StableEquivalence
public import TauCeti.Algebra.Module.AuslanderReiten.Defect.Formula

/-!
# Auslander's defect formula on stable categories

The covariant defect of a monomorphism descends to modules modulo injectives, and the dual
contravariant defect of an epimorphism descends to modules modulo projectives
(`TauCeti/Algebra/Category/ModuleCat/AuslanderReiten/Defect/Functor.lean`). For a short
exact sequence, Auslander's defect formula identifies the two functors on finitely presented
modules after composing the covariant defect with the stable translate `D Tr`. Morphisms of
short exact sequences give commutative squares of these natural isomorphisms.

## Main results

* `defectFormulaEquiv`: Auslander's defect formula as a linear equivalence for a short exact
  sequence.
* `stableDefectFormula`: the formula as a natural isomorphism of functors on the stable category,
  with its components `stableDefectFormula_hom_app`.
* `stableDefectFormula_naturality`: morphisms of short exact sequences give commutative squares
  of these natural isomorphisms.

## References

* H. Krause, *A short proof for Auslander's defect formula*, Linear Algebra Appl. **365** (2003),
  267–270, Theorem and the functoriality argument on p. 269.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits LinearMap TauCeti

open scoped ModuleCat.Algebra

universe u v

namespace CategoryTheory.ShortComplex.ShortExact

open ModuleCat

variable {R : Type v} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
  {Q : Type v} [AddCommGroup Q] [Module R Q] [Module.Injective R Q]
  {S : ShortComplex (ModuleCat.{max u v} A)} (hS : S.ShortExact)

-- The target is the bundled translate. The formula for linear maps uses the native base
-- action of the dual of the transpose, so transport via the underlying `A`-linear equivalence.
/-- Auslander's defect formula for a specified finite projective presentation, with the
covariant defect evaluated at the bundled translate `D Tr X`. -/
def defectFormulaEquiv {X : ModuleCat.{max u v} A} (P : FiniteProjectivePresentation X) :
    (contravariantDefect R S.g.hom X →ₗ[R] Q) ≃ₗ[R]
      covariantDefect R S.f.hom (matlisDualTranspose R Q P) :=
  Function.Exact.dualContravariantDefectEquivCovariantDefect P.exact P.surjective
      hS.moduleCat_injective_f hS.moduleCat_surjective_g
      ((moduleCat_exact_iff_function_exact S).1 hS.exact) ≪≫ₗ
    LinearEquiv.ofLinearMap
      (homCokernelMap R S.f.hom (matlisDualTransposeEquiv R Q P).toLinearMap)
      (homCokernelMap R S.f.hom (matlisDualTransposeEquiv R Q P).symm.toLinearMap)
      (by rw [← homCokernelMap_comp, LinearEquiv.comp_symm, homCokernelMap_id])
      (by rw [← homCokernelMap_comp, LinearEquiv.symm_comp, homCokernelMap_id])

/-- On linear forms, the bundled defect formula is the linear-map formula followed by the
change of target to the bundled `D Tr X`. -/
theorem defectFormulaEquiv_apply {X : ModuleCat.{max u v} A} (P : FiniteProjectivePresentation X)
    (χ : contravariantDefect R S.g.hom X →ₗ[R] Q) :
    hS.defectFormulaEquiv P χ =
      homCokernelMap R S.f.hom (matlisDualTransposeEquiv R Q P).toLinearMap
        (Function.Exact.dualContravariantDefectEquivCovariantDefect P.exact P.surjective
          hS.moduleCat_injective_f hS.moduleCat_surjective_g
          ((moduleCat_exact_iff_function_exact S).1 hS.exact) χ) :=
  (rfl)

/-- The presentation defect formula commutes with a module morphism lifted to the chosen
finite projective presentations. -/
theorem defectFormulaEquiv_naturality {X Y : ModuleCat.{max u v} A}
    (P : FiniteProjectivePresentation X) (P' : FiniteProjectivePresentation Y) (a : X ⟶ Y)
    {a₀ : P.P₀ →ₗ[A] P'.P₀} {a₁ : P.P₁ →ₗ[A] P'.P₁}
    (h₀ : P'.π ∘ₗ a₀ = a.hom ∘ₗ P.π) (h₁ : a₀ ∘ₗ P.p = P'.p ∘ₗ a₁)
    (χ : contravariantDefect R S.g.hom X →ₗ[R] Q) :
    hS.defectFormulaEquiv P' (χ ∘ₗ contravariantDefectComap R S.g.hom a.hom) =
      homCokernelMap R S.f.hom (matlisDualTransposeMap R Q P P' h₁).hom
        (hS.defectFormulaEquiv P χ) := by
  simp only [defectFormulaEquiv_apply,
    Function.Exact.dualContravariantDefectEquivCovariantDefect_comap P.exact P.surjective
      P'.exact P'.surjective _ _ _ h₀ h₁,
    matlisDualTransposeMap_eq, hom_ofHom, ← LinearMap.comp_apply, ← homCokernelMap_comp,
    LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.comp_id]

/-- The component of the stable defect formula is the presentation formula, transported
along the canonical comparison between the stable translate and `D Tr X`. -/
private def stableDefectFormulaApp (X : FinitelyPresentedStableModule.{u, max u v} A) :
    letI := hS.epi_g
    letI := hS.mono_f
    ((ObjectProperty.ι _ ⋙ stableDualContravariantDefect R Q S.g).obj X) ≅
      ((stableTranslate R A Q ⋙ stableCovariantDefect R S.f).obj X) :=
  letI := hS.epi_g
  letI := hS.mono_f
  (hS.defectFormulaEquiv (FinitelyPresentedStableModule.presentation X)).toModuleIso ≪≫
    (stableCovariantDefect R S.f).mapIso (stableTranslateObjIsoMatlisDualTranspose X).symm

@[reassoc]
private theorem stableDefectFormulaApp_hom_comp (X : FinitelyPresentedStableModule.{u, max u v} A) :
    letI := hS.mono_f
    (hS.stableDefectFormulaApp (R := R) (Q := Q) X).hom ≫
        (stableCovariantDefect R S.f).map
          (stableTranslateObjIsoMatlisDualTranspose (R := R) (E := Q) X).hom =
      (hS.defectFormulaEquiv (FinitelyPresentedStableModule.presentation X)).toModuleIso.hom := by
  -- The component is `toModuleIso ≪≫ F.mapIso e.symm` by definition, but its objects are written
  -- as values of composite functors, so `rw [Iso.trans_hom]` does not find the pattern. We
  -- restate the composite with the objects spelled out and cancel `e.inv ≫ e.hom`.
  let _ := hS.mono_f
  let F := stableCovariantDefect R S.f
  let e := F.mapIso (stableTranslateObjIsoMatlisDualTranspose (R := R) (E := Q) X)
  let P := FinitelyPresentedStableModule.presentation X
  let p : of R (contravariantDefect R S.g.hom X.obj.as →ₗ[R] Q) ⟶
      F.obj ((ExactStructure.abelian _).injectiveStableFunctor.obj (matlisDualTranspose R Q P)) :=
    (hS.defectFormulaEquiv P).toModuleIso.hom
  have h : (p ≫ e.inv) ≫ e.hom = p := by
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  exact h

/-- **Auslander's defect formula on the stable category.** For a short exact sequence
`δ : 0 → L → M → N → 0`, the dual of its contravariant defect on finitely presented
modules modulo projectives is naturally isomorphic to its covariant defect applied to the
stable translate `D Tr`. -/
def stableDefectFormula :
    letI := hS.epi_g
    letI := hS.mono_f
    ObjectProperty.ι _ ⋙ stableDualContravariantDefect R Q S.g ≅
      stableTranslate R A Q ⋙ stableCovariantDefect R S.f := by
  letI := hS.epi_g
  letI := hS.mono_f
  refine NatIso.ofComponents (hS.stableDefectFormulaApp (R := R) (Q := Q)) ?_
  intro X Y t
  obtain ⟨a, ha⟩ := (ExactStructure.abelian (ModuleCat.{max u v} A)).projectiveStableFunctor
    |>.map_surjective t.hom
  have ht : ObjectProperty.homMk ((ExactStructure.abelian _).projectiveStableFunctor.map a) = t :=
    ObjectProperty.hom_ext _ ha
  subst t
  let P := FinitelyPresentedStableModule.presentation X
  let P' := FinitelyPresentedStableModule.presentation Y
  obtain ⟨a₀, a₁, h₀, h₁⟩ :=
    exists_lift_projective_presentation P.exact.linearMap_comp_eq_zero P'.exact P'.surjective a.hom
  have h := congrArg (stableCovariantDefect R S.f).map
    (stableTranslateObjIsoMatlisDualTranspose_naturality (R := R) (E := Q) a h₀ h₁)
  dsimp only [Functor.comp_obj, ObjectProperty.ι_obj] at *
  simp only [Functor.comp_map, ObjectProperty.ι_map, ObjectProperty.homMk_hom]
  -- Postcompose with the comparison isomorphism to read the square on module representatives.
  apply (cancel_mono ((stableCovariantDefect R S.f).map
    (stableTranslateObjIsoMatlisDualTranspose (R := R) (E := Q) Y).hom)).1
  simp only [Functor.map_comp] at h
  simp only [Category.assoc, h, stableDefectFormulaApp_hom_comp,
    stableDefectFormulaApp_hom_comp_assoc, stableDualContravariantDefect_map,
    stableCovariantDefect_map]
  ext χ
  exact hS.defectFormulaEquiv_naturality P P' a h₀ h₁ χ

private theorem stableDefectFormula_hom_app_eq (X : FinitelyPresentedStableModule.{u, max u v} A) :
    (hS.stableDefectFormula (R := R) (Q := Q)).hom.app X = (hS.stableDefectFormulaApp X).hom :=
  (rfl)

/-- The forward component is the presentation defect formula composed with the inverse of
the comparison between the stable translate and the chosen `D Tr X`. -/
@[simp]
theorem stableDefectFormula_hom_app (X : FinitelyPresentedStableModule.{u, max u v} A) :
    letI := hS.epi_g
    letI := hS.mono_f
    (hS.stableDefectFormula (R := R) (Q := Q)).hom.app X =
      eqToHom (stableDualContravariantDefect_obj R Q S.g X.obj) ≫
        (hS.defectFormulaEquiv (FinitelyPresentedStableModule.presentation X)).toModuleIso.hom ≫
          eqToHom (stableCovariantDefect_obj R S.f _).symm ≫
            (stableCovariantDefect R S.f).map
              (stableTranslateObjIsoMatlisDualTranspose (R := R) (E := Q) X).inv :=
  (rfl)

/-- The inverse component is the comparison between the stable translate and the chosen `D Tr X`,
followed by the inverse of the presentation defect formula. -/
@[simp]
theorem stableDefectFormula_inv_app (X : FinitelyPresentedStableModule.{u, max u v} A) :
    letI := hS.epi_g
    letI := hS.mono_f
    (hS.stableDefectFormula (R := R) (Q := Q)).inv.app X =
      (stableCovariantDefect R S.f).map
          (stableTranslateObjIsoMatlisDualTranspose (R := R) (E := Q) X).hom ≫
        eqToHom (stableCovariantDefect_obj R S.f _) ≫
          (hS.defectFormulaEquiv (FinitelyPresentedStableModule.presentation X)).toModuleIso.inv ≫
            eqToHom (stableDualContravariantDefect_obj R Q S.g X.obj).symm := by
  have := hS.epi_g
  have := hS.mono_f
  have h : (hS.stableDefectFormula (R := R) (Q := Q)).app X =
      eqToIso (stableDualContravariantDefect_obj R Q S.g X.obj) ≪≫
        (hS.defectFormulaEquiv (FinitelyPresentedStableModule.presentation X)).toModuleIso ≪≫
          eqToIso (stableCovariantDefect_obj R S.f _).symm ≪≫
            (stableCovariantDefect R S.f).mapIso
              (stableTranslateObjIsoMatlisDualTranspose (R := R) (E := Q) X).symm :=
    Iso.ext <| by
      rw [Iso.app_hom, stableDefectFormula_hom_app]
      -- The homs of `eqToIso`, `toModuleIso` and `mapIso` of a symmetric iso are by definition
      -- the factors of `stableDefectFormula_hom_app`. `Iso.trans_hom` splits the chain, but
      -- `eqToIso.hom` and `Functor.mapIso_hom` do not fire on the last two factors: as in
      -- `stableDefectFormulaApp_hom_comp`, their objects are values of composite functors.
      rfl
  rw [← Iso.app_inv, h]
  simp only [Iso.trans_inv, Category.assoc]
  -- As above, the inverses of `eqToIso`, `mapIso` and a symmetric iso are by definition the
  -- stated factors; the cancellation lemmas `Iso.inv_hom_id_map_assoc` and
  -- `Functor.map_comp_assoc` do not match for the same reason.
  rfl

section SequenceNaturality

variable {S' : ShortComplex (ModuleCat.{max u v} A)} (hS' : S'.ShortExact)

variable (b : S ⟶ S')

include hS' in
/-- The presentation defect formula commutes with the maps of defects induced by a morphism
of short exact sequences. -/
theorem defectFormulaEquiv_naturality_sequence {X : ModuleCat.{max u v} A}
    (P : FiniteProjectivePresentation X) (χ : contravariantDefect R S'.g.hom X →ₗ[R] Q) :
    hS.defectFormulaEquiv P
        (χ ∘ₗ contravariantDefectMap R (congrArg Hom.hom b.comm₂₃.symm) X) =
      covariantDefectMap R (congrArg Hom.hom b.comm₁₂.symm) _
        (hS'.defectFormulaEquiv P χ) := by
  rw [defectFormulaEquiv_apply, defectFormulaEquiv_apply,
    Function.Exact.dualContravariantDefectEquivCovariantDefect_naturality P.exact P.surjective
      hS.moduleCat_injective_f hS.moduleCat_surjective_g
      ((moduleCat_exact_iff_function_exact S).1 hS.exact)
      hS'.moduleCat_injective_f hS'.moduleCat_surjective_g
      ((moduleCat_exact_iff_function_exact S').1 hS'.exact)
      (congrArg Hom.hom b.comm₁₂.symm) (congrArg Hom.hom b.comm₂₃.symm)]
  generalize Function.Exact.dualContravariantDefectEquivCovariantDefect P.exact P.surjective
    hS'.moduleCat_injective_f hS'.moduleCat_surjective_g
    ((moduleCat_exact_iff_function_exact S').1 hS'.exact) χ = y
  induction y using Submodule.Quotient.induction_on with
  | _ y => simp [LinearMap.comp_assoc]

/-- The stable defect formula commutes with the maps of defects induced by a morphism of short
exact sequences, with the covariant defect evaluated after the stable translate. -/
theorem stableDefectFormula_naturality :
    letI := hS.mono_f
    letI := hS'.mono_f
    letI := hS.epi_g
    letI := hS'.epi_g
    (Functor.whiskerLeft (ObjectProperty.ι _)
        (stableDualContravariantDefectNatTrans R Q b.comm₂₃.symm)) ≫
      (hS.stableDefectFormula (R := R) (Q := Q)).hom =
    (hS'.stableDefectFormula (R := R) (Q := Q)).hom ≫
      Functor.whiskerLeft (stableTranslate R A Q)
        (stableCovariantDefectNatTrans R b.comm₁₂.symm) := by
  let _ := hS.mono_f
  let _ := hS'.mono_f
  let _ := hS.epi_g
  let _ := hS'.epi_g
  apply NatTrans.ext
  funext X
  have h := (stableCovariantDefectNatTrans R b.comm₁₂.symm).naturality
    (stableTranslateObjIsoMatlisDualTranspose (R := R) (E := Q) X).hom
  dsimp only [Functor.comp_obj, ObjectProperty.ι_obj] at *
  -- Postcompose with the comparison at the common stable translate and use naturality of η.
  apply (cancel_mono ((stableCovariantDefect R S.f).map
    (stableTranslateObjIsoMatlisDualTranspose (R := R) (E := Q) X).hom)).1
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, stableDefectFormula_hom_app_eq,
    Category.assoc, ← h, stableDefectFormulaApp_hom_comp, stableDefectFormulaApp_hom_comp_assoc]
  simp only [stableDualContravariantDefectNatTrans_app, stableCovariantDefectNatTrans_app]
  ext χ
  exact hS.defectFormulaEquiv_naturality_sequence hS' b _ χ

end SequenceNaturality

end CategoryTheory.ShortComplex.ShortExact
