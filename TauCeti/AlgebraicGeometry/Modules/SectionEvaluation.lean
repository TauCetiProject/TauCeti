/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sections

/-!
# Evaluation of families of global sections

A family `s : ι → Γ(M, ⊤)` of global sections of a scheme module `M` determines the morphism
`Scheme.Modules.sectionEvaluation M s` from the free module with one generator for each index,
sending the `i`-th generator to `s i`. Every morphism out of a free module is the evaluation of
the global sections given by its generators. A morphism out of the pullback of a free module is
determined by its values on the pulled-back generators
(`Scheme.Modules.pullback_free_hom_ext`).
-/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) {ι : Type u}

/-- Evaluation of a family of global sections, as the morphism from the free module that sends
the `i`-th generator to `s i`. -/
@[expose] def sectionEvaluation (s : ι → Γ(M, ⊤)) :
    (SheafOfModules.free (R := X.ringCatSheaf) ι : X.Modules) ⟶ M :=
  M.freeHomEquiv.symm fun i ↦ M.sectionsEquivTop.symm (s i)

/-- The family of compatible sections attached by `SheafOfModules.freeHomEquiv` to the evaluation
of `s` is the family `s`, read through `sectionsEquivTop`. -/
@[simp]
lemma freeHomEquiv_sectionEvaluation (s : ι → Γ(M, ⊤)) :
    M.freeHomEquiv (M.sectionEvaluation s) = fun i ↦ M.sectionsEquivTop.symm (s i) :=
  M.freeHomEquiv.apply_symm_apply _

/-- The `i`-th generator of the free module evaluates to the section `s i`. -/
@[simp, reassoc]
lemma ιFree_sectionEvaluation (s : ι → Γ(M, ⊤)) (i : ι) :
    SheafOfModules.ιFree i ≫ M.sectionEvaluation s = M.unitHomEquivTop.symm (s i) := by
  -- Mathlib's generator rule is stated with the composition of `SheafOfModules`, which `rw`
  -- does not match against the composition of `X.Modules`, so it enters as a `calc` step.
  calc SheafOfModules.ιFree i ≫ M.sectionEvaluation s
      = M.unitHomEquiv.symm (M.freeHomEquiv (M.sectionEvaluation s) i) :=
        (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply _ i).symm
    _ = M.unitHomEquivTop.symm (s i) := by
        rw [freeHomEquiv_sectionEvaluation, Equiv.eq_symm_apply,
          unitHomEquivTop_eq_sectionsEquivTop, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Every morphism out of a free module is the evaluation of the global sections given by its
generators. -/
lemma sectionEvaluation_unitHomEquivTop
    (φ : (SheafOfModules.free (R := X.ringCatSheaf) ι : X.Modules) ⟶ M) :
    M.sectionEvaluation (fun i ↦ M.unitHomEquivTop (SheafOfModules.ιFree i ≫ φ)) = φ := by
  apply M.freeHomEquiv.injective
  rw [freeHomEquiv_sectionEvaluation]
  funext i
  rw [unitHomEquivTop_eq_sectionsEquivTop, Equiv.symm_apply_apply]
  exact (M.unitHomEquiv.symm_apply_eq.mp
    (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply φ i)).symm

/-- A family of global sections is determined by its evaluation. -/
lemma sectionEvaluation_injective :
    Function.Injective (M.sectionEvaluation : (ι → Γ(M, ⊤)) → _) := fun s t h ↦ funext fun i ↦ by
  rw [← M.unitHomEquivTop.symm.injective.eq_iff, ← ιFree_sectionEvaluation,
    ← ιFree_sectionEvaluation, h]

/-- Composing the evaluation of a family of sections with a morphism evaluates the image
sections. -/
@[reassoc]
lemma sectionEvaluation_comp {N : X.Modules} (s : ι → Γ(M, ⊤)) (p : M ⟶ N) :
    M.sectionEvaluation s ≫ p = N.sectionEvaluation fun i ↦ p.app ⊤ (s i) := by
  conv_lhs => rw [← N.sectionEvaluation_unitHomEquivTop (M.sectionEvaluation s ≫ p)]
  congr 1
  funext i
  calc N.unitHomEquivTop (SheafOfModules.ιFree i ≫ M.sectionEvaluation s ≫ p)
      = p.app ⊤ (M.unitHomEquivTop (SheafOfModules.ιFree i ≫ M.sectionEvaluation s)) :=
        (congrArg N.unitHomEquivTop (Category.assoc _ _ _).symm).trans
          (unitHomEquivTop_comp M _ p)
    _ = p.app ⊤ (s i) := by rw [ιFree_sectionEvaluation, Equiv.apply_symm_apply]

/-- The global section attached to the `i`-th generator of a free module is the basis section
`SheafOfModules.freeSection i`. -/
lemma unitHomEquivTop_ιFree (i : ι) :
    unitHomEquivTop (SheafOfModules.free (R := X.ringCatSheaf) ι) (SheafOfModules.ιFree i) =
      (SheafOfModules.freeSection i).eval (.op ⊤) := by
  -- `rw` does not see through the coercion of the free module to `X.Modules`. By definition,
  -- `freeSection i` is the family of sections of `ιFree i ≫ 𝟙 _`.
  exact (unitHomEquivTop_eq_sectionsEquivTop _ _).trans ((sectionsEquivTop_apply _ _).trans
    (congrArg (fun f ↦ (SheafOfModules.unitHomEquiv _ f).eval (.op ⊤))
      (Category.comp_id (SheafOfModules.ιFree i)).symm))

/-- A morphism out of the pullback `g^* 𝒪_X^ι` of a free module is determined by its values on the
pullbacks of the basis sections. -/
theorem pullback_free_hom_ext {Y : Scheme.{u}} {g : Y ⟶ X} {N : Y.Modules}
    {φ ψ : (pullback g).obj (SheafOfModules.free (R := X.ringCatSheaf) ι) ⟶ N}
    (h : ∀ i, φ.app ⊤ (g.pullbackSections _ ⊤ ((SheafOfModules.freeSection i).eval (.op ⊤))) =
      ψ.app ⊤ (g.pullbackSections _ ⊤ ((SheafOfModules.freeSection i).eval (.op ⊤)))) :
    φ = ψ := by
  apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
  rw [← sectionEvaluation_unitHomEquivTop _ ((pullbackPushforwardAdjunction g).homEquiv _ _ φ),
    ← sectionEvaluation_unitHomEquivTop _ ((pullbackPushforwardAdjunction g).homEquiv _ _ ψ)]
  congr 1
  funext i
  have key (χ : (pullback g).obj (SheafOfModules.free (R := X.ringCatSheaf) ι) ⟶ N) :
      ((pushforward g).obj N).unitHomEquivTop
          (SheafOfModules.ιFree i ≫ (pullbackPushforwardAdjunction g).homEquiv _ _ χ) =
        χ.app ⊤ (g.pullbackSections _ ⊤ ((SheafOfModules.freeSection i).eval (.op ⊤))) :=
    (unitHomEquivTop_comp _ _ _).trans
      ((congrArg (((pullbackPushforwardAdjunction g).homEquiv _ _ χ).app ⊤)
        (unitHomEquivTop_ιFree i)).trans
          (pullbackPushforwardAdjunction_homEquiv_app_apply g χ ⊤ _))
  exact (key φ).trans ((h i).trans (key ψ).symm)

end AlgebraicGeometry.Scheme.Modules
