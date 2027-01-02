/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Filtration

/-!
# The principal filtration

Trivializing the powers of a principal ideal presents the filtration by copies
of the original complex with transition maps given by scalar multiplication.
Its diagonal décalage recovers the normalized principal décalage naturally.
-/

public section

open CategoryTheory HomologicalComplex

universe v u

namespace CochainComplex.DecalageFiltration

variable {R : Type u} [CommRing R] {C D : CochainComplex (ModuleCat.{v} R) ℤ}
  {f : R} (hC : ∀ n, IsSMulRegular (C.X n) f) (hD : ∀ n, IsSMulRegular (D.X n) f)

/-- Powers of a scalar in their natural trivializations. -/
@[expose]
noncomputable def principal : DecalageFiltration.{v} R where
  level _ := C
  step _ := f • 𝟙 C
  injective _ i := hC i

lemma principal_term (n : ℤ) : (principal hC).term n = C.decalageSubmodule f n := by
  ext x
  erw [mem_term_iff, mem_decalageSubmodule_iff]
  rfl

/-- Identification with normalized principal décalage, by the identity on elements. -/
noncomputable def principalIso : (principal hC).decalage ≅ C.principalDecalage f hC :=
  Hom.isoOfComponents
    (fun n ↦ (LinearEquiv.ofEq _ _ (principal_term hC n)).toModuleIso) (by
      rintro n _ rfl
      ext x
      apply hC (n + 1)
      have h := (principal hC).step_d n x
      exact (smul_principalDecalage_d hC n (n + 1)
        ((LinearEquiv.ofEq _ _ (principal_term hC n)) x)).trans h.symm)

lemma principalIso_hom_f_apply (n : ℤ) (x : (principal hC).term n) :
    ((principalIso hC).hom.f n x).val = x.val := by rfl

lemma principalIso_naturality (φ : C ⟶ D) :
    map (F := principal hC) (G := principal hD) (fun _ ↦ φ)
        (by intro n; simp [principal, Linear.comp_smul, Linear.smul_comp]) ≫
      (principalIso hD).hom = (principalIso hC).hom ≫ principalDecalageMap hC hD φ := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_
  erw [comp_f, comp_f, ModuleCat.comp_apply, ModuleCat.comp_apply, principalIso_hom_f_apply,
    map_f_apply, principalDecalageMap_f_apply, principalIso_hom_f_apply]
  rfl

end CochainComplex.DecalageFiltration
