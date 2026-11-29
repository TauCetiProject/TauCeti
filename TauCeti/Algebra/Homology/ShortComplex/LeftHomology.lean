/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.QuasiIso

/-!
# Complements on left homology

Two facts about `ShortComplex.LeftHomologyMapData`: the compatibility `commf'` follows from the
compatibility `commi` (`LeftHomologyMapData.commf'_of_commi`), and a variant of
`LeftHomologyMapData.homologyMap_comm` where the left homology objects are replaced by isomorphic
objects (`LeftHomologyMapData.homologyMap_comp_homologyIso_trans_hom`).

When the first differential is zero, homology is the kernel of the second differential, and
`ShortComplex.isIso_kernel_map_of_quasiIso_of_f_eq_zero` expresses this for quasi-isomorphisms.
-/

public section

namespace CategoryTheory.ShortComplex.LeftHomologyMapData

variable {C : Type*} [Category* C] [Limits.HasZeroMorphisms C] {S₁ S₂ : ShortComplex C}

/-- The compatibility `commf'` of a left homology map data follows from the compatibility
`commi`. -/
lemma commf'_of_commi {φ : S₁ ⟶ S₂} (h₁ : S₁.LeftHomologyData) (h₂ : S₂.LeftHomologyData)
    {φK : h₁.K ⟶ h₂.K} (commi : φK ≫ h₂.i = h₁.i ≫ φ.τ₂) :
    h₁.f' ≫ φK = φ.τ₁ ≫ h₂.f' := by
  simp [← cancel_mono h₂.i, commi, φ.comm₁₂]

/-- A variant of `LeftHomologyMapData.homologyMap_comm` where the left homology objects are
replaced by isomorphic objects. -/
lemma homologyMap_comp_homologyIso_trans_hom [S₁.HasHomology] [S₂.HasHomology] {φ : S₁ ⟶ S₂}
    {h₁ : S₁.LeftHomologyData} {h₂ : S₂.LeftHomologyData} (γ : LeftHomologyMapData φ h₁ h₂)
    {A₁ A₂ : C} (e₁ : A₁ ≅ h₁.H) (e₂ : A₂ ≅ h₂.H)
    (g : A₁ ⟶ A₂) (hg : e₁.hom ≫ γ.φH = g ≫ e₂.hom) :
    homologyMap φ ≫ (h₂.homologyIso ≪≫ e₂.symm).hom =
      (h₁.homologyIso ≪≫ e₁.symm).hom ≫ g := by
  simp [γ.homologyMap_eq, Iso.comp_inv_eq, ← hg]

end CategoryTheory.ShortComplex.LeftHomologyMapData

namespace CategoryTheory.ShortComplex

open Limits

/-- A quasi-isomorphism between short complexes with zero first differentials induces an
isomorphism between the kernels of their second differentials. -/
lemma isIso_kernel_map_of_quasiIso_of_f_eq_zero {C : Type*} [Category C] [HasZeroMorphisms C]
    {S T : ShortComplex C} [S.HasHomology] [T.HasHomology] [HasKernel S.g] [HasKernel T.g]
    (f : S ⟶ T) [QuasiIso f]
    (hS : S.f = 0) (hT : T.f = 0) :
    IsIso (kernel.map S.g T.g f.τ₂ f.τ₃ f.comm₂₃.symm) := by
  let e := (S.asIsoHomologyπ hS).symm ≪≫ S.cyclesIsoKernel
  let e' := (T.asIsoHomologyπ hT).symm ≪≫ T.cyclesIsoKernel
  have h :
      kernel.map S.g T.g f.τ₂ f.τ₃ f.comm₂₃.symm =
        e.inv ≫ ShortComplex.homologyMap f ≫ e'.hom := by
    apply (cancel_mono (kernel.ι T.g)).1
    simp only [kernel.map, kernel.lift_ι, Category.assoc, e', Iso.trans_hom,
      ShortComplex.cyclesIsoKernel_hom, e, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom,
      ShortComplex.asIsoHomologyπ_hom]
    rw [ShortComplex.homologyπ_naturality_assoc,
      ShortComplex.homologyπ_comp_asIsoHomologyπ_inv_assoc,
      ShortComplex.cyclesMap_i, ← Category.assoc S.cyclesIsoKernel.inv,
      ShortComplex.cyclesIsoKernel_inv, ShortComplex.liftCycles_i]
  rw [h]
  infer_instance

end CategoryTheory.ShortComplex
