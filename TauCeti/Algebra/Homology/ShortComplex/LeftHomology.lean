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

The map induced on homology depends only on the middle component of a morphism of short complexes
(`ShortComplex.homologyMap_eq_of_τ₂_eq`).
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

/-- Two morphisms of short complexes with the same middle component induce the same map on
homology. -/
lemma homologyMap_eq_of_τ₂_eq {C : Type*} [Category* C] [HasZeroMorphisms C]
    {S₁ S₂ : ShortComplex C} [S₁.HasHomology] [S₂.HasHomology] {φ ψ : S₁ ⟶ S₂}
    (h : φ.τ₂ = ψ.τ₂) : homologyMap φ = homologyMap ψ := by
  have h' : cyclesMap φ = cyclesMap ψ := by
    rw [← cancel_mono S₂.iCycles, cyclesMap_i, cyclesMap_i, h]
  rw [← cancel_epi S₁.homologyπ, homologyπ_naturality, homologyπ_naturality, h']

/-- A quasi-isomorphism between short complexes with zero first differentials induces an
isomorphism between the kernels of their second differentials. -/
lemma isIso_kernel_map_of_quasiIso_of_f_eq_zero {C : Type*} [Category C] [HasZeroMorphisms C]
    {S T : ShortComplex C} [S.HasHomology] [T.HasHomology] [HasKernel S.g] [HasKernel T.g]
    (f : S ⟶ T) [QuasiIso f]
    (hS : S.f = 0) (hT : T.f = 0) :
    IsIso (kernel.map S.g T.g f.τ₂ f.τ₃ f.comm₂₃.symm) :=
  -- With zero first differentials, the kernels are left homology data and the kernel map is the
  -- induced map on left homology.
  (LeftHomologyMapData.ofIsLimitKernelFork f hS _ (kernelIsKernel S.g) hT _ (kernelIsKernel T.g)
    (kernel.map S.g T.g f.τ₂ f.τ₃ f.comm₂₃.symm) (by simp)).quasiIso_iff.mp inferInstance

end CategoryTheory.ShortComplex
