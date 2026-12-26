/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis

/-!
# Epimorphisms of module sheaves

Let `p : M ⟶ N` be an epimorphism of `𝒪_X`-modules on a scheme `X`. A morphism `f : M ⟶ P`
factors through `p` exactly when `f` kills the kernel of `p` on sections over the members of a
basis of opens, for example over the affine opens
(`AlgebraicGeometry.Scheme.Modules.Hom.exists_comp_eq_iff_ker_appₗ_le_of_isBasis`). None of the
modules need be quasi-coherent. The dual criterion for a monomorphism is
`AlgebraicGeometry.Scheme.Modules.Hom.exists_comp_eq_iff_range_subset`.

The category `X.Modules` is by definition the category of sheaves of modules over `X.ringCatSheaf`,
but instance search does not unfold this definition.
`AlgebraicGeometry.Scheme.Modules.Hom.epi_sheafOfModules` carries `Epi p` from the first category to
the second.
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules.Hom

/-- An epimorphism of `𝒪_X`-modules is an epimorphism in the category of sheaves of modules over
`X.ringCatSheaf`. -/
theorem epi_sheafOfModules {X : Scheme.{u}} {M N : X.Modules} (p : M ⟶ N) [Epi p] :
    Epi (C := SheafOfModules X.ringCatSheaf) p :=
  -- `X.Modules` is defined as `SheafOfModules X.ringCatSheaf`, with the same morphisms.
  ‹Epi p›

/-- A morphism `f` factors through an epimorphism `p` with the same source if and only if, on
sections over every member of a basis of opens, the kernel of `p` lies in the kernel of `f`. -/
theorem exists_comp_eq_iff_ker_appₗ_le_of_isBasis {X : Scheme.{u}} {M N P : X.Modules}
    (p : M ⟶ N) [Epi p] (f : M ⟶ P) {ι : Type*} {B : ι → X.Opens}
    (hB : TopologicalSpace.Opens.IsBasis (Set.range B)) :
    (∃ r : N ⟶ P, p ≫ r = f) ↔
      ∀ i, LinearMap.ker (p.appₗ (B i)) ≤ LinearMap.ker (f.appₗ (B i)) := by
  constructor
  · rintro ⟨r, rfl⟩ i
    rw [appₗ_comp]
    exact LinearMap.ker_le_ker_comp _ _
  intro h
  have hf : kernel.ι p ≫ f = 0 := by
    -- `hom_ext_of_isBasis` compares the maps underlying `Hom.app` on sections.
    refine TauCeti.SheafOfModules.hom_ext_of_isBasis hB fun i (x : Γ(kernel p, B i)) ↦ ?_
    change (kernel.ι p ≫ f).app (B i) x = (0 : kernel p ⟶ P).app (B i) x
    have hx : (kernel.ι p ≫ p).app (B i) x = (0 : kernel p ⟶ N).app (B i) x := by
      rw [kernel.condition]
    simp only [comp_app, ConcreteCategory.comp_apply, zero_app, AddCommGrpCat.zero_apply] at hx ⊢
    simpa using h i (x := (kernel.ι p).app (B i) x) (by simpa using hx)
  exact ⟨Abelian.epiDesc p f hf, Abelian.comp_epiDesc p f hf⟩

end AlgebraicGeometry.Scheme.Modules.Hom
