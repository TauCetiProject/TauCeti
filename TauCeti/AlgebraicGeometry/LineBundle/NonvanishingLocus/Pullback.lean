/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Pulling back sections of an invertible sheaf along a morphism

Let `f : Y ⟶ X` be a morphism of schemes, for instance the inclusion of a closed subscheme, and `s₀`
a section over an open `U` of an invertible sheaf on `X`, without zeros on `f(Y) ∩ U`. If functions
on `f⁻¹ U` are pullbacks of functions on `U`, then sections over `f⁻¹ U` are pullbacks of multiples
of `s₀` (`Scheme.Hom.exists_pullbackSections_smul_eq`), and each section over `U` pulls back to zero
after subtracting a multiple of `s₀` (`Scheme.Hom.exists_pullbackSections_sub_smul_eq_zero`).
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- Suppose that every function on `f⁻¹ U` is the pullback of a function on `U`, and that the
section `s₀` over `U` of the invertible sheaf `M` vanishes at no point of `f(Y) ∩ U`. Then every
section over `f⁻¹ U` of the pullback of `M` along `f` is the pullback of some multiple `c • s₀`. -/
theorem exists_pullbackSections_smul_eq (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] {U : X.Opens}
    (hf : Function.Surjective (f.app U)) {s₀ : Γ(M, U)}
    (hs₀ : Set.range f ∩ U ⊆ M.nonvanishingLocus s₀)
    (g : Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U)) :
    ∃ c : Γ(X, U), f.pullbackSections M U (c • s₀) = g := by
  have hle : f ⁻¹ᵁ U ≤ f ⁻¹ᵁ M.nonvanishingLocus s₀ := fun z hz ↦ hs₀ ⟨Set.mem_range_self z, hz⟩
  rw [← nonvanishingLocus_pullbackSections] at hle
  obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus hle g
  obtain ⟨c, rfl⟩ := hf r
  exact ⟨c, (map_smulₛₗ _ c s₀).trans hr⟩

/-- Suppose that every function on `f⁻¹ U` is the pullback of a function on `U`, and that the
section `s₀` over `U` of the invertible sheaf `M` vanishes at no point of `f(Y) ∩ U`. Then for every
section `t` of `M` over `U`, some `t - c • s₀` pulls back to zero along `f`. -/
theorem exists_pullbackSections_sub_smul_eq_zero (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] {U : X.Opens}
    (hf : Function.Surjective (f.app U)) {s₀ : Γ(M, U)}
    (hs₀ : Set.range f ∩ U ⊆ M.nonvanishingLocus s₀) (t : Γ(M, U)) :
    ∃ c : Γ(X, U), f.pullbackSections M U (t - c • s₀) = 0 :=
  (f.exists_pullbackSections_smul_eq M hf hs₀ (f.pullbackSections M U t)).imp
    fun _ hc ↦ (map_sub _ _ _).trans (sub_eq_zero.mpr hc.symm)

end AlgebraicGeometry.Scheme.Hom
