/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.RingTheory.Flat.Extensions

/-!
# Flatness over the base in short exact sequences of quasi-coherent sheaves

Let `X` be a scheme over a ring `R`. Flatness over `R` of the stalks of a module sheaf on `X` is
inherited by the left term of a short exact sequence of quasi-coherent sheaves
(`AlgebraicGeometry.Scheme.Modules.flat_stalk_left_of_shortExact`), and by direct images along
affine morphisms (`AlgebraicGeometry.Scheme.Modules.flat_stalk_pushforward_of_isAffineHom`). Both
follow from the corresponding statements for sections over affine opens.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (R : Type u) [CommRing R] [X.Over (Spec (.of R))]

/-- In a short exact sequence of quasi-coherent sheaves on a scheme over `R`, if the stalks of the
middle and right terms are flat over `R`, then so are those of the left term. -/
theorem flat_stalk_left_of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (h₂ : ∀ x : X, Module.Flat R (S.X₂.presheaf.stalk x))
    (h₃ : ∀ x : X, Module.Flat R (S.X₃.presheaf.stalk x)) (x : X) :
    Module.Flat R (S.X₁.presheaf.stalk x) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  let := fun M : X.Modules ↦ sectionsBaseModule R M U
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  have (M : X.Modules) : IsScalarTower R Γ(X, U) Γ(M, U) := IsScalarTower.of_compHom _ _ _
  have : S.X₂.IsQuasicoherent := (isQuasicoherent X).prop_X₂_of_shortExact hS ‹_› ‹_›
  have := flat_sections_of_flat_stalk R S.X₂ hU fun x ↦ h₂ x.val
  have := flat_sections_of_flat_stalk R S.X₃ hU fun x ↦ h₃ x.val
  have hΓ := shortExact_map_sectionsFunctor hS hU
  have hf : Function.Injective (S.f.app U) := hΓ.moduleCat_injective_f
  have hg : Function.Surjective (S.g.app U) := hΓ.moduleCat_surjective_g
  have : Module.Flat R Γ(S.X₁, U) := Function.Exact.flat_left_of_injective_of_surjective
    (f := (S.f.appₗ U).restrictScalars R) (g := (S.g.appₗ U).restrictScalars R)
    (by simpa only [LinearMap.coe_restrictScalars, Hom.coe_appₗ] using
      exact_app_of_isAffineOpen hS.exact U hU)
    (by simpa only [LinearMap.coe_restrictScalars, Hom.coe_appₗ] using hf)
    (by simpa only [LinearMap.coe_restrictScalars, Hom.coe_appₗ] using hg)
  exact flat_stalk_of_flat_sections R _ hU ⟨x, hxU⟩

/-- Flatness over the base ring of the stalk of a module sheaf is invariant under isomorphism. -/
theorem flat_stalk_of_iso {M N : X.Modules} (e : M ≅ N) (x : X)
    [Module.Flat R (M.presheaf.stalk x)] :
    Module.Flat R (N.presheaf.stalk x) :=
  Module.Flat.of_linearEquiv ((LinearEquiv.ofLinearMap (e.inv.stalkₗ x) (e.hom.stalkₗ x)
    (by rw [← Hom.stalkₗ_comp]; simp) (by rw [← Hom.stalkₗ_comp]; simp)).restrictScalars R)

/-- The pushforward along an affine morphism over `R` of a quasi-coherent sheaf with stalks flat
over `R` has stalks flat over `R`. -/
theorem flat_stalk_pushforward_of_isAffineHom {Y : Scheme.{u}} [Y.Over (Spec (.of R))] (f : X ⟶ Y)
    [f.IsOver (Spec (.of R))] [IsAffineHom f] (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x)) (y : Y) :
    Module.Flat R (((pushforward f).obj M).presheaf.stalk y) := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  let := sectionsBaseModule R M (f ⁻¹ᵁ U)
  let := sectionsBaseModule R ((pushforward f).obj M) U
  have := flat_sections_of_flat_stalk R M (hU.preimage f) fun x ↦ hM x.val
  have := Module.Flat.of_linearEquiv (pushforwardSectionsBaseLinearEquiv R f M U)
  exact flat_stalk_of_flat_sections R _ hU ⟨y, hyU⟩

end AlgebraicGeometry.Scheme.Modules
