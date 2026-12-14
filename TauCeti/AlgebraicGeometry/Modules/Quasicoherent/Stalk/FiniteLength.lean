/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.FiniteLength
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.RingTheory.Length.Localization
import TauCeti.RingTheory.Length.Support

/-!
# Finite length of stalks at maximal points of the support

Let `F` be a quasi-coherent module of finite type on a locally Noetherian scheme `X`, and let `ξ`
be a point with no proper generalization in the support `{y | F_y ≠ 0}` of `F`. Then the stalk
`F_ξ` has finite length over the local ring `𝒪_{X,ξ}`
(`AlgebraicGeometry.Scheme.Modules.isFiniteLength_stalk_of_forall_specializes`). On an affine
chart `U ∋ ξ`, the stalk is the localization of the finite `Γ(X, U)`-module `Γ(F, U)` at the prime
of `ξ`, which is minimal in its support, and a localization of a finite module over a Noetherian
ring at a minimal prime of its support has finite length.

This is the finiteness that drives the length induction of coherent dévissage.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- On a locally Noetherian scheme, the stalk of a quasi-coherent module `F` of finite type at a
point `ξ` has finite length over the local ring `𝒪_{X,ξ}` when no other point of the support of
`F` specializes to `ξ`. If `F_ξ ≠ 0`, such a point is the generic point of an irreducible
component of the support, and the stalk there is the localization of a finite module at a
minimal prime of its support. -/
theorem isFiniteLength_stalk_of_forall_specializes [IsLocallyNoetherian X] (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] {ξ : X}
    (hξ : ∀ y, Nontrivial (F.presheaf.stalk y) → y ⤳ ξ → y = ξ) :
    IsFiniteLength (X.presheaf.stalk ξ) (F.presheaf.stalk ξ) := by
  by_cases hF : Nontrivial (F.presheaf.stalk ξ)
  swap
  · have : Subsingleton (F.presheaf.stalk ξ) := not_nontrivial_iff_subsingleton.mp hF
    exact .of_subsingleton
  obtain ⟨U, hU, hξU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top ξ)
  obtain ⟨x, rfl⟩ : ∃ x : U, (x : X) = ξ := ⟨⟨ξ, hξU⟩, rfl⟩
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have := F.finite_sections_of_isAffineOpen U hU
  let := X.presheaf.algebra_section_stalk x
  have := hU.isLocalization_stalk x
  have := F.isLocalizedModule_germₗ x hU
  rw [← Module.length_ne_top_iff, IsLocalizedModule.length_eq_length_localizedModule
    (hU.primeIdealOf x).asIdeal.primeCompl (F.germₗ x), Module.length_ne_top_iff]
  refine Module.isFiniteLength_localizedModule_of_mem_minimalPrimes ?_
  -- A prime `q` of `Γ(X, U)` corresponds to the point `hU.fromSpec q` of `U`, whose stalk is
  -- the localization of `Γ(F, U)` at `q`.
  have hpt : ∀ q : PrimeSpectrum Γ(X, U), ∃ y : U, hU.primeIdealOf y = q ∧
      (y : X) = hU.fromSpec q := by
    intro q
    have hq : hU.fromSpec q ∈ U := by
      rw [← SetLike.mem_coe, ← hU.range_fromSpec]
      exact ⟨q, rfl⟩
    refine ⟨⟨_, hq⟩, hU.fromSpec.isOpenEmbedding.injective ?_, rfl⟩
    rw [hU.fromSpec_primeIdealOf]
  have hsupp : ∀ q : PrimeSpectrum Γ(X, U), q ∈ Module.support Γ(X, U) Γ(F, U) →
      Nontrivial (F.presheaf.stalk (hU.fromSpec q)) := by
    intro q hq
    obtain ⟨y, hyq, hy⟩ := hpt q
    have := hU.isLocalization_stalk y
    have := F.isLocalizedModule_germₗ y hU
    rw [Module.mem_support_iff, ← hyq] at hq
    rw [← hy]
    exact (IsLocalizedModule.iso _ (F.germₗ y)).toEquiv.nontrivial_congr.mp hq
  have hp : hU.primeIdealOf x ∈ Module.support Γ(X, U) Γ(F, U) := by
    rw [Module.mem_support_iff]
    exact (IsLocalizedModule.iso _ (F.germₗ x)).toEquiv.nontrivial_congr.mpr hF
  -- The prime of `ξ` is minimal in the support, since `ξ` has no proper generalization there.
  refine ⟨⟨inferInstance, Module.mem_support_iff_of_finite.mp hp⟩, fun q ⟨hq, hIq⟩ hqp ↦ ?_⟩
  let Q : PrimeSpectrum Γ(X, U) := ⟨q, hq⟩
  have hQ : hU.fromSpec Q = hU.fromSpec (hU.primeIdealOf x) := by
    rw [hU.fromSpec_primeIdealOf]
    refine hξ _ (hsupp Q (Module.mem_support_iff_of_finite.mpr hIq)) ?_
    rw [← hU.fromSpec_primeIdealOf x]
    exact ((PrimeSpectrum.le_iff_specializes Q _).mp hqp).map hU.fromSpec.continuous
  exact (congrArg PrimeSpectrum.asIdeal (hU.fromSpec.isOpenEmbedding.injective hQ)).ge

end AlgebraicGeometry.Scheme.Modules
