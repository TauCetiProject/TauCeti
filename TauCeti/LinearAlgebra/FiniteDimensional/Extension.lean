/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Injective linear maps from a finite-dimensional space differ by an automorphism

Let `U` be a finite-dimensional vector space over a division ring `K`. Two injective linear maps
`f₁ f₂ : U → V` differ by a linear automorphism of `V`, whatever the dimension of `V`: there is
`e : V ≃ₗ[K] V` with `e ∘ f₁ = f₂` (`TauCeti.exists_linearEquiv_comp_eq_of_injective`). The
automorphism extends the isomorphism `f₂ ∘ f₁⁻¹` from the range of `f₁` onto that of `f₂`
(`Submodule.exists_linearEquiv_restrict_eq`).

For instance the general linear group of `Kⁿ⁺¹` acts transitively on the injective linear maps
`K² → Kⁿ⁺¹`, so every line of the projective space `ℙ(Kⁿ⁺¹)` is the image of a coordinate line
under a projective linear transformation.

As a consequence, an isomorphism `e : V ≃ₗ[K] V₂` can be corrected so as to carry a
finite-dimensional subspace `U` onto a given subspace `Y` of the same dimension, without changing it
on a subspace `T ≤ U` with `e(T) ≤ Y` (`LinearEquiv.exists_eqOn_and_map_eq`).
-/

public section

namespace TauCeti

variable {K U V : Type*} [DivisionRing K] [AddCommGroup U] [Module K U] [AddCommGroup V]
  [Module K V] [FiniteDimensional K U]

/-- **Injective linear maps from a finite-dimensional space differ by an automorphism.** For
injective linear maps `f₁ f₂ : U → V` from a finite-dimensional space, some linear automorphism
`e` of `V` satisfies `e ∘ f₁ = f₂`. -/
theorem exists_linearEquiv_comp_eq_of_injective {f₁ f₂ : U →ₗ[K] V}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    ∃ e : V ≃ₗ[K] V, (e : V →ₗ[K] V) ∘ₗ f₁ = f₂ := by
  -- Extend the isomorphism `f₂ ∘ f₁⁻¹` of the ranges to an automorphism of `V`.
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((LinearEquiv.ofInjective f₁ hf₁).symm.trans (LinearEquiv.ofInjective f₂ hf₂))
  refine ⟨e, LinearMap.ext fun u ↦ ?_⟩
  have hs : (LinearEquiv.ofInjective f₁ hf₁).symm ⟨f₁ u, LinearMap.mem_range_self f₁ u⟩ = u :=
    (LinearEquiv.ofInjective f₁ hf₁).symm_apply_eq.2
      (Subtype.ext (LinearEquiv.ofInjective_apply ..).symm)
  simpa [hs, LinearEquiv.ofInjective_apply] using (he ⟨f₁ u, LinearMap.mem_range_self f₁ u⟩).symm

/-- **Correcting an isomorphism on a subspace.** Let `e : V ≃ₗ[K] V₂` be an isomorphism, and let
`U ≤ V` and `Y ≤ V₂` be finite-dimensional subspaces of the same dimension. If `T ≤ U` is mapped by
`e` into `Y`, then some isomorphism `V ≃ₗ[K] V₂` agrees with `e` on `T` and maps `U` onto `Y`. -/
theorem _root_.LinearEquiv.exists_eqOn_and_map_eq {K V V₂ : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup V₂] [Module K V₂] (e : V ≃ₗ[K] V₂)
    {T U : Submodule K V} {Y : Submodule K V₂} [FiniteDimensional K U] [FiniteDimensional K Y]
    (hTU : T ≤ U) (hTY : T.map (e : V →ₗ[K] V₂) ≤ Y)
    (h : Module.finrank K U = Module.finrank K Y) :
    ∃ e' : V ≃ₗ[K] V₂, Set.EqOn e' e T ∧ U.map (e' : V →ₗ[K] V₂) = Y := by
  have : FiniteDimensional K T := Submodule.finiteDimensional_of_le hTU
  -- An isomorphism `f : U ≃ Y` which agrees with `e` on `T`.
  obtain ⟨f, hf⟩ : ∃ f : U ≃ₗ[K] Y, ∀ x : T, (f (Submodule.inclusion hTU x) : V₂) = e x := by
    let φ := LinearEquiv.ofFinrankEq U Y h
    let eT : T →ₗ[K] Y := ((e : V →ₗ[K] V₂) ∘ₗ T.subtype).codRestrict Y fun x ↦
      hTY (Submodule.mem_map_of_mem x.property)
    have heT : Function.Injective eT := (LinearMap.injective_codRestrict_iff _).2
      (e.injective.comp T.subtype_injective)
    obtain ⟨ψ, hψ⟩ := exists_linearEquiv_comp_eq_of_injective
      (f₁ := (φ : U →ₗ[K] Y) ∘ₗ Submodule.inclusion hTU)
      (φ.injective.comp (Submodule.inclusion_injective hTU)) heT
    exact ⟨φ.trans ψ, fun x ↦ congrArg Subtype.val (LinearMap.congr_fun hψ x)⟩
  -- An automorphism of `V₂` which carries `e` on `U` to `f`.
  obtain ⟨ψ, hψ⟩ := exists_linearEquiv_comp_eq_of_injective
    (f₁ := (e : V →ₗ[K] V₂) ∘ₗ U.subtype) (f₂ := Y.subtype ∘ₗ (f : U →ₗ[K] Y))
    (e.injective.comp U.subtype_injective) (Y.subtype_injective.comp f.injective)
  have hψ' (x : U) : ψ (e x) = f x := LinearMap.congr_fun hψ x
  refine ⟨e.trans ψ, fun x hx ↦ (hψ' ⟨x, hTU hx⟩).trans (hf ⟨x, hx⟩), ?_⟩
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hψ' ⟨x, hx⟩ ▸ (f ⟨x, hx⟩).property
  · intro hy
    exact ⟨f.symm ⟨y, hy⟩, Submodule.coe_mem _, by simp [hψ']⟩

end TauCeti
