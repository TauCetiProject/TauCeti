/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.HeckeOperator.Basic

/-!
# Transport of coinduced functions along an isomorphism of groups

Let `ρ` be a representation of `Γ` on `W`, coinduced to `G` along `e : Γ →* G`: the space of the
functions `ψ : G → W` with `ψ (e γ * g) = ρ γ (ψ g)`. Let `ρ'` on `W'` and `e' : Γ' →* G'` be a
second such pair. Isomorphisms `σ : G ≃* G'` and `τ : Γ ≃* Γ'` with `e' ∘ τ = σ ∘ e`, and a linear
map `s : W → W'` with `s ∘ ρ γ = ρ' (τ γ) ∘ s`, send `ψ` to `s ∘ ψ ∘ σ⁻¹`, which is again a
coinduced function. For `G = G'`, a Galois automorphism `σ` of the adelic points of a group and an
intertwining operator `s` of the coefficients, this is the twist in a twisted trace formula.

## Main definitions

* `Representation.coindTwist`: the linear map `ψ ↦ s ∘ ψ ∘ σ⁻¹`.

## Main results

* `Representation.coindTwist_coind_apply`: it turns right translation by `g` into right translation
  by `σ g`.
* `Representation.coindTwist_mem_weightSpace`: it sends `χ`-eigenfunctions of right translation by
  `L` to `χ ∘ σ⁻¹`-eigenfunctions of right translation by `L'`, if `σ⁻¹ L' ≤ L`.
* `Representation.heckeOperator_coind_apply`: the values of a Hecke operator on a coinduced
  representation.

## Provenance

Adapted from `New.Space.compLeft_comp_funLeft_mem_forms` and
`New.Space.restrict_compLeft_comp_funLeft_mem_levelSpace` in
`src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), generalized from
the finite adelic points of definite unitary groups to an isomorphism of arbitrary groups.
-/

public section

open Function

namespace Representation

variable {A G G' Γ Γ' W W' : Type*} [CommSemiring A] [Group G] [Group G'] [Group Γ] [Group Γ']
  [AddCommMonoid W] [Module A W] [AddCommMonoid W'] [Module A W'] {e : Γ →* G} {e' : Γ' →* G'}
  {ρ : Representation A Γ W} {ρ' : Representation A Γ' W'} (σ : G ≃* G') (τ : Γ ≃* Γ')
  (hτ : ∀ γ, e' (τ γ) = σ (e γ)) (s : W →ₗ[A] W') (hs : ∀ γ, s ∘ₗ ρ γ = ρ' (τ γ) ∘ₗ s)

include hτ hs in
/-- If `ψ` is equivariant along `e`, then `s ∘ ψ ∘ σ⁻¹` is equivariant along `e'`. -/
theorem comp_comp_symm_mem_coindV {ψ : G → W} (hψ : ψ ∈ coindV e ρ) :
    s ∘ ψ ∘ σ.symm ∈ coindV e' ρ' := by
  rw [mem_coindV] at hψ ⊢
  intro γ' g
  obtain ⟨γ, rfl⟩ := τ.surjective γ'
  simp only [comp_apply, map_mul, hτ, MulEquiv.symm_apply_apply, hψ]
  exact LinearMap.congr_fun (hs γ) _

/-- **Transport of coinduced functions**: the linear map `ψ ↦ s ∘ ψ ∘ σ⁻¹` from the functions
equivariant along `e` to the functions equivariant along `e'`. -/
def coindTwist : coindV e ρ →ₗ[A] coindV e' ρ' :=
  ((s.compLeft G').comp (LinearMap.funLeft A W σ.symm)).restrict
    fun _ hψ ↦ comp_comp_symm_mem_coindV σ τ hτ s hs hψ

/-- The value of `coindTwist` at `g` is `s (ψ (σ⁻¹ g))`. -/
@[simp]
theorem coindTwist_apply (ψ : coindV e ρ) (g : G') :
    (coindTwist σ τ hτ s hs ψ).val g = s (ψ.val (σ.symm g)) := by
  rfl

/-- `coindTwist` turns right translation by `g` into right translation by `σ g`. -/
theorem coindTwist_coind_apply (g : G) (ψ : coindV e ρ) :
    coindTwist σ τ hτ s hs (coind e ρ g ψ) = coind e' ρ' (σ g) (coindTwist σ τ hτ s hs ψ) := by
  ext x
  simp

/-- If `σ⁻¹ L' ≤ L` and the character `χ'` of `L'` is `χ ∘ σ⁻¹`, then `coindTwist` sends the
`χ`-eigenfunctions of right translation by `L` to the `χ'`-eigenfunctions of right translation by
`L'`. -/
theorem coindTwist_mem_weightSpace {L : Subgroup G} {L' : Subgroup G'} {χ : L →* A}
    {χ' : L' →* A} (hσ : ∀ k ∈ L', σ.symm k ∈ L)
    (hχ : ∀ k : L', χ' k = χ ⟨σ.symm k, hσ k k.property⟩) {ψ : coindV e ρ}
    (hψ : ψ ∈ weightSpace ((coind e ρ).comp L.subtype) χ) :
    coindTwist σ τ hτ s hs ψ ∈ weightSpace ((coind e' ρ').comp L'.subtype) χ' := by
  rw [mem_weightSpace_coind_comp_subtype_iff] at hψ ⊢
  intro k g
  simpa [hχ] using congrArg s (hψ ⟨σ.symm k, hσ k k.property⟩ (σ.symm g))

/-- The value at `x` of the Hecke operator of `f` on a coinduced function `ψ` is
`∑_{q ∈ G ⧸ L} f q · ψ (x q)`. -/
theorem heckeOperator_coind_apply {L : Subgroup G} {f : G → A}
    (hf_fin : (support fun q : G ⧸ L ↦ f q.out).Finite) (ψ : coindV e ρ) (x : G) :
    ((coind e ρ).heckeOperator L f ψ).val x = ∑ᶠ q : G ⧸ L, f q.out • ψ.val (x * q.out) := by
  rw [heckeOperator_eq_sum hf_fin, finsum_eq_sum_of_support_subset _ fun q hq ↦
    hf_fin.mem_toFinset.2 (left_ne_zero_of_smul hq)]
  simp

end Representation
