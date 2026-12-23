/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Level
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
* `Representation.coindTwist_mem_weightSpace_one`: it sends functions which are right invariant
  under `L` to functions which are right invariant under `L'`, if `σ⁻¹ L' ≤ L`.
* `Representation.heckeOperator_coindTwist_apply`: the values of a Hecke operator on the image.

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
def coindTwist : coindV e ρ →ₗ[A] coindV e' ρ' where
  toFun ψ := ⟨s ∘ ψ.val ∘ σ.symm, comp_comp_symm_mem_coindV σ τ hτ s hs ψ.property⟩
  map_add' ψ ψ' := by
    ext g
    simp
  map_smul' a ψ := by
    ext g
    simp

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

/-- If `σ⁻¹ L' ≤ L`, then `coindTwist` sends functions which are right invariant under `L` to
functions which are right invariant under `L'`. -/
theorem coindTwist_mem_weightSpace_one {L : Subgroup G} {L' : Subgroup G'}
    (hσ : ∀ k ∈ L', σ.symm k ∈ L) {ψ : coindV e ρ}
    (hψ : ψ ∈ weightSpace ((coind e ρ).comp L.subtype) 1) :
    coindTwist σ τ hτ s hs ψ ∈ weightSpace ((coind e' ρ').comp L'.subtype) 1 := by
  rw [mem_weightSpace_coind_comp_subtype_iff] at hψ ⊢
  intro k g
  simpa using congrArg s (hψ ⟨σ.symm k, hσ k k.property⟩ (σ.symm g))

/-- The value at `x` of the Hecke operator of `f` on `s ∘ ψ ∘ σ⁻¹` is
`∑_{q ∈ G' ⧸ L'} f q · s (ψ (σ⁻¹ (x q)))`. -/
theorem heckeOperator_coindTwist_apply {L' : Subgroup G'} {f : G' → A}
    (hf_fin : (support fun q : G' ⧸ L' ↦ f q.out).Finite) (ψ : coindV e ρ) (x : G') :
    ((coind e' ρ').heckeOperator L' f (coindTwist σ τ hτ s hs ψ)).val x =
      ∑ᶠ q : G' ⧸ L', f q.out • s (ψ.val (σ.symm (x * q.out))) := by
  rw [heckeOperator_eq_sum hf_fin, finsum_eq_sum_of_support_subset _ fun q hq ↦
    hf_fin.mem_toFinset.2 (left_ne_zero_of_smul hq)]
  simp

end Representation
