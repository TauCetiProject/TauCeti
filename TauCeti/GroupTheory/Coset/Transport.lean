/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Transport of coset representatives under translations

This file provides basic lemmas on left cosets `G ⧸ K` of a subgroup `K ≤ G`:

* `QuotientGroup.mk_mul_left_eq`: left multiplication preserves equality of left cosets.
* `QuotientGroup.exists_mk_mul_eq_mk_mul_of_commute`: transports a coset equality `(y : G ⧸ K) = x`
  along right translations by `β : A →* G` when every `κ ∈ K` factors as `β c * κ'` with
  `β c ∈ K` and `κ'` centralizing `β(A)`.
* `QuotientGroup.exists_mk_mul_eq_mul_left_iff`: left multiplication by `i γ` preserves membership
  in the union of cosets `i(Γ) · j(ι) · K`.

## Provenance

`QuotientGroup.exists_mk_mul_eq_mk_mul_of_commute` is adapted and generalized from
`New.GaloisRep.exists_forall_mk_eq_mk_mul_conjAtSplit` in
`src/Lib/GaloisRep/Main/SeedRepresentation.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

/-- Left multiplication on `G` preserves equality of left cosets in `G ⧸ K`. -/
theorem QuotientGroup.mk_mul_left_eq {G : Type*} [Group G] {K : Subgroup G}
    (g : G) {a b : G} (h : (a : G ⧸ K) = b) :
    ((g * a : G) : G ⧸ K) = (g * b : G) := by
  simpa [← MulAction.Quotient.smul_coe, smul_eq_mul] using congrArg (g • ·) h

/-- Transport of a coset representative `(y : G ⧸ K) = x` along right translations by
`β : A →* G` when every `κ ∈ K` factors as `β c * κ'` with `β c ∈ K` and `κ'` commuting with the
image of `β`. -/
theorem QuotientGroup.exists_mk_mul_eq_mk_mul_of_commute
    {G A : Type*} [Group G] [Monoid A] {K : Subgroup G} {β : A →* G}
    (hK : ∀ κ ∈ K, ∃ c : A, β c ∈ K ∧ ∀ a : A, Commute (β a) ((β c)⁻¹ * κ))
    {y x : G} (hx : (y : G ⧸ K) = x) :
    ∃ c : A, ∀ a : A, ((y * β (c * a) : G) : G ⧸ K) = (x * β a : G) := by
  set κ : G := y⁻¹ * x
  have hκ : κ ∈ K := QuotientGroup.eq.mp hx
  obtain ⟨c, hcK, hcomm⟩ := hK κ hκ
  refine ⟨c, fun a ↦ QuotientGroup.eq.mpr ?_⟩
  have h_elt : (y * β (c * a))⁻¹ * (x * β a) = (β c)⁻¹ * κ := by
    simpa [κ, mul_assoc] using (hcomm a).inv_mul_cancel
  exact h_elt.symm ▸ K.mul_mem (K.inv_mem hcK) hκ

/-- Left multiplication by `i γ` preserves membership in the union of cosets `i(Γ) · j(ι) · K`. -/
theorem QuotientGroup.exists_mk_mul_eq_mul_left_iff
    {Γ ι G : Type*} [Group Γ] [Group G] {i : Γ →* G} {j : ι → G} {K : Subgroup G}
    (γ : Γ) (x : G) :
    (∃ (γ₁ : Γ) (h₁ : ι), ((i γ₁ * j h₁ : G) : G ⧸ K) = (i γ * x : G)) ↔
      ∃ (γ₀ : Γ) (h₀ : ι), ((i γ₀ * j h₀ : G) : G ⧸ K) = x := by
  constructor
  · rintro ⟨γ₁, h₁, hx⟩
    refine ⟨γ⁻¹ * γ₁, h₁, ?_⟩
    simpa [mul_assoc] using QuotientGroup.mk_mul_left_eq (i γ)⁻¹ hx
  · rintro ⟨γ₀, h₀, hx⟩
    refine ⟨γ * γ₀, h₀, ?_⟩
    simpa [mul_assoc] using QuotientGroup.mk_mul_left_eq (i γ) hx
