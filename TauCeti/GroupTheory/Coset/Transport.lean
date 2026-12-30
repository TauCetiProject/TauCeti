/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.Coset.Basic

/-!
# Transport of coset representatives under translations

This file provides basic lemmas on left cosets `G ⧸ K` of a subgroup `K ≤ G`:

* `QuotientGroup.exists_mk_mul_eq_mk_mul_of_commute`: given `(y : G ⧸ K) = x` and a splitting of
  every `κ ∈ K` as `β c * κ'` with `β c ∈ K` and `κ'` centralizing `β(A)`, there exists a fixed
  shift `c : A` such that `((y * β (c * a) : G) : G ⧸ K) = (x * β a : G)` for all `a : A`
  (transporting the coset equality along right translations by `β` up to the shift `c`).
* `QuotientGroup.exists_mk_mul_eq_mul_left_iff`: left multiplication by `i γ` preserves membership
  in the union of cosets `i(Γ) · j(ι) · K`.
* `MonoidHom.surjective_mk_range_symm`: for two homomorphisms into `G`, meeting every left coset of
  the range of the other is a symmetric relation.
* `MonoidHom.bijective_mul_iff_bijective_mk`: for an injective homomorphism `p : M →* G`, a family
  `f` represents the left cosets of the range of `p` exactly when every element of `G` is
  `f i * p m` for exactly one `i` and one `m`.

## Provenance

`QuotientGroup.exists_mk_mul_eq_mk_mul_of_commute` is adapted and generalized from
`New.GaloisRep.exists_forall_mk_eq_mk_mul_conjAtSplit` in
`src/Lib/GaloisRep/Main/SeedRepresentation.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

/-- Let `f : A →* G` and `g : B →* G`. If `f` meets every left coset of the range of `g`, then `g`
meets every left coset of the range of `f`: both say that `G` is the product of the two ranges. -/
theorem MonoidHom.surjective_mk_range_symm {G A B : Type*} [Group G] [Group A] [Group B]
    {f : A →* G} {g : B →* G} (h : Function.Surjective fun a : A ↦ (f a : G ⧸ g.range)) :
    Function.Surjective fun b : B ↦ (g b : G ⧸ f.range) := fun q ↦ by
  induction q using QuotientGroup.induction_on with | H x => ?_
  obtain ⟨a, ha⟩ := h (x⁻¹ : G)
  obtain ⟨b, hb⟩ := QuotientGroup.eq.1 ha
  exact ⟨b⁻¹, QuotientGroup.eq.2 ⟨a⁻¹, by simp [hb]⟩⟩

/-- **Coset representatives and unique factorization.** Let `p : M →* G` be injective with range
`H`. Every element of `G` is `f i * p m` for exactly one `i` and exactly one `m` if and only if every
left coset of `H` contains `f i` for exactly one `i`. -/
theorem MonoidHom.bijective_mul_iff_bijective_mk {G M ι : Type*} [Group G] [Group M] {p : M →* G}
    (hp : Function.Injective p) {H : Subgroup G} (hH : p.range = H) {f : ι → G} :
    Function.Bijective (fun x : ι × M ↦ f x.1 * p x.2) ↔
      Function.Bijective fun i ↦ (f i : G ⧸ H) := by
  subst hH
  have hmk (i) (m : M) : (f i * p m : G ⧸ p.range) = f i :=
    QuotientGroup.mk_mul_of_mem _ ⟨m, rfl⟩
  refine ⟨fun hf ↦ ⟨fun i j h ↦ ?_, fun u ↦ ?_⟩, fun hf ↦ ⟨fun ⟨i, m⟩ ⟨j, n⟩ h ↦ ?_, fun g ↦ ?_⟩⟩
  · obtain ⟨m, hm⟩ := QuotientGroup.eq.1 h
    exact congrArg Prod.fst <| hf.1 (a₁ := (i, m)) (a₂ := (j, 1)) (by simp [hm])
  · induction u using QuotientGroup.induction_on with | H g => ?_
    obtain ⟨⟨i, m⟩, rfl⟩ := hf.2 g
    exact ⟨i, (hmk i m).symm⟩
  · obtain rfl : i = j := hf.1 <| by
      simpa only [hmk] using congrArg (QuotientGroup.mk (s := p.range)) h
    exact Prod.ext rfl (hp (mul_left_cancel h))
  · obtain ⟨i, hi⟩ := hf.2 g
    obtain ⟨m, hm⟩ := QuotientGroup.eq.1 hi
    exact ⟨(i, m), by simp [hm]⟩

/-- Given `(y : G ⧸ K) = x` and a splitting of every `κ ∈ K` as `β c * κ'` with `β c ∈ K` and
`κ'` commuting with the image of `β : A →* G`, there exists a fixed shift `c : A` such that
`((y * β (c * a) : G) : G ⧸ K) = (x * β a : G)` for all `a : A`, transporting the coset equality
along right translations by `β` up to the shift `c`. -/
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
    simpa [mul_assoc] using (QuotientGroup.mk_mul_left_cancel_iff (a := (i γ)⁻¹)).mpr hx
  · rintro ⟨γ₀, h₀, hx⟩
    refine ⟨γ * γ₀, h₀, ?_⟩
    simpa [mul_assoc] using (QuotientGroup.mk_mul_left_cancel_iff (a := i γ)).mpr hx
