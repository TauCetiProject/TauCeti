/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Twist

/-!
# Character twists of Hodge–Tate jumps

Building on `TauCeti.NumberTheory.Padics.Complex.HodgeTate.Twist`, we extract a nonzero period
from any nonzero Hodge–Tate map of an eventually scalar character representation `ρ_μ`
(`∀ x, ∀ᶠ g in comap j (𝓝 1), ρ_μ g x = a g • x`), and use it to determine the Hodge–Tate jumps
of `ρ_μ` and of any character twist `ρ'` (`∀ x, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x`):

* `PadicComplex.exists_period_of_hodgeTateMaps_ne_bot` and
  `PadicComplex.exists_period_of_hodgeTateJump_ne_zero`: extract a nonzero period `y : ℂ_[p]` with
  `γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y` near `1`.
* `PadicComplex.hodgeTateMaps_eq_bot_of_scalar_of_ne` and
  `PadicComplex.hasHodgeTateJumps_of_scalar_of_ne_bot`: when `Set.range j ∈ 𝓝 1`, `ρ_μ` has no
  nonzero Hodge–Tate maps in any weight `w ≠ v`, and (for finite free `M` with eventually fixed
  `γ r`) has jump multiset `Multiset.replicate (Module.finrank R M) v`.
* `PadicComplex.hodgeTateJump_twist_of_hodgeTateMaps_ne_bot` and
  `PadicComplex.hodgeTateJump_twist_of_character`: twisting `ρ` by `ρ_μ` shifts Hodge–Tate jumps
  by `v`: `hodgeTateJump j ρ' γ (u + v) = hodgeTateJump j ρ γ u`.
* `PadicComplex.jumpsRel_twist_iff_of_hodgeTateMaps_ne_bot` and
  `PadicComplex.hasHodgeTateJumps_twist_iff_of_character`: pointwise jump-count relations and
  `HasHodgeTateJumps` transfer equivalently under `J ↦ J.map (· + v)`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque **223**
  (1994), Exp. III.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), §2.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Characters.lean` (`New.GaloisRep.jump_twist`, `New.GaloisRep.JumpsRelAt.twist`).
-/

public section

open Topology Filter Module

namespace PadicComplex

section ScalarPeriod

variable {p : ℕ} [Fact p.Prime] {Γ R M : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid M]
  [Module R M] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ_μ : Representation R Γ M} {γ : R →+* ℂ_[p]}

/-- Evaluating a nonzero Hodge–Tate map of weight `v` for an eventually scalar representation `ρ_μ`
produces a nonzero period `y : ℂ_[p]` satisfying
`γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y` near `1`. -/
theorem exists_period_of_hodgeTateMaps_ne_bot (a : Γ → R) {v : ℤ}
    (hμ : ∀ x : M, ∀ᶠ g in comap j (𝓝 1), ρ_μ g x = a g • x)
    (hne : hodgeTateMaps j ρ_μ γ v ≠ ⊥) :
    ∃ y : ℂ_[p], y ≠ 0 ∧
      ∀ᶠ g in comap j (𝓝 1), γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y := by
  obtain ⟨f, hf, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨x, hx⟩ : ∃ x : M, f x ≠ 0 := not_forall.mp fun h ↦ hf_ne (LinearMap.ext h)
  refine ⟨f x, hx, ?_⟩
  filter_upwards [(mem_hodgeTateMaps.mp hf) x, hμ x] with g hfw hact
  simpa only [hact, map_smulₛₗ, smul_eq_mul] using hfw

/-- An eventually scalar representation `ρ_μ` with nonzero Hodge–Tate jump of weight `v` admits a
nonzero period `y : ℂ_[p]` satisfying `γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y`
near `1`. -/
theorem exists_period_of_hodgeTateJump_ne_zero (a : Γ → R) {v : ℤ}
    (hμ : ∀ x : M, ∀ᶠ g in comap j (𝓝 1), ρ_μ g x = a g • x)
    (hμ_jump : hodgeTateJump j ρ_μ γ v ≠ 0) :
    ∃ y : ℂ_[p], y ≠ 0 ∧
      ∀ᶠ g in comap j (𝓝 1), γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y := by
  refine exists_period_of_hodgeTateMaps_ne_bot a hμ fun hbot ↦ hμ_jump ?_
  rw [hodgeTateJump_def, hbot, finrank_bot]

/-- When `Set.range j ∈ 𝓝 1`, an eventually scalar representation `ρ_μ` with a nonzero Hodge–Tate
map of weight `v` has no nonzero Hodge–Tate maps of any other weight `w ≠ v`. -/
theorem hodgeTateMaps_eq_bot_of_scalar_of_ne (hj : Set.range j ∈ 𝓝 1) (a : Γ → R) {v w : ℤ}
    (hμ : ∀ x : M, ∀ᶠ g in comap j (𝓝 1), ρ_μ g x = a g • x)
    (hne : hodgeTateMaps j ρ_μ γ v ≠ ⊥) (hw : w ≠ v) :
    hodgeTateMaps j ρ_μ γ w = ⊥ := by
  obtain ⟨y, hy, h_period⟩ := exists_period_of_hodgeTateMaps_ne_bot a hμ hne
  have e := hodgeTateMaps.twistEquiv (ρ := Representation.trivial R Γ M) (ρ' := ρ_μ) a hy
    h_period (fun x ↦ (hμ x).mono fun g hg ↦ by simpa using hg) (w - v)
  have hbot : hodgeTateMaps j (Representation.trivial R Γ M) γ (w - v) = ⊥ :=
    hodgeTateMaps_trivial_eq_bot hj (sub_ne_zero.mpr hw)
  rw [eq_bot_iff]
  intro f hf
  have hmem : f ∈ hodgeTateMaps j ρ_μ γ (w - v + v) := by simpa [sub_add_cancel] using hf
  have h0 : e.symm ⟨f, hmem⟩ = 0 := Subtype.ext (by simpa [hbot] using (e.symm ⟨f, hmem⟩).prop)
  have hf0 : (⟨f, hmem⟩ : hodgeTateMaps j ρ_μ γ (w - v + v)) = 0 := by
    rw [← e.apply_symm_apply ⟨f, hmem⟩, h0, map_zero]
  exact congrArg Subtype.val hf0

/-- When `Set.range j ∈ 𝓝 1`, `M` is finite free over `R` (with `StrongRankCondition R`), and
every scalar `γ r` is eventually fixed near `1`, an eventually scalar representation `ρ_μ` with
`hodgeTateMaps j ρ_μ γ v ≠ ⊥` has Hodge–Tate jump multiset
`Multiset.replicate (Module.finrank R M) v`. -/
theorem hasHodgeTateJumps_of_scalar_of_ne_bot [Module.Free R M] [Module.Finite R M]
    [StrongRankCondition R] (hj : Set.range j ∈ 𝓝 1)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r) (a : Γ → R) {v : ℤ}
    (hμ : ∀ x : M, ∀ᶠ g in comap j (𝓝 1), ρ_μ g x = a g • x)
    (hne : hodgeTateMaps j ρ_μ γ v ≠ ⊥) :
    HasHodgeTateJumps j ρ_μ γ (Multiset.replicate (Module.finrank R M) v) := by
  obtain ⟨y, hy, h_period⟩ := exists_period_of_hodgeTateMaps_ne_bot a hμ hne
  have htriv := hasHodgeTateJumps_trivial (j := j) (Γ := Γ) (R := R) (T := M) (γ := γ) hj hγ
  have htw := hasHodgeTateJumps_twist_of_period (ρ := Representation.trivial R Γ M) (ρ' := ρ_μ)
    a hy h_period (fun x ↦ (hμ x).mono fun g hg ↦ by simpa using hg) htriv
  simpa only [Multiset.map_replicate, zero_add] using htw

end ScalarPeriod

section CharacterTwist

variable {p : ℕ} [Fact p.Prime] {Γ R M T : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid M]
  [Module R M] [AddCommMonoid T] [Module R T]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ_μ : Representation R Γ M} {ρ ρ' : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- Twisting `ρ` by an eventually scalar character `ρ_μ` with `hodgeTateMaps j ρ_μ γ v ≠ ⊥` shifts
Hodge–Tate jumps by `v`: `hodgeTateJump j ρ' γ (u + v) = hodgeTateJump j ρ γ u`. -/
theorem hodgeTateJump_twist_of_hodgeTateMaps_ne_bot (a : Γ → R) {v : ℤ}
    (hμ : ∀ x : M, ∀ᶠ g in comap j (𝓝 1), ρ_μ g x = a g • x)
    (hne : hodgeTateMaps j ρ_μ γ v ≠ ⊥)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (u : ℤ) :
    hodgeTateJump j ρ' γ (u + v) = hodgeTateJump j ρ γ u := by
  obtain ⟨y, hy, h_period⟩ := exists_period_of_hodgeTateMaps_ne_bot a hμ hne
  exact hodgeTateJump_twist_of_period a hy h_period h_twist u

/-- Twisting `ρ` by an eventually scalar character `ρ_μ` with `hodgeTateJump j ρ_μ γ v ≠ 0` shifts
Hodge–Tate jumps by `v`: `hodgeTateJump j ρ' γ (u + v) = hodgeTateJump j ρ γ u`. -/
theorem hodgeTateJump_twist_of_character (a : Γ → R) {v : ℤ}
    (hμ : ∀ x : M, ∀ᶠ g in comap j (𝓝 1), ρ_μ g x = a g • x)
    (hμ_jump : hodgeTateJump j ρ_μ γ v ≠ 0)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (u : ℤ) :
    hodgeTateJump j ρ' γ (u + v) = hodgeTateJump j ρ γ u := by
  obtain ⟨y, hy, h_period⟩ := exists_period_of_hodgeTateJump_ne_zero a hμ hμ_jump
  exact hodgeTateJump_twist_of_period a hy h_period h_twist u

/-- Under a character twist by `ρ_μ` with `hodgeTateMaps j ρ_μ γ v ≠ ⊥`, any pointwise relation `P`
between multiset counts and Hodge–Tate jumps transfers equivalently via `J ↦ J.map (· + v)`. -/
theorem jumpsRel_twist_iff_of_hodgeTateMaps_ne_bot (a : Γ → R) {v : ℤ}
    (hμ : ∀ x : M, ∀ᶠ g in comap j (𝓝 1), ρ_μ g x = a g • x)
    (hne : hodgeTateMaps j ρ_μ γ v ≠ ⊥)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x)
    (P : ℕ → ℕ → Prop) (J : Multiset ℤ) :
    (∀ w : ℤ, P ((J.map (· + v)).count w) (hodgeTateJump j ρ' γ w)) ↔
      ∀ w : ℤ, P (J.count w) (hodgeTateJump j ρ γ w) := by
  constructor
  · intro h w
    have hw := h (w + v)
    rwa [Multiset.count_map_eq_count' (· + v) J (add_left_injective v) w,
      hodgeTateJump_twist_of_hodgeTateMaps_ne_bot a hμ hne h_twist w] at hw
  · intro h w
    have hw : w = w - v + v := (sub_add_cancel w v).symm
    rw [hw, Multiset.count_map_eq_count' (· + v) J (add_left_injective v),
      hodgeTateJump_twist_of_hodgeTateMaps_ne_bot a hμ hne h_twist]
    exact h (w - v)

/-- Under a character twist by `ρ_μ` with `hodgeTateJump j ρ_μ γ v ≠ 0`, `J.map (· + v)` is the
Hodge–Tate jump multiset of `ρ'` iff `J` is the Hodge–Tate jump multiset of `ρ`. -/
theorem hasHodgeTateJumps_twist_iff_of_character (a : Γ → R) {v : ℤ}
    (hμ : ∀ x : M, ∀ᶠ g in comap j (𝓝 1), ρ_μ g x = a g • x)
    (hμ_jump : hodgeTateJump j ρ_μ γ v ≠ 0)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (J : Multiset ℤ) :
    HasHodgeTateJumps j ρ' γ (J.map (· + v)) ↔ HasHodgeTateJumps j ρ γ J := by
  have hne : hodgeTateMaps j ρ_μ γ v ≠ ⊥ := fun hbot ↦
    hμ_jump (by rw [hodgeTateJump_def, hbot, finrank_bot])
  simpa only [hasHodgeTateJumps_iff, eq_comm] using
    jumpsRel_twist_iff_of_hodgeTateMaps_ne_bot a hμ hne h_twist (· = ·) J

end CharacterTwist

end PadicComplex
