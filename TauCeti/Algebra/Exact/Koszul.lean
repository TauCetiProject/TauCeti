/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic

/-!
# Koszul-exact pairs

A map `i : X₁ → X₂` and a self-map `g` of an additive group `X₂` are *Koszul-exact*
(`TauCeti.KoszulExact i g`) if `i` is injective, every fixed point of `g` lies in the range of
`i`, and `z ↦ g z - z` is onto. When `g` fixes the range of `i`, this says exactly that the
two-term Koszul sequence `0 → X₁ → X₂ → X₂ → 0` with maps `i` and `g - 1` is exact
(`TauCeti.KoszulExact.iff_exact`). Such sequences compute the cohomology of `ℕ` (or `ℤ`) acting
through `g`, one coordinate of the continuous cohomology of `ℤ_p^d` at a time.

## Main definitions

* `TauCeti.KoszulExact i g`: `i` and `g` are Koszul-exact.

## Main results

* `TauCeti.koszulExact_def`: unfolding of `KoszulExact` for an arbitrary pair.
* `TauCeti.KoszulExact.mem_range_iff`: the range of `i` is the set of fixed points of `g`.
* `TauCeti.KoszulExact.iff_exact`: Koszul-exactness as exactness of the Koszul sequence.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  Lemma 7.3: Koszul complexes computing the continuous cohomology of `ℤ_p^d`.
* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `src/Lib/PadicComparison/ToricTower.lean`
  (declaration `New.Variety.KoszulExact`); Apache 2.0, Copyright 2026 Anthropic, PBC.

## Provenance

The name and fields of `KoszulExact` are due to Dharmavati213; `KoszulExact.mem_range_iff` and
`KoszulExact.iff_exact`, with their proofs, are adapted from work of weiwensangsang.
-/

public section

namespace TauCeti

/-- A map `i : X₁ → X₂` and a self-map `g` of the additive group `X₂` are *Koszul-exact* if `i` is
injective, every fixed point of `g` lies in the range of `i`, and `z ↦ g z - z` is onto. When the
range of `i` consists of fixed points of `g`, this says that the sequence
`0 → X₁ → X₂ → X₂ → 0` with maps `i` and `g - 1` is exact (`TauCeti.KoszulExact.iff_exact`). -/
structure KoszulExact {X₁ X₂ : Type*} [AddGroup X₂] (i : X₁ → X₂) (g : X₂ → X₂) : Prop where
  injective : Function.Injective i
  mem_range_of_apply_eq {z : X₂} : g z = z → z ∈ Set.range i
  surjective_sub : Function.Surjective fun z ↦ g z - z

variable {X₁ X₂ : Type*} [AddGroup X₂] {i : X₁ → X₂} {g : X₂ → X₂}

/-- `KoszulExact i g` unfolded, for an arbitrary pair `(i, g)`. -/
theorem koszulExact_def :
    KoszulExact i g ↔ Function.Injective i ∧ (∀ z, g z = z → z ∈ Set.range i) ∧
      Function.Surjective fun z ↦ g z - z :=
  ⟨fun h ↦ ⟨h.injective, fun _ ↦ h.mem_range_of_apply_eq, h.surjective_sub⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂ _, h₃⟩⟩

namespace KoszulExact

/-- When `g` fixes the range of `i`, a Koszul-exact pair identifies the range of `i` with the
fixed points of `g`. -/
lemma mem_range_iff (hK : KoszulExact i g) (hfix : ∀ x, g (i x) = i x) (z : X₂) :
    z ∈ Set.range i ↔ g z = z :=
  ⟨fun ⟨x, hx⟩ ↦ hx ▸ hfix x, hK.mem_range_of_apply_eq⟩

/-- When `g` fixes the range of `i`, the pair `(i, g)` is Koszul-exact if and only if the sequence
`0 → X₁ → X₂ → X₂ → 0` with maps `i` and `g - 1` is exact. -/
theorem iff_exact (hfix : ∀ x, g (i x) = i x) :
    KoszulExact i g ↔ Function.Injective i ∧ Function.Exact i (fun z ↦ g z - z) ∧
      Function.Surjective fun z ↦ g z - z := by
  refine ⟨fun h ↦ ⟨h.injective, fun z ↦ ?_, h.surjective_sub⟩,
    fun ⟨hinj, hex, hsurj⟩ ↦ ⟨hinj, fun hz ↦ (hex _).1 (sub_eq_zero.2 hz), hsurj⟩⟩
  rw [sub_eq_zero]
  exact (h.mem_range_iff hfix z).symm

end KoszulExact

end TauCeti
