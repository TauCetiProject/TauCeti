/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic

/-!
# Koszul-exact pairs

A map `i : X₁ → X₂` from a type `X₁` and a self-map `g` of an additive group `X₂` are
*Koszul-exact* (`Function.KoszulExact i g`) if `i` is injective, every fixed point of `g` lies in
the range of `i`, and `z ↦ g z - z` is onto. Neither map is assumed additive. When `g` fixes the
range of `i`, this says that `i` is injective, that `i` and `z ↦ g z - z` are exact in the sense
of `Function.Exact` (the range of `i` is the set of `z` with `g z - z = 0`), and that
`z ↦ g z - z` is onto (`Function.koszulExact_iff`).

Only in the additive case is this a statement about cohomology. If `X₁` and `X₂` are abelian
groups and `i` and `g` are additive, then `g - 1` is the differential of the two-term Koszul
complex `X₂ → X₂` of `g`, and, when `g` fixes the range of `i`, Koszul-exactness is the exactness
of `0 → X₁ → X₂ → X₂ → 0` with maps `i` and `g - 1`: the complex has cohomology `X₁` in degree
`0`, through `i`, and none in degree `1`. This is the case of the values of a coefficient functor,
whose Koszul-exactness is the hypothesis of the criterion for lines in the cohomology of functors
on `C × Bℕ` (`CategoryTheory.TimesBNat.IsLineFor.of_koszulExact`).

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `src/Lib/PadicComparison/ToricTower.lean`
  (declaration `New.Variety.KoszulExact`); Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

namespace Function

variable {X₁ X₂ : Type*} [AddGroup X₂]

/-- A map `i : X₁ → X₂` and a self-map `g` of the additive group `X₂` are *Koszul-exact* if `i` is
injective, every fixed point of `g` lies in the range of `i`, and `z ↦ g z - z` is onto. Neither
map is assumed additive. When the range of `i` consists of fixed points of `g`, this says that `i`
is injective, `i` and `z ↦ g z - z` are exact (`Function.Exact`), and `z ↦ g z - z` is onto
(`Function.koszulExact_iff`); for additive maps of abelian groups, that is the exactness of
`0 → X₁ → X₂ → X₂ → 0` with maps `i` and `g - 1`. -/
structure KoszulExact (i : X₁ → X₂) (g : X₂ → X₂) : Prop where
  injective : Injective i
  mem_range_of_apply_eq {z : X₂} : g z = z → z ∈ Set.range i
  surjective_sub : Surjective fun z ↦ g z - z

/-- When `g` fixes the range of `i`, `i` and `g` are Koszul-exact exactly when `i` is injective,
`i` and `z ↦ g z - z` are exact, and `z ↦ g z - z` is onto. For additive maps of abelian groups,
this is the exactness of the sequence `0 → X₁ → X₂ → X₂ → 0` with maps `i` and `g - 1`. -/
theorem koszulExact_iff {i : X₁ → X₂} {g : X₂ → X₂} (hfix : ∀ x, g (i x) = i x) :
    KoszulExact i g ↔ Injective i ∧ Exact i (fun z ↦ g z - z) ∧ Surjective fun z ↦ g z - z :=
  ⟨fun h ↦ ⟨h.injective, fun z ↦ sub_eq_zero.trans
      ⟨h.mem_range_of_apply_eq, by rintro ⟨x, rfl⟩; exact hfix x⟩, h.surjective_sub⟩,
    fun ⟨hi, he, hs⟩ ↦ ⟨hi, fun hz ↦ (he _).1 (sub_eq_zero.2 hz), hs⟩⟩

end Function
