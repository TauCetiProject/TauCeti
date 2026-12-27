/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.WittTateTwist.Basic

import TauCeti.NumberTheory.Padics.Complex.CFlat.Topology

/-!
# Continuity of the Galois action on `W(C♭) ⊗ ℤ/p^m(1)`

For a group `Γ` with `j : Γ →* Gal(PadicAlgCl p / ℚ_p)`, every element `x` of the Witt Tate twist
`W(C♭) ⊗ ℤ/p^m(1)` is fixed modulo its small part `W(𝔪♭)·(1 ⊗ 1)` by every `g` with `j g` in some
neighbourhood of `1` (depending on `x`). This follows from the continuity of the Galois action on
`C♭` and of the cyclotomic character modulo `p ^ m`.

## Main results

* `TauCeti.PadicComplexInt.WittTateTwist.eventually_gal_sub_mem_smallPart`.

## Provenance

Adapted from `src/Lib/PadicHodge/ArtinSchreierSequence.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; `New.Lift.TateTwist.eventually_map_smul_sub_mem_smallPart`),
descending from `grh-lean`, https://github.com/lsernau/grh-lean.
-/

public section

open Filter Topology TensorProduct

namespace TauCeti.PadicComplexInt.WittTateTwist

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {m : ℕ}

/-- For each `x`, every `g : Γ` with `j g` in some neighbourhood of `1` (depending on `x`)
satisfies `gal g x - x ∈ S_m`. -/
theorem eventually_gal_sub_mem_smallPart (x : WittTateTwist p m) :
    ∀ᶠ g in (𝓝 1).comap j, gal p j m g x - x ∈ smallPart p m := by
  obtain ⟨w, rfl⟩ := exists_eq_tmul_one x
  have hχ : ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      cyclotomicCharacterModPow p ℚ_[p] (PadicAlgCl p) m σ = 1 := by
    filter_upwards [((continuous_cyclotomicCharacterModPow p ℚ_[p] (PadicAlgCl p) m).tendsto
      1).eventually_mem ((isOpen_discrete {1}).mem_nhds (map_one _))] with σ hσ
    exact Set.mem_singleton_iff.mp hσ
  filter_upwards [((eventually_smul_sub_mul_mem_idealModPow w 1 m).and hχ).comap j]
    with g ⟨hw, hg⟩
  rw [mul_one] at hw
  rw [gal_tmul, hg, Units.val_one, one_mul, ← sub_tmul, tmul_one_mem_smallPart_iff]
  exact hw

end TauCeti.PadicComplexInt.WittTateTwist
