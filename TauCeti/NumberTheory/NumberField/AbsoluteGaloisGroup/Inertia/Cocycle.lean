/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Transitivity
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle

/-!
# Cocycles of the absolute Galois group vanishing on conjugate inertia groups

Let `G_F = Field.absoluteGaloisGroup F` for a perfect field `F`, `O` the integral closure of
`𝓞 F` in `F^alg`, and `c : G_F → M` a `1`-cocycle (Mathlib's `groupCohomology.IsCocycle₁`). For
primes `Q` and `Q'` of `O` over the same prime of `𝓞 F` the inertia groups `I_Q` and `I_{Q'}` are
conjugate (`TauCeti.GaloisRep.exists_inertiaGroup_eq_map_conj`). When `I_{Q'}` acts trivially on
`M`, the cocycle identity transports vanishing on `I_Q` along the conjugation to `I_{Q'}`.

## Main results

* `groupCohomology.IsCocycle₁.apply_eq_zero_of_mem_inertiaGroup_of_under_eq`: vanishing on `I_Q`
  passes to `I_{Q'}` for `Q'` over the same prime of `𝓞 F`, when `I_{Q'}` acts trivially on `M`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/ClassField/GaloisCohomology/TameSelmerCocycles.lean`
(`New.Selmer.eq_zero_on_inertiaAbove`), stated for Mathlib's unbundled `IsCocycle₁`.
-/

public section

open NumberField TauCeti.GaloisRep

namespace groupCohomology

variable {F : Type*} [Field F] {M : Type*} [AddCommGroup M]
  [MulAction (Field.absoluteGaloisGroup F) M] {c : Field.absoluteGaloisGroup F → M}
  {Q Q' : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))}

/-- **Vanishing on inertia passes to a conjugate prime when inertia acts trivially.** Let `Q` and
`Q'` be primes of `O` over the same prime of `𝓞 F`, and let `I_{Q'}` act trivially on `M`. A
`1`-cocycle of `G_F` that vanishes on `I_Q` vanishes on `I_{Q'}`. -/
theorem IsCocycle₁.apply_eq_zero_of_mem_inertiaGroup_of_under_eq [PerfectField F]
    (hc : IsCocycle₁ c) [Q.IsPrime] [Q'.IsPrime] (hQQ' : Q.under (𝓞 F) = Q'.under (𝓞 F))
    (hI : ∀ g ∈ inertiaGroup F Q, c g = 0) (htriv : ∀ g ∈ inertiaGroup F Q', ∀ m : M, g • m = m)
    {g : Field.absoluteGaloisGroup F} (hg : g ∈ inertiaGroup F Q') : c g = 0 := by
  obtain ⟨s, hs⟩ := exists_inertiaGroup_eq_map_conj Q Q' hQQ'
  -- an action admitting a `1`-cocycle fixes `0`
  let _ : SMulZeroClass (Field.absoluteGaloisGroup F) M := ⟨smul_zero_of_isCocycle₁ hc⟩
  refine hc.apply_eq_zero_of_apply_conj_eq_zero (s := s) (hI _ ?_) (htriv g hg _)
  simpa only [MulAut.conj_symm_apply] using
    (Subgroup.mem_map_equiv (f := MulAut.conj s)).1 (hs ▸ hg)

end groupCohomology
