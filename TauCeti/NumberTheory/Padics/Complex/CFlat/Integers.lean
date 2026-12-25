/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.WittCFlat
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing

/-!
# The tilt of `𝓞_ℂ_[p]` inside `C♭`

Let `C♭` be the fraction field of the tilt `𝓞_ℂ_[p]♭` of `𝓞_ℂ_[p]`. As the tilt is a valuation
ring, Mathlib identifies it with the integers `𝒪♭` of its valuation on `C♭`
(`ValuationRing.equivInteger`). This file transports the maximal ideal `𝔪♭` of the tilt to `𝒪♭`,
the form in which the general results on `W(K) ⊗ (ℤ ⧸ p^m)` modulo `W(𝔪)` for a subring `O` of
`K` and an ideal `𝔪` of `O` apply to `K = C♭`.

## Main definitions

* `TauCeti.PadicComplexInt.tiltMaximalIdeal p`: the maximal ideal of the tilt of `𝓞_ℂ_[p]`, as an
  ideal of `𝒪♭`.

## Main results

* `TauCeti.PadicComplexInt.mem_tiltMaximalIdeal_iff`,
  `TauCeti.PadicComplexInt.equivInteger_mem_tiltMaximalIdeal_iff`: membership in
  `tiltMaximalIdeal p` is membership of the corresponding element of the tilt in `𝔪♭`.

## Provenance

Adapted from `src/Lib/PadicHodge/ArtinSchreierSequence.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; `New.Lift.mem_wittOfMaxIdeal`), descending from `grh-lean`,
https://github.com/lsernau/grh-lean.
-/

public section

noncomputable section

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

local notation "𝒪♭" =>
  Valuation.integer (ValuationRing.valuation (PreTilt 𝓞_ℂ_[p] p) (CFlat p))

variable (p) in
/-- The maximal ideal of the tilt of `𝓞_ℂ_[p]`, as an ideal of its image `𝒪♭` in `C♭`. -/
def tiltMaximalIdeal : Ideal 𝒪♭ :=
  (IsLocalRing.maximalIdeal (PreTilt 𝓞_ℂ_[p] p)).comap
    (ValuationRing.equivInteger (PreTilt 𝓞_ℂ_[p] p) (CFlat p)).symm.toRingHom

theorem mem_tiltMaximalIdeal_iff (x : 𝒪♭) :
    x ∈ tiltMaximalIdeal p ↔
      (ValuationRing.equivInteger _ (CFlat p)).symm x ∈
        IsLocalRing.maximalIdeal (PreTilt 𝓞_ℂ_[p] p) := by
  rw [tiltMaximalIdeal, Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]

@[simp]
theorem equivInteger_mem_tiltMaximalIdeal_iff (a : PreTilt 𝓞_ℂ_[p] p) :
    ValuationRing.equivInteger _ (CFlat p) a ∈ tiltMaximalIdeal p ↔
      a ∈ IsLocalRing.maximalIdeal (PreTilt 𝓞_ℂ_[p] p) := by
  rw [mem_tiltMaximalIdeal_iff, RingEquiv.symm_apply_apply]

instance : (tiltMaximalIdeal p).IsPrime := Ideal.comap_isPrime _ _

end TauCeti.PadicComplexInt
