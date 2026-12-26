/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.PreTilt.Basic

/-!
# Continuity of the Galois action on the tilt of `𝓞_ℂ_[p]`

An element `x` of the tilt of `𝓞_ℂ_[p]` is a compatible sequence of elements of `𝓞_ℂ_[p] / p`.
For `σ` near `g` in `Gal(PadicAlgCl p / K)`, the `n`-th coordinates of `σ • x` and `g • x`
agree, since `σ` and `g` agree modulo `p` on a lift of the `n`-th coordinate of `x`.

## Main results

* `TauCeti.PadicComplexInt.eventually_coeff_smul_eq`: for `h` near `g`, the elements `h • x` and
  `g • x` of the tilt have the same `n`-th coordinate.

## Provenance

Adapted from `src/Lib/PadicHodge/ArtinSchreierSequence.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; `New.Lift.eventually_coeff_smul_eq`), descending from `grh-lean`,
https://github.com/lsernau/grh-lean.
-/

public section

open Filter Topology

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- For `h` near `g`, the elements `h • x` and `g • x` of the tilt of `𝓞_ℂ_[p]` have the same
`n`-th coordinate. -/
theorem eventually_coeff_smul_eq (x : PreTilt 𝓞_ℂ_[p] p)
    (g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (n : ℕ) :
    ∀ᶠ h in 𝓝 g, PreTilt.coeff n (h • x) = PreTilt.coeff n (g • x) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
  have hp : (p : 𝓞_ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hlim : Tendsto (fun h ↦ g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa only [id, inv_mul_cancel] using (tendsto_id : Tendsto id (𝓝 g) (𝓝 g)).const_mul g⁻¹
  filter_upwards [hlim.eventually (eventually_smul_sub_mem_span a hp)] with h hh
  rw [← mul_inv_cancel_left g h, mul_smul, PreTilt.coeff_smul, PreTilt.coeff_smul,
    PreTilt.coeff_smul, ← ha, ModP.map_mk, MulSemiringAction.toRingHom_apply,
    Ideal.Quotient.eq.mpr hh]

end TauCeti.PadicComplexInt
