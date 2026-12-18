/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Topology.Algebra.Valued.Integer

/-!
# Prime residue fields of normed extensions of the p-adic numbers

When every integer of the extension is within distance strictly less than one of a natural
number, the canonical map from the prime field to the residue field is an isomorphism.
This criterion applies even to extensions with nondiscrete value group.
-/

public section

open IsLocalRing
open scoped NormedField Valued

namespace TauCeti

/-- Identify the residue field with the prime field using natural number representatives. -/
noncomputable def residueFieldEquivOfNatCast (p : ℕ) [hp : Fact p.Prime]
    (L : Type*) [NormedField L] [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L]
    (h : ∀ x : L, ‖x‖ ≤ 1 → ∃ a : ℕ, ‖x - a‖ < 1) : ZMod p ≃+* 𝓀[L] := by
  haveI : CharP 𝓀[L] p := by
    apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
    rw [← map_natCast (residue 𝒪[L]), Valued.integer.residue_eq_zero_iff_norm_lt_one]
    simp only [SubringClass.coe_natCast]
    rw [← map_natCast (algebraMap ℚ_[p] L), norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  let f := ZMod.castHom (dvd_refl p) 𝓀[L]
  refine RingEquiv.ofBijective f ⟨ZMod.castHom_injective _, fun b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := residue_surjective b
  obtain ⟨a, ha⟩ := h x (Valued.integer.mem_iff_norm_le_one.mp x.property)
  refine ⟨a, ?_⟩
  rw [map_natCast, ← map_natCast (residue 𝒪[L]), eq_comm,
    Valued.integer.residue_eq_residue_iff_norm_sub_lt_one]
  simpa using ha

end TauCeti
