/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Different.Hilbert
public import TauCeti.NumberTheory.LocalField.Different.Trace
public import TauCeti.NumberTheory.LocalField.Herbrand.Basic
import TauCeti.NumberTheory.LocalField.Herbrand.Bounds

/-!
# The trace below the Herbrand shift

Let `L/K` be a finite Galois extension of nonarchimedean local fields. Hilbert's formula
`d(L/K) = ∑_{i ≥ 0} (#G_i - 1)`, truncated at `m = ψℕ_{L/K}(n)`, together with the defining
identity `#G_1 + ⋯ + #G_m = n · #G_0`, gives

`e(L/K) (n + 1) ≤ ψℕ_{L/K}(n) + 1 + d(L/K)`.

If the upper ramification group at `n` is trivial, this inequality is an equality.
The trace formula for powers of the maximal ideal then bounds the integral trace below the
Herbrand shift. This is the trace input to the Herbrand-shifted norm inclusion in
`TauCeti.NumberTheory.LocalField.Norm.Herbrand`.

## Main results

* `TauCeti.ramificationIndex_mul_succ_le_psiNat_add_one_add_differentExponent`:
  Serre’s inequality comparing the different exponent with the integral inverse Herbrand value.
* `TauCeti.differentExponent_add_psiNat_add_one_eq_of_upperRamificationGroup_eq_bot` determines
  the different exponent at an integral upper cutoff with trivial ramification group.
* `TauCeti.differentExponent_le_ramificationIndex_mul_succ_of_upperRamificationGroup_eq_bot`
  bounds the different exponent by the corresponding ramification index times the successor
  of the upper depth.
* `TauCeti.intTrace_mem_maximalIdeal_pow_succ_of_mem_psiNat`: the integral trace carries
  `𝓂[L] ^ (ψℕ_{L/K}(n) + 1)` into `𝓂[K] ^ (n + 1)`.
* `TauCeti.trace_mem_maximalIdeal_pow_succ`: when `[L : K] ≥ 2` and `G_{v+1} = Gal(L/K)`,
  the trace carries `𝓂[L] ^ v` into `𝓂[K] ^ (v + 1)`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter V, §3 (Lemmas 4 and 5) and §6
  (Proposition 8).
-/

public section

open ValuativeRel IsLocalRing TauCeti.LocalFieldsRamification

namespace TauCeti

section Trace

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [IsGalois K L]

/-- If the upper ramification group is trivial at an integral depth `n`, the different
exponent `d`, relative ramification index `e` and inverse Herbrand value `ψ(n)` satisfy
`d + ψ(n) + 1 = e * (n + 1)`. -/
theorem differentExponent_add_psiNat_add_one_eq_of_upperRamificationGroup_eq_bot {n : ℕ}
    (h : upperRamificationGroup K L ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ = ⊥) :
    differentExponent K L + (psiNat K L n + 1) = ramificationIndex K L * (n + 1) := by
  rw [upperRamificationGroup_natCast] at h
  have hsucc : lowerRamificationGroup K L (psiNat K L n + 1 : ℕ) = ⊥ := by
    apply eq_bot_iff.mpr
    rw [← h]
    apply lowerRamificationGroup_antitone
    exact_mod_cast Nat.le_succ (psiNat K L n)
  rw [differentExponent_eq_sum_range_lowerRamificationGroup K L hsucc]
  exact sum_range_card_lowerRamificationGroup_sub_one_add_psiNat_add_one_eq n

/-- At an integral upper depth where the ramification group is trivial, the different
exponent is bounded by the ramification index times the successor of that depth. -/
theorem differentExponent_le_ramificationIndex_mul_succ_of_upperRamificationGroup_eq_bot {n : ℕ}
    (h : upperRamificationGroup K L ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ = ⊥) :
    differentExponent K L ≤ ramificationIndex K L * (n + 1) := by
  have heq := differentExponent_add_psiNat_add_one_eq_of_upperRamificationGroup_eq_bot h
  omega

/-- For every natural number `n`, the ramification index, inverse Herbrand depth, and different
exponent satisfy `e(L/K) (n + 1) ≤ ψℕ_{L/K}(n) + 1 + d(L/K)`
(Serre, *Local Fields*, Chapter V, §3). -/
theorem ramificationIndex_mul_succ_le_psiNat_add_one_add_differentExponent (n : ℕ) :
    ramificationIndex K L * (n + 1) ≤ psiNat K L n + 1 + differentExponent K L := by
  have hsum := sum_range_card_lowerRamificationGroup_sub_one_add_psiNat_add_one_eq
    (K := K) (L := L) n
  have htrunc := sum_range_card_lowerRamificationGroup_sub_one_le_differentExponent K L
    (psiNat K L n + 1)
  omega

/-- **The trace below the Herbrand shift.** In a finite Galois extension `L/K` of nonarchimedean
local fields, the integral trace carries `𝓂[L] ^ (ψℕ_{L/K}(n) + 1)` into `𝓂[K] ^ (n + 1)`. -/
theorem intTrace_mem_maximalIdeal_pow_succ_of_mem_psiNat {n : ℕ} {x : 𝒪[L]}
    (hx : x ∈ 𝓂[L] ^ (psiNat K L n + 1)) :
    Algebra.intTrace 𝒪[K] 𝒪[L] x ∈ 𝓂[K] ^ (n + 1) :=
  intTrace_mem_maximalIdeal_pow_of_mem hx
    (ramificationIndex_mul_succ_le_psiNat_add_one_add_differentExponent n)

/-- If `[L : K] ≥ 2` and `G_{v+1} = Gal(L/K)`, the trace carries `𝓂[L] ^ v` into
`𝓂[K] ^ (v + 1)`: Hilbert's formula, truncated at `v + 1`, gives
`d(L/K) ≥ (v + 2) ([L : K] - 1)`. -/
theorem trace_mem_maximalIdeal_pow_succ (h2 : 2 ≤ Module.finrank K L) {v : ℕ}
    (hG : lowerRamificationGroup K L (v + 1) = ⊤) {w : 𝒪[L]} (hw : w ∈ 𝓂[L] ^ v) :
    Algebra.trace 𝒪[K] 𝒪[L] w ∈ 𝓂[K] ^ (v + 1) := by
  have hGi (i : ℕ) (hi : i ≤ v + 1) : lowerRamificationGroup K L i = ⊤ :=
    top_le_iff.1 (hG ▸ lowerRamificationGroup_antitone K L (by omega))
  have he : ramificationIndex K L = Module.finrank K L :=
    (isTotallyRamified_iff_ramificationIndex_eq_finrank K L).1 <|
      (lowerRamificationGroup_zero_eq_top_iff K L).1 (by simpa using hGi 0 (by omega))
  have hd : (v + 2) * (Module.finrank K L - 1) ≤ differentExponent K L :=
    succ_mul_finrank_sub_one_le_differentExponent_of_lowerRamificationGroup_eq_top K L hG
  rw [← Algebra.intTrace_eq_trace]
  refine intTrace_mem_maximalIdeal_pow_of_mem hw ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2
  have hm1 : 2 + m - 1 = m + 1 := by omega
  rw [he, hm]
  rw [hm, hm1] at hd
  nlinarith

end Trace

end TauCeti
