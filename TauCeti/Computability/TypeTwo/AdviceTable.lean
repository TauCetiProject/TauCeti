/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TypeTwo.Basic

/-!
# The advice table of a map on Baire space

The **advice table** of a map `F : (ℕ → ℕ) → ℕ → ℕ` records, for each output coordinate `n` and
each finite prefix of an input, whether that prefix already determines `F · n`. At the address
`Nat.pair n (prefixCode x m)` it stores `F x n + 1` when `F · n` is constant on the cylinder of
streams agreeing with `x` below `m`, and `0` otherwise; every other address holds `0`. The entry
depends only on the prefix, not on the stream `x` chosen to represent it, since equal prefix codes
have equal lengths and agreeing streams.

The table is not computable in general: for a constant map at a stream `a`, the entries at the
empty prefix are `a n + 1`, so the table computes `a`. For a continuous map, each output
coordinate is determined by some prefix of each input
(`TauCeti.TypeTwo.continuous_iff_forall_exists_cylinder`), so the entries along the prefixes of any
input eventually become positive.

## Main definitions

* `TauCeti.TypeTwo.adviceTable F`: the advice table of `F`.

## Main results

* `TauCeti.TypeTwo.adviceTable_pair_prefixCode`: the entry at a prefix of `x` is `F x n + 1` when
  `F · n` is constant on the cylinder of that prefix, and `0` otherwise.
* `TauCeti.TypeTwo.adviceTable_eq_zero`: the addresses that are not a prefix code hold `0`.

## References

* The definition and the evaluation lemma follow the roadmap's suggested statements,
  `TauCetiRoadmap/TypeTwoComputability/Suggested.lean`, §3.1.
-/

public section

namespace TauCeti.TypeTwo

open scoped Classical in
/-- The **advice table** of `F`: at `Nat.pair n (prefixCode x m)` it stores `F x n + 1` when every
stream with the same length-`m` prefix as `x` has the same `n`-th output, and `0` otherwise. Every
other address holds `0`. -/
noncomputable def adviceTable (F : (ℕ → ℕ) → ℕ → ℕ) : ℕ → ℕ := fun k =>
  if h : ∃ x m, k.unpair.2 = prefixCode x m ∧
      ∀ y ∈ PiNat.cylinder x m, F y k.unpair.1 = F x k.unpair.1
  then F h.choose k.unpair.1 + 1 else 0

open scoped Classical in
/-- **The entries along a prefix.** The entry of the advice table at a prefix of `x` is `F x n + 1`
when `F · n` is constant on the cylinder of that prefix, and `0` otherwise. -/
theorem adviceTable_pair_prefixCode (F : (ℕ → ℕ) → ℕ → ℕ) (x : ℕ → ℕ) (n m : ℕ) :
    adviceTable F (Nat.pair n (prefixCode x m)) =
      if ∀ y ∈ PiNat.cylinder x m, F y n = F x n then F x n + 1 else 0 := by
  -- equal prefix codes have equal lengths and the same cylinder
  have hcyl : ∀ {x' : ℕ → ℕ} {m' : ℕ}, prefixCode x m = prefixCode x' m' →
      m = m' ∧ PiNat.cylinder x m = PiNat.cylinder x' m := by
    intro x' m' h
    obtain ⟨rfl, hx⟩ := eq_and_mem_cylinder_of_prefixCode_eq h
    exact ⟨rfl, PiNat.mem_cylinder_iff_eq.1 hx⟩
  unfold adviceTable
  simp only [Nat.unpair_pair]
  split_ifs with h hc hc
  · obtain ⟨hpre, hconst⟩ := h.choose_spec.choose_spec
    obtain ⟨hm, hc'⟩ := hcyl hpre
    rw [← hm] at hconst
    rw [hconst x (hc' ▸ PiNat.self_mem_cylinder x m)]
  · refine absurd (fun y hy => ?_) hc
    obtain ⟨hpre, hconst⟩ := h.choose_spec.choose_spec
    obtain ⟨hm, hc'⟩ := hcyl hpre
    rw [← hm] at hconst
    rw [hconst y (hc' ▸ hy), hconst x (hc' ▸ PiNat.self_mem_cylinder x m)]
  · exact absurd ⟨x, m, rfl, hc⟩ h
  · rfl

/-- The addresses whose second component is not a prefix code hold `0`. -/
theorem adviceTable_eq_zero (F : (ℕ → ℕ) → ℕ → ℕ) {k : ℕ}
    (hk : ∀ (x : ℕ → ℕ) m, k.unpair.2 ≠ prefixCode x m) : adviceTable F k = 0 := by
  unfold adviceTable
  exact dite_eq_right fun ⟨x, m, h, _⟩ => absurd h (hk x m)

end TauCeti.TypeTwo
