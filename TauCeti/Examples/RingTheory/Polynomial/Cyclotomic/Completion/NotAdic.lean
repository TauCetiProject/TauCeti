/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.NotAdic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Cyclotomic completions that are not adic

Habiro's Proposition 6.1 as the roadmap states it: for a nonzero subring `R` of the algebraic
numbers and an infinite set of orders `S`, no ideal-adic topology on `R[q]` is the topology induced
from `R[q]^S`, and `R[q]^S` is adic for no ideal. Over every nonzero ring the full Habiro ring is
neither the `q`-adic nor the `(q - 1)`-adic completion of `R[q]`. The orders must be nonzero in a
domain over `R`: over `𝔽₂` every `Φ_{2 ^ k}` divides a power of `q - 1`, and the completion along
the orders `2 ^ k` is adic, for the ideal of `q - 1`.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- For a subring `R` of the algebraic numbers, infinitely many orders of an infinite set are
nonzero in `R`. -/
theorem infinite_setOf_natCast_ne_zero_of_subring (R : Subring (AlgebraicClosure ℚ)) {S : Set ℕ}
    (hS : S.Infinite) : {m ∈ S | (m : R) ≠ 0}.Infinite :=
  Set.Infinite.mono (s := S \ {0}) (fun _ hm ↦ ⟨hm.1, Nat.cast_ne_zero.2 hm.2⟩)
    (hS.sdiff (Set.finite_singleton 0))

/-- **Habiro, Proposition 6.1**: for a subring `R` of the algebraic numbers and an infinite set of
orders `S`, the powers of no ideal `I` of `R[q]` are mutually cofinal with the cyclotomic ideals,
so the `I`-adic topology is not the topology induced from `R[q]^S`. -/
example (R : Subring (AlgebraicClosure ℚ)) {S : Set ℕ} (hS : S.Infinite) (I : Ideal R[X]) :
    I.adicTopology ≠ .induced (fromPoly R S) inferInstance :=
  adicTopology_ne_induced_fromPoly (infinite_setOf_natCast_ne_zero_of_subring R hS) I

/-- For a subring `R` of the algebraic numbers and an infinite set of orders `S`, the completion
`R[q]^S` is adic for no ideal. -/
example (R : Subring (AlgebraicClosure ℚ)) {S : Set ℕ} (hS : S.Infinite)
    (J : Ideal (CycloCompletion R S)) : ¬IsAdic J :=
  not_isAdic (infinite_setOf_natCast_ne_zero_of_subring R hS) J

/-- Over a nonzero ring the full Habiro ring is neither the `q`-adic nor the `(q - 1)`-adic
completion of `R[q]` through the identity of `R[q]`. -/
example (R : Type*) [CommRing R] [Nontrivial R] :
    (Ideal.span {X} : Ideal R[X]).adicTopology ≠ .induced (fromPoly R {n | 0 < n}) inferInstance ∧
      (Ideal.span {X - 1} : Ideal R[X]).adicTopology ≠
        .induced (fromPoly R {n | 0 < n}) inferInstance :=
  ⟨adicTopology_ne_induced_fromPoly_setOf_pos _, adicTopology_ne_induced_fromPoly_setOf_pos _⟩

/-- Over `𝔽₂` every `Φ_{2 ^ k}` divides a power of `q - 1`, as `Φ_{2 ^ k} = (q - 1) ^ 2 ^ (k - 1)`
for `k > 0`. So the orders in `Polynomial.finite_setOf_cyclotomic_dvd_pow` must be nonzero. -/
theorem cyclotomic_two_pow_dvd_X_sub_one_pow (k : ℕ) :
    cyclotomic (2 ^ k) (ZMod 2) ∣ (X - 1) ^ 2 ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h := cyclotomic_mul_prime_pow_eq (ZMod 2) (m := 1) (p := 2) (by norm_num) hk
    rw [mul_one, cyclotomic_one] at h
    rw [h]
    exact pow_dvd_pow _ (Nat.sub_le _ _)

/-- Over `𝔽₂` the completion along the infinitely many orders `2 ^ k` is adic, for the ideal of
`q - 1`, since every index divides a power of `q - 1`. So the orders in
`TauCeti.CycloCompletion.not_isAdic` must be nonzero in a domain over `R`. -/
example : IsAdic (Ideal.span {fromPoly (ZMod 2) (Set.range fun k : ℕ ↦ 2 ^ k) (X - 1)}) := by
  have h1 : (X - 1 : (ZMod 2)[X]) ∈ cycloIndex (ZMod 2) (Set.range fun k : ℕ ↦ 2 ^ k) := by
    rw [← cyclotomic_one]
    exact cyclotomic_mem_cycloIndex ⟨0, pow_zero 2⟩
  have hdvd (f : (ZMod 2)[X]) (hf : f ∈ cycloIndex (ZMod 2) (Set.range fun k : ℕ ↦ 2 ^ k)) :
      ∃ N, f ∣ (X - 1) ^ N := by
    induction hf using cycloIndex_induction with
    | one => exact ⟨0, one_dvd _⟩
    | gen n hn =>
      obtain ⟨k, rfl⟩ := hn
      exact ⟨_, cyclotomic_two_pow_dvd_X_sub_one_pow k⟩
    | mul f g _ _ hf hg =>
      obtain ⟨M, hM⟩ := hf
      obtain ⟨N, hN⟩ := hg
      exact ⟨M + N, pow_add (X - 1 : (ZMod 2)[X]) M N ▸ mul_dvd_mul hM hN⟩
  rw [isAdic_iff]
  refine ⟨fun n ↦ ?_, fun U hU ↦ ?_⟩
  · rw [Ideal.span_singleton_pow, ← map_pow]
    exact isOpen_span_fromPoly ⟨_, pow_mem h1 n⟩
  · obtain ⟨f, -, hfU⟩ := (hasBasis_nhds_zero_span _ _).mem_iff.mp hU
    obtain ⟨N, hN⟩ := hdvd f f.property
    refine ⟨N, Set.Subset.trans ?_ hfU⟩
    rw [Ideal.span_singleton_pow, ← map_pow]
    exact span_fromPoly_le_of_dvd (g := ⟨_, pow_mem h1 N⟩) hN

end TauCeti.Examples
