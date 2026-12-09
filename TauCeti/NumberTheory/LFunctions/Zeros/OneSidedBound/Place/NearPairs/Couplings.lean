/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.NearPairs.Basic
public import TauCeti.NumberTheory.Padics.Coupling.SelectedExponents
import TauCeti.NumberTheory.Padics.Coupling.ShortOrbits

/-!
# Near-pair couplings in cyclotomic place coordinates

For odd `e`, the partner with label `-p^e` is the `e`-fold translate by the label of `-p`.
Sparsity of the large-weight places then identifies each near pair as the unique shortest
odd coupling into its target from the selected sources.

The application is `New.Data.isCouplingFamily_of_isNearPair` in
`grh/src/New/Derivatives/Sharpness/Cases.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
at commit `72fead1`.
-/

public section

namespace TauCeti.OneSidedBound.Parameters

/-- Chosen short odd steps between large-weight place labels form a coupling family.
Sparsity forbids two short positive translates by the label of `-p` from a large-weight
place back into the set. In particular this applies when the steps are near pairs, whose
lengths are less than half the cutoff. -/
theorem isCouplingFamily_placeOfInt_neg_pow (P : Parameters) (s : ℕ) (p : ℤ)
    {A B : Set (ZMod (P.q₁ s))ˣ} (e : A → ℕ) (hA : A ⊆ B) (he : ∀ v, Odd (e v))
    (hlt : ∀ v, e v < l₀ s) (hend : ∀ v, P.placeOfInt s (-(p ^ e v)) * v.val ∈ B)
    (hsparse : ∀ v ∈ B, ∀ ⦃i j : ℕ⦄, 0 < i → i < j → j < l₀ s →
      P.placeOfInt s (-p) ^ i * v ∈ B → P.placeOfInt s (-p) ^ j * v ∉ B) :
    IsCouplingFamily {j | Odd j} (fun j v ↦ P.placeOfInt s (-(p ^ j)) * v.val) e := by
  have hend' (v : A) : P.placeOfInt s (-p) ^ e v * v.val ∈ B := by
    rw [← P.placeOfInt_neg_pow s p (he v)]
    exact hend v
  have hf := isCouplingFamily_of_short_returns (P.placeOfInt s (-p))
    (S := {j | Odd j}) (by simp) e hA he hlt hend' hsparse
  refine ⟨he, fun {i j k} hk hle h ↦ hf.eq_of_exponent_le hk hle ?_⟩
  simpa only [smul_eq_mul, P.placeOfInt_neg_pow s p hk,
    P.placeOfInt_neg_pow s p (he i)] using h

/-- In a sparse set, chosen near pairs at a prime in the sparsity range form an odd coupling
family if each pair preserves the base class. Each target has a unique least odd exponent
among arrivals from all selected starting places. -/
theorem isCouplingFamily_of_isNearPair {P : Parameters} {s L p : ℕ}
    {A S : Set (ZMod (P.q₁ s))ˣ} (hS : P.IsSparse s L S) (hp : p.Prime) (hpL : p ≤ L)
    {e : A → ℕ} (hclass : ∀ v : A,
      ZMod.unitsMap (P.q₀_dvd_q₁ s) (P.placeOfInt s (-(p : ℤ) ^ e v) * v.val) =
        ZMod.unitsMap (P.q₀_dvd_q₁ s) v.val) (he : ∀ v, P.IsNearPair s S p v.val (e v)) :
    IsCouplingFamily {j | Odd j} (fun j v ↦ P.placeOfInt s (-(p : ℤ) ^ j) * v.val) e := by
  rcases isEmpty_or_nonempty (↥A) with hA | hA
  · exact ⟨fun v ↦ isEmptyElim v, fun {v} ↦ isEmptyElim v⟩
  obtain ⟨v₀⟩ := hA
  have hu := P.isUnit_natCast_of_legendreSym_ne_one hp (he v₀).legendreSym_ne_one
  refine P.isCouplingFamily_placeOfInt_neg_pow s p e ?_ ?_ ?_ ?_
    (fun v hv _ _ hi hij hj ↦ hS.notMem_placeOfInt_neg_pow_mul hp hpL hu hv hi hij hj)
  · exact fun v hv ↦ (he ⟨v, hv⟩).start_mem
  · exact fun v ↦ ((he v).legendreSym_eq_neg_one_and_odd (hclass v)).2
  · intro v
    have := (he v).two_mul_lt
    omega
  · exact fun v ↦ (he v).partner_mem

end TauCeti.OneSidedBound.Parameters
