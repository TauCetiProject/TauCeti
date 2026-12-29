/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Data.Finsupp.Interval
import TauCeti.Data.Finsupp.Weight

/-!
# Finite weight sublevels with multiplicity restrictions

For embedded contact homology, take the indices to be embedded Reeb orbits, the weights to be
their actions and the set H to consist of hyperbolic orbits. Admissibility limits each index in
H to one occurrence. Below a fixed action, finiteness can be tested on individual orbits and
their allowed iterates, even when the full index type is infinite.
-/

public section

namespace Finsupp

variable {ι M : Type*} [AddCommMonoid M]
  {w : ι → M} {L : M} {H : Set ι}

/-- A strict weight sublevel with multiplicity at most one on H is finite exactly when only
finitely many indices occur below the cutoff and each unrestricted index eventually reaches
or leaves the cutoff. The latter condition also detects infinitesimal weights. -/
theorem finite_weight_lt_with_restriction_iff [Preorder M] [AddLeftMono M]
    (hw : ∀ i, 0 ≤ w i) :
    {f : ι →₀ ℕ | weight w f < L ∧ ∀ i ∈ H, f i ≤ 1}.Finite ↔
      {i | w i < L}.Finite ∧ ∀ i ∉ H, ∃ n : ℕ, ¬ n • w i < L := by
  classical
  constructor
  · intro hf
    constructor
    · refine (hf.preimage (single_left_injective one_ne_zero).injOn).subset ?_
      intro i hi
      refine ⟨by simpa [weight_single] using hi, fun j _ ↦ ?_⟩
      rw [single_apply]
      split <;> simp
    · intro i hi
      by_contra! h
      apply Set.infinite_range_of_injective (single_injective (M := ℕ) i)
      refine hf.subset ?_
      rintro _ ⟨n, rfl⟩
      refine ⟨by simpa [weight_single] using h n, fun j hj ↦ ?_⟩
      simp [single_eq_of_ne (show j ≠ i from fun e ↦ hi (e ▸ hj))]
  · rintro ⟨hs, hn⟩
    have bound (i : ι) : ∃ n : ℕ, ∀ f : ι →₀ ℕ, weight w f < L → (∀ j ∈ H, f j ≤ 1) →
        f i ≤ n := by
      by_cases hi : i ∈ H
      · exact ⟨1, fun _ _ h ↦ h i hi⟩
      obtain ⟨n, h⟩ := hn i hi
      refine ⟨n, fun f hf _ ↦ le_of_not_gt fun hlt ↦ h ?_⟩
      rw [← weight_single]
      exact (weight_mono_of_nonneg hw (single_le_iff.mpr hlt.le)).trans_lt hf
    choose b hb using bound
    let g : ι →₀ ℕ := onFinset hs.toFinset (fun i ↦ if w i < L then b i else 0)
      (by simp; grind)
    refine (Set.finite_Icc 0 g).subset ?_
    rintro f ⟨hf, ha⟩
    refine ⟨zero_le, fun i ↦ ?_⟩
    by_cases hi : f i = 0
    · simp [hi]
    have h : w i < L := by
      have hle : single i 1 ≤ f := single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
      simpa [weight_single] using (weight_mono_of_nonneg hw hle).trans_lt hf
    simpa [g, h] using hb i f hf ha

/-- For positive weights in an Archimedean monoid, finitely many indices below a cutoff give
finitely many multiplicity functions below it, without any admissibility restriction. -/
theorem finite_weight_lt_iff [PartialOrder M] [AddLeftMono M] [Archimedean M]
    (hw : ∀ i, 0 < w i) :
    {f : ι →₀ ℕ | weight w f < L}.Finite ↔ {i | w i < L}.Finite := by
  have h (i : ι) : ∃ n : ℕ, ¬ n • w i < L := by
    obtain ⟨n, hn⟩ := Archimedean.arch L (hw i)
    exact ⟨n, hn.not_gt⟩
  simpa [h] using finite_weight_lt_with_restriction_iff (H := ∅) (L := L) (fun i ↦ (hw i).le)

end Finsupp
