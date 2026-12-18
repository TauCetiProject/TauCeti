/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Analysis.Polynomial.Tail
public import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.Trace.CompactPowers

/-!
# Compact powers on a polynomial matrix path

A nonconstant polynomial matrix path from the identity cannot have relatively
compact powers at arbitrarily large times.
-/

public section

open Matrix Set Filter TauCeti.Polynomial

namespace Matrix.PolynomialPath

variable {ι : Type*} {T : ℝ} [Fintype ι] [DecidableEq ι] {R : ℝ → GeneralLinearGroup ι ℝ}

/-- Far enough along a nonconstant polynomial path starting at the
identity, no compact set contains all the natural powers of a value. -/
theorem eventually_not_exists_isCompact_forall_pow_mem
    (hp : ∀ i j, IsPolynomialOnTail T (fun t ↦ (R t).val i j))
    (h0 : R T = 1) (hne : ∃ t ≥ T, R t ≠ 1) :
    ∀ᶠ t in atTop, ¬∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧
      ∀ n : ℕ, R t ^ n ∈ K := by
  by_contra! hb
  have ht := IsPolynomialOnTail.trace (A := fun t ↦ (R t).val) hp
  have hpow : ∃ᶠ t in atTop, ∃ K : Set (Matrix ι ι ℝ), IsCompact K ∧
      ∃ᶠ n : ℕ in atTop, (R t).val ^ n ∈ K := by
    refine hb.mono ?_
    rintro t ⟨K, hk, hK⟩
    refine ⟨_, hk.image Units.continuous_val, (Eventually.of_forall fun n ↦ ?_).frequently⟩
    exact ⟨_, hK n, Units.val_pow_eq_pow_val _ _⟩
  have htrace : ∃ᶠ t in atTop, |(R t).val.trace| ≤ (Fintype.card ι : ℝ) := by
    exact hpow.mono fun _ ↦ Matrix.abs_trace_le_card_of_frequently_pow_mem_isCompact
  have hfreq : ∃ᶠ t in atTop, R t = 1 := by
    refine (hpow.and_eventually (eventually_ge_atTop T)).mono ?_
    rintro t ⟨hk, hT⟩
    apply Units.ext
    apply Matrix.eq_one_of_frequently_pow_mem_isCompact_of_trace_eq_card hk
    simpa [h0] using ht.eq_of_frequently_bounded htrace t hT
  obtain ⟨s, hs, hs'⟩ := hne
  apply hs'
  rw [← h0]
  apply Units.ext
  ext i j
  refine (hp i j).eq_of_frequently_bounded (C := |(1 : Matrix ι ι ℝ) i j|) ?_ s hs
  exact hfreq.mono fun t h ↦ by rw [h, Units.val_one]

end Matrix.PolynomialPath
