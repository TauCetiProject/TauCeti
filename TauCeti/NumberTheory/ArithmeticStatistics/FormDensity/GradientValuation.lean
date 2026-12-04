/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Find

/-!
# Capped valuations for gradient strata

For a residue vector `v : ι → ZMod (p ^ r)`, `cappedValuation v` is the largest
exponent at most `r` for which that power of `p` divides every coordinate
representative. For prime `p`, this is the minimum of the coordinatewise
`p`-adic valuations capped at `r`, with zero coordinates imposing no constraint.

This quantity sorts vectors such as hypersurface gradients into valuation strata
modulo `p ^ r`. The lemma `le_cappedValuation_iff` tests divisibility up to the cap.
The lemmas `cappedValuation_eq_iff_of_lt` and `cappedValuation_eq_self_iff`
characterize the strata below and at the cap, respectively. In particular,
`cappedValuation_zero` puts the zero vector in the top stratum.
-/

public section

namespace TauCeti.ArithmeticStatistics

variable {ι : Type*} {p r e : ℕ}

/-- The capped valuation of `v` modulo `p ^ r` is the largest exponent at most `r`
such that `p` to that exponent divides every coordinate's `ZMod.val`. -/
noncomputable def cappedValuation (v : ι → ZMod (p ^ r)) : ℕ :=
  haveI := Classical.propDecidable
  Nat.findGreatest (fun k => ∀ i, p ^ k ∣ (v i).val) r

/-- Internal equation for the chosen bounded search. Users can test divisibility with
`le_cappedValuation_iff` without depending on the search implementation. -/
private theorem cappedValuation_eq_findGreatest (v : ι → ZMod (p ^ r)) :
    cappedValuation v =
      @Nat.findGreatest (fun k => ∀ i, p ^ k ∣ (v i).val)
        (fun _ => Classical.propDecidable _) r := (rfl)

/-- An exponent `e` is at most the capped valuation of `v` exactly when it is at most `r`
and `p ^ e` divides each coordinate representative. -/
@[simp]
theorem le_cappedValuation_iff (v : ι → ZMod (p ^ r)) :
    e ≤ cappedValuation v ↔ e ≤ r ∧ ∀ i, p ^ e ∣ (v i).val := by
  classical
  let P (k : ℕ) : Prop := ∀ i, p ^ k ∣ (v i).val
  rw [cappedValuation_eq_findGreatest]
  constructor
  · intro he
    have hzero : P 0 := by simp [P]
    have hdiv : P (Nat.findGreatest P r) := Nat.findGreatest_spec (Nat.zero_le r) hzero
    exact ⟨he.trans (Nat.findGreatest_le r), fun i => (pow_dvd_pow p he).trans (hdiv i)⟩
  · rintro ⟨he, hdiv⟩
    exact Nat.le_findGreatest he hdiv

/-- The capped valuation of `v` is at most the modulus exponent `r`. -/
theorem cappedValuation_le (v : ι → ZMod (p ^ r)) : cappedValuation v ≤ r :=
  ((le_cappedValuation_iff v).mp le_rfl).1

/-- The capped valuation reaches the cap exactly when the modulus divides every
coordinate representative. -/
@[simp]
theorem cappedValuation_eq_self_iff (v : ι → ZMod (p ^ r)) :
    cappedValuation v = r ↔ ∀ i, p ^ r ∣ (v i).val := by
  constructor
  · intro h
    exact ((le_cappedValuation_iff v).mp h.ge).2
  · intro h
    exact le_antisymm (cappedValuation_le v) ((le_cappedValuation_iff v).mpr ⟨le_rfl, h⟩)

/-- The zero residue vector has capped valuation equal to the cap. -/
@[simp]
theorem cappedValuation_zero : cappedValuation (0 : ι → ZMod (p ^ r)) = r := by
  rw [cappedValuation_eq_self_iff]
  simp only [Pi.zero_apply, ZMod.val_zero, dvd_zero, implies_true]

/-- Below the cap `r`, the capped valuation of `v` equals `e` precisely when
`p ^ e` divides every coordinate representative but `p ^ (e + 1)` fails to divide one. -/
@[simp]
theorem cappedValuation_eq_iff_of_lt (v : ι → ZMod (p ^ r)) (he : e < r) :
    cappedValuation v = e ↔
      (∀ i, p ^ e ∣ (v i).val) ∧ ∃ i, ¬ p ^ (e + 1) ∣ (v i).val := by
  classical
  constructor
  · intro h
    have hnext : ¬ ∀ i, p ^ (e + 1) ∣ (v i).val := by
      intro hdiv
      have hle : e + 1 ≤ cappedValuation v :=
        (le_cappedValuation_iff v).mpr ⟨Nat.succ_le_of_lt he, hdiv⟩
      exact (Nat.not_succ_le_self e) (h ▸ hle)
    exact ⟨((le_cappedValuation_iff v).mp h.ge).2, not_forall.mp hnext⟩
  · rintro ⟨hdiv, i, hi⟩
    refine le_antisymm (Nat.le_of_not_gt ?_) ((le_cappedValuation_iff v).mpr ⟨he.le, hdiv⟩)
    intro hlt
    exact hi (((le_cappedValuation_iff v).mp (Nat.succ_le_of_lt hlt)).2 i)

end TauCeti.ArithmeticStatistics
