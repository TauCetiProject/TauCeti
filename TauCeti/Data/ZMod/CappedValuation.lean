/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic

import TauCeti.Data.ZMod.Divisibility
import TauCeti.Data.ZMod.Ideal

/-!
# Capped valuations of residue vectors

For a residue vector `v : ι → ZMod (p ^ r)`, `cappedValuation v` is the largest
exponent at most `r` for which that power of `p` divides every coordinate
representative. For prime `p`, this is the minimum of the coordinatewise
`p`-adic valuations capped at `r`, with zero coordinates imposing no constraint.

This quantity sorts vectors such as hypersurface gradients into valuation strata
modulo `p ^ r`. The lemma `le_cappedValuation_iff` tests divisibility up to the cap.
The lemmas `cappedValuation_eq_iff_of_lt` and `cappedValuation_eq_iff_forall_dvd`
characterize the strata below and at the cap, respectively. In particular,
`cappedValuation_zero` puts the zero vector in the top stratum.

The same tests can be run inside the ring `ZMod (p ^ r)`, dividing by powers of the class of `p`
(`le_cappedValuation_iff_natCast_pow_dvd`, `cappedValuation_eq_iff_natCast_pow_dvd_of_lt`). In this
form, scaling by a unit (`cappedValuation_smul_of_isUnit`) or adding a vector divisible by a power
of `p` beyond the capped valuation (`cappedValuation_add_of_lt`) leaves it unchanged, and reducing
to a smaller modulus `p ^ m` caps it at `m` (`cappedValuation_castHom_comp`). These are the
stability properties used to lift solutions with a prescribed gradient valuation from one modulus to
the next.
-/

public section

namespace TauCeti

namespace ZMod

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
theorem cappedValuation_eq_iff_forall_dvd (v : ι → ZMod (p ^ r)) :
    cappedValuation v = r ↔ ∀ i, p ^ r ∣ (v i).val := by
  constructor
  · intro h
    exact ((le_cappedValuation_iff v).mp h.ge).2
  · intro h
    exact le_antisymm (cappedValuation_le v) ((le_cappedValuation_iff v).mpr ⟨le_rfl, h⟩)

/-- The zero residue vector has capped valuation equal to the cap. -/
@[simp]
theorem cappedValuation_zero : cappedValuation (0 : ι → ZMod (p ^ r)) = r := by
  rw [cappedValuation_eq_iff_forall_dvd]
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

/-- An exponent `e` is at most the capped valuation of `v` exactly when it is at most `r` and
`p ^ e` divides each coordinate of `v` in the ring `ZMod (p ^ r)`. -/
theorem le_cappedValuation_iff_natCast_pow_dvd (v : ι → ZMod (p ^ r)) :
    e ≤ cappedValuation v ↔ e ≤ r ∧ ∀ i, (p : ZMod (p ^ r)) ^ e ∣ v i := by
  rw [le_cappedValuation_iff]
  refine and_congr_right fun he ↦ forall_congr' fun i ↦ ?_
  rw [← Nat.cast_pow, ZMod.natCast_dvd_iff_dvd_val (pow_dvd_pow p he)]

/-- Below the cap `r`, the capped valuation of `v` equals `e` precisely when, in the ring
`ZMod (p ^ r)`, `p ^ e` divides every coordinate but `p ^ (e + 1)` fails to divide one. -/
theorem cappedValuation_eq_iff_natCast_pow_dvd_of_lt (v : ι → ZMod (p ^ r)) (he : e < r) :
    cappedValuation v = e ↔
      (∀ i, (p : ZMod (p ^ r)) ^ e ∣ v i) ∧ ∃ i, ¬ (p : ZMod (p ^ r)) ^ (e + 1) ∣ v i := by
  simp only [cappedValuation_eq_iff_of_lt v he, ← Nat.cast_pow,
    ZMod.natCast_dvd_iff_dvd_val (pow_dvd_pow p he.le),
    ZMod.natCast_dvd_iff_dvd_val (pow_dvd_pow p (Nat.succ_le_of_lt he))]

/-- Scaling a residue vector by a unit does not change its capped valuation. -/
@[simp]
theorem cappedValuation_smul_of_isUnit {u : ZMod (p ^ r)} (hu : IsUnit u) (v : ι → ZMod (p ^ r)) :
    cappedValuation (u • v) = cappedValuation v := by
  refine eq_of_forall_le_iff fun k ↦ ?_
  simp only [le_cappedValuation_iff_natCast_pow_dvd, Pi.smul_apply, smul_eq_mul,
    hu.dvd_mul_left]

/-- Adding a vector `w` divisible by `p ^ e`, for an exponent `e` beyond the capped valuation of
`v`, does not change the capped valuation. -/
theorem cappedValuation_add_of_lt {v w : ι → ZMod (p ^ r)} (hv : cappedValuation v < e)
    (hw : ∀ i, (p : ZMod (p ^ r)) ^ e ∣ w i) : cappedValuation (v + w) = cappedValuation v := by
  have key {k : ℕ} (hk : k ≤ e) :
      (∀ i, (p : ZMod (p ^ r)) ^ k ∣ (v + w) i) ↔ ∀ i, (p : ZMod (p ^ r)) ^ k ∣ v i :=
    forall_congr' fun i ↦ dvd_add_left ((pow_dvd_pow _ hk).trans (hw i))
  refine eq_of_forall_le_iff fun k ↦ ?_
  constructor
  · intro hk
    obtain ⟨hkr, hdvd⟩ := (le_cappedValuation_iff_natCast_pow_dvd (v + w)).mp hk
    by_contra! hlt
    have hsucc := (le_cappedValuation_iff_natCast_pow_dvd v).mpr
      ⟨hlt.trans_le hkr, (key hv).mp fun i ↦ (pow_dvd_pow _ hlt).trans (hdvd i)⟩
    omega
  · intro hk
    obtain ⟨hkr, hdvd⟩ := (le_cappedValuation_iff_natCast_pow_dvd v).mp hk
    exact (le_cappedValuation_iff_natCast_pow_dvd (v + w)).mpr
      ⟨hkr, (key (hk.trans hv.le)).mpr hdvd⟩

/-- Reducing a residue vector modulo a smaller power `p ^ m` caps its capped valuation at `m`. -/
@[simp]
theorem cappedValuation_castHom_comp {m : ℕ} (hm : m ≤ r) (v : ι → ZMod (p ^ r)) :
    cappedValuation (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m)) ∘ v) =
      min (cappedValuation v) m := by
  refine eq_of_forall_le_iff fun k ↦ ?_
  rw [le_min_iff, le_cappedValuation_iff_natCast_pow_dvd, le_cappedValuation_iff_natCast_pow_dvd]
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨⟨hk.trans hm, fun i ↦ (ZMod.natCast_pow_dvd_castHom_iff hk hm _).mp (h i)⟩, hk⟩
  · rintro ⟨⟨-, h⟩, hk⟩
    exact ⟨hk, fun i ↦ (ZMod.natCast_pow_dvd_castHom_iff hk hm _).mpr (h i)⟩

end ZMod

end TauCeti
