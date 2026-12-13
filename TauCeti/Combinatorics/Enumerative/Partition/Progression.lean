/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.WeightedGenFun
public import TauCeti.RingTheory.PowerSeries.Cartier

/-!
# Partition numbers along the progressions `M n + δ` with `24 δ ≡ 1 [MOD M]`

For a positive integer `M` prime to `24`, `Nat.Partition.progressionOffset M` is the unique
natural number `δ < M` with `24 δ ≡ 1 [MOD M]`, and `Nat.Partition.progressionGenFun R M` is the
series `∑ₙ p(M n + δ) Xⁿ` of partition numbers along the progression `M n + δ`. Ramanujan's
congruences for `p(n)` and their prime-power extensions concern these progressions, with
`M = 5 ^ r`, `7 ^ r` or `11 ^ r`: the offsets for `r = 1` are `4`, `5` and `6`
(A. O. L. Atkin, *Proof of a conjecture of Ramanujan*, Glasgow Math. J. 8 (1967), 14–32).

The offset is characterised by the inverse congruence and the bound (`eq_progressionOffset`),
it reduces along divisors (`progressionOffset_mod_of_dvd`), and at modulus `1` the series is the
whole partition series. A Cartier operator of modulus `q` sends the series of modulus `M` to the
series of modulus `q * M` when the offsets match (`cartier_progressionGenFun`); this is how
coefficient extraction moves from one power of a prime to the next.
-/

public section

open PowerSeries

namespace Nat.Partition

/-! ### The offset -/

/-- The offset of the partition progression of modulus `M`: the canonical representative of the
inverse of `24` modulo `M`. For positive `M` prime to `24` it is the unique natural number
`δ < M` with `24 δ ≡ 1 [MOD M]`. -/
def progressionOffset (M : ℕ) : ℕ :=
  ((24 : ZMod M)⁻¹).val

theorem progressionOffset_def (M : ℕ) : progressionOffset M = ((24 : ZMod M)⁻¹).val := (rfl)

/-- The offset is smaller than its positive modulus. -/
theorem progressionOffset_lt {M : ℕ} (hM : 0 < M) : progressionOffset M < M := by
  have : NeZero M := ⟨hM.ne'⟩
  exact ZMod.val_lt _

/-- The offset inverts `24` modulo `M`. -/
theorem mul_progressionOffset_modEq_one {M : ℕ} (h : Coprime 24 M) :
    24 * progressionOffset M ≡ 1 [MOD M] := by
  have : NeZero M := ⟨by rintro rfl; simp at h⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast [progressionOffset_def, ZMod.natCast_val, ZMod.cast_id', id]
  exact_mod_cast ZMod.coe_mul_inv_eq_one 24 h

/-- **Uniqueness of the offset.** A natural number below `M` that inverts `24` modulo `M` is the
offset. -/
theorem eq_progressionOffset {M d : ℕ} (hd : d < M) (h : 24 * d ≡ 1 [MOD M]) :
    d = progressionOffset M := by
  have h' : (24 : ZMod M) * d = 1 := by exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [progressionOffset_def, ZMod.inv_eq_of_mul_eq_one _ _ _ h', ZMod.val_natCast_of_lt hd]

/-- The offset is the only natural number below `M` that inverts `24` modulo `M`. -/
theorem eq_progressionOffset_iff {M d : ℕ} (h : Coprime 24 M) :
    d = progressionOffset M ↔ d < M ∧ 24 * d ≡ 1 [MOD M] := by
  refine ⟨?_, fun hd ↦ eq_progressionOffset hd.1 hd.2⟩
  rintro rfl
  exact ⟨progressionOffset_lt (Nat.pos_of_ne_zero (by rintro rfl; simp at h)),
    mul_progressionOffset_modEq_one h⟩

/-- If `24 ∣ 1 + c M` with `c < 24` and `1 < M`, then `24 δ = 1 + c M` for the offset `δ` of
`M`. -/
theorem twentyFour_mul_progressionOffset_eq {M c : ℕ} (hM : 1 < M) (hc : c < 24)
    (hdvd : 24 ∣ 1 + c * M) : 24 * progressionOffset M = 1 + c * M := by
  obtain ⟨d, hd⟩ := hdvd
  rw [← eq_progressionOffset (by nlinarith) (by rw [Nat.ModEq, ← hd, Nat.add_mul_mod_self_right]),
    hd]

/-- The offset at modulus `1` is `0`. -/
@[simp]
theorem progressionOffset_one : progressionOffset 1 = 0 :=
  (eq_progressionOffset zero_lt_one Nat.modEq_one).symm

/-- **Reduction of the offset.** Reducing the offset of modulus `M` modulo a divisor `N` gives
the offset of modulus `N`. -/
theorem progressionOffset_mod_of_dvd {M N : ℕ} (hNM : N ∣ M) (h : Coprime 24 M) :
    progressionOffset M % N = progressionOffset N := by
  have hM : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  refine eq_progressionOffset (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos hNM hM)) ?_
  exact ((Nat.mod_modEq _ N).mul_left 24).trans ((mul_progressionOffset_modEq_one h).of_dvd hNM)

/-- Reducing the offset of a power `ℓ ^ (r + 1)` modulo `ℓ ^ r` gives the offset of `ℓ ^ r`. -/
theorem progressionOffset_pow_succ_mod {ℓ : ℕ} (r : ℕ) (h : Coprime 24 ℓ) :
    progressionOffset (ℓ ^ (r + 1)) % ℓ ^ r = progressionOffset (ℓ ^ r) :=
  progressionOffset_mod_of_dvd (pow_dvd_pow ℓ r.le_succ) (h.pow_right _)

/-! ### The progression series -/

variable (R : Type*) [Semiring R]

/-- The series `∑ₙ p(M n + δ) Xⁿ` of partition numbers along the progression of modulus `M` and
offset `δ = progressionOffset M`. -/
noncomputable def progressionGenFun (M : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Fintype.card (M * n + progressionOffset M).Partition : R)

variable {R}

/-- The coefficient of `Xⁿ` is the number of partitions of `M n + δ`. -/
@[simp]
theorem coeff_progressionGenFun (M n : ℕ) :
    coeff n (progressionGenFun R M) = (Fintype.card (M * n + progressionOffset M).Partition : R) :=
  coeff_mk _ _

/-- The constant coefficient is the number of partitions of the offset `δ`. -/
@[simp]
theorem constantCoeff_progressionGenFun (M : ℕ) :
    constantCoeff (progressionGenFun R M) = (Fintype.card (progressionOffset M).Partition : R) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_progressionGenFun, mul_zero, zero_add]

/-- At modulus `1` the progression series is the partition series. -/
@[simp]
theorem progressionGenFun_one : progressionGenFun R 1 = partCountGenFun (1 : R) := by
  ext n
  simp

/-- Changing the coefficient semiring does not change the underlying partition numbers. -/
@[simp]
theorem map_progressionGenFun {S : Type*} [Semiring S] (f : R →+* S) (M : ℕ) :
    map f (progressionGenFun R M) = progressionGenFun S M := by
  ext n
  simp

/-- **Extraction along a progression.** The Cartier operator of modulus `q` and index `r` sends
the progression series of modulus `M` to the one of modulus `q * M`, provided the offsets satisfy
`δ (q M) = M r + δ M`. -/
theorem cartier_progressionGenFun {q r M : ℕ}
    (h : progressionOffset (q * M) = M * r + progressionOffset M) :
    cartier R q r (progressionGenFun R M) = progressionGenFun R (q * M) := by
  ext n
  rw [coeff_cartier, coeff_progressionGenFun, coeff_progressionGenFun, h,
    show M * (q * n + r) + progressionOffset M = q * M * n + (M * r + progressionOffset M) by ring]

/-! The values below are the offsets of Ramanujan's congruences and of their first
prime-power extensions; the offset of `13` exists although `p(13 n + 6)` satisfies no
congruence modulo `13`. -/

example : progressionOffset 5 = 4 := (eq_progressionOffset (by decide) (by decide)).symm
example : progressionOffset 7 = 5 := (eq_progressionOffset (by decide) (by decide)).symm
example : progressionOffset 11 = 6 := (eq_progressionOffset (by decide) (by decide)).symm
example : progressionOffset 13 = 6 := (eq_progressionOffset (by decide) (by decide)).symm
example : progressionOffset 25 = 24 := (eq_progressionOffset (by decide) (by decide)).symm
example : progressionOffset 343 = 243 := (eq_progressionOffset (by decide) (by decide)).symm
example : progressionOffset 65 = 19 ∧ 19 % 13 = progressionOffset 13 :=
  ⟨(eq_progressionOffset (by decide) (by decide)).symm,
    (eq_progressionOffset (by decide) (by decide))⟩

/-- No natural number inverts `24` modulo `2`, so the bound and congruence cannot both hold. -/
example (d : ℕ) : ¬ (d < 2 ∧ 24 * d ≡ 1 [MOD 2]) := by
  rintro ⟨h, h'⟩
  interval_cases d <;> simp_all [Nat.ModEq]

end Nat.Partition
