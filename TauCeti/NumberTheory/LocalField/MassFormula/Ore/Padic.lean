/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.MassFormula.Ore.Basic
public import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.Data.Nat.Interval
import TauCeti.NumberTheory.Padics.PadicVal.Basic

/-!
# Ore admissibility and coefficient depths over `ℚ_[p]`

This module specializes Ore's admissibility predicate (`TauCeti.IsOreAdmissible 𝒪[ℚ_[p]] n j`)
and coefficient-depth sums to the `p`-adic numbers `ℚ_[p]` for a prime `p`. It defines the
computable predicate `TauCeti.IsOreAdmissiblePadic p n j`, proves
`TauCeti.isOreAdmissible_padic_iff`: a wild exponent `j` arises from a totally ramified degree-`n`
subextension inside `SeparableClosure ℚ_[p]` (when `p` is prime) if and only if `0 < n` and
`min(v_p(j % n) * n, v_p(n) * n) ≤ j ≤ v_p(n) * n` (reading `v_p(0) = ∞`), and evaluates
`∑_{1 ≤ h < n} oreCoefficientDepth 𝒪[ℚ_[p]] n j h` in closed form by double counting powers of `p`
via `TauCeti.sum_Ico_sub_padicValNat_add_sum_Icc_div` and `Nat.Ico_filter_not_dvd_card_add_div`.

## Main definitions

* `TauCeti.IsOreAdmissiblePadic p n j`: computable predicate on `(p, n, j)` characterizing Ore
  admissibility over `ℚ_[p]` for prime `p`.

## Main results

* `TauCeti.isOreAdmissiblePadic_iff`, `TauCeti.not_isOreAdmissiblePadic_zero_left`: arithmetic
  characterization and degree-zero vanishing for `IsOreAdmissiblePadic`.
* `TauCeti.IsOreAdmissible.div_le_padicValNat`: the upper bound `j / n ≤ v_p(n)` for
  `p`-adically Ore-admissible pairs.
* `TauCeti.isOreAdmissible_padic_iff`: Ore's inequality characterizing admissible wild exponents for
  degree-`n` totally ramified subextensions of `SeparableClosure ℚ_[p]` (Pauli–Roblot,
  Proposition 3.1).
* `TauCeti.oreCoefficientDepth_padic`: closed form for `oreCoefficientDepth 𝒪[ℚ_[p]] n j h` when
  `0 < h`.
* `TauCeti.sum_oreCoefficientDepth_padic_of_mod_eq_zero`,
  `TauCeti.sum_oreCoefficientDepth_padic_of_mod_pos`: closed-form identities for the sum of Ore
  coefficient depths over `𝒪[ℚ_[p]]`.

## References

* Ø. Ore, *Newtonsche Polygone in der Theorie der algebraischen Körper*, Math. Ann. **99** (1928),
  84–117.
* S. Pauli and X.-F. Roblot, *On the computation of all extensions of a p-adic field of a given
  degree*, Math. Comp. **70** (2001), 1641–1659, Proposition 3.1.
-/

public section

open ValuativeRel IsDiscreteValuationRing

namespace TauCeti

/-- **Ore's `p`-adic admissibility predicate** (Pauli–Roblot, Proposition 3.1): computable condition
on `(p, n, j)`. When `p` is prime, it is equivalent to `IsOreAdmissible 𝒪[ℚ_[p]] n j`
(`TauCeti.isOreAdmissible_padic_iff`), i.e., to the existence of a totally ramified degree-`n`
subextension of `SeparableClosure ℚ_[p]` with wild exponent `j`. -/
def IsOreAdmissiblePadic (p n j : ℕ) : Prop :=
  0 < n ∧
    (if j % n = 0 then padicValNat p n * n
      else min (padicValNat p (j % n) * n) (padicValNat p n * n)) ≤ j ∧
      j ≤ padicValNat p n * n

/-- Arithmetic characterization of `TauCeti.IsOreAdmissiblePadic`. -/
theorem isOreAdmissiblePadic_iff (p n j : ℕ) :
    IsOreAdmissiblePadic p n j ↔
      0 < n ∧
        (if j % n = 0 then padicValNat p n * n
          else min (padicValNat p (j % n) * n) (padicValNat p n * n)) ≤ j ∧
          j ≤ padicValNat p n * n := by
  rw [IsOreAdmissiblePadic]

/-- Degree zero has no `p`-adically Ore-admissible wild exponents. -/
@[simp]
theorem not_isOreAdmissiblePadic_zero_left (p j : ℕ) : ¬ IsOreAdmissiblePadic p 0 j := by
  rw [isOreAdmissiblePadic_iff]
  simp

instance (p n j : ℕ) : Decidable (IsOreAdmissiblePadic p n j) :=
  decidable_of_iff _ (isOreAdmissiblePadic_iff p n j).symm

noncomputable section

/-- For a `p`-adically Ore-admissible pair `(n, j)` (with `p` prime), `j / n ≤ v_p(n)`. -/
theorem IsOreAdmissible.div_le_padicValNat {p : ℕ} [Fact p.Prime] {n j : ℕ}
    (hadm : IsOreAdmissible 𝒪[ℚ_[p]] n j) : j / n ≤ padicValNat p n := by
  have h := hadm.div_le_addVal
  rw [_root_.Padic.addVal_natCast_eq_padicValNat p hadm.pos.ne'] at h
  exact_mod_cast h

/-- **Ore's inequality over `ℚ_[p]`** (Pauli–Roblot, Proposition 3.1): for prime `p`, a wild
exponent `j` is Ore-admissible for degree `n` over `𝒪[ℚ_[p]]` (equivalently, occurs for a totally
ramified degree-`n` subextension inside `SeparableClosure ℚ_[p]`) if and only if
`IsOreAdmissiblePadic p n j` holds, i.e., `0 < n` and
`min(v_p(j % n) * n, v_p(n) * n) ≤ j ≤ v_p(n) * n`, with `v_p(0)` read as `∞` so that `n ∣ j`
requires `j = v_p(n) * n`. -/
theorem isOreAdmissible_padic_iff (p : ℕ) [Fact p.Prime] {n j : ℕ} :
    IsOreAdmissible 𝒪[ℚ_[p]] n j ↔ IsOreAdmissiblePadic p n j := by
  rw [isOreAdmissiblePadic_iff]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hvn := _root_.Padic.addVal_natCast_eq_padicValNat p hn.ne'
  have hdiv := Nat.div_add_mod j n
  have hlt := Nat.mod_lt j hn
  rcases Nat.eq_zero_or_pos (j % n) with hmod | hmod
  · rw [isOreAdmissible_iff_of_mod_eq_zero hmod, ite_eq_left hmod, hvn]
    simp only [hn, true_and, ENat.natCast_inj]
    rw [hmod, add_zero, Nat.mul_comm n (j / n)] at hdiv
    rw [← hdiv, ← le_antisymm_iff, Nat.mul_div_cancel _ hn, Nat.mul_left_inj hn.ne', eq_comm]
  · have hvb := _root_.Padic.addVal_natCast_eq_padicValNat p hmod.ne'
    rw [isOreAdmissible_iff_of_mod_pos hmod, ite_eq_right hmod.ne', hvn, hvb]
    simp only [hn, true_and]
    norm_cast
    rw [Nat.mul_comm n (j / n)] at hdiv
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have hm1 := Nat.mul_le_mul_right n h1
      have hm2 := Nat.mul_le_mul_right n h2
      rw [Nat.add_one_mul] at hm2
      exact ⟨(min_le_left _ _).trans (by omega), by omega⟩
    · have hj_ne : j ≠ padicValNat p n * n := fun heq ↦ hmod.ne' (by rw [heq, Nat.mul_mod_left])
      have hdiv_lt : j / n + 1 ≤ padicValNat p n :=
        Nat.lt_of_mul_lt_mul_right (by omega : (j / n) * n < padicValNat p n * n)
      rcases min_le_iff.mp h1 with hmin | hmin
      · have hm_lt : padicValNat p (j % n) * n < (j / n + 1) * n := by rw [Nat.add_one_mul]; omega
        exact ⟨Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hm_lt), hdiv_lt⟩
      · exact absurd (le_antisymm h2 hmin) hj_ne

/-- Over `𝒪[ℚ_[p]]` (for prime `p`), the Ore coefficient depth at `0 < h` equals
`max 1 (j / n + 1 + (if h < j % n then 1 else 0) - padicValNat p h)`. -/
theorem oreCoefficientDepth_padic (p : ℕ) [Fact p.Prime] {n j h : ℕ} (hh : 0 < h) :
    oreCoefficientDepth 𝒪[ℚ_[p]] n j h =
      max 1 (j / n + 1 + (if h < j % n then 1 else 0) - padicValNat p h) := by
  rw [oreCoefficientDepth_of_natCast_ne_zero ℚ_[p] n j (Nat.cast_ne_zero.mpr hh.ne'),
    _root_.Padic.natCastValuation_eq_padicValNat]

/-- **Sum of Ore coefficient depths over `𝒪[ℚ_[p]]` when `n ∣ j`**: for an Ore-admissible pair
`(n, j)` with `j % n = 0`, `(∑_{1 ≤ h < n} ν_h) + ∑_{1 ≤ i ≤ j / n} n / p ^ i = n + j - 1`. -/
theorem sum_oreCoefficientDepth_padic_of_mod_eq_zero (p : ℕ) [Fact p.Prime] {n j : ℕ}
    (hadm : IsOreAdmissible 𝒪[ℚ_[p]] n j) (hmod : j % n = 0) :
    (∑ h ∈ Finset.Ico 1 n, oreCoefficientDepth 𝒪[ℚ_[p]] n j h) +
      ∑ i ∈ Finset.Icc 1 (j / n), n / p ^ i = n + j - 1 := by
  have hn := hadm.pos
  have ha_le : j / n ≤ padicValNat p n := hadm.div_le_padicValNat
  have hdepth : ∀ h ∈ Finset.Ico 1 n,
      oreCoefficientDepth 𝒪[ℚ_[p]] n j h = 1 + (j / n - padicValNat p h) := by
    intro h hh
    rw [oreCoefficientDepth_padic p (Finset.mem_Ico.mp hh).1, hmod]
    simp only [not_lt_zero, ↓reduceIte, add_zero]
    omega
  have hj : (j / n) * n = j := by
    have := Nat.div_add_mod j n
    rwa [hmod, add_zero, Nat.mul_comm] at this
  rw [Finset.sum_congr rfl hdepth, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
    smul_eq_mul, mul_one, add_assoc, sum_Ico_sub_padicValNat_add_sum_Icc_div p hn ha_le, hj]
  omega

/-- **Sum of Ore coefficient depths over `𝒪[ℚ_[p]]` when `0 < j % n`**: for an Ore-admissible pair
`(n, j)` with `0 < j % n`,
`(∑_{1 ≤ h < n} ν_h) + (∑_{1 ≤ i ≤ j / n} n / p ^ i + (j % n) / p ^ (j / n + 1)) = n + j - 2`. -/
theorem sum_oreCoefficientDepth_padic_of_mod_pos (p : ℕ) [Fact p.Prime] {n j : ℕ}
    (hadm : IsOreAdmissible 𝒪[ℚ_[p]] n j) (hmod : 0 < j % n) :
    (∑ h ∈ Finset.Ico 1 n, oreCoefficientDepth 𝒪[ℚ_[p]] n j h) +
      (∑ i ∈ Finset.Icc 1 (j / n), n / p ^ i + (j % n) / p ^ (j / n + 1)) = n + j - 2 := by
  have hn := hadm.pos
  have ha_le : j / n ≤ padicValNat p n := hadm.div_le_padicValNat
  obtain ⟨hvb, -⟩ := (isOreAdmissible_iff_of_mod_pos hmod).mp hadm |>.2
  rw [_root_.Padic.addVal_natCast_eq_padicValNat p hmod.ne'] at hvb
  have hvb_le : padicValNat p (j % n) ≤ j / n := by exact_mod_cast hvb
  have hlt_b : j % n < n := Nat.mod_lt j hn
  have hdepth : ∀ h ∈ Finset.Ico 1 n,
      oreCoefficientDepth 𝒪[ℚ_[p]] n j h =
        1 + (j / n - padicValNat p h) +
          if h < j % n then (if ¬ p ^ (j / n + 1) ∣ h then 1 else 0) else 0 := by
    intro h hh
    have hh0 : 0 < h := (Finset.mem_Ico.mp hh).1
    rw [oreCoefficientDepth_padic p hh0]
    by_cases hlt : h < j % n
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      have hdvd : p ^ (j / n + 1) ∣ h ↔ j / n + 1 ≤ padicValNat p h := by
        rw [Nat.padicValNat_def, multiplicity_dvd_iff_le hh0.ne']
      by_cases hle : j / n + 1 ≤ padicValNat p h
      · rw [ite_eq_right (not_not.mpr (hdvd.mpr hle))]; omega
      · rw [ite_eq_left (mt hdvd.mp hle)]; omega
    · rw [ite_eq_right hlt, ite_eq_right hlt]; omega
  have hndvd : ¬ p ^ (j / n + 1) ∣ j % n := by
    rw [Nat.padicValNat_def] at hvb_le
    rw [multiplicity_dvd_iff_le hmod.ne']
    omega
  have hextra :
      (∑ h ∈ Finset.Ico 1 n,
        if h < j % n then (if ¬ p ^ (j / n + 1) ∣ h then 1 else 0) else 0) +
        (j % n) / p ^ (j / n + 1) = j % n - 1 := by
    have hdiv : (j % n) / p ^ (j / n + 1) = (j % n - 1) / p ^ (j / n + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hmod]
      exact Nat.succ_div_of_not_dvd (by rw [Nat.sub_add_cancel hmod]; exact hndvd)
    rw [← Finset.sum_filter, Finset.Ico_filter_lt_of_le_right hlt_b.le, Finset.sum_boole,
      Nat.cast_id, hdiv]
    exact Nat.Ico_filter_not_dvd_card_add_div (j % n) (p ^ (j / n + 1))
  have := Nat.div_add_mod j n
  have hbase := sum_Ico_sub_padicValNat_add_sum_Icc_div p hn ha_le
  rw [Nat.mul_comm (j / n) n] at hbase
  rw [Finset.sum_congr rfl hdepth, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  omega

end

end TauCeti
