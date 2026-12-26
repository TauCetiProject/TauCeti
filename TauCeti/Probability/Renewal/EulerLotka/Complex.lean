/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.SpecificLimits.InvPowSeries
import TauCeti.NumberTheory.FrobeniusNumber
import TauCeti.Probability.Renewal.EulerLotka.Basic

/-!
# Complex roots of the discrete Euler-Lotka equation

For a net maternity `k : ℕ → ℝ` (`k s ≥ 0`, `k 0 = 0`) with positive Euler-Lotka root `ρ > 0`
satisfying `HasSum (fun s => k s * (ρ ^ s)⁻¹) 1`, this file locates the complex roots of the
discrete Euler-Lotka equation `HasSum (fun s => (k s : ℂ) * (z ^ s)⁻¹) 1`.

Every complex root `z` satisfies `‖z‖ ≤ ρ`, and the roots on the peripheral circle `‖z‖ = ρ`
are precisely the solutions of `z ^ d = ρ ^ d`, where `d = Nat.setGcd {s | 0 < k s}` is the
greatest common divisor of the fertile ages. Conversely, every `z : ℂ` with `z ^ d = ρ ^ d` is
a complex root. In particular, `ρ` is the unique complex root of modulus at least `ρ` if and
only if the fertile ages are aperiodic (`d = 1`), in which case every other complex root `z ≠ ρ`
is strictly dominated (`‖z‖ < ρ`).

## Main statements

* `TauCeti.setGcd_pos_of_eulerLotka_root`: the gcd `d = Nat.setGcd {s | 0 < k s}` of fertile ages
  is positive whenever `k ≥ 0`, `k 0 ≠ 1`, and `k` has a real Euler-Lotka root.
* `TauCeti.norm_le_of_eulerLotka_complex_root`: every complex root satisfies `‖z‖ ≤ ρ` once some
  positive age is fertile.
* `TauCeti.pow_setGcd_eq_of_eulerLotka_complex_root`: every complex root with `‖z‖ = ρ` satisfies
  `z ^ d = ρ ^ d`.
* `TauCeti.hasSum_eulerLotka_complex_of_pow_eq`: every `z : ℂ` with `z ^ d = ρ ^ d` is a complex
  root.
* `TauCeti.eulerLotka_complex_roots`: full characterization of the complex roots in the closed
  disc `‖z‖ ≤ ρ` and on the boundary circle `‖z‖ = ρ`.
* `TauCeti.norm_lt_of_eulerLotka_complex_root_ne`: strict dominance `‖z‖ < ρ` for `z ≠ ρ` in the
  aperiodic case `d = 1`.
* `TauCeti.existsUnique_eulerLotka_complex_root_le_norm`: uniqueness of `ρ` among complex roots
  of modulus at least `ρ` when `d = 1`.
* `TauCeti.setGcd_eq_one_iff_unique_eulerLotka_complex_root`: `ρ` is the unique complex root of
  modulus `ρ` if and only if `d = 1`.

## References

* B. Boldin, O. Diekmann, J. A. J. Metz, *Population growth in discrete time: a renewal
  equation oriented survey*, J. Difference Equ. Appl. (2023); arXiv:2306.09193v2, Section 2.1,
  p. 5.
-/

public section

namespace TauCeti

section

variable {k : ℕ → ℝ}

section ComplexRoots

/-- A nonnegative sequence with `k 0 ≠ 1` and a real Euler-Lotka root has positive gcd of
fertile ages. -/
theorem setGcd_pos_of_eulerLotka_root (hk : ∀ s, 0 ≤ k s) (hk0 : k 0 ≠ 1) {ρ : ℝ}
    (hEL : HasSum (fun s => k s * (ρ ^ s)⁻¹) 1) : 0 < Nat.setGcd {s | 0 < k s} := by
  obtain ⟨s, hs0, hks⟩ := exists_pos_of_eulerLotka_root hk hk0 hEL
  exact Nat.pos_of_ne_zero fun h => hs0 (Nat.setGcd_eq_zero_iff.mp h hks)

/-- Every complex root of the discrete Euler-Lotka equation has modulus at most the positive
root `ρ`, provided some positive age is fertile. -/
theorem norm_le_of_eulerLotka_complex_root (hk : ∀ s, 0 ≤ k s) (hs : ∃ s ≠ 0, 0 < k s) {ρ : ℝ}
    (hρ : 0 < ρ) (hEL : HasSum (fun s => k s * (ρ ^ s)⁻¹) 1) {z : ℂ}
    (hz : HasSum (fun s => (k s : ℂ) * (z ^ s)⁻¹) 1) : ‖z‖ ≤ ρ := by
  by_contra hlt
  push Not at hlt
  have hnorm : ∀ s, ‖(k s : ℂ) * (z ^ s)⁻¹‖ = k s * (‖z‖ ^ s)⁻¹ := fun s => by
    rw [norm_mul, Complex.norm_of_nonneg (hk s), norm_inv, norm_pow]
  have hsum : Summable fun s => ‖(k s : ℂ) * (z ^ s)⁻¹‖ := by
    simpa only [hnorm] using summable_mul_inv_pow_of_le hρ hlt.le hEL.summable
  have h1 : (1 : ℝ) ≤ ∑' s, k s * (‖z‖ ^ s)⁻¹ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖∑' s, (k s : ℂ) * (z ^ s)⁻¹‖ := by rw [hz.tsum_eq]
      _ ≤ ∑' s, ‖(k s : ℂ) * (z ^ s)⁻¹‖ := norm_tsum_le_tsum_norm hsum
      _ = ∑' s, k s * (‖z‖ ^ s)⁻¹ := by simp only [hnorm]
  have hlt' := strictAntiOn_tsum_mul_inv_pow hk hs hρ hEL.summable
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hlt.le) hlt
  dsimp only at hlt'
  rw [hEL.tsum_eq] at hlt'
  exact not_lt_of_ge h1 hlt'

open scoped ComplexOrder in
/-- A complex root `z` of the discrete Euler-Lotka equation of modulus `ρ` satisfies
`z ^ d = ρ ^ d`, where `d = Nat.setGcd {s | 0 < k s}` is the gcd of the fertile ages. -/
theorem pow_setGcd_eq_of_eulerLotka_complex_root (hk : ∀ s, 0 ≤ k s) {ρ : ℝ}
    (hEL : HasSum (fun s => k s * (ρ ^ s)⁻¹) 1) {z : ℂ}
    (hz : HasSum (fun s => (k s : ℂ) * (z ^ s)⁻¹) 1) (hnorm : ‖z‖ = ρ) :
    z ^ Nat.setGcd {s | 0 < k s} = (ρ : ℂ) ^ Nat.setGcd {s | 0 < k s} := by
  rcases lt_trichotomy ρ 0 with hρ | rfl | hρ
  · exact absurd (hnorm ▸ norm_nonneg z) (not_le.mpr hρ)
  · rw [norm_eq_zero.mp hnorm, Complex.ofReal_zero]
  · have hre : HasSum (fun s => k s * ((z ^ s)⁻¹).re) 1 := by
      simpa only [Complex.re_ofReal_mul, Complex.one_re] using Complex.hasSum_re hz
    have hdiff : HasSum (fun s => k s * ((ρ ^ s)⁻¹ - ((z ^ s)⁻¹).re)) 0 := by
      simpa only [mul_sub, sub_self] using hEL.sub hre
    have hnonneg : ∀ s, 0 ≤ k s * ((ρ ^ s)⁻¹ - ((z ^ s)⁻¹).re) := fun s => by
      refine mul_nonneg (hk s) (sub_nonneg.mpr ?_)
      calc ((z ^ s)⁻¹).re ≤ ‖(z ^ s)⁻¹‖ := Complex.re_le_norm _
        _ = (ρ ^ s)⁻¹ := by rw [norm_inv, norm_pow, hnorm]
    have hzero : ∀ s, k s * ((ρ ^ s)⁻¹ - ((z ^ s)⁻¹).re) = 0 :=
      congrFun ((hasSum_zero_iff_of_nonneg hnonneg).mp hdiff)
    have hdiv : ∀ s ∈ {s | 0 < k s}, (z / (ρ : ℂ)) ^ s = 1 := fun s hs => by
      have hre_eq : ((z ^ s)⁻¹).re = ‖(z ^ s)⁻¹‖ := by
        have hsub : (ρ ^ s)⁻¹ - ((z ^ s)⁻¹).re = 0 :=
          (mul_eq_zero.mp (hzero s)).resolve_left (ne_of_gt hs)
        rw [norm_inv, norm_pow, hnorm]
        exact (sub_eq_zero.mp hsub).symm
      have hinv : (z ^ s)⁻¹ = ((ρ : ℂ) ^ s)⁻¹ := by
        simpa only [norm_inv, norm_pow, hnorm, Complex.ofReal_inv, Complex.ofReal_pow] using
          Complex.eq_coe_norm_of_nonneg (Complex.re_eq_norm.mp hre_eq)
      rw [div_pow, inv_inj.mp hinv, div_self (pow_ne_zero s (Complex.ofReal_ne_zero.mpr hρ.ne'))]
    have hd := Nat.pow_setGcd_eq_one_iff.mpr hdiv
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ.ne'))] at hd
    exact hd

/-- Every `z : ℂ` with `z ^ d = ρ ^ d`, where `d = Nat.setGcd {s | 0 < k s}` is the gcd of the
fertile ages, is a complex root of the discrete Euler-Lotka equation. -/
theorem hasSum_eulerLotka_complex_of_pow_eq (hk : ∀ s, 0 ≤ k s) {ρ : ℝ}
    (hEL : HasSum (fun s => k s * (ρ ^ s)⁻¹) 1) {z : ℂ}
    (hz : z ^ Nat.setGcd {s | 0 < k s} = (ρ : ℂ) ^ Nat.setGcd {s | 0 < k s}) :
    HasSum (fun s => (k s : ℂ) * (z ^ s)⁻¹) 1 := by
  have hρC : HasSum (fun s => (k s : ℂ) * ((ρ : ℂ) ^ s)⁻¹) 1 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_one]
      using Complex.hasSum_ofReal.mpr hEL
  have hfun :
      (fun s => (k s : ℂ) * ((ρ : ℂ) ^ s)⁻¹) = (fun s => (k s : ℂ) * (z ^ s)⁻¹) := by
    funext s
    by_cases hs : 0 < k s
    · obtain ⟨m, hm⟩ := Nat.setGcd_dvd_of_mem (s := {s | 0 < k s}) hs
      rw [hm, pow_mul, pow_mul, hz]
    · have hks : k s = 0 := le_antisymm (not_lt.mp hs) (hk s)
      simp [hks]
  rwa [← hfun]

/-- **Complex roots of the discrete Euler-Lotka equation.** Every complex root `z` lies in the
closed disc `‖z‖ ≤ ρ`; those on the boundary circle `‖z‖ = ρ` are exactly the solutions of
`z ^ d = ρ ^ d`, where `d = Nat.setGcd {s | 0 < k s}` is the gcd of the fertile ages; and every
such `z` is a root. -/
theorem eulerLotka_complex_roots (hk : ∀ s, 0 ≤ k s) (hk0 : k 0 = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hEL : HasSum (fun s => k s * (ρ ^ s)⁻¹) 1) :
    (∀ z : ℂ, HasSum (fun s => (k s : ℂ) * (z ^ s)⁻¹) 1 →
        ‖z‖ ≤ ρ ∧
          (‖z‖ = ρ ↔
            z ^ Nat.setGcd {s | 0 < k s} = (ρ : ℂ) ^ Nat.setGcd {s | 0 < k s})) ∧
      ∀ z : ℂ, z ^ Nat.setGcd {s | 0 < k s} = (ρ : ℂ) ^ Nat.setGcd {s | 0 < k s} →
        HasSum (fun s => (k s : ℂ) * (z ^ s)⁻¹) 1 := by
  have hs := exists_pos_of_eulerLotka_root hk (by simp [hk0]) hEL
  refine ⟨fun z hz => ⟨norm_le_of_eulerLotka_complex_root hk hs hρ hEL hz,
    ⟨pow_setGcd_eq_of_eulerLotka_complex_root hk hEL hz, fun hpow => ?_⟩⟩,
    fun z hz => hasSum_eulerLotka_complex_of_pow_eq hk hEL hz⟩
  have hd : Nat.setGcd {s | 0 < k s} ≠ 0 :=
    (setGcd_pos_of_eulerLotka_root hk (by simp [hk0]) hEL).ne'
  have hnorm : ‖z‖ ^ Nat.setGcd {s | 0 < k s} = ρ ^ Nat.setGcd {s | 0 < k s} := by
    simpa only [norm_pow, Complex.norm_of_nonneg hρ.le] using congrArg norm hpow
  exact (pow_left_inj₀ (norm_nonneg z) hρ.le hd).mp hnorm

end ComplexRoots

section Aperiodic

/-- In the aperiodic case (`Nat.setGcd {s | 0 < k s} = 1`), the positive root `ρ` strictly
dominates every other complex root: if `z ≠ ρ` is a root, then `‖z‖ < ρ`. -/
theorem norm_lt_of_eulerLotka_complex_root_ne (hk : ∀ s, 0 ≤ k s)
    (hd : Nat.setGcd {s | 0 < k s} = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hEL : HasSum (fun s => k s * (ρ ^ s)⁻¹) 1) {z : ℂ}
    (hz : HasSum (fun s => (k s : ℂ) * (z ^ s)⁻¹) 1) (hne : z ≠ ρ) : ‖z‖ < ρ := by
  obtain ⟨s, hks, hs0⟩ := Nat.exists_ne_zero_of_setGcd_ne_zero (hd ▸ one_ne_zero)
  have hle := norm_le_of_eulerLotka_complex_root hk ⟨s, hs0, hks⟩ hρ hEL hz
  refine lt_of_le_of_ne hle fun hnorm => hne ?_
  simpa only [hd, pow_one] using pow_setGcd_eq_of_eulerLotka_complex_root hk hEL hz hnorm

/-- In the aperiodic case (`Nat.setGcd {s | 0 < k s} = 1`), `ρ` is the unique complex root of
the discrete Euler-Lotka equation of modulus at least `ρ`. -/
theorem existsUnique_eulerLotka_complex_root_le_norm (hk : ∀ s, 0 ≤ k s)
    (hd : Nat.setGcd {s | 0 < k s} = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hEL : HasSum (fun s => k s * (ρ ^ s)⁻¹) 1) :
    ∃! z : ℂ, ρ ≤ ‖z‖ ∧ HasSum (fun s => (k s : ℂ) * (z ^ s)⁻¹) 1 := by
  refine ⟨ρ, ⟨by rw [Complex.norm_of_nonneg hρ.le],
    hasSum_eulerLotka_complex_of_pow_eq hk hEL rfl⟩, fun z ⟨hle, hz⟩ => ?_⟩
  by_contra hne
  exact not_lt_of_ge hle (norm_lt_of_eulerLotka_complex_root_ne hk hd hρ hEL hz hne)

/-- The positive root `ρ` is the unique complex root of the discrete Euler-Lotka equation of
modulus `ρ` if and only if the fertile ages are aperiodic (`Nat.setGcd {s | 0 < k s} = 1`). -/
theorem setGcd_eq_one_iff_unique_eulerLotka_complex_root (hk : ∀ s, 0 ≤ k s) {ρ : ℝ} (hρ : 0 < ρ)
    (hEL : HasSum (fun s => k s * (ρ ^ s)⁻¹) 1) :
    Nat.setGcd {s | 0 < k s} = 1 ↔
      ∀ z : ℂ, HasSum (fun s => (k s : ℂ) * (z ^ s)⁻¹) 1 → ‖z‖ = ρ → z = ρ := by
  refine ⟨fun hd z hz hnorm => ?_, fun huniq => ?_⟩
  · simpa only [hd, pow_one] using pow_setGcd_eq_of_eulerLotka_complex_root hk hEL hz hnorm
  · set d := Nat.setGcd {s | 0 < k s}
    by_cases hd : d = 0
    · have hpow : (-(ρ : ℂ)) ^ d = (ρ : ℂ) ^ d := by simp [hd]
      have hz := hasSum_eulerLotka_complex_of_pow_eq hk hEL hpow
      have hnorm : ‖-(ρ : ℂ)‖ = ρ := by rw [norm_neg, Complex.norm_of_nonneg hρ.le]
      have hneg := huniq (-(ρ : ℂ)) hz hnorm
      exact absurd (Complex.ofReal_eq_zero.mp (CharZero.neg_eq_self_iff.mp hneg)) hρ.ne'
    · have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / d)) d :=
        Complex.isPrimitiveRoot_exp d hd
      let z : ℂ := (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I / d)
      have hpow : z ^ d = (ρ : ℂ) ^ d := by rw [mul_pow, hζ.pow_eq_one, mul_one]
      have hz := hasSum_eulerLotka_complex_of_pow_eq hk hEL hpow
      have hnorm : ‖z‖ = ρ := by
        rw [norm_mul, hζ.norm'_eq_one hd, mul_one, Complex.norm_of_nonneg hρ.le]
      have hzeq : (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I / d) = (ρ : ℂ) * 1 := by
        simpa only [mul_one] using huniq z hz hnorm
      have hζ1 : Complex.exp (2 * Real.pi * Complex.I / d) = 1 :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne') hzeq
      exact Nat.dvd_one.mp (hζ.dvd_of_pow_eq_one 1 (by simpa only [pow_one] using hζ1))

end Aperiodic

end

section Checks

/- Concrete sharpness checks for the kept hypotheses. -/

/-- The aperiodicity hypothesis `Nat.setGcd {s | 0 < k s} = 1` cannot be dropped for strict
dominance: for `k 2 = 1` (and `0` elsewhere), `ρ = 1` and `d = 2`, and `z = -1 ≠ 1` is a complex
root of modulus `1 = ρ`. -/
example :
    let k : ℕ → ℝ := fun s => if s = 2 then 1 else 0
    (∀ s, 0 ≤ k s) ∧ k 0 = 0 ∧ HasSum (fun s => k s * ((1 : ℝ) ^ s)⁻¹) 1 ∧
      Nat.setGcd {s | 0 < k s} = 2 ∧
      HasSum (fun s => (k s : ℂ) * ((-1 : ℂ) ^ s)⁻¹) 1 ∧
      (-1 : ℂ) ≠ (1 : ℂ) ∧ ‖(-1 : ℂ)‖ = 1 := by
  intro k
  have hsupp : {s | 0 < k s} = {2} := by
    ext s
    by_cases hs : s = 2 <;> simp [k, hs]
  refine ⟨fun s => by by_cases hs : s = 2 <;> simp [k, hs], by simp [k], ?_, ?_, ?_,
    by norm_num, by simp⟩
  · simpa [k] using (hasSum_ite_eq 2 (1 : ℝ))
  · rw [hsupp]
    exact Nat.dvd_antisymm (Nat.setGcd_dvd_of_mem rfl)
      (Nat.dvd_setGcd_iff.mpr fun m hm => (Set.mem_singleton_iff.mp hm) ▸ dvd_rfl)
  · convert hasSum_ite_eq 2 (1 : ℂ) using 1
    ext s
    by_cases hs : s = 2 <;> simp [k, hs]

/-- The hypothesis `k 0 = 0` (or `k 0 ≠ 1`) cannot be dropped in `eulerLotka_complex_roots`:
for `k 0 = 1` (and `0` elsewhere), `ρ = 1` is a positive root, yet `z = 2` is a complex root
with `‖z‖ > ρ`. -/
example :
    let k : ℕ → ℝ := fun s => if s = 0 then 1 else 0
    (∀ s, 0 ≤ k s) ∧ HasSum (fun s => k s * ((1 : ℝ) ^ s)⁻¹) 1 ∧
      HasSum (fun s => (k s : ℂ) * ((2 : ℂ) ^ s)⁻¹) 1 ∧ (1 : ℝ) < ‖(2 : ℂ)‖ := by
  intro k
  refine ⟨fun s => by by_cases hs : s = 0 <;> simp [k, hs], ?_, ?_, by norm_num⟩
  · simpa [k] using (hasSum_ite_eq 0 (1 : ℝ))
  · convert hasSum_ite_eq 0 (1 : ℂ) using 1
    ext s
    by_cases hs : s = 0 <;> simp [k, hs]

/-- Nonnegativity `∀ s, 0 ≤ k s` cannot be dropped in `eulerLotka_complex_roots`: for `k 1 = -1`,
`k 2 = 2` (and `0` elsewhere), `k 0 = 0` and `ρ = 1` is a positive root, yet `z = -2` is a
complex root with `‖z‖ = 2 > 1 = ρ`. -/
example :
    let k : ℕ → ℝ := fun s => if s = 1 then -1 else if s = 2 then 2 else 0
    k 0 = 0 ∧ HasSum (fun s => k s * ((1 : ℝ) ^ s)⁻¹) 1 ∧
      HasSum (fun s => (k s : ℂ) * ((-2 : ℂ) ^ s)⁻¹) 1 ∧ (1 : ℝ) < ‖(-2 : ℂ)‖ := by
  intro k
  refine ⟨by simp [k], ?_, ?_, by norm_num⟩
  · have h : HasSum (fun s => k s * ((1 : ℝ) ^ s)⁻¹)
        (∑ s ∈ ({1, 2} : Finset ℕ), k s * ((1 : ℝ) ^ s)⁻¹) :=
      hasSum_sum_of_ne_finset_zero fun s hs => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        simp [k, hs.left, hs.right]
    have hsum : ∑ s ∈ ({1, 2} : Finset ℕ), k s * ((1 : ℝ) ^ s)⁻¹ = 1 := by
      norm_num [k]
    rwa [hsum] at h
  · have h : HasSum (fun s => (k s : ℂ) * ((-2 : ℂ) ^ s)⁻¹)
        (∑ s ∈ ({1, 2} : Finset ℕ), (k s : ℂ) * ((-2 : ℂ) ^ s)⁻¹) :=
      hasSum_sum_of_ne_finset_zero fun s hs => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        simp [k, hs.left, hs.right]
    have hsum : ∑ s ∈ ({1, 2} : Finset ℕ), (k s : ℂ) * ((-2 : ℂ) ^ s)⁻¹ = 1 := by
      norm_num [k]
    rwa [hsum] at h

/-- Positivity `0 < ρ` cannot be dropped in `eulerLotka_complex_roots`: for `k 2 = 4` (and `0`
elsewhere), `ρ = -2` is a real root, yet `z = 2` is a complex root with `‖z‖ > ρ`. -/
example :
    let k : ℕ → ℝ := fun s => if s = 2 then 4 else 0
    (∀ s, 0 ≤ k s) ∧ k 0 = 0 ∧ HasSum (fun s => k s * ((-2 : ℝ) ^ s)⁻¹) 1 ∧
      HasSum (fun s => (k s : ℂ) * ((2 : ℂ) ^ s)⁻¹) 1 ∧ (-2 : ℝ) < ‖(2 : ℂ)‖ := by
  intro k
  refine ⟨fun s => by by_cases hs : s = 2 <;> simp [k, hs], by simp [k], ?_, ?_, by norm_num⟩
  · convert hasSum_ite_eq 2 (1 : ℝ) using 1
    ext s
    by_cases hs : s = 2 <;> norm_num [k, hs]
  · convert hasSum_ite_eq 2 (1 : ℂ) using 1
    ext s
    by_cases hs : s = 2 <;> norm_num [k, hs]

end Checks

end TauCeti
