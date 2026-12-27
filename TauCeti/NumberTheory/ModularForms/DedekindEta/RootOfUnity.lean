/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.NumberTheory.DedekindSum
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Complex.RootsOfUnity.LogOneSub
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.DedekindSum

/-!
# The Euler product near a root of unity and the Dedekind phase

Let `ζ` be a primitive `m`-th root of unity and let `q = ζ exp (-ε / m)` tend radially to `ζ` as
`ε → 0⁺`. The Euler product `(q; q)_∞ = ∏_{n ≥ 1} (1 - qⁿ)` then satisfies

`(q; q)_∞ = χ⁻¹ (2π / ε)^(1/2) exp (-π² / (6 m ε) + ε / (24 m)) (1 + O(exp (-4π² / (m ε))))`,

so after the exponential and the square root are removed the error is flat to every order. The
constant `χ` is the **Dedekind phase**

`χ = m^(-1/2) exp ((1/m) ∑_{r < m} r Log (1 - ζ ^ r))`,

defined with the principal logarithm `Log` and the positive square root, so that no root has to be
chosen. For `ζ = exp (2π i a / m)` with `a` prime to `m` it is `exp (π i s(a, m))`, where
`s(a, m)` is the Dedekind sum `TauCeti.dedekindSum`. In particular it has modulus one. The phase
normalises the radial expansions of `q`-series whose denominators are Euler products, such as
Nahm sums at roots of unity.

The phase need not be the root of unity `exp (2π i (m - 1) (m - 2) a / (24 m))`: at `a = 2`,
`m = 5` the Dedekind sum vanishes, so `χ = 1`, while that root is `exp (2π i / 5)`.

## Main definitions

* `TauCeti.dedekindPhase m ζ`: the Dedekind phase `χ` of `ζ`.

## Main results

* `TauCeti.sum_mul_log_one_sub_exp_pow`: for `ζ = exp (2π i a / m)`,
  `∑_{r < m} r Log (1 - ζ ^ r) = (m / 2) log m + π m s(a, m) i`.
* `TauCeti.dedekindPhase_exp`: `χ = exp (π i s(a, m))` for `ζ = exp (2π i a / m)`.
* `IsPrimitiveRoot.norm_dedekindPhase`: `‖χ‖ = 1`.
* `TauCeti.tprod_one_sub_exp_mul_pow_eq`: the exact transformation formula for `(q; q)_∞`, whose
  last factor is the Euler product at `exp (-2π i u / m) exp (-4π² / (m ε))`, with
  `a u ≡ 1 mod m`.
* `IsPrimitiveRoot.norm_dedekindPhase_mul_tprod_sub_one_le`,
  `IsPrimitiveRoot.isBigO_dedekindPhase_mul_tprod_sub_one`: after normalisation the Euler product
  is `1 + O(exp (-4π² / (m ε)))`, hence `1 + O(ε ^ k)` for every `k`.

## Implementation notes

The weighted logarithms are computed separately: their real parts sum to `(m / 2) log m`
(`IsPrimitiveRoot.sum_mul_log_norm_one_sub_pow`) and their imaginary parts to `π m s(a, m)`. The
transformation formula is Dedekind's functional equation `TauCeti.ModularForm.eta_smul_of_c_pos`
for `γ = (-u -v; m -a)`, with `a u + m v = 1`, at `τ = a / m + i ε / (2π m)`. Then
`m τ - a = i ε / (2π)` and `γ τ = -u / m + 2π i / (m ε)`.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238; arXiv:1812.07690, equation (23).
* C. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023); arXiv:1712.04887, equations (48)–(49).
* T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, 2nd ed., GTM 41,
  Theorem 3.4.
-/

public section

open Complex Filter Finset Asymptotics
open scoped Real Topology ModularForm UpperHalfPlane MatrixGroups

namespace TauCeti

/-- The **Dedekind phase** `χ = m^(-1/2) exp ((1/m) ∑_{r < m} r Log (1 - ζ ^ r))` of `ζ`, with the
principal logarithm and the positive square root. For a primitive `m`-th root of unity it has
modulus one (`IsPrimitiveRoot.norm_dedekindPhase`); for `ζ = exp (2π i a / m)` it is
`exp (π i s(a, m))` (`TauCeti.dedekindPhase_exp`). -/
noncomputable def dedekindPhase (m : ℕ) (ζ : ℂ) : ℂ :=
  (√(m : ℝ) : ℂ)⁻¹ * cexp ((∑ r ∈ range m, (r : ℂ) * log (1 - ζ ^ r)) / m)

/-- The defining formula of the Dedekind phase. -/
theorem dedekindPhase_def (m : ℕ) (ζ : ℂ) :
    dedekindPhase m ζ = (√(m : ℝ) : ℂ)⁻¹ * cexp ((∑ r ∈ range m, (r : ℂ) * log (1 - ζ ^ r)) / m) :=
  (rfl)

/-- At `m = 1` the sum in the exponent is empty after its zero term, so the phase is `1`. -/
@[simp]
theorem dedekindPhase_one (ζ : ℂ) : dedekindPhase 1 ζ = 1 := by
  simp [dedekindPhase_def]

/-- For a primitive `m`-th root of unity `ζ` with `m ≠ 0`, the Dedekind phase has modulus one: the
real part of its exponent is `(1/2) log m`. -/
theorem _root_.IsPrimitiveRoot.norm_dedekindPhase {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m)
    (hm : m ≠ 0) : ‖dedekindPhase m ζ‖ = 1 := by
  have hre : (∑ r ∈ range m, (r : ℂ) * log (1 - ζ ^ r)).re = m * Real.log m / 2 := by
    rw [re_sum, ← hζ.sum_mul_log_norm_one_sub_pow]
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [mul_re, natCast_re, natCast_im, log_re, zero_mul, sub_zero]
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  rw [dedekindPhase_def, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_exp, div_natCast_re, hre, show (m : ℝ) * Real.log m / 2 / m = Real.log m / 2 by
      field_simp, Real.exp_half, Real.exp_log hm', inv_mul_cancel₀ (Real.sqrt_pos.2 hm').ne']

/-- The Dedekind phase of a primitive `m`-th root of unity with `m ≠ 0` is not zero. -/
theorem _root_.IsPrimitiveRoot.dedekindPhase_ne_zero {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m)
    (hm : m ≠ 0) : dedekindPhase m ζ ≠ 0 := by
  rw [← norm_ne_zero_iff, hζ.norm_dedekindPhase hm]
  exact one_ne_zero

/-- For `a` prime to `m`, `π m s(a, m) = ∑_{r < m} r π (⟨a r / m⟩ - 1/2)`: the Dedekind sum as a
real sum over `range m`, whose zero term vanishes. -/
private theorem pi_mul_mul_dedekindSum_eq_sum {a : ℤ} {m : ℕ} (ha : IsCoprime a m) :
    (π * m * dedekindSum a m : ℝ) =
      ∑ r ∈ range m, r * (π * (Int.fract ((a * r : ℤ) / m : ℝ) - 1 / 2)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [ha.dedekindSum_eq, Rat.cast_sum, mul_sum]
  rw [← sum_subset (s₁ := Ioo 0 m) (fun r hr ↦ mem_range.2 (mem_Ioo.1 hr).2)
    (fun r _ hr ↦ by
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · exact absurd (mem_Ioo.2 ⟨Nat.pos_of_ne_zero hr0, by simp_all⟩) hr)]
  refine sum_nbij' Int.toNat (↑) (fun r hr ↦ ?_) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    (fun r _ ↦ by simp) (fun r hr ↦ ?_)
  · simp only [mem_Ioo] at hr ⊢
    omega
  · simp only [mem_Ioo] at hr ⊢
    omega
  · have : 0 ≤ r := (mem_Ioo.1 hr).1.le
    simp [this]
  · have : 0 ≤ r := (mem_Ioo.1 hr).1.le
    have hr' : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg this
    have hr'' : ((r.toNat : ℕ) : ℝ) = r := by exact_mod_cast hr'
    rw [hr']
    push_cast
    rw [hr'']
    field_simp

/-- The weighted principal logarithms at `ζ = exp (2π i a / m)`, for `a` prime to `m`:
`∑_{r < m} r Log (1 - ζ ^ r) = (m / 2) log m + π m s(a, m) i`. -/
theorem sum_mul_log_one_sub_exp_pow {a : ℤ} {m : ℕ} (ha : IsCoprime a m) :
    ∑ r ∈ range m, (r : ℂ) * log (1 - cexp (2 * π * I * a / m) ^ r) =
      (m * Real.log m / 2 : ℝ) + (π * m * dedekindSum a m : ℝ) * I := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hprim : IsPrimitiveRoot (cexp (2 * π * I * a / m)) m := by
    have h := (isPrimitiveRoot_exp m hm).zpow_of_gcd_eq_one a (Int.isCoprime_iff_gcd_eq_one.1 ha)
    rwa [← exp_intCast_mul, show (a : ℂ) * (2 * π * I / m) = 2 * π * I * a / m by ring] at h
  -- The fractional part of `a r / m` is not zero for `0 < r < m`.
  have hfract (r : ℕ) (hr0 : r ≠ 0) (hrm : r < m) : Int.fract ((a * r : ℤ) / m : ℝ) ≠ 0 := by
    rw [Ne, Int.fract_eq_zero_iff]
    rintro ⟨z, hz⟩
    have hdr : a * r = m * z := by
      rw [eq_div_iff hm'] at hz
      exact_mod_cast hz.symm.trans (mul_comm _ _)
    have hdvd : (m : ℤ) ∣ r := ha.symm.dvd_of_dvd_mul_left ⟨z, hdr⟩
    exact (Int.le_of_dvd (by omega) hdvd).not_gt (by exact_mod_cast hrm)
  -- Each nonzero term has argument `π (⟨a r / m⟩ - 1/2)`.
  have harg (r : ℕ) (hr : r ∈ range m) : (r : ℝ) * arg (1 - cexp (2 * π * I * a / m) ^ r) =
      r * (π * (Int.fract ((a * r : ℤ) / m : ℝ) - 1 / 2)) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    rw [← exp_natCast_mul, show (r : ℂ) * (2 * π * I * a / m) =
        2 * π * I * (((a * r : ℤ) / m : ℝ) : ℂ) by push_cast; ring,
      arg_one_sub_exp_two_pi_mul_I (hfract r hr0 (mem_range.1 hr))]
  apply Complex.ext
  · simp only [re_sum, mul_re, natCast_re, natCast_im, log_re, add_re, ofReal_re, ofReal_im,
      I_re, I_im, zero_mul, mul_zero, mul_one, sub_zero, add_zero]
    rw [← hprim.sum_mul_log_norm_one_sub_pow]
  · simp only [im_sum, mul_im, natCast_re, natCast_im, log_im, add_im, ofReal_im, ofReal_re,
      I_re, I_im, zero_mul, mul_zero, mul_one, add_zero, zero_add]
    rw [pi_mul_mul_dedekindSum_eq_sum ha]
    exact sum_congr rfl harg

/-- **The Dedekind phase as a Dedekind sum.** For `a` prime to `m ≠ 0` and
`ζ = exp (2π i a / m)`, the Dedekind phase is `exp (π i s(a, m))`. -/
theorem dedekindPhase_exp {a : ℤ} {m : ℕ} (hm : m ≠ 0) (ha : IsCoprime a m) :
    dedekindPhase m (cexp (2 * π * I * a / m)) = cexp (π * I * dedekindSum a m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hsqrt : (√(m : ℝ) : ℂ) = cexp (Real.log m / 2 : ℝ) := by
    rw [← ofReal_exp, Real.exp_half, Real.exp_log hm']
  rw [dedekindPhase_def, sum_mul_log_one_sub_exp_pow ha, hsqrt, ← exp_neg, ← exp_add]
  congr 1
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  push_cast
  field_simp
  ring

/-- Dedekind's functional equation for `γ = (-u -v; m -a)` at `τ = a / m + i ε / (2π m)`, where
`a u + m v = 1`: then `m τ - a = i ε / (2π)` and `γ τ = -u / m + 2π i / (m ε)`. -/
private theorem eta_neg_div_add_mul_I {a u v : ℤ} {m : ℕ} (hm : m ≠ 0) (hv : a * u + m * v = 1)
    {ε : ℝ} (hε : 0 < ε) :
    η (-u / m + 2 * π / (m * ε) * I) =
      cexp (π * I * ((-u + -a) / (12 * m) - -(dedekindSum a m : ℂ) - 1 / 4)) *
        ((√(ε / (2 * π)) : ℂ) * cexp (π * I / 4)) * η (a / m + ε / (2 * π * m) * I) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hεC : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hvC : (a : ℂ) * u + m * v = 1 := by exact_mod_cast hv
  let γ : SL(2, ℤ) := ⟨!![-u, -v; m, -a], by simp [Matrix.det_fin_two]; linarith⟩
  let τ : ℍ := ⟨a / m + ((ε / (2 * π * m) : ℝ) : ℂ) * I, by
    simpa [-ofReal_div] using div_pos hε (by positivity : (0 : ℝ) < 2 * π * m)⟩
  have hτ : (τ : ℂ) = a / m + ε / (2 * π * m) * I := by
    rw [← ofReal_natCast, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul, ← ofReal_div]; rfl
  have hden : (m : ℂ) * (a / m + ε / (2 * π * m) * I) + -a = ((ε / (2 * π) : ℝ) : ℂ) * I := by
    push_cast
    field_simp
    ring
  have hγτ : ((γ • τ : ℍ) : ℂ) = -u / m + 2 * π / (m * ε) * I := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [γ, hτ]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast, Int.cast_neg,
      Int.cast_natCast, ofReal_neg, ofReal_intCast, ofReal_natCast]
    rw [hden, div_eq_iff (mul_ne_zero (ofReal_ne_zero.2 (by positivity)) I_ne_zero)]
    push_cast
    field_simp
    linear_combination (-2 * π : ℂ) * hvC + (-2 * π : ℂ) * I_sq
  have h := ModularForm.eta_smul_of_c_pos γ (by simp [γ]; omega) τ
  rw [hγτ] at h
  simp only [γ] at h
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, dedekindSum_neg, Rat.cast_neg, Int.cast_neg,
    Int.cast_natCast, hτ, hden] at h
  rw [h, sqrt_ofReal_mul (by positivity), sqrt_ofReal_of_nonneg (by positivity), sqrt_I_eq_exp]

/-- The exponents in `eta_neg_div_add_mul_I` combine to `ε / (24 m) - π² / (6 m ε) - π i s`. -/
private theorem exp_mul_exp_pi_mul_I_eq {a u : ℤ} {m : ℕ} {ε : ℝ} (hm : (m : ℂ) ≠ 0)
    (hε : (ε : ℂ) ≠ 0) (s : ℂ) :
    cexp (2 * π * I * (-u / m + 2 * π / (m * ε) * I) / 24) * cexp (π * I * s) =
      cexp (ε / (24 * m) - π ^ 2 / (6 * m * ε)) *
        (cexp (π * I * ((-u + -a) / (12 * m) - -s - 1 / 4)) *
          cexp (π * I / 4) * cexp (2 * π * I * (a / m + ε / (2 * π * m) * I) / 24)) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [← exp_add]
  congr 1
  field_simp
  linear_combination (1152 * π ^ 2 - 288 * ε ^ 2 : ℂ) * I_sq

/-- **The Euler product near a root of unity.** Let `m ≠ 0`, `a u ≡ 1 mod m`, `ε > 0` and
`ζ = exp (2π i a / m)`. Then `q = ζ exp (-ε / m)` satisfies
`(q; q)_∞ = χ⁻¹ (2π / ε)^(1/2) exp (ε / (24 m) - π² / (6 m ε)) (q'; q')_∞`, where `χ` is the
Dedekind phase of `ζ` and `q' = exp (-2π i u / m) exp (-4π² / (m ε))`. -/
theorem tprod_one_sub_exp_mul_pow_eq {a u : ℤ} {m : ℕ} (hau : a * u ≡ 1 [ZMOD m]) {ε : ℝ}
    (hε : 0 < ε) :
    ∏' n : ℕ, (1 - (cexp (2 * π * I * a / m) * (Real.exp (-(ε / m)) : ℂ)) ^ (n + 1)) =
      (dedekindPhase m (cexp (2 * π * I * a / m)))⁻¹ *
        ((√(2 * π / ε) * Real.exp (ε / (24 * m) - π ^ 2 / (6 * m * ε)) : ℝ) : ℂ) *
        ∏' n : ℕ, (1 - (cexp (-(2 * π * I * u / m)) *
          (Real.exp (-(4 * π ^ 2 / (m * ε))) : ℂ)) ^ (n + 1)) := by
  -- At `m = 0` both sides are zero: the factors on the left and the phase on the right vanish.
  rcases eq_or_ne m 0 with rfl | hm
  · simp [dedekindPhase_def, tprod_of_exists_eq_zero]
  obtain ⟨v, hv⟩ : ∃ v : ℤ, a * u + m * v = 1 := by
    obtain ⟨k, hk⟩ := hau.dvd
    exact ⟨k, by linarith⟩
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hεC : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have h := eta_neg_div_add_mul_I hm hv hε
  have hq : cexp (2 * π * I * (a / m + ε / (2 * π * m) * I)) =
      cexp (2 * π * I * a / m) * (Real.exp (-(ε / m)) : ℂ) := by
    rw [ofReal_exp, ← exp_add]
    congr 1
    push_cast
    field_simp
    linear_combination (ε : ℂ) * I_sq
  have hq' : cexp (2 * π * I * (-u / m + 2 * π / (m * ε) * I)) =
      cexp (-(2 * π * I * u / m)) * (Real.exp (-(4 * π ^ 2 / (m * ε))) : ℂ) := by
    rw [ofReal_exp, ← exp_add]
    congr 1
    push_cast
    field_simp
    linear_combination (4 * π : ℂ) * I_sq
  rw [ModularForm.eta_eq_exp_mul_tprod, ModularForm.eta_eq_exp_mul_tprod, hq, hq'] at h
  rw [dedekindPhase_exp hm ⟨u, v, by linarith⟩, show √(2 * π / ε) = (√(ε / (2 * π)))⁻¹ by
    rw [← Real.sqrt_inv, inv_div]]
  generalize ∏' n : ℕ, (1 - (cexp (2 * π * I * a / m) * (Real.exp (-(ε / m)) : ℂ)) ^ (n + 1))
    = P at h ⊢
  generalize ∏' n : ℕ, (1 - (cexp (-(2 * π * I * u / m)) *
    (Real.exp (-(4 * π ^ 2 / (m * ε))) : ℂ)) ^ (n + 1)) = P' at h ⊢
  push_cast
  have hkey := exp_mul_exp_pi_mul_I_eq (a := a) (u := u) hmC hεC (dedekindSum a m : ℂ)
  have hr : (√(ε / (2 * π)) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have hX := exp_ne_zero (π * I * dedekindSum a m)
  have hA' := exp_ne_zero (2 * π * I * (-u / m + 2 * π / (m * ε) * I) / 24)
  -- Only the relations `h` and `hkey` between the exponentials are needed from here on.
  generalize cexp (π * I * dedekindSum a m) = X at h hkey hX ⊢
  generalize cexp (2 * π * I * (-u / m + 2 * π / (m * ε) * I) / 24) = A' at h hkey hA' ⊢
  generalize cexp (ε / (24 * m) - π ^ 2 / (6 * m * ε)) = eR at hkey ⊢
  generalize (√(ε / (2 * π)) : ℂ) = R at h hr ⊢
  generalize cexp (π * I * ((-u + -a) / (12 * m) - -(dedekindSum a m : ℂ) - 1 / 4)) = E at h hkey
  generalize cexp (π * I / 4) = c₄ at h hkey
  generalize cexp (2 * π * I * (a / m + ε / (2 * π * m) * I) / 24) = B at h hkey
  rw [show P' = _ / A' from eq_div_of_mul_eq hA' ((mul_comm _ _).trans h)]
  field_simp
  linear_combination P * hkey

/-- **The normalised Euler product near a primitive root of unity**, with an explicit error. Let
`ζ` be a primitive `m`-th root of unity and `δ = exp (-4π² / (m ε)) < 1/2`, which forces `m ≠ 0`
and `ε > 0`. Then
`χ (ε / (2π))^(1/2) exp (π² / (6 m ε) - ε / (24 m)) (q; q)_∞` differs from `1` by at most
`δ / (1 - 2 δ)`, where `q = ζ exp (-ε / m)` and `χ` is the Dedekind phase of `ζ`. -/
theorem _root_.IsPrimitiveRoot.norm_dedekindPhase_mul_tprod_sub_one_le {ζ : ℂ} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) {ε : ℝ} (hδ : 2 * Real.exp (-(4 * π ^ 2 / (m * ε))) < 1) :
    ‖dedekindPhase m ζ *
        ((√(ε / (2 * π)) * Real.exp (π ^ 2 / (6 * m * ε) - ε / (24 * m)) : ℝ) : ℂ) *
        ∏' n : ℕ, (1 - (ζ * (Real.exp (-(ε / m)) : ℂ)) ^ (n + 1)) - 1‖ ≤
      Real.exp (-(4 * π ^ 2 / (m * ε))) / (1 - 2 * Real.exp (-(4 * π ^ 2 / (m * ε)))) := by
  -- The bound `δ < 1/2` forces `m ε > 0`, hence `m ≠ 0` and `ε > 0`.
  have hmε : 0 < (m : ℝ) * ε := by
    by_contra hneg
    have h0 : 0 ≤ -(4 * π ^ 2 / (m * ε)) :=
      neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hneg))
    linarith [Real.one_le_exp h0]
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hmε
  have hε : 0 < ε := pos_of_mul_pos_right hmε (Nat.cast_nonneg m)
  obtain ⟨i, -, hi, rfl⟩ := (Complex.isPrimitiveRoot_iff ζ m hm).1 hζ
  obtain ⟨u, v, huv⟩ : IsCoprime (i : ℤ) m := Nat.isCoprime_iff_coprime.2 hi
  have hau : (i : ℤ) * u ≡ 1 [ZMOD m] := Int.modEq_iff_dvd.2 ⟨v, by linarith⟩
  have hexp : cexp (2 * π * I * (i / m)) = cexp (2 * π * I * ((i : ℤ) : ℂ) / m) := by
    push_cast
    ring_nf
  rw [hexp, tprod_one_sub_exp_mul_pow_eq hau hε]
  rw [← hexp]
  have hχ := hζ.dedekindPhase_ne_zero hm
  have hreal : ((√(ε / (2 * π)) * Real.exp (π ^ 2 / (6 * m * ε) - ε / (24 * m)) : ℝ) : ℂ) *
      ((√(2 * π / ε) * Real.exp (ε / (24 * m) - π ^ 2 / (6 * m * ε)) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, mul_mul_mul_comm, ← Real.sqrt_mul (by positivity), ← Real.exp_add,
      div_mul_div_comm, mul_comm ε, div_self (by positivity), Real.sqrt_one, one_mul,
      sub_add_sub_cancel', sub_self, Real.exp_zero, ofReal_one]
  have hnorm : ‖cexp (-(2 * π * I * u / m)) * (Real.exp (-(4 * π ^ 2 / (m * ε))) : ℂ)‖ =
      Real.exp (-(4 * π ^ 2 / (m * ε))) := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_exp,
      show (-(2 * π * I * u / m)).re = 0 by simp, Real.exp_zero, one_mul]
  calc _ = ‖∏' n : ℕ, (1 - (cexp (-(2 * π * I * u / m)) *
        (Real.exp (-(4 * π ^ 2 / (m * ε))) : ℂ)) ^ (n + 1) * 1) - 1‖ := by
        rw [← mul_assoc, ← mul_assoc, mul_assoc _ _ (dedekindPhase _ _)⁻¹,
          mul_comm _ (dedekindPhase _ _)⁻¹, ← mul_assoc, mul_inv_cancel₀ hχ, one_mul, hreal,
          one_mul]
        simp only [mul_one]
    _ ≤ _ := by
        have h := norm_tprod_one_sub_pow_mul_sub_one_le_div (by rwa [hnorm]) (norm_one (α := ℂ)).le
        rwa [hnorm] at h

/-- **The Euler product near a primitive root of unity is flat after normalisation.** For a
primitive `m`-th root of unity `ζ`, `q = ζ exp (-ε / m)` and every `k`,
`χ (ε / (2π))^(1/2) exp (π² / (6 m ε) - ε / (24 m)) (q; q)_∞ = 1 + O(ε ^ k)` as `ε → 0⁺`, where `χ`
is the Dedekind phase of `ζ`. Equivalently,
`(q; q)_∞ ∼ χ⁻¹ (2π / ε)^(1/2) exp (-π² / (6 m ε) + ε / (24 m))` to all orders. -/
theorem _root_.IsPrimitiveRoot.isBigO_dedekindPhase_mul_tprod_sub_one {ζ : ℂ} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) (k : ℕ) :
    (fun ε : ℝ ↦ dedekindPhase m ζ *
        ((√(ε / (2 * π)) * Real.exp (π ^ 2 / (6 * m * ε) - ε / (24 * m)) : ℝ) : ℂ) *
        ∏' n : ℕ, (1 - (ζ * (Real.exp (-(ε / m)) : ℂ)) ^ (n + 1)) - 1) =O[𝓝[>] 0]
      fun ε ↦ ε ^ k := by
  have hc : 0 < 4 * π ^ 2 / m := by
    have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    positivity
  have hform (ε : ℝ) : -(4 * π ^ 2 / m) * ε⁻¹ = -(4 * π ^ 2 / (m * ε)) := by
    rw [div_mul_eq_div_div, neg_mul, div_eq_mul_inv _ ε]
  -- `exp (-c / ε)` tends to zero faster than every power of `ε`.
  have hflat : (fun ε : ℝ ↦ Real.exp (-(4 * π ^ 2 / (m * ε)))) =O[𝓝[>] 0] fun ε ↦ ε ^ k := by
    refine ((isLittleO_exp_neg_mul_inv_pow_atTop hc k).comp_tendsto
      tendsto_inv_nhdsGT_zero).isBigO.congr' ?_ ?_
    · exact Eventually.of_forall fun ε ↦ by simp only [Function.comp_apply, hform]
    · exact Eventually.of_forall fun ε ↦ by simp
  have hlim : Tendsto (fun ε : ℝ ↦ Real.exp (-(4 * π ^ 2 / (m * ε)))) (𝓝[>] 0) (𝓝 0) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)).congr fun ε ↦ ?_
    simp only [Function.comp_apply, ← hform, neg_mul]
  refine (IsBigO.of_bound 2 ?_).trans hflat
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with ε hsmall
  have hpos := Real.exp_pos (-(4 * π ^ 2 / (m * ε)))
  refine (hζ.norm_dedekindPhase_mul_tprod_sub_one_le (by linarith)).trans ?_
  rw [Real.norm_of_nonneg hpos.le, div_le_iff₀ (by linarith)]
  nlinarith

/-! ### Checks -/

/-- At `a = 1`, `m = 3` the Dedekind sum is `s(1, 3) = 1/18`, so the phase is `exp (π i / 18)`. -/
example : dedekindPhase 3 (cexp (2 * π * I * (1 : ℤ) / (3 : ℕ))) = cexp (π * I / 18) := by
  rw [dedekindPhase_exp (by norm_num) isCoprime_one_left, dedekindSum_one_left (by norm_num)]
  congr 1
  push_cast
  ring

/-- At `a = 2`, `m = 5` the Dedekind sum vanishes, so the phase is `1`, while the root of unity
`exp (2π i (m - 1) (m - 2) a / (24 m)) = exp (2π i / 5)` is not `1`: the two normalisations of the
Euler product differ. -/
example : dedekindPhase 5 (cexp (2 * π * I * (2 : ℤ) / (5 : ℕ))) = 1 ∧
    cexp (2 * π * I * ((5 - 1) * (5 - 2) * 2 / (24 * 5))) ≠ 1 := by
  have hcop : IsCoprime (2 : ℤ) (5 : ℕ) := Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)
  have hs : dedekindSum 2 (5 : ℕ) = 0 := by
    have h := dedekindSum_add_dedekindSum (by norm_num) (by norm_num) hcop
    rw [dedekindSum_two_right] at h
    norm_num at h
    exact_mod_cast h
  refine ⟨by rw [dedekindPhase_exp (by norm_num) hcop, hs]; simp, ?_⟩
  have h := (isPrimitiveRoot_exp 5 (by norm_num)).ne_one (by norm_num)
  convert h using 2
  push_cast
  ring

/-- At `m = 1` the phase is `1` and the transformation formula is the inversion law
`(e^{-ε}; e^{-ε})_∞ = (2π / ε)^(1/2) exp (ε / 24 - π² / (6 ε)) (e^{-4π²/ε}; e^{-4π²/ε})_∞`. -/
example {ε : ℝ} (hε : 0 < ε) :
    ∏' n : ℕ, (1 - (Real.exp (-ε) : ℂ) ^ (n + 1)) =
      ((√(2 * π / ε) * Real.exp (ε / 24 - π ^ 2 / (6 * ε)) : ℝ) : ℂ) *
        ∏' n : ℕ, (1 - (Real.exp (-(4 * π ^ 2 / ε)) : ℂ) ^ (n + 1)) := by
  simpa using tprod_one_sub_exp_mul_pow_eq (a := 0) (u := 0) (m := 1) Int.modEq_one hε

end TauCeti
