/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Coulomb.Wave

import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Relations
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Contiguous

/-!
# Recurrence in `ℓ` and ladder relations for the Coulomb waves

Put `R_L = (1 + η²/L²)^{1/2}` and `S_L = L/ρ + η/L`. Each of the four Coulomb waves
`X ∈ {F, G, H⁺, H⁻}` of `TauCeti.Analysis.SpecialFunctions.Coulomb.Wave` satisfies the ladder
relations (DLMF 33.4.3 and 33.4.4, written at `ℓ + 1`)

`X'_{ℓ+1} = R_{ℓ+1} X_ℓ - S_{ℓ+1} X_{ℓ+1}` and `X'_ℓ = S_{ℓ+1} X_ℓ - R_{ℓ+1} X_{ℓ+1}`,

with the derivative in the radius `ρ`, and hence the three-term recurrence (DLMF 33.4.2)

`R_{ℓ+1} X_ℓ - (S_{ℓ+1} + S_{ℓ+2}) X_{ℓ+1} + R_{ℓ+2} X_{ℓ+2} = 0`.

The ladder relations hold at every radius `ρ ≠ 0` and the recurrence at every real `ρ`, for every
natural number `ℓ` and every real `η`.

## Main results

* `TauCeti.hasDerivAt_coulomb_ladder`: the two ladder relations for `F`, `G`, `H⁺` and `H⁻`.
* `TauCeti.coulomb_recurrence`: the three-term recurrence for `F`, `G`, `H⁺` and `H⁻`.

The use of contiguous relations of Tricomi's function for `H⁺` is adapted from
`DLMF/Coulomb/RhoEtaProperties.lean` in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>).

## References

* *NIST Digital Library of Mathematical Functions*, [§33.4](https://dlmf.nist.gov/33.4),
  equations 33.4.2–33.4.4.
* N. M. Temme, *Special Functions*, Wiley, 1996, §13.3, Example 4, p. 339.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped Real Nat ComplexConjugate

namespace TauCeti

/-! ### The ladder relations as a property of two functions -/

/-- The ladder relations at `ρ` between the waves `X` of order `ℓ` and `Y` of order `ℓ + 1`, with
coefficients `r = R_{ℓ+1}` and `s = S_{ℓ+1}`. -/
private def IsLadder (r s : ℝ) (X Y : ℝ → ℂ) (ρ : ℝ) : Prop :=
  HasDerivAt Y (r * X ρ - s * Y ρ) ρ ∧ HasDerivAt X (s * X ρ - r * Y ρ) ρ

private theorem IsLadder.conj {r s ρ : ℝ} {X Y : ℝ → ℂ} (h : IsLadder r s X Y ρ) :
    IsLadder r s (fun x => conj (X x)) (fun x => conj (Y x)) ρ :=
  ⟨(conjCLE.hasFDerivAt.comp_hasDerivAt ρ h.1).congr_deriv (by simp),
    (conjCLE.hasFDerivAt.comp_hasDerivAt ρ h.2).congr_deriv (by simp)⟩

private theorem IsLadder.average {r s ρ : ℝ} {X Y X' Y' : ℝ → ℂ} (h : IsLadder r s X Y ρ)
    (h' : IsLadder r s X' Y' ρ) :
    IsLadder r s (fun x => (X x + X' x) / 2) (fun x => (Y x + Y' x) / 2) ρ :=
  ⟨((h.1.add h'.1).div_const 2).congr_deriv (by ring),
    ((h.2.add h'.2).div_const 2).congr_deriv (by ring)⟩

private theorem IsLadder.congr {r s ρ : ℝ} {X Y X' Y' : ℝ → ℂ} (h : IsLadder r s X Y ρ)
    (hX : X' =ᶠ[𝓝 ρ] X) (hY : Y' =ᶠ[𝓝 ρ] Y) : IsLadder r s X' Y' ρ := by
  constructor
  · rw [hX.eq_of_nhds, hY.eq_of_nhds]
    exact h.1.congr_of_eventuallyEq hY
  · rw [hX.eq_of_nhds, hY.eq_of_nhds]
    exact h.2.congr_of_eventuallyEq hX

/-- Reflection of the radius, with a change of sign at each step of the order. -/
private theorem IsLadder.reflect {r s ρ : ℝ} {X Y : ℝ → ℂ} (h : IsLadder r s X Y (-ρ)) (c : ℂ) :
    IsLadder r (-s) (fun x => c * X (-x)) (fun x => -c * Y (-x)) ρ := by
  have h₁ := (h.1.scomp ρ (hasDerivAt_neg ρ)).const_mul (-c)
  have h₂ := (h.2.scomp ρ (hasDerivAt_neg ρ)).const_mul c
  constructor
  · refine h₁.congr_deriv ?_
    rw [neg_one_smul, ofReal_neg]
    ring
  · refine h₂.congr_deriv ?_
    rw [neg_one_smul, ofReal_neg]
    ring

/-! ### The ladder relations in the variable `z = -2iρ` -/

/-- The derivative of `z ^ n e^{-z/2} u(z)`. -/
private theorem hasDerivAt_pow_mul_exp_mul {u : ℂ → ℂ} {u' z : ℂ} (n : ℕ) (hz : z ≠ 0)
    (hu : HasDerivAt u u' z) :
    HasDerivAt (fun z => z ^ n * cexp (-z / 2) * u z)
      (z ^ n * cexp (-z / 2) * ((n / z - 1 / 2) * u z + u')) z := by
  have he : HasDerivAt (fun z : ℂ => cexp (-z / 2)) (cexp (-z / 2) * (-1 / 2)) z :=
    ((hasDerivAt_neg z).div_const 2).cexp
  refine (((hasDerivAt_pow n z).mul he).mul hu).congr_deriv ?_
  rcases n with _ | n
  · simp only [pow_zero, Nat.cast_zero, Pi.mul_apply]
    ring
  · simp only [Nat.add_sub_cancel, pow_succ, Pi.mul_apply]
    field_simp
    ring

/-- Let `u` and `v` be functions whose derivatives at `z = -2iρ` are the combinations `hu'` and
`hv'` of `u(z)` and `v(z)`. Then the multiples by `k` and `k'` of `z ^ (ℓ + 1) e^{-z/2} u(z)` and
`z ^ (ℓ + 2) e^{-z/2} v(z)` satisfy the ladder relations in `ρ`, provided that `k` and `k'` match
the coefficients `p` and `q`. -/
private theorem isLadder_of_hasDerivAt (ℓ : ℕ) {u v : ℂ → ℂ} {u' v' p q k k' : ℂ} {r η ρ : ℝ}
    (hρ : ρ ≠ 0) (hu : HasDerivAt u u' (-2 * ρ * I)) (hv : HasDerivAt v v' (-2 * ρ * I))
    (hu' : 2 * ((ℓ : ℂ) + 1) * u' =
      (ℓ + 1 + η * I) * u (-2 * ρ * I) + p * (-2 * ρ * I) * v (-2 * ρ * I))
    (hv' : 2 * ((ℓ : ℂ) + 1) * (-2 * ρ * I) * v' =
      ((ℓ + 1 - η * I) * (-2 * ρ * I) - 2 * (ℓ + 1) * (2 * ℓ + 3)) * v (-2 * ρ * I) +
        q * u (-2 * ρ * I))
    (hp : I * p * k = (ℓ + 1) * r * k') (hq : -(I * q * k') = (ℓ + 1) * r * k) :
    IsLadder r (((ℓ : ℝ) + 1) / ρ + η / ((ℓ : ℝ) + 1))
      (fun x => k * ((-2 * x * I) ^ (ℓ + 1) * cexp (-(-2 * x * I) / 2) * u (-2 * x * I)))
      (fun x => k' * ((-2 * x * I) ^ (ℓ + 1 + 1) * cexp (-(-2 * x * I) / 2) * v (-2 * x * I)))
      ρ := by
  have hlin : HasDerivAt (fun x : ℝ => -2 * (x : ℂ) * I) (-2 * I) ρ := by
    simpa using ((hasDerivAt_id ρ).ofReal_comp.const_mul (-2 : ℂ)).mul_const I
  have hL : (ℓ : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero ℓ
  have hz : -2 * (ρ : ℂ) * I ≠ 0 := by simp [hρ]
  have hs : (((ℓ : ℝ) + 1) / ρ + η / ((ℓ : ℝ) + 1) : ℝ) =
      -2 * I * ((ℓ + 1) / (-2 * ρ * I) + η * I / (2 * (ℓ + 1))) := by
    have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ
    push_cast
    field_simp
    linear_combination (η : ℂ) * ρ * I_sq
  have hf := ((hasDerivAt_pow_mul_exp_mul (ℓ + 1) hz hu).comp ρ hlin).const_mul k
  have hg := ((hasDerivAt_pow_mul_exp_mul (ℓ + 1 + 1) hz hv).comp ρ hlin).const_mul k'
  rw [IsLadder, hs]
  generalize -2 * (ρ : ℂ) * I = z at *
  have hu'' : u' = ((ℓ + 1 + η * I) * u z + p * z * v z) / (2 * (ℓ + 1)) := by
    field_simp
    linear_combination hu'
  have hv'' : v' = (((ℓ + 1 - η * I) * z - 2 * (ℓ + 1) * (2 * ℓ + 3)) * v z + q * u z) /
      (2 * (ℓ + 1) * z) := by
    field_simp
    linear_combination hv'
  constructor
  · refine hg.congr_deriv ?_
    rw [hv'']
    push_cast
    field_simp
    linear_combination z ^ (ℓ + 2) * u z * hq
  · refine hf.congr_deriv ?_
    rw [hu'']
    push_cast
    field_simp
    linear_combination -z ^ (ℓ + 3) * v z * hp

/-- `R_{ℓ+1}² (ℓ + 1)² = (ℓ + 1)² + η²`, factored over the complex numbers. -/
private theorem ofReal_sqrt_mul_self (ℓ : ℕ) (η : ℝ) :
    (√(1 + η ^ 2 / ((ℓ : ℝ) + 1) ^ 2) : ℂ) * √(1 + η ^ 2 / ((ℓ : ℝ) + 1) ^ 2) *
      ((ℓ : ℂ) + 1) ^ 2 = (ℓ + 1 + η * I) * (ℓ + 1 - η * I) := by
  have hL : (ℓ : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero ℓ
  rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  field_simp
  linear_combination (η : ℂ) ^ 2 * I_sq

/-- `((ℓ + 1)² + η²)^{1/2} = (ℓ + 1) R_{ℓ+1}`. -/
private theorem sqrt_add_sq_eq_mul_sqrt (ℓ : ℕ) (η : ℝ) :
    √(((ℓ : ℝ) + 1) ^ 2 + η ^ 2) = (ℓ + 1) * √(1 + η ^ 2 / ((ℓ : ℝ) + 1) ^ 2) := by
  have hL : (0 : ℝ) < (ℓ : ℝ) + 1 := Nat.cast_add_one_pos ℓ
  rw [← Real.sqrt_sq hL.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL.le]
  congr 1
  field_simp

/-! ### The regular wave -/

/-- The ladder relations for the regular wave. -/
private theorem isLadder_coulombF (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsLadder √(1 + η ^ 2 / ((ℓ : ℝ) + 1) ^ 2) (((ℓ : ℝ) + 1) / ρ + η / ((ℓ : ℝ) + 1))
      (coulombF ℓ η) (coulombF (ℓ + 1) η) ρ := by
  -- `F_n` as a constant multiple of `z ^ (n + 1) e^{-z/2} 𝐌(n + 1 + iη, 2n + 2, z)`, `z = -2iρ`.
  let k (n : ℕ) : ℂ := coulombC n η * (2 * n + 1)! * (I / 2) ^ (n + 1)
  have hF (n : ℕ) (x : ℝ) : coulombF n η x =
      k n * ((-2 * x * I) ^ (n + 1) * cexp (-(-2 * x * I) / 2) *
        regularizedHGFun {(n : ℂ) + 1 + η * I} {2 * (n : ℂ) + 2} (-2 * x * I)) := by
    have hpow : (x : ℂ) ^ (n + 1) = (I / 2) ^ (n + 1) * (-2 * x * I) ^ (n + 1) := by
      rw [← mul_pow]
      congr 1
      linear_combination (x : ℂ) * I_sq
    have he : -(-2 * (x : ℂ) * I) / 2 = x * I := by ring
    rw [coulombF_def, hpow, he]
    ring
  have hk : k (ℓ + 1) = I * (ℓ + 1) * √(1 + η ^ 2 / ((ℓ : ℝ) + 1) ^ 2) * k ℓ := by
    have hL : (ℓ : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero ℓ
    have h3 : 2 * (ℓ : ℂ) + 3 ≠ 0 := by exact_mod_cast (2 * ℓ + 2).succ_ne_zero
    have hfac : ((2 * (ℓ + 1) + 1)! : ℂ) = (2 * ℓ + 3) * (2 * (ℓ + 1)) * (2 * ℓ + 1)! := by
      rw [show 2 * (ℓ + 1) + 1 = (2 * ℓ + 1) + 1 + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast
      ring
    simp only [k]
    rw [hfac, coulombC_succ, sqrt_add_sq_eq_mul_sqrt, pow_succ (I / 2) (ℓ + 1)]
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_iff (mul_ne_zero hL h3)]
    ring
  have hrr := ofReal_sqrt_mul_self ℓ η
  set z : ℂ := -2 * ρ * I
  have h₁ := regularizedHGFun_singleton_sub_mul_add_one_left ((ℓ : ℂ) + 1 + η * I) (2 * ℓ + 2) z
  have h₂ := regularizedHGFun_singleton_sub_mul ((ℓ : ℂ) + 1 + η * I + 1) (2 * ℓ + 2 + 1) z
  rw [show (2 * ℓ + 2 + 1 + 1 : ℂ) = 2 * ℓ + 2 + 2 by ring,
    show (2 * ℓ + 2 + 1 + 2 : ℂ) = 2 * ℓ + 2 + 2 + 1 by ring] at h₂
  have ha : ((ℓ + 1 : ℕ) : ℂ) + 1 + η * I = ℓ + 1 + η * I + 1 := by push_cast; ring
  have hb : 2 * ((ℓ + 1 : ℕ) : ℂ) + 2 = 2 * ℓ + 2 + 2 := by push_cast; ring
  refine (isLadder_of_hasDerivAt ℓ (p := (ℓ + 1 + η * I) * (ℓ + 1 - η * I)) (q := 1) (k := k ℓ)
    (k' := k (ℓ + 1)) hρ (hasDerivAt_regularizedHGFun_singleton _ _ _)
    (hasDerivAt_regularizedHGFun_singleton _ _ _) ?_ ?_ ?_ ?_).congr
    (.of_forall (hF ℓ)) (.of_forall (hF (ℓ + 1)))
  · rw [ha, hb]
    linear_combination (-(ℓ + 1 + η * I : ℂ)) * h₁
  · rw [ha, hb]
    linear_combination -h₁ - (2 * ℓ + 2 : ℂ) * h₂
  · rw [hk]
    linear_combination (-I * k ℓ) * hrr
  · rw [hk]
    linear_combination (-(ℓ + 1 : ℂ) * √(1 + η ^ 2 / ((ℓ : ℝ) + 1) ^ 2) * k ℓ) * I_sq

/-! ### The outgoing wave -/

/-- The constants in front of the outgoing waves of orders `ℓ + 1` and `ℓ`. -/
private theorem exp_coulombPhase_succ (ℓ : ℕ) (η : ℝ) :
    ((ℓ : ℂ) + 1) * √(1 + η ^ 2 / ((ℓ : ℝ) + 1) ^ 2) *
        ((-I) ^ (ℓ + 1) * cexp ((π * η / 2 : ℝ) + (coulombPhase (ℓ + 1) η : ℂ) * I)) =
      -I * (ℓ + 1 + η * I) *
        ((-I) ^ ℓ * cexp ((π * η / 2 : ℝ) + (coulombPhase ℓ η : ℂ) * I)) := by
  have h := Complex.norm_mul_exp_arctan_natCast_add_one_add_mul_I ℓ η
  have hn : ‖(ℓ : ℂ) + 1 + η * I‖ = (ℓ + 1) * √(1 + η ^ 2 / ((ℓ : ℝ) + 1) ^ 2) := by
    rw [← sqrt_add_sq_eq_mul_sqrt]
    simpa using Complex.norm_add_mul_I ((ℓ : ℝ) + 1) η
  rw [hn] at h
  push_cast at h
  have he : cexp ((π * η / 2 : ℝ) + (coulombPhase (ℓ + 1) η : ℂ) * I) =
      cexp ((π * η / 2 : ℝ) + (coulombPhase ℓ η : ℂ) * I) *
        cexp ((Real.arctan (η / ((ℓ : ℝ) + 1)) : ℂ) * I) := by
    rw [← Complex.exp_add, coulombPhase_succ]
    push_cast
    ring_nf
  rw [he]
  push_cast
  linear_combination (-I) ^ (ℓ + 1) * cexp (π * η / 2 + (coulombPhase ℓ η : ℂ) * I) * h

/-- The ladder relations for the outgoing wave at positive radius. -/
private theorem isLadder_coulombHPlus_of_pos (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsLadder √(1 + η ^ 2 / ((ℓ : ℝ) + 1) ^ 2) (((ℓ : ℝ) + 1) / ρ + η / ((ℓ : ℝ) + 1))
      (coulombHPlus ℓ η) (coulombHPlus (ℓ + 1) η) ρ := by
  -- `H⁺_n` as a multiple of `z ^ (n + 1) e^{-z/2} U(n + 1 + iη, 2n + 2, z)`, `z = -2iρ`.
  let k (n : ℕ) : ℂ := (-I) ^ n * cexp ((π * η / 2 : ℝ) + (coulombPhase n η : ℂ) * I)
  have hH (n : ℕ) : coulombHPlus n η =ᶠ[𝓝 ρ] fun x =>
      k n * ((-2 * x * I) ^ (n + 1) * cexp (-(-2 * x * I) / 2) *
        kummerU ((n : ℂ) + 1 + η * I) (2 * (n : ℂ) + 2) (-2 * x * I)) := by
    filter_upwards [lt_mem_nhds hρ] with x hx
    have ha : 1 / 2 + ((n : ℂ) + 1 / 2) = (n + 1 : ℕ) := by push_cast; ring
    have hb : 1 + 2 * ((n : ℂ) + 1 / 2) = 2 * n + 2 := by ring
    rw [coulombHPlus_eq_whittakerW n η hx, whittakerW_def, ha, hb, cpow_natCast, sub_neg_eq_add,
      Nat.cast_add_one]
    simp only [k]
    ring
  have hk := exp_coulombPhase_succ ℓ η
  have hrr := ofReal_sqrt_mul_self ℓ η
  have ha₀ : (ℓ : ℂ) + 1 + η * I ≠ 0 := fun h => by
    simpa using (Nat.cast_add_one_pos (α := ℝ) ℓ).ne' (by simpa using congrArg re h)
  have hzρ : -2 * (ρ : ℂ) * I ≠ 0 := by simp [hρ.ne']
  have hzs : -2 * (ρ : ℂ) * I ∈ slitPlane := by simp [mem_slitPlane_iff, hρ.ne']
  set z : ℂ := -2 * ρ * I with hz
  have h₁ := kummerU_add_mul_add_one_add_one ((ℓ : ℂ) + 1 + η * I) (2 * ℓ + 2) hzρ
  have h₂ := kummerU_add_mul_add_one_add_one ((ℓ : ℂ) + 1 + η * I + 1) (2 * ℓ + 2 + 1) hzρ
  have h₃ := kummerU_contiguous_upper_add_one_lower_sub_one ((ℓ : ℂ) + 1 + η * I + 1)
    (2 * ℓ + 2 + 2) z
  rw [show (2 * ℓ + 2 + 1 + 1 : ℂ) = 2 * ℓ + 2 + 2 by ring,
    show (2 * ℓ + 2 + 1 + 2 : ℂ) = 2 * ℓ + 2 + 2 + 1 by ring] at h₂
  rw [show (2 * ℓ + 2 + 2 - 1 : ℂ) = 2 * ℓ + 2 + 1 by ring] at h₃
  have ha : ((ℓ + 1 : ℕ) : ℂ) + 1 + η * I = ℓ + 1 + η * I + 1 := by push_cast; ring
  have hb : 2 * ((ℓ + 1 : ℕ) : ℂ) + 2 = 2 * ℓ + 2 + 2 := by push_cast; ring
  refine (isLadder_of_hasDerivAt ℓ (p := -(ℓ + 1 + η * I)) (q := -(ℓ + 1 - η * I)) (k := k ℓ)
    (k' := k (ℓ + 1)) hρ.ne' (hasDerivAt_kummerU _ _ hzs) (hasDerivAt_kummerU _ _ hzs)
    ?_ ?_ ?_ ?_).congr (hH ℓ) (hH (ℓ + 1))
  · rw [ha, hb]
    linear_combination (-(ℓ + 1 + η * I : ℂ)) * h₁
  · rw [ha, hb, ← hz]
    linear_combination (2 * ℓ + 2 : ℂ) * (ℓ + 1 + η * I + 1) * h₂ + (ℓ + 1 - η * I : ℂ) * h₁ +
      (2 * ℓ + 2 : ℂ) * (2 * ℓ + 3) * h₃
  · linear_combination -hk
  · refine mul_left_cancel₀ ha₀ ?_
    linear_combination -I * k (ℓ + 1) * hrr +
      I * (ℓ + 1) * √(1 + η ^ 2 / ((ℓ : ℝ) + 1) ^ 2) * hk -
      (ℓ + 1 + η * I) * (ℓ + 1) * √(1 + η ^ 2 / ((ℓ : ℝ) + 1) ^ 2) * k ℓ * I_sq

/-- The ladder relations for the outgoing wave. -/
private theorem isLadder_coulombHPlus (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsLadder √(1 + η ^ 2 / ((ℓ : ℝ) + 1) ^ 2) (((ℓ : ℝ) + 1) / ρ + η / ((ℓ : ℝ) + 1))
      (coulombHPlus ℓ η) (coulombHPlus (ℓ + 1) η) ρ := by
  rcases hρ.lt_or_gt with hρ | hρ
  · -- `H⁺_ℓ(η, ρ) = (-1)^ℓ H⁻_ℓ(-η, -ρ)`, and `H⁻` is the conjugate of `H⁺`
    have h := ((isLadder_coulombHPlus_of_pos ℓ (-η) (neg_pos.2 hρ)).conj).reflect ((-1) ^ ℓ)
    have hH (n : ℕ) (x : ℝ) :
        coulombHPlus n η x = (-1) ^ n * conj (coulombHPlus n (-η) (-x)) := by
      rw [conj_coulombHPlus, ← coulombHPlus_neg_neg, neg_neg, neg_neg]
    have hs : -(((ℓ : ℝ) + 1) / -ρ + -η / ((ℓ : ℝ) + 1)) =
        ((ℓ : ℝ) + 1) / ρ + η / ((ℓ : ℝ) + 1) := by
      rw [div_neg, neg_div, neg_add, neg_neg, neg_neg]
    rw [neg_sq, hs] at h
    refine h.congr (.of_forall (hH ℓ)) (.of_forall fun x => ?_)
    rw [hH (ℓ + 1), pow_succ, mul_neg_one]
  · exact isLadder_coulombHPlus_of_pos ℓ η hρ

/-! ### The four waves -/

/-- **Ladder relations for the Coulomb waves** (DLMF 33.4.3 and 33.4.4). For each of the waves
`X = F, G, H⁺, H⁻`, with `R = (1 + η²/(ℓ + 1)²)^{1/2}` and `S = (ℓ + 1)/ρ + η/(ℓ + 1)`, the
derivatives in the radius `ρ ≠ 0` are `X'_{ℓ+1} = R X_ℓ - S X_{ℓ+1}` and
`X'_ℓ = S X_ℓ - R X_{ℓ+1}`. -/
theorem hasDerivAt_coulomb_ladder {X : ℕ → ℝ → ℝ → ℂ}
    (hX : X ∈ ({coulombF, coulombG, coulombHPlus, coulombHMinus} : Set (ℕ → ℝ → ℝ → ℂ)))
    (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (X (ℓ + 1) η)
        ((Real.sqrt (1 + η ^ 2 / ((ℓ : ℝ) + 1) ^ 2) : ℂ) * X ℓ η ρ -
          ((((ℓ : ℝ) + 1) / ρ + η / ((ℓ : ℝ) + 1) : ℝ) : ℂ) * X (ℓ + 1) η ρ) ρ ∧
      HasDerivAt (X ℓ η)
        (((((ℓ : ℝ) + 1) / ρ + η / ((ℓ : ℝ) + 1) : ℝ) : ℂ) * X ℓ η ρ -
          (Real.sqrt (1 + η ^ 2 / ((ℓ : ℝ) + 1) ^ 2) : ℂ) * X (ℓ + 1) η ρ) ρ := by
  have hP := isLadder_coulombHPlus ℓ η hρ
  have hM := hP.conj
  simp only [conj_coulombHPlus] at hM
  rcases hX with rfl | rfl | rfl | rfl
  · exact isLadder_coulombF ℓ η hρ
  · have hG (n : ℕ) : coulombG n η =ᶠ[𝓝 ρ]
        fun x => (coulombHPlus n η x + coulombHMinus n η x) / 2 := .of_forall (coulombG_def n η)
    exact (hP.average hM).congr (hG ℓ) (hG (ℓ + 1))
  · exact hP
  · exact hM

/-- **Three-term recurrence for the Coulomb waves in `ℓ`** (DLMF 33.4.2). For each of the waves
`X = F, G, H⁺, H⁻`, with `R_L = (1 + η²/L²)^{1/2}` and `S_L = L/ρ + η/L`,
`R_{ℓ+1} X_ℓ - (S_{ℓ+1} + S_{ℓ+2}) X_{ℓ+1} + R_{ℓ+2} X_{ℓ+2} = 0`. At `ρ = 0` every wave
takes the value `0`. -/
theorem coulomb_recurrence {X : ℕ → ℝ → ℝ → ℂ}
    (hX : X ∈ ({coulombF, coulombG, coulombHPlus, coulombHMinus} : Set (ℕ → ℝ → ℝ → ℂ)))
    (ℓ : ℕ) (η ρ : ℝ) :
    (Real.sqrt (1 + η ^ 2 / ((ℓ : ℝ) + 1) ^ 2) : ℂ) * X ℓ η ρ -
        ((((ℓ : ℝ) + 1) / ρ + η / ((ℓ : ℝ) + 1) + ((ℓ : ℝ) + 2) / ρ + η / ((ℓ : ℝ) + 2) : ℝ) : ℂ) *
          X (ℓ + 1) η ρ +
        (Real.sqrt (1 + η ^ 2 / ((ℓ : ℝ) + 2) ^ 2) : ℂ) * X (ℓ + 2) η ρ = 0 := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · have h0 (n : ℕ) : X n η 0 = 0 := by
      rcases hX with rfl | rfl | rfl | rfl <;> simp
    simp only [h0, mul_zero, sub_zero, add_zero]
  -- The two ladder relations at `ℓ` and `ℓ + 1` both give the derivative of `X_{ℓ+1}`.
  have h := (hasDerivAt_coulomb_ladder hX ℓ η hρ).1.unique
    (hasDerivAt_coulomb_ladder hX (ℓ + 1) η hρ).2
  rw [add_assoc ℓ, one_add_one_eq_two, Nat.cast_succ, add_assoc (ℓ : ℝ),
    one_add_one_eq_two] at h
  push_cast at h ⊢
  linear_combination h

end TauCeti
