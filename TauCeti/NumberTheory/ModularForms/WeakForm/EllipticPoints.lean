/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EllipticPoints
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic

/-!
# Forced elliptic zeros of weak modular forms

Weak modular forms use a predicate on raw functions, rather than the bundled
`SlashInvariantFormClass` interface.  This file supplies the corresponding forced-zero
statements at the two elliptic points.  In particular, a level-one weak form of weight two
vanishes at both `i` and `ρ`.  Applied to weak forms of complementary weights, this says their
scalar product vanishes at both points without introducing a separate pairing carrier.

These are pointwise vanishing statements.  In particular, the order-at-least-two statement at
`ρ` needed to descend a weight-two form to a differential on the coarse modular curve is a
strictly stronger result and is not asserted here.  Poles at the cusp remain allowed.

## Main results

* `TauCeti.IsWeakForm.apply_I_eq_zero_of_not_dvd`.
* `TauCeti.IsWeakForm.apply_ρ_eq_zero_of_not_dvd`.
* `TauCeti.IsWeakForm.apply_I_eq_zero_of_weight_two` and
  `TauCeti.IsWeakForm.apply_ρ_eq_zero_of_weight_two`.
* `TauCeti.IsWeakForm.mul_apply_I_eq_zero_of_complementary_weight` and
  `TauCeti.IsWeakForm.mul_apply_ρ_eq_zero_of_complementary_weight`.

## Consumer context

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, Proposition 3.4 and Theorem 3.5.  Those results motivate the
  complementary-weight scalar pairing; they do not supply the proofs below.
-/

public section

open UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup
open UpperHalfPlane (I)
open scoped MatrixGroups

namespace TauCeti.IsWeakForm

/-- A weak form whose group contains `S` vanishes at `i` unless its weight is divisible by four. -/
theorem apply_I_eq_zero_of_not_dvd {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm Γ k f) (hS : S ∈ Γ) (hk : ¬ (4 : ℤ) ∣ k) : f I = 0 := by
  have hSI : S • I = I := stabilizer_I.mpr (by simp)
  have h := congrFun (hf.slash_eq S hS) I
  rw [ModularForm.SL_slash_apply, hSI] at h
  rw [Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
    show denom (mapGL ℝ S) I = Complex.I by simp [denom, coe_S, mapGL_coe_matrix]] at h
  by_contra hfi
  have hpow : Complex.I ^ (-k) = 1 := (mul_eq_left₀ hfi).mp h
  exact hk (by
    have : (4 : ℤ) ∣ -k := (Complex.isPrimitiveRoot_I.zpow_eq_one_iff_dvd (-k)).mp hpow
    simpa using this)

/-- A weak form whose group contains `S * T` vanishes at `ρ` unless its weight is divisible by
six. -/
theorem apply_ρ_eq_zero_of_not_dvd {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm Γ k f) (hST : S * T ∈ Γ) (hk : ¬ (6 : ℤ) ∣ k) : f ρ = 0 := by
  have hSTρ : (S * T) • ρ = ρ := stabilizer_ρ.mpr (by simp)
  have h := congrFun (hf.slash_eq (S * T) hST) ρ
  rw [ModularForm.SL_slash_apply, hSTρ] at h
  rw [Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
    show denom (mapGL ℝ (S * T)) ρ = (ρ : ℂ) + 1 by
      simp [denom, coe_S, coe_T, mapGL_coe_matrix, Matrix.mul_apply, Fin.sum_univ_two]] at h
  by_contra hfρ
  have hpow : ((ρ : ℂ) + 1) ^ (-k) = 1 := (mul_eq_left₀ hfρ).mp h
  exact hk (by
    have : (6 : ℤ) ∣ -k := (isPrimitiveRoot_ρ_add_one.zpow_eq_one_iff_dvd (-k)).mp hpow
    simpa using this)

/-- A level-one weak form of weight two vanishes at `i`. -/
theorem apply_I_eq_zero_of_weight_two {f : ℍ → ℂ} (hf : IsWeakForm ⊤ 2 f) : f I = 0 :=
  hf.apply_I_eq_zero_of_not_dvd (by simp) (by norm_num)

/-- A level-one weak form of weight two vanishes at `ρ`. -/
theorem apply_ρ_eq_zero_of_weight_two {f : ℍ → ℂ} (hf : IsWeakForm ⊤ 2 f) : f ρ = 0 :=
  hf.apply_ρ_eq_zero_of_not_dvd (by simp) (by norm_num)

/-- The scalar pairing of level-one weak forms of weights `k` and `2 - k` vanishes at `i`. -/
theorem mul_apply_I_eq_zero_of_complementary_weight {k : ℤ} {f g : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) (hg : IsWeakForm ⊤ (2 - k) g) : (f * g) I = 0 := by
  have hfg : IsWeakForm ⊤ 2 (f * g) := by
    convert hf.mul hg using 1
    ring
  exact hfg.apply_I_eq_zero_of_weight_two

/-- The scalar pairing of level-one weak forms of weights `k` and `2 - k` vanishes at `ρ`. -/
theorem mul_apply_ρ_eq_zero_of_complementary_weight {k : ℤ} {f g : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) (hg : IsWeakForm ⊤ (2 - k) g) : (f * g) ρ = 0 := by
  have hfg : IsWeakForm ⊤ 2 (f * g) := by
    convert hf.mul hg using 1
    ring
  exact hfg.apply_ρ_eq_zero_of_weight_two

end TauCeti.IsWeakForm

end
