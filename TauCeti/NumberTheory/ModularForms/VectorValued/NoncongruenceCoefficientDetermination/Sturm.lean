/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.NoncongruenceCoefficientDetermination.Analytic
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic

import TauCeti.NumberTheory.Modular.Abelianization
import TauCeti.NumberTheory.ModularForms.Derivative.Serre.NormalizedJet
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Sturm argument for uniform noncongruence coefficient determination

For a nonzero holomorphic weak vector-valued form of integral weight `k` with real normalized
cusp shifts, there is a nonzero coefficient of exponent at most `(k + s - 1) / 12`, where
`s` is the dimension of the span of the form's values. The twelfth power of the modular
Wronskian of the value-span coordinates has trivial character. Multiplication by a power of
the discriminant gives a holomorphic scalar form to which the level-one Sturm bound applies.

The bound makes the finite coefficient window injective and bounds the dimension by the number
of retained coefficients. The cusp data require diagonalizable translation with unit-modulus
eigenvalues. The bound applies without a finite-image or positive invariant form hypothesis.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  [arXiv:1310.4458v1](https://arxiv.org/abs/1310.4458v1), Lemma 2.2(a) and §3.4,
  Lemma 3.2(c), equation (42).
* G. Mason, *Vector-valued modular forms and linear differential operators*,
  Int. J. Number Theory **3** (2007), 377–390. Gannon attributes the lower-weight
  bound in equation (42) to Mason.
-/

public section

open Asymptotics Complex Filter Function Matrix.SpecialLinearGroup ModularForm UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups Topology
namespace TauCeti

open TauCeti.UpperHalfPlane (pow_isBigO_exp)

noncomputable section
/-! ### Level-one Sturm bounds and the invariant Wronskian power -/

private theorem levelOne_sturmCutoff_lt_clearedRate {s m : ℕ} {k : ℤ} {C : ℝ}
    (hs : 0 < s) (hw : 0 ≤ (s : ℤ) * (k + s - 1) + m)
    (hC : ((k : ℝ) + s - 1) / 12 < C) :
    (((12 * ((s : ℤ) * (k + s - 1)) + 12 * (m : ℤ)).toNat / 12 : ℕ) : ℝ) <
      12 * (s : ℝ) * C + m := by
  let w : ℤ := (s : ℤ) * (k + s - 1) + m
  have hw' : 0 ≤ w := hw
  rw [show 12 * ((s : ℤ) * (k + s - 1)) + 12 * (m : ℤ) = 12 * w by dsimp [w]; ring]
  have hcutoff : (12 * w).toNat / 12 = w.toNat := by omega
  rw [hcutoff, show (w.toNat : ℝ) = (w : ℝ) by exact_mod_cast Int.toNat_of_nonneg hw']
  have h := mul_lt_mul_of_pos_left hC (show 0 < 12 * (s : ℝ) by positivity)
  dsimp only [w]
  push_cast
  nlinarith

namespace HolomorphicWeakVectorForm

/-- The twelfth power of the actual Wronskian is an invariant scalar weak form. -/
theorem modularWronskian_scalarCoordinate_pow_twelve_slash
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}
    (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ)) :
    (modularWronskian k F.scalarCoordinate ^ (12 : ℕ))
        ∣[12 * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1))] γ =
      modularWronskian k F.scalarCoordinate ^ (12 : ℕ) := by
  rw [show 12 * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)) =
      ((12 : ℕ) : ℤ) * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)) by norm_num,
    ModularForm.pow_slash_SL2 12 (((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1))) γ
      (modularWronskian k F.scalarCoordinate), F.modularWronskian_scalarCoordinate_slash γ]
  funext τ
  simp only [Pi.pow_apply, mul_pow]
  have hχ := congrArg Units.val
    (TauCeti.ModularGroup.apply_pow_twelve_eq_one F.determinantCharacter γ)
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, one_mul] using
    congrArg (fun z : ℂ ↦ z * modularWronskian k F.scalarCoordinate τ ^ (12 : ℕ)) hχ
/-- The actual invariant Wronskian power has the cusp growth required of a weak form. -/
theorem modularWronskian_scalarCoordinate_pow_twelve_isBigO
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k) :
    ∃ C : ℝ, (modularWronskian k F.scalarCoordinate ^ (12 : ℕ)) =O[atImInfty]
      fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨C, hC⟩ := exists_modularWronskian_isBigO_exp
    F.scalarCoordinate_mdifferentiable F.scalarCoordinate_isBigO_exp k
  exact ⟨12 * C, pow_isBigO_exp hC 12⟩

/-- If each nonzero coefficient has exponent at least `C`, the twelfth Wronskian power
is `O(exp(-24π s C Im τ))` at the cusp. -/
theorem modularWronskian_scalarCoordinate_pow_twelve_isBigO_of_le_exponent
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k) (C : ℝ)
    (hcoeff : ∀ i n, F.coeff i n ≠ 0 → C ≤ D.exponent i n) :
    (modularWronskian k F.scalarCoordinate ^ (12 : ℕ)) =O[atImInfty]
      fun τ ↦ Real.exp ((-24 * Real.pi * F.effectiveRank * C) * τ.im) := by
  have hW := modularWronskian_isBigO_exp F.scalarCoordinate_mdifferentiable
    (F.scalarCoordinate_isBigO_exp_of_le_exponent C hcoeff) k
  exact (pow_isBigO_exp hW 12).congr_right fun τ ↦ by
    congr 1
    ring
/-- An exponential bound at infinity makes the twelfth Wronskian power a scalar weak form. -/
theorem modularWronskian_scalarCoordinate_pow_twelve_isWeakForm_of_isBigO
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}
    (F : HolomorphicWeakVectorForm D k) {C : ℝ}
    (hgrowth : (modularWronskian k F.scalarCoordinate ^ (12 : ℕ)) =O[atImInfty]
      fun τ ↦ Real.exp (C * τ.im)) :
    TauCeti.IsWeakForm ⊤ (12 * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)))
      (modularWronskian k F.scalarCoordinate ^ (12 : ℕ)) where
  mdifferentiable := (mdifferentiable_modularWronskian F.scalarCoordinate_mdifferentiable k).pow 12
  slash_eq γ _ := F.modularWronskian_scalarCoordinate_pow_twelve_slash γ
  exists_isBigO_exp γ := by
    refine ⟨C, ?_⟩
    rw [F.modularWronskian_scalarCoordinate_pow_twelve_slash γ]
    exact hgrowth
/-- The invariant Wronskian power is unconditionally an actual scalar weak form. -/
theorem modularWronskian_scalarCoordinate_pow_twelve_isWeakForm
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k) :
    TauCeti.IsWeakForm ⊤ (12 * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)))
      (modularWronskian k F.scalarCoordinate ^ (12 : ℕ)) := by
  obtain ⟨C, hC⟩ := F.modularWronskian_scalarCoordinate_pow_twelve_isBigO
  exact F.modularWronskian_scalarCoordinate_pow_twelve_isWeakForm_of_isBigO hC
/-- Native pole clearing for the actual invariant Wronskian power. -/
theorem exists_modularForm_mul_discriminant_pow_of_modularWronskian
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k) :
    ∃ m : ℕ, ∃ G : ModularForm (⊤ : Subgroup SL(2, ℤ))
        (12 * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)) + 12 * m),
      ⇑G = (modularWronskian k F.scalarCoordinate ^ (12 : ℕ)) *
        ModularForm.discriminant ^ m :=
  TauCeti.isWeakForm_iff_exists_modularForm_coe_eq_mul_discriminant_pow.mp
    F.modularWronskian_scalarCoordinate_pow_twelve_isWeakForm

/-- Pole clearing preserves nonvanishing of the actual Wronskian because `Δ` has no zeros on the
upper half-plane. -/
theorem modularForm_mul_discriminant_pow_ne_zero_of_modularWronskian_ne_zero
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k)
    (hW : modularWronskian k F.scalarCoordinate ≠ 0) (m : ℕ)
    (G : ModularForm (⊤ : Subgroup SL(2, ℤ))
      (12 * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)) + 12 * m))
    (hG : ⇑G = (modularWronskian k F.scalarCoordinate ^ (12 : ℕ)) *
      ModularForm.discriminant ^ m) :
    G ≠ 0 := by
  intro hzero
  have hprod : (modularWronskian k F.scalarCoordinate ^ (12 : ℕ)) *
      ModularForm.discriminant ^ m = 0 := by
    rw [← hG, hzero]
    rfl
  have hpow : modularWronskian k F.scalarCoordinate ^ (12 : ℕ) = 0 := by
    funext τ
    have hτ := congrFun hprod τ
    exact (mul_eq_zero.mp hτ).resolve_right (pow_ne_zero m (discriminant_ne_zero τ))
  exact (pow_ne_zero 12 hW) hpow

/-- If each nonzero coefficient has exponent at least `C`, the Wronskian power times
`Δ^m` is `O(exp(-2π (12 s C + m) Im τ))` at the cusp. -/
theorem modularForm_isBigO_exp_of_le_exponent
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k) (C : ℝ)
    (hcoeff : ∀ i n, F.coeff i n ≠ 0 → C ≤ D.exponent i n) (m : ℕ)
    (G : ModularForm (⊤ : Subgroup SL(2, ℤ))
      (12 * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)) + 12 * m))
    (hG : ⇑G = (modularWronskian k F.scalarCoordinate ^ (12 : ℕ)) *
      ModularForm.discriminant ^ m) :
    (G : ℍ → ℂ) =O[atImInfty]
      fun τ ↦ Real.exp
        (-2 * Real.pi * (12 * F.effectiveRank * C + m) * τ.im) := by
  rw [hG]
  have hmul := (F.modularWronskian_scalarCoordinate_pow_twelve_isBigO_of_le_exponent C hcoeff).mul
    (ModularForm.discriminant_pow_isBigO_exp m)
  convert hmul using 1
  funext τ
  rw [← Real.exp_add]
  congr 1
  ring

/-- A nonzero weak vector-valued form with real cusp shifts has a nonzero coefficient of
exponent at most `(k + s - 1) / 12`, where `s` is its effective rank. -/
theorem hasEffectiveBoundedCoefficient
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k)
    (hF : F ≠ 0) :
    F.HasEffectiveBoundedCoefficient := by
  by_contra hbound
  have hs : 0 < F.effectiveRank := F.effectiveRank_pos hF
  have hcoeff : ∀ i n, F.coeff i n ≠ 0 →
      F.effectiveCoefficientBound < D.exponent i n := by
    intro i n hin
    apply lt_of_not_ge
    intro hle
    exact hbound (F.hasEffectiveBoundedCoefficient_iff.mpr ⟨i, n, hin, hle⟩)
  -- The shifted lattices give a uniform gap above the coefficient threshold.
  obtain ⟨C, hC, hcoeffC⟩ :=
    D.exists_uniform_strict_exponent_cutoff F.effectiveCoefficientBound
  have hcoeff' : ∀ i n, F.coeff i n ≠ 0 → C ≤ D.exponent i n :=
    fun i n hin ↦ (hcoeffC i n (hcoeff i n hin)).le
  obtain ⟨m, G, hG⟩ := F.exists_modularForm_mul_discriminant_pow_of_modularWronskian
  have hW := modularWronskian_ne_zero F.scalarCoordinate_mdifferentiable
    F.scalarCoordinate_linearIndependent k
  have hGne : G ≠ 0 :=
    F.modularForm_mul_discriminant_pow_ne_zero_of_modularWronskian_ne_zero hW m G hG
  have hdecay := F.modularForm_isBigO_exp_of_le_exponent C hcoeff' m G hG
  have hweight : 0 ≤ (F.effectiveRank : ℤ) * (k + F.effectiveRank - 1) + m := by
    by_contra hneg
    have hwneg : 12 * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)) + 12 * (m : ℤ) < 0 := by
      omega
    exact hGne (ModularForm.isZero_of_neg_weight hwneg G)
  let N : ℕ :=
    ((12 * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)) + 12 * (m : ℤ)).toNat / 12)
  have hNR : (N : ℝ) < 12 * F.effectiveRank * C + m :=
    levelOne_sturmCutoff_lt_clearedRate hs hweight (F.effectiveCoefficientBound_def ▸ hC)
  have horder := ModularForm.levelOne_qExpansion_order_gt_of_isBigO_exp G
    (12 * F.effectiveRank * C + m) hdecay N hNR
  have hwidth : ((⊤ : Subgroup SL(2, ℤ)).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictWidthInfty = 1 := by
    simpa [MonoidHom.range_eq_map] using Subgroup.strictWidthInfty_SL2Z
  -- Compare the analytic order with the Sturm bound at strict width one.
  refine hGne (ModularForm.sturm_bound_finiteIndex_SL2Z G ?_)
  rw [hwidth]
  simpa [N] using horder

variable {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}

/-- Two forms with real cusp shifts and equal finite coefficient windows are equal. -/
theorem eq_of_window_eq (F G : HolomorphicWeakVectorForm D k) (hwindow : F.window = G.window) :
    F = G := by
  by_contra hne
  have hsub : F - G ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨i, n, hcoeff, hle⟩ :=
    (F - G).hasEffectiveBoundedCoefficient_iff.mp ((F - G).hasEffectiveBoundedCoefficient hsub)
  have hmem := (F - G).coeff_mem_window_of_effectiveBound hcoeff hle
  have heq := (F.window_eq_iff G).mp hwindow i n hmem
  exact hcoeff (by simp only [coeff_sub, Pi.sub_apply, heq, sub_self])

/-- The finite coefficient window is injective for holomorphic weak forms with real cusp shifts. -/
theorem windowLinearMap_injective :
    Injective (windowLinearMap (D := D) (k := k)) := by
  intro F G h
  simp only [windowLinearMap_apply] at h
  exact F.eq_of_window_eq G h

/-- The space of holomorphic weak forms with these real cusp shifts is finite-dimensional. -/
theorem finiteDimensional : Module.Finite ℂ (HolomorphicWeakVectorForm D k) :=
  Module.Finite.of_injective windowLinearMap windowLinearMap_injective

/-- The dimension is at most the number of positions in the finite coefficient window. -/
theorem finrank_le_card_windowIndex :
    Module.finrank ℂ (HolomorphicWeakVectorForm D k) ≤ Fintype.card (D.WindowIndex k) := by
  have := finiteDimensional (D := D) (k := k)
  rw [← Module.finrank_pi ℂ]
  exact windowLinearMap.finrank_le_finrank_of_injective windowLinearMap_injective

/-- A form with real cusp shifts vanishes if and only if its finite coefficient window vanishes. -/
theorem window_eq_zero_iff (F : HolomorphicWeakVectorForm D k) : F.window = 0 ↔ F = 0 := by
  rw [← windowLinearMap_apply, ← map_zero (windowLinearMap (D := D) (k := k))]
  exact windowLinearMap_injective.eq_iff

end HolomorphicWeakVectorForm

end
end TauCeti
