/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.NoncongruenceUniformCoefficientDetermination.Analytic
import TauCeti.NumberTheory.Modular.Abelianization
import Mathlib.NumberTheory.ModularForms.OrderAtInfty
import TauCeti.NumberTheory.ModularForms.Derivative.Serre.NormalizedJet

/-!
# Sturm argument for uniform noncongruence coefficient determination

This is the Sturm stage of the endpoint attributed in the parent module to
`TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, accepted in PR 5007.
-/

public section

open Asymptotics Complex Filter Function Matrix.SpecialLinearGroup ModularForm UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups Topology
namespace TauCetiRoadmap.ModularCovariantDifferentialEquations

open TauCeti (modularWronskian)

noncomputable section
/-! ### Level-one Sturm bounds and the invariant Wronskian power -/

private theorem levelOne_qExpansion_order_gt_of_isBigO_exp {k : ℤ}
    (G : ModularForm (⊤ : Subgroup SL(2, ℤ)) k) (R : ℝ)
    (hdecay : (G : ℍ → ℂ) =O[atImInfty]
      fun τ ↦ Real.exp (-2 * Real.pi * R * τ.im))
    (N : ℕ) (hN : (N : ℝ) < R) :
    (N : ℕ∞) < (qExpansion 1 G).order := by
  have hperiod := SlashInvariantFormClass.periodic_comp_ofComplex (h := 1) G
    (by simpa [MonoidHom.range_eq_map] using one_mem_strictPeriods_SL)
  have hdecay' : (G : ℍ → ℂ) =O[atImInfty] fun τ ↦ Real.exp (-(2 * Real.pi * τ.im * R)) :=
    hdecay.congr_right fun τ ↦ by
      congr 1
      ring
  have horder := UpperHalfPlane.le_orderAtInfty_of_isBigO hdecay'
  rw [UpperHalfPlane.orderAtInfty_eq_qExpansion_order one_pos hperiod
    (ModularFormClass.holo G) (ModularFormClass.bdd_at_infty G), EReal.coe_one, div_one] at horder
  have hlt := (EReal.coe_lt_coe hN).trans_le horder
  rw [EReal.coe_natCast] at hlt
  exact ENat.natCast_lt_toENNReal.mp (EReal.natCast_lt_ennrealToEReal.mp hlt)

private theorem pow_isBigO_exp {f : ℍ → ℂ} {C : ℝ}
    (h : f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) (m : ℕ) :
    (f ^ m) =O[atImInfty] fun τ ↦ Real.exp ((m * C) * τ.im) :=
  (h.pow m).congr_right fun τ ↦ by rw [← Real.exp_natCast_mul, mul_assoc]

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
theorem actual_modularWronskian_pow_twelve_invariant
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}
    (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ)) :
    (modularWronskian k F.scalarCoordinate ^ (12 : ℕ))
        ∣[12 * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1))] γ =
      modularWronskian k F.scalarCoordinate ^ (12 : ℕ) := by
  rw [show 12 * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)) =
      ((12 : ℕ) : ℤ) * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)) by norm_num,
    ModularForm.pow_slash_SL2 12 (((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1))) γ
      (modularWronskian k F.scalarCoordinate), modularWronskian_scalarCoordinate_slash F γ]
  funext τ
  simp only [Pi.pow_apply, mul_pow]
  have hχ := congrArg Units.val
    (TauCeti.ModularGroup.apply_pow_twelve_eq_one F.determinantCharacter γ)
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, one_mul] using
    congrArg (fun z : ℂ ↦ z * modularWronskian k F.scalarCoordinate τ ^ (12 : ℕ)) hχ
/-- The invariant twelfth power is holomorphic on the upper half-plane. -/
theorem actual_modularWronskian_pow_twelve_mdifferentiable
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}
    (F : HolomorphicWeakVectorForm D k) :
    MDiff (modularWronskian k F.scalarCoordinate ^ (12 : ℕ)) :=
  (TauCeti.mdifferentiable_modularWronskian F.scalarCoordinate_mdifferentiable k).pow 12
/-- The actual invariant Wronskian power has the cusp growth required of a weak form. -/
theorem actual_modularWronskian_pow_twelve_isBigO
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k) :
    ∃ C : ℝ, (modularWronskian k F.scalarCoordinate ^ (12 : ℕ)) =O[atImInfty]
      fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨C, hC⟩ := exists_modularWronskian_isBigO_exp
    F.scalarCoordinate_mdifferentiable F.scalarCoordinate_isBigO_exp k
  exact ⟨12 * C, pow_isBigO_exp hC 12⟩

/-- If every actual coefficient exponent is strictly above `C`, the invariant twelfth Wronskian
power has the sharp determinant decay rate `-24πsC`. -/
theorem actual_modularWronskian_pow_twelve_isBigO_of_coeff_exponent_gt
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k) (C : ℝ)
    (hcoeff : ∀ i n, F.coeff i n ≠ 0 → C < D.exponent i n) :
    (modularWronskian k F.scalarCoordinate ^ (12 : ℕ)) =O[atImInfty]
      fun τ ↦ Real.exp ((-24 * Real.pi * F.effectiveRank * C) * τ.im) := by
  have hW := modularWronskian_isBigO_exp F.scalarCoordinate_mdifferentiable
    (F.scalarCoordinate_isBigO_exp_of_coeff_exponent_gt C hcoeff) k
  exact (pow_isBigO_exp hW 12).congr_right fun τ ↦ by
    congr 1
    ring
/-- Once the identity-cusp growth estimate has been derived from the normally convergent component
expansions, invariance transports that one estimate to every full-group cusp. -/
theorem actual_modularWronskian_pow_twelve_isWeakForm_of_isBigO
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}
    (F : HolomorphicWeakVectorForm D k) {C : ℝ}
    (hgrowth : (modularWronskian k F.scalarCoordinate ^ (12 : ℕ)) =O[atImInfty]
      fun τ ↦ Real.exp (C * τ.im)) :
    TauCeti.IsWeakForm ⊤ (12 * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)))
      (modularWronskian k F.scalarCoordinate ^ (12 : ℕ)) where
  mdifferentiable := F.actual_modularWronskian_pow_twelve_mdifferentiable
  slash_eq γ _ := F.actual_modularWronskian_pow_twelve_invariant γ
  exists_isBigO_exp γ := by
    refine ⟨C, ?_⟩
    rw [F.actual_modularWronskian_pow_twelve_invariant γ]
    exact hgrowth
/-- The invariant Wronskian power is unconditionally an actual scalar weak form. -/
theorem actual_modularWronskian_pow_twelve_isWeakForm
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k) :
    TauCeti.IsWeakForm ⊤ (12 * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)))
      (modularWronskian k F.scalarCoordinate ^ (12 : ℕ)) := by
  obtain ⟨C, hC⟩ := F.actual_modularWronskian_pow_twelve_isBigO
  exact F.actual_modularWronskian_pow_twelve_isWeakForm_of_isBigO hC
/-- Every natural power `Δ^m` of the discriminant is bounded at the cusp by
`exp(-2πm Im τ)`. -/
theorem discriminant_pow_isBigO_exp (m : ℕ) :
    (ModularForm.discriminant ^ m : ℍ → ℂ) =O[atImInfty]
      fun τ ↦ Real.exp ((-2 * Real.pi * m) * τ.im) := by
  have hΔ : (ModularForm.discriminant : ℍ → ℂ) =O[atImInfty]
      fun τ ↦ Real.exp ((-2 * Real.pi) * τ.im) := by
    simpa [neg_mul] using CuspFormClass.exp_decay_atImInfty (h := 1)
      CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  exact (pow_isBigO_exp hΔ m).congr_right fun τ ↦ by
    congr 1
    ring
/-- Native pole clearing for the actual invariant Wronskian power. -/
theorem exists_modularForm_mul_discriminant_pow_of_modularWronskian
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k) :
    ∃ m : ℕ, ∃ G : ModularForm (⊤ : Subgroup SL(2, ℤ))
        (12 * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)) + 12 * m),
      ⇑G = (modularWronskian k F.scalarCoordinate ^ (12 : ℕ)) *
        ModularForm.discriminant ^ m :=
  TauCeti.isWeakForm_iff_exists_modularForm_coe_eq_mul_discriminant_pow.mp
    F.actual_modularWronskian_pow_twelve_isWeakForm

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

/-- After clearing the cusp pole, the sharp Wronskian rate gains exactly the discriminant order
`m`; no growth slack is introduced in this step. -/
theorem actual_clearedWronskian_isBigO_of_coeff_exponent_gt
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k) (C : ℝ)
    (hcoeff : ∀ i n, F.coeff i n ≠ 0 → C < D.exponent i n) (m : ℕ)
    (G : ModularForm (⊤ : Subgroup SL(2, ℤ))
      (12 * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)) + 12 * m))
    (hG : ⇑G = (modularWronskian k F.scalarCoordinate ^ (12 : ℕ)) *
      ModularForm.discriminant ^ m) :
    (G : ℍ → ℂ) =O[atImInfty]
      fun τ ↦ Real.exp
        (-2 * Real.pi * (12 * F.effectiveRank * C + m) * τ.im) := by
  rw [hG]
  have hmul := (F.actual_modularWronskian_pow_twelve_isBigO_of_coeff_exponent_gt C hcoeff).mul
    (discriminant_pow_isBigO_exp m)
  convert hmul using 1
  funext τ
  rw [← Real.exp_add]
  congr 1
  ring

/-- The full Sturm contradiction once nonvanishing of the actual Serre Wronskian is known.  The
strict shifted-lattice gap upgrades the requested coefficient cutoff just enough to obtain a
strict power-series order inequality; the clearing exponent then cancels exactly. -/
theorem hasEffectiveBoundedCoefficient_of_modularWronskian_ne_zero
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k)
    (hF : F.toFun ≠ 0) (hW : modularWronskian k F.scalarCoordinate ≠ 0) :
    F.HasEffectiveBoundedCoefficient := by
  by_contra hbound
  have hs : 0 < F.effectiveRank := F.effectiveRank_pos_of_toFun_ne_zero hF
  have hd : 0 < d := hs.trans_le F.effectiveRank_le
  have hcoeff : ∀ i n, F.coeff i n ≠ 0 →
      F.effectiveCoefficientBound < D.exponent i n := by
    intro i n hin
    apply lt_of_not_ge
    intro hle
    apply hbound
    change ∃ i n, F.coeff i n ≠ 0 ∧ D.exponent i n ≤ F.effectiveCoefficientBound
    exact ⟨i, n, hin, hle⟩
  obtain ⟨C, hC, hcoeffC⟩ :=
    D.exists_uniform_strict_exponent_cutoff hd F.effectiveCoefficientBound
  have hcoeff' : ∀ i n, F.coeff i n ≠ 0 → C < D.exponent i n :=
    fun i n hin ↦ hcoeffC i n (hcoeff i n hin)
  obtain ⟨m, G, hG⟩ := F.exists_modularForm_mul_discriminant_pow_of_modularWronskian
  have hGne : G ≠ 0 :=
    F.modularForm_mul_discriminant_pow_ne_zero_of_modularWronskian_ne_zero hW m G hG
  have hdecay := F.actual_clearedWronskian_isBigO_of_coeff_exponent_gt C hcoeff' m G hG
  have hweight : 0 ≤ (F.effectiveRank : ℤ) * (k + F.effectiveRank - 1) + m := by
    by_contra hneg
    have hwneg : 12 * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)) + 12 * (m : ℤ) < 0 := by
      omega
    exact hGne (ModularForm.isZero_of_neg_weight hwneg G)
  let N : ℕ :=
    ((12 * ((F.effectiveRank : ℤ) * (k + F.effectiveRank - 1)) + 12 * (m : ℤ)).toNat / 12)
  have hNR : (N : ℝ) < 12 * F.effectiveRank * C + m :=
    levelOne_sturmCutoff_lt_clearedRate hs hweight hC
  have horder := levelOne_qExpansion_order_gt_of_isBigO_exp G
    (12 * F.effectiveRank * C + m) hdecay N hNR
  have hwidth : ((⊤ : Subgroup SL(2, ℤ)).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictWidthInfty = 1 := by
    simpa [MonoidHom.range_eq_map] using Subgroup.strictWidthInfty_SL2Z
  refine hGne (ModularForm.sturm_bound_finiteIndex_SL2Z G ?_)
  rw [hwidth]
  simpa [N] using horder

/-- The effective first-coefficient bound for an arbitrary nonzero holomorphic weak
vector-valued modular form, with no congruence-kernel or rank restriction. -/
theorem hasEffectiveBoundedCoefficient
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k)
    (hF : F.toFun ≠ 0) : F.HasEffectiveBoundedCoefficient := by
  apply F.hasEffectiveBoundedCoefficient_of_modularWronskian_ne_zero hF
  exact TauCeti.modularWronskian_ne_zero F.scalarCoordinate_mdifferentiable
    F.scalarCoordinate_linearIndependent k

/-- The native finite coefficient window determines every actual weak form. -/
theorem windowLinearMap_injective
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} :
    Function.Injective (HolomorphicWeakVectorForm.windowLinearMap (D := D) (k := k)) :=
  HolomorphicWeakVectorForm.windowLinearMap_injective_of_effectiveBound
    fun F hF ↦ F.hasEffectiveBoundedCoefficient hF

/-- The full weak-form space is finite-dimensional without any congruence-kernel assumption. -/
theorem finiteDimensional
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} :
    Module.Finite ℂ (HolomorphicWeakVectorForm D k) :=
  HolomorphicWeakVectorForm.finiteDimensional_of_effectiveBound
    fun F hF ↦ F.hasEffectiveBoundedCoefficient hF

/-- Its dimension is bounded by the explicit uniform coefficient window. -/
theorem finrank_le_card_windowIndex
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} :
    Module.finrank ℂ (HolomorphicWeakVectorForm D k) ≤ Fintype.card (D.WindowIndex k) :=
  HolomorphicWeakVectorForm.finrank_le_card_windowIndex_of_effectiveBound
    fun F hF ↦ F.hasEffectiveBoundedCoefficient hF

/-- Equality on the uniform finite window implies equality of the actual functions. -/
theorem toFun_eq_of_window_eq
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}
    (F G : HolomorphicWeakVectorForm D k) (hwindow : F.window = G.window) :
    F.toFun = G.toFun :=
  F.toFun_eq_of_window_eq_of_effectiveBound
    (fun H hH ↦ H.hasEffectiveBoundedCoefficient hH) G hwindow

/-- Equality of the uniform finite windows determines the bundled actual forms themselves. -/
theorem eq_of_window_eq
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}
    (F G : HolomorphicWeakVectorForm D k) (hwindow : F.window = G.window) : F = G := by
  apply windowLinearMap_injective
  exact hwindow

/-- Vanishing of every retained coefficient recognizes the zero actual function, including an
empty component window. -/
theorem toFun_eq_zero_of_window_eq_zero
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}
    (F : HolomorphicWeakVectorForm D k)
    (hwindow : F.window = (0 : HolomorphicWeakVectorForm D k).window) :
    F.toFun = 0 :=
  F.toFun_eq_zero_of_window_eq_zero_of_effectiveBound
    (fun H hH ↦ H.hasEffectiveBoundedCoefficient hH) hwindow

end HolomorphicWeakVectorForm
end
end TauCetiRoadmap.ModularCovariantDifferentialEquations

