/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.NoncongruenceUniformCoefficientDetermination.Analytic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Sturm argument for uniform noncongruence coefficient determination

This is the Sturm stage of the endpoint attributed in the parent module to
`TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, accepted in PR 5007.
-/

public section

open Asymptotics Complex Filter Function Matrix.SpecialLinearGroup ModularForm UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups Topology
namespace TauCetiRoadmap.ModularCovariantDifferentialEquations

noncomputable section
/-! ### The universal twelfth power of a determinant character -/

/-- Contrapositive form of the native full-group Sturm theorem: the expansion order of a
nonzero level-one modular form cannot lie strictly above its Sturm bound. -/
theorem levelOne_qExpansion_order_not_above_sturm {k : ℤ}
    (G : ModularForm ((⊤ : Subgroup SL(2, ℤ)).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) k) (hG : G ≠ 0) :
    ¬ (↑((k * (⊤ : Subgroup SL(2, ℤ)).index).toNat / 12) : ℕ∞) <
      (qExpansion (((⊤ : Subgroup SL(2, ℤ)).map
        (Matrix.SpecialLinearGroup.mapGL ℝ)).strictWidthInfty) G).order := by
  intro horder
  exact hG (ModularForm.sturm_bound_finiteIndex_SL2Z G horder)

/-- Exponential decay faster than the `n`-th Fourier mode forces the corresponding level-one
`q`-coefficient to vanish.  This is the quantitative bridge from the sharp analytic Wronskian
estimate to the native power-series order used by the Sturm theorem. -/
theorem levelOne_qExpansion_coeff_eq_zero_of_isBigO_exp {k : ℤ}
    (G : ModularForm (⊤ : Subgroup SL(2, ℤ)) k) (R : ℝ)
    (hdecay : (G : ℍ → ℂ) =O[atImInfty]
      fun τ ↦ Real.exp (-2 * Real.pi * R * τ.im))
    (n : ℕ) (hn : (n : ℝ) < R) : (qExpansion 1 G).coeff n = 0 := by
  obtain ⟨C, hCpos, hC⟩ := hdecay.exists_pos
  rw [isBigOWith_iff, atImInfty, eventually_comap, eventually_atTop] at hC
  obtain ⟨A, hA⟩ := hC
  have hbound (t : ℝ) (ht : max A 1 ≤ t) :
      ‖(qExpansion 1 G).coeff n‖ ≤ C * Real.exp (-2 * Real.pi * (R - n) * t) := by
    have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_right A 1).trans ht)
    rw [ModularFormClass.qExpansion_coeff_eq_intervalIntegral (t := t) G zero_lt_one
      (by simpa [MonoidHom.range_eq_map] using one_mem_strictPeriods_SL) n ht0]
    simp only [one_div, inv_one, one_mul, ofReal_one]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C * Real.exp (-2 * Real.pi * (R - n) * t)) fun u hu ↦ ?_).trans ?_
    · rw [norm_mul]
      grw [hA t (le_max_left A 1 |>.trans ht)
          ⟨u + t * Complex.I, by simpa using ht0⟩ (by simp)]
      simp only [norm_inv, norm_pow, Function.Periodic.norm_qParam, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
        zero_add, mul_one, zero_mul, add_zero, div_one,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [show (⟨u + t * Complex.I, by simpa using ht0⟩ : ℍ).im = t by simp,
        ← Real.exp_natCast_mul]
      apply le_of_eq
      calc
        (Real.exp (n * (-2 * Real.pi * t)))⁻¹ *
              (C * Real.exp (-2 * Real.pi * R * t)) =
            C * ((Real.exp (n * (-2 * Real.pi * t)))⁻¹ *
              Real.exp (-2 * Real.pi * R * t)) := by ring
        _ = C * (Real.exp (-(n * (-2 * Real.pi * t))) *
              Real.exp (-2 * Real.pi * R * t)) := by rw [Real.exp_neg]
        _ = C * Real.exp (-(n * (-2 * Real.pi * t)) +
              (-2 * Real.pi * R * t)) := by rw [Real.exp_add]
        _ = C * Real.exp (-2 * Real.pi * (R - n) * t) := by congr 2 <;> ring
    · norm_num
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-2 * Real.pi * (R - n) * t))
      atTop (𝓝 0) := by
    have hrate : 0 < 2 * Real.pi * (R - n) := mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (sub_pos.mpr hn)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * Real.pi * (R - n)) * t))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate))
    convert (tendsto_const_nhds (x := C)).mul hexp using 1 <;> norm_num
  have hnonneg : 0 ≤ ‖(qExpansion 1 G).coeff n‖ := norm_nonneg _
  have hev : ∀ᶠ t in atTop,
      ‖(qExpansion 1 G).coeff n‖ ≤ C * Real.exp (-2 * Real.pi * (R - n) * t) :=
    eventually_ge_atTop (max A 1) |>.mono fun t ht ↦ hbound t ht
  have hle : ‖(qExpansion 1 G).coeff n‖ ≤ 0 := ge_of_tendsto hlim hev
  exact norm_eq_zero.mp (le_antisymm hle hnonneg)

/-- Hence any integral cutoff strictly below the exponential decay order lies strictly below the
native level-one `q`-expansion order. -/
theorem levelOne_qExpansion_order_gt_of_isBigO_exp {k : ℤ}
    (G : ModularForm (⊤ : Subgroup SL(2, ℤ)) k) (R : ℝ)
    (hdecay : (G : ℍ → ℂ) =O[atImInfty]
      fun τ ↦ Real.exp (-2 * Real.pi * R * τ.im))
    (N : ℕ) (hN : (N : ℝ) < R) :
    (N : ℕ∞) < (qExpansion 1 G).order := by
  have hNs : (N : ℕ∞) < (N + 1 : ℕ) := by
    exact_mod_cast Nat.lt_succ_self N
  refine hNs.trans_le (PowerSeries.nat_le_order (qExpansion 1 G) (N + 1) fun n hn ↦ ?_)
  apply levelOne_qExpansion_coeff_eq_zero_of_isBigO_exp G R hdecay n
  have hnN : n ≤ N := Nat.lt_succ_iff.mp hn
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hnN
  exact hnR.trans_lt hN

namespace HolomorphicWeakVectorForm

/-- The elementary abelianized `S,T` calculation behind the universal exponent twelve.

For commuting target elements, the modular relations `S⁴ = 1` and `(ST)³ = S²` force the image
of `T` to have twelfth power one.  The full determinant-character theorem applies this lemma to
the determinant representation and then uses generation by `S,T`. -/
theorem translation_twelfth_power_of_relations {A : Type*} [CommGroup A] (a b : A)
    (hS : a ^ 4 = 1) (hR : (a * b) ^ 3 = a ^ 2) : b ^ 12 = 1 := by
  have hab : a * b ^ 3 = 1 := by
    calc
      a * b ^ 3 = (a * b) ^ 3 * (a ^ 2)⁻¹ := by
        rw [mul_pow, eq_mul_inv_iff_mul_eq]
        simp only [pow_succ]
        ac_rfl
      _ = a ^ 2 * (a ^ 2)⁻¹ := by rw [hR]
      _ = 1 := mul_inv_cancel _
  have hb3 : b ^ 3 = a⁻¹ := by
    have h := congrArg (fun x ↦ a⁻¹ * x) hab
    simpa [mul_assoc] using h
  calc
    b ^ 12 = (b ^ 3) ^ 4 := by rw [show 12 = 3 * 4 by norm_num, pow_mul]
    _ = (a⁻¹) ^ 4 := by rw [hb3]
    _ = (a ^ 4)⁻¹ := by rw [inv_pow]
    _ = 1 := by rw [hS, inv_one]
/-- The corresponding twelfth-power statement for the image of `S`. -/
theorem inversion_twelfth_power_of_fourth_power {A : Type*} [Group A] (a : A)
    (hS : a ^ 4 = 1) : a ^ 12 = 1 := by
  calc
    a ^ 12 = (a ^ 4) ^ 3 := by rw [show 12 = 4 * 3 by norm_num, pow_mul]
    _ = 1 := by rw [hS, one_pow]
/-- The defining fourth-power relation for the standard inversion generator. -/
theorem modular_S_fourth_power : ModularGroup.S ^ 4 = (1 : SL(2, ℤ)) := by
  calc
    ModularGroup.S ^ 4 = (ModularGroup.S * ModularGroup.S) *
        (ModularGroup.S * ModularGroup.S) := by norm_num [pow_succ, mul_assoc]
    _ = (-1) * (-1) := by rw [ModularGroup.S_mul_S_eq]
    _ = 1 := by simp
/-- The defining relation `(ST)³ = S²`, retained at the actual matrix level. -/
theorem modular_ST_cube : (ModularGroup.S * ModularGroup.T) ^ 3 = ModularGroup.S ^ 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ModularGroup.S, ModularGroup.T, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
/-- The determinant of translation on the actual value span has twelfth power one. -/
theorem determinantCharacter_T_twelfth {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}
    (F : HolomorphicWeakVectorForm D k) :
      F.determinantCharacter ModularGroup.T ^ 12 = 1 := by
  apply translation_twelfth_power_of_relations
  · simpa only [map_pow, map_one] using congrArg F.determinantCharacter modular_S_fourth_power
  · simpa only [map_mul, map_pow] using congrArg F.determinantCharacter modular_ST_cube
/-- The determinant of inversion on the actual value span also has twelfth power one. -/
theorem determinantCharacter_S_twelfth {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}
    (F : HolomorphicWeakVectorForm D k) :
      F.determinantCharacter ModularGroup.S ^ 12 = 1 := by
  apply inversion_twelfth_power_of_fourth_power
  simpa only [map_pow, map_one] using congrArg F.determinantCharacter modular_S_fourth_power
/-- The subgroup on which the determinant character has trivial twelfth power. -/
def determinantTwelfthKernel {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}
    (F : HolomorphicWeakVectorForm D k) : Subgroup SL(2, ℤ) where
  carrier := {γ | F.determinantCharacter γ ^ 12 = 1}
  one_mem' := by simp
  mul_mem' {γ δ} hγ hδ := by
    change F.determinantCharacter γ ^ 12 = 1 at hγ
    change F.determinantCharacter δ ^ 12 = 1 at hδ
    change F.determinantCharacter (γ * δ) ^ 12 = 1
    simp only [map_mul, mul_pow, hγ, hδ, one_mul]
  inv_mem' {γ} hγ := by
    change F.determinantCharacter γ ^ 12 = 1 at hγ
    change F.determinantCharacter γ⁻¹ ^ 12 = 1
    simp only [map_inv, inv_pow, hγ, inv_one]
/-- Every determinant character of the actual stable representation has exponent dividing twelve.
This uses the concrete `S,T` relations and their generation of `SL₂(ℤ)`, rather than a finite-image
or congruence-kernel hypothesis. -/
theorem determinantCharacter_twelfth {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}
    (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ)) :
    F.determinantCharacter γ ^ 12 = 1 := by
  have hST : ({ModularGroup.S, ModularGroup.T * ModularGroup.S} : Set SL(2, ℤ)) ≤
      F.determinantTwelfthKernel := by
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact F.determinantCharacter_S_twelfth
    · rw [Set.mem_singleton_iff] at hg
      subst g
      exact F.determinantTwelfthKernel.mul_mem
        F.determinantCharacter_T_twelfth F.determinantCharacter_S_twelfth
  have htop : F.determinantTwelfthKernel = ⊤ := by
    apply top_unique
    rw [← TauCeti.Matrix.SpecialLinearGroup.closure_S_T_mul_S]
    rw [Subgroup.closure_le]
    exact hST
  have hγ : γ ∈ F.determinantTwelfthKernel := by
    rw [htop]
    trivial
  exact hγ
/-- The twelfth power of the actual Wronskian is an invariant scalar weak form. -/
theorem actual_serreWronskian_pow_twelve_invariant
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}
    (F : HolomorphicWeakVectorForm D k) (γ : SL(2, ℤ)) :
    (serreWronskian k F.scalarCoordinate ^ (12 : ℕ))
        ∣[12 * wronskianWeight F.effectiveRank k] γ =
      serreWronskian k F.scalarCoordinate ^ (12 : ℕ) := by
  rw [show 12 * wronskianWeight F.effectiveRank k =
      ((12 : ℕ) : ℤ) * wronskianWeight F.effectiveRank k by norm_num,
    ModularForm.pow_slash_SL2 12 (wronskianWeight F.effectiveRank k) γ
      (serreWronskian k F.scalarCoordinate), actual_serreWronskian_slash F γ]
  funext τ
  simp only [Pi.pow_apply, mul_pow]
  have hχ := congrArg Units.val (F.determinantCharacter_twelfth γ)
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, one_mul] using
    congrArg (fun z : ℂ ↦ z * serreWronskian k F.scalarCoordinate τ ^ (12 : ℕ)) hχ
/-- The invariant twelfth power is holomorphic on the upper half-plane. -/
theorem actual_serreWronskian_pow_twelve_mdifferentiable
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}
    (F : HolomorphicWeakVectorForm D k) :
    MDiff (serreWronskian k F.scalarCoordinate ^ (12 : ℕ)) :=
  (serreWronskian_mdifferentiable F.scalarCoordinate
    F.scalarCoordinate_mdifferentiable k).pow 12
/-- The actual invariant Wronskian power has the cusp growth required of a weak form. -/
theorem actual_serreWronskian_pow_twelve_isBigO
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k) :
    ∃ C : ℝ, (serreWronskian k F.scalarCoordinate ^ (12 : ℕ)) =O[atImInfty]
      fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨C, hC⟩ := serreWronskian_isBigO_exp F.scalarCoordinate
    F.scalarCoordinate_mdifferentiable F.scalarCoordinate_isBigO_exp k
  refine ⟨12 * C, ?_⟩
  convert hC.pow 12 using 1
  funext τ
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

/-- If every actual coefficient exponent is strictly above `C`, the invariant twelfth Wronskian
power has the sharp determinant decay rate `-24πsC`. -/
theorem actual_serreWronskian_pow_twelve_isBigO_of_coeff_exponent_gt
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k) (C : ℝ)
    (hcoeff : ∀ i n, F.coeff i n ≠ 0 → C < D.exponent i n) :
    (serreWronskian k F.scalarCoordinate ^ (12 : ℕ)) =O[atImInfty]
      fun τ ↦ Real.exp ((-24 * Real.pi * F.effectiveRank * C) * τ.im) := by
  have hW := serreWronskian_isBigO_exp_same F.scalarCoordinate
    F.scalarCoordinate_mdifferentiable (-2 * Real.pi * C)
    (F.scalarCoordinate_isBigO_exp_of_coeff_exponent_gt C hcoeff) k
  convert hW.pow 12 using 1
  funext τ
  rw [← Real.exp_natCast_mul]
  congr 1
  ring
/-- Once the identity-cusp growth estimate has been derived from the normally convergent component
expansions, invariance transports that one estimate to every full-group cusp. -/
theorem actual_serreWronskian_pow_twelve_isWeakForm_of_isBigO
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ}
    (F : HolomorphicWeakVectorForm D k) {C : ℝ}
    (hgrowth : (serreWronskian k F.scalarCoordinate ^ (12 : ℕ)) =O[atImInfty]
      fun τ ↦ Real.exp (C * τ.im)) :
    TauCeti.IsWeakForm ⊤ (12 * wronskianWeight F.effectiveRank k)
      (serreWronskian k F.scalarCoordinate ^ (12 : ℕ)) where
  mdifferentiable := F.actual_serreWronskian_pow_twelve_mdifferentiable
  slash_eq γ _ := F.actual_serreWronskian_pow_twelve_invariant γ
  exists_isBigO_exp γ := by
    refine ⟨C, ?_⟩
    rw [F.actual_serreWronskian_pow_twelve_invariant γ]
    exact hgrowth
/-- The invariant Wronskian power is unconditionally an actual scalar weak form. -/
theorem actual_serreWronskian_pow_twelve_isWeakForm
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k) :
    TauCeti.IsWeakForm ⊤ (12 * wronskianWeight F.effectiveRank k)
      (serreWronskian k F.scalarCoordinate ^ (12 : ℕ)) := by
  obtain ⟨C, hC⟩ := F.actual_serreWronskian_pow_twelve_isBigO
  exact F.actual_serreWronskian_pow_twelve_isWeakForm_of_isBigO hC
/-- The exact exponential cusp rate of every natural power of the discriminant. -/
theorem discriminant_pow_isBigO_exp (m : ℕ) :
    (ModularForm.discriminant ^ m : ℍ → ℂ) =O[atImInfty]
      fun τ ↦ Real.exp ((-2 * Real.pi * m) * τ.im) := by
  have hΔ : (ModularForm.discriminant : ℍ → ℂ) =O[atImInfty]
      fun τ ↦ Real.exp ((-2 * Real.pi) * τ.im) := by
    simpa [neg_mul] using CuspFormClass.exp_decay_atImInfty (h := 1)
      CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  convert hΔ.pow m using 1
  funext τ
  rw [← Real.exp_natCast_mul]
  congr 1
  ring
/-- Native pole clearing for the actual invariant Wronskian power. -/
theorem exists_modularForm_mul_discriminant_pow_of_serreWronskian
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k) :
    ∃ m : ℕ, ∃ G : ModularForm (⊤ : Subgroup SL(2, ℤ))
        (12 * wronskianWeight F.effectiveRank k + 12 * m),
      ⇑G = (serreWronskian k F.scalarCoordinate ^ (12 : ℕ)) *
        ModularForm.discriminant ^ m :=
  TauCeti.isWeakForm_iff_exists_modularForm_coe_eq_mul_discriminant_pow.mp
    F.actual_serreWronskian_pow_twelve_isWeakForm

/-- Pole clearing preserves nonvanishing of the actual Wronskian because `Δ` has no zeros on the
upper half-plane. -/
theorem modularForm_mul_discriminant_pow_ne_zero_of_serreWronskian_ne_zero
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k)
    (hW : serreWronskian k F.scalarCoordinate ≠ 0) (m : ℕ)
    (G : ModularForm (⊤ : Subgroup SL(2, ℤ))
      (12 * wronskianWeight F.effectiveRank k + 12 * m))
    (hG : ⇑G = (serreWronskian k F.scalarCoordinate ^ (12 : ℕ)) *
      ModularForm.discriminant ^ m) :
    G ≠ 0 := by
  intro hzero
  have hprod : (serreWronskian k F.scalarCoordinate ^ (12 : ℕ)) *
      ModularForm.discriminant ^ m = 0 := by
    rw [← hG, hzero]
    rfl
  have hpow : serreWronskian k F.scalarCoordinate ^ (12 : ℕ) = 0 := by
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
      (12 * wronskianWeight F.effectiveRank k + 12 * m))
    (hG : ⇑G = (serreWronskian k F.scalarCoordinate ^ (12 : ℕ)) *
      ModularForm.discriminant ^ m) :
    (G : ℍ → ℂ) =O[atImInfty]
      fun τ ↦ Real.exp
        (-2 * Real.pi * (12 * F.effectiveRank * C + m) * τ.im) := by
  rw [hG]
  have hmul := (F.actual_serreWronskian_pow_twelve_isBigO_of_coeff_exponent_gt C hcoeff).mul
    (discriminant_pow_isBigO_exp m)
  convert hmul using 1
  funext τ
  rw [← Real.exp_add]
  congr 1
  ring

/-- The full Sturm contradiction once nonvanishing of the actual Serre Wronskian is known.  The
strict shifted-lattice gap upgrades the requested coefficient cutoff just enough to obtain a
strict power-series order inequality; the clearing exponent then cancels exactly. -/
theorem hasEffectiveBoundedCoefficient_of_serreWronskian_ne_zero
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k)
    (hF : F.toFun ≠ 0) (hW : serreWronskian k F.scalarCoordinate ≠ 0) :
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
  obtain ⟨m, G, hG⟩ := F.exists_modularForm_mul_discriminant_pow_of_serreWronskian
  have hGne : G ≠ 0 :=
    F.modularForm_mul_discriminant_pow_ne_zero_of_serreWronskian_ne_zero hW m G hG
  have hdecay := F.actual_clearedWronskian_isBigO_of_coeff_exponent_gt C hcoeff' m G hG
  let K : ℤ := wronskianWeight F.effectiveRank k
  have hKm : 0 ≤ K + m := by
    by_contra hneg
    have hwneg : 12 * wronskianWeight F.effectiveRank k + 12 * (m : ℤ) < 0 := by
      change 12 * K + 12 * (m : ℤ) < 0
      omega
    exact hGne (ModularForm.isZero_of_neg_weight hwneg G)
  let N : ℕ :=
    ((12 * wronskianWeight F.effectiveRank k + 12 * (m : ℤ)).toNat / 12)
  have hN_eq : N = (K + m).toNat := by
    simp only [N, K]
    rw [show 12 * wronskianWeight F.effectiveRank k + 12 * (m : ℤ) =
      12 * (wronskianWeight F.effectiveRank k + m) by ring]
    omega
  have hKR : (K + m : ℤ) < 12 * F.effectiveRank * C + m := by
    dsimp only [K]
    rw [wronskianWeight_eq]
    simp only [HolomorphicWeakVectorForm.effectiveCoefficientBound] at hC
    have hmul := mul_lt_mul_of_pos_left hC
      (show 0 < 12 * (F.effectiveRank : ℝ) by positivity)
    change (((F.effectiveRank : ℤ) * (k + (F.effectiveRank : ℤ) - 1) +
      (m : ℤ) : ℤ) : ℝ) < 12 * (F.effectiveRank : ℝ) * C + m
    push_cast
    nlinarith
  have hNR : (N : ℝ) < 12 * F.effectiveRank * C + m := by
    rw [hN_eq]
    have hNatCast : ((K + m).toNat : ℝ) = (K + m : ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg hKm
    rw [hNatCast]
    exact hKR
  have horder := levelOne_qExpansion_order_gt_of_isBigO_exp G
    (12 * F.effectiveRank * C + m) hdecay N hNR
  have hwidth : ((⊤ : Subgroup SL(2, ℤ)).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictWidthInfty = 1 := by
    simpa [MonoidHom.range_eq_map] using Subgroup.strictWidthInfty_SL2Z
  apply levelOne_qExpansion_order_not_above_sturm G hGne
  rw [hwidth]
  simpa [N] using horder

/-- The effective first-coefficient bound for an arbitrary nonzero holomorphic weak
vector-valued modular form, with no congruence-kernel or rank restriction. -/
theorem hasEffectiveBoundedCoefficient
    {d : ℕ} {D : NormalizedCuspData d} {k : ℤ} (F : HolomorphicWeakVectorForm D k)
    (hF : F.toFun ≠ 0) : F.HasEffectiveBoundedCoefficient := by
  apply F.hasEffectiveBoundedCoefficient_of_serreWronskian_ne_zero hF
  exact serreWronskian_ne_zero k F.scalarCoordinate
    F.scalarCoordinate_mdifferentiable F.scalarCoordinate_linearIndependent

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

