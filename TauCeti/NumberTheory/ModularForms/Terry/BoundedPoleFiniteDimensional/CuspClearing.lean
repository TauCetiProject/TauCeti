/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.Terry.BoundedPoleFiniteDimensional.Carrier

/-!
# Clearing uniformly bounded cusp poles

This file records the exact order and leading coefficient of the discriminant in the positive
integral parameter attached to an actual cusp width.  These are the quantitative facts needed
to clear a uniform pole cutoff without replacing it by an unscaled strict-level bound.
-/

public noncomputable section

open UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm

namespace TauCeti.BoundedPoleFiniteDimensional

/-- The discriminant is analytic in the parameter of every positive integral period. -/
theorem discriminant_analyticAt_cuspFunction_nat (N : ℕ) [NeZero N] :
    AnalyticAt ℂ (cuspFunction N ModularForm.discriminant) 0 := by
  have hperiod : (N : ℝ) ∈ (𝒮ℒ).strictPeriods := by
    rw [Subgroup.strictPeriods_SL2Z]
    exact ⟨N, by simp⟩
  simpa only [CuspForm.coe_discriminant] using
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant
      (by exact_mod_cast NeZero.pos N) hperiod

/-- At period `N`, the discriminant has exact Laurent order `N`. -/
theorem laurentQExpansion_discriminant_orderTop (N : ℕ) [NeZero N] :
    (UpperHalfPlane.laurentQExpansion N ModularForm.discriminant).orderTop =
      (N : WithTop ℤ) := by
  rw [UpperHalfPlane.laurentQExpansion_of_analyticAt
      (discriminant_analyticAt_cuspFunction_nat N),
    PowerSeries.orderTop_coe]
  have horder : (qExpansion N ModularForm.discriminant).order = N :=
    PowerSeries.order_eq_nat.mpr ⟨by simp, fun i hi ↦ by
      exact ModularForm.qExpansion_natCast_discriminant_coeff_of_lt hi⟩
  rw [horder]
  simp

/-- The coefficient at the exact leading exponent `N` is normalized to `1`. -/
theorem laurentQExpansion_discriminant_coeff_width (N : ℕ) [NeZero N] :
    (UpperHalfPlane.laurentQExpansion N ModularForm.discriminant).coeff (N : ℤ) = 1 := by
  rw [UpperHalfPlane.laurentQExpansion_of_analyticAt
    (discriminant_analyticAt_cuspFunction_nat N)]
  simp

/-- The reciprocal discriminant has exactly one pole in the standard period-one parameter. -/
theorem hasPoleBound_inv_discriminant :
    HasPoleBound ((1 : ℕ) : ℝ) 1 ModularForm.discriminant⁻¹ := by
  have hΔ := discriminant_analyticAt_cuspFunction_nat 1
  refine ⟨UpperHalfPlane.meromorphicAt_cuspFunction_inv hΔ.meromorphicAt, ?_⟩
  rw [UpperHalfPlane.laurentQExpansion_inv hΔ.meromorphicAt]
  let x := UpperHalfPlane.laurentQExpansion ((1 : ℕ) : ℝ) ModularForm.discriminant
  have hxorder : x.orderTop = (1 : WithTop ℤ) :=
    laurentQExpansion_discriminant_orderTop 1
  have hx : x ≠ 0 := by
    intro hx
    rw [hx] at hxorder
    simp at hxorder
  have hmul := HahnSeries.orderTop_mul_of_ne_zero
    (x := x) (y := x⁻¹)
    (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hx)
      (HahnSeries.leadingCoeff_ne_zero.mpr (inv_ne_zero hx)))
  rw [mul_inv_cancel₀ hx] at hmul
  simp only [HahnSeries.orderTop_one, hxorder] at hmul
  change (((-(1 : ℤ) : ℤ) : WithTop ℤ)) ≤ x⁻¹.orderTop
  have hnotop : x⁻¹.orderTop ≠ ⊤ := by
    intro htop
    rw [htop] at hmul
    simp at hmul
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp hnotop
  rw [← hz] at hmul ⊢
  norm_cast at hmul ⊢
  omega

/-- Multiplying a pole of order at most `P` by `Δ^m`, with `m ≥ P`, gives nonnegative
Laurent order at every positive integral width.  The gain is `mN`, not merely `m`. -/
theorem HasPoleBound.orderTop_mul_discriminant_pow_nonneg {N P m : ℕ} [NeZero N]
    {f : ℍ → ℂ} (hf : HasPoleBound (N : ℝ) P f) (hm : P ≤ m) :
    0 ≤ (UpperHalfPlane.laurentQExpansion N
      (f * ModularForm.discriminant ^ m)).orderTop := by
  have hΔ := discriminant_analyticAt_cuspFunction_nat N
  rw [UpperHalfPlane.laurentQExpansion_mul hf.1
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow hΔ.meromorphicAt m),
    UpperHalfPlane.laurentQExpansion_pow hΔ.meromorphicAt m,
    HahnSeries.orderTop_mul, HahnSeries.orderTop_pow,
    laurentQExpansion_discriminant_orderTop N]
  calc
    0 ≤ ((-(P : ℤ) : ℤ) : WithTop ℤ) + m • (N : WithTop ℤ) := by
      have hPmN : P ≤ m * N := hm.trans (Nat.le_mul_of_pos_right m (NeZero.pos N))
      have hnsmul : m • (N : WithTop ℤ) = (((m * N : ℕ) : ℤ) : WithTop ℤ) := by
        clear hf hΔ hm hPmN P f
        induction m with
        | zero => simp
        | succ m ih =>
          rw [succ_nsmul, ih]
          norm_cast
          simp only [Nat.succ_mul, add_comm]
      have hcast : (P : WithTop ℤ) ≤ m • (N : WithTop ℤ) := by
        rw [hnsmul]
        exact WithTop.coe_le_coe.mpr (by exact_mod_cast hPmN)
      have hcancel : (P : WithTop ℤ) + (((-(P : ℤ) : ℤ) : WithTop ℤ)) = 0 := by
        change (P : WithTop ℤ) + -(P : WithTop ℤ) = 0
        exact LinearOrderedAddCommGroupWithTop.add_neg_cancel_of_ne_top (by simp)
      calc
        0 = (P : WithTop ℤ) + (((-(P : ℤ) : ℤ) : WithTop ℤ)) := hcancel.symm
        _ ≤ m • (N : WithTop ℤ) + (((-(P : ℤ) : ℤ) : WithTop ℤ)) :=
          add_le_add_left hcast _
        _ = (((-(P : ℤ) : ℤ) : WithTop ℤ)) + m • (N : WithTop ℤ) := add_comm _ _
    _ ≤ (UpperHalfPlane.laurentQExpansion (N : ℝ) f).orderTop +
        m • (N : WithTop ℤ) := by
      simpa only [add_comm] using add_le_add_right hf.2 (m • (N : WithTop ℤ))

/-- Slashing a cleared coordinate is the cleared scalar function at that cusp. -/
theorem coordinate_mul_discriminant_pow_slash {V ι : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (b : Module.Basis ι ℂ V) (i : ι) (k : ℤ) (F : ℍ → V)
    (m : ℕ) (δ : SL(2, ℤ)) :
    (coordinate b i F * ModularForm.discriminant ^ m) ∣[k + 12 * (m : ℤ)] δ =
      scalarAtCusp b i k F δ * ModularForm.discriminant ^ m := by
  rw [show k + 12 * (m : ℤ) = k + (m : ℤ) * 12 by ring,
    ModularForm.mul_slash_SL2, ModularForm.pow_slash_SL2,
    ModularForm.discriminant_slash]
  rfl

/-- A uniform pole cutoff `P` is cleared at every actual cusp by every power `Δ^m`, `m ≥ P`. -/
theorem IsUniformlyPoleBounded.isBoundedAtImInfty_coordinate_mul_discriminant_pow_slash
    {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (b : Module.Basis ι ℂ V) (i : ι) {ρ : Representation V} [Finite ρ.range]
    {k : ℤ} {P m : ℕ} {F : ℍ → V} (hcov : IsCovariant ρ k F)
    (hpole : IsUniformlyPoleBounded b ρ k P F) (hm : P ≤ m) (δ : SL(2, ℤ)) :
    IsBoundedAtImInfty
      ((coordinate b i F * ModularForm.discriminant ^ m) ∣[k + 12 * (m : ℤ)] δ) := by
  let N := cuspWidth ρ δ
  have hN : 0 < N := cuspWidth_pos ρ δ
  let _ : NeZero N := ⟨hN.ne'⟩
  let g := scalarAtCusp b i k F δ * ModularForm.discriminant ^ m
  have hpole' := hpole.hasPoleBound i δ
  have hΔ := discriminant_analyticAt_cuspFunction_nat N
  have hgmer : MeromorphicAt (cuspFunction (N : ℝ) g) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_mul hpole'.1
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow hΔ.meromorphicAt m)
  have hgorder : 0 ≤ (UpperHalfPlane.laurentQExpansion N g).orderTop :=
    hpole'.orderTop_mul_discriminant_pow_nonneg hm
  have hgan : AnalyticAt ℂ (cuspFunction (N : ℝ) g) 0 :=
    (UpperHalfPlane.analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
      hgmer).mpr hgorder
  have hperiod : (N : ℝ) ∈ (𝒮ℒ).strictPeriods := by
    rw [Subgroup.strictPeriods_SL2Z]
    exact ⟨N, by simp⟩
  have hΔper := SlashInvariantFormClass.periodic_comp_ofComplex
    CuspForm.discriminant hperiod
  have hgper : Function.Periodic (g ∘ ofComplex) N := by
    dsimp only [N] at hΔper ⊢
    have hs := hcov.scalarAtCusp_periodic b i δ
    have hcast : (((cuspWidth ρ δ : ℝ) : ℂ)) = (cuspWidth ρ δ : ℂ) := by norm_cast
    intro z
    change scalarAtCusp b i k F δ
        (ofComplex (z + ((cuspWidth ρ δ : ℝ) : ℂ))) *
      ModularForm.discriminant
        (ofComplex (z + ((cuspWidth ρ δ : ℝ) : ℂ))) ^ m =
        scalarAtCusp b i k F δ (ofComplex z) *
          ModularForm.discriminant (ofComplex z) ^ m
    exact congrArg₂ (· * ·)
      (by rw [hcast]; simpa only [Function.comp_apply] using hs z)
      (congrArg (· ^ m) (by
        simpa only [Function.comp_apply, CuspForm.coe_discriminant] using hΔper z))
  rw [coordinate_mul_discriminant_pow_slash]
  exact ((hgan.continuousAt.tendsto.comp
    (qParam_tendsto_atImInfty (by exact_mod_cast hN))).congr
      fun τ ↦ eq_cuspFunction τ (by exact_mod_cast hN.ne') hgper).isBigO_one ℝ

/-- Every cleared coordinate is the function of a genuine scalar modular form on the actual
representation kernel. -/
theorem exists_modularForm_coordinate_mul_discriminant_pow
    {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (b : Module.Basis ι ℂ V) (i : ι) {ρ : Representation V} [Finite ρ.range]
    {k : ℤ} {P m : ℕ} {F : ℍ → V} (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) F)
    (hcov : IsCovariant ρ k F) (hpole : IsUniformlyPoleBounded b ρ k P F)
    (hm : P ≤ m) :
    ∃ f : ModularForm (kernel ρ) (k + 12 * (m : ℤ)),
      ⇑f = coordinate b i F * ModularForm.discriminant ^ m := by
  have hf := coordinate_isWeakForm b i hhol hcov hpole
  have hΔ := isWeakForm_discriminant.pow m
  refine exists_modularForm_coe_eq_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_comm (12 : ℤ) m] using hf.mul (hΔ.mono (le_top : kernel ρ ≤ ⊤))
  · exact hpole.isBoundedAtImInfty_coordinate_mul_discriminant_pow_slash b i hcov hm

end TauCeti.BoundedPoleFiniteDimensional
