/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.NumberTheory.ModularForms.WeakForm
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# Clearing explicit cusp poles with the discriminant

At a cusp of positive integral width `w`, the discriminant has Laurent order exactly `w` and
leading coefficient one.  Consequently an explicit pole bound `p ≤ m * w` is enough to show
that multiplication by `Δ ^ m` removes the principal part.  Applying this at every cusp gives a
modular form for the fixed exponent `m`, rather than merely for an unspecified sufficiently large
exponent.
-/

public noncomputable section

open Function UpperHalfPlane Filter Topology
open ModularForm CongruenceSubgroup
open scoped Manifold MatrixGroups ModularForm

namespace TauCeti

private lemma discriminant_periodic_one :
    Periodic (discriminant ∘ ofComplex) (1 : ℝ) := by
  have hΔ : IsWeakForm (Gamma 1) 12 discriminant :=
    isWeakForm_discriminant.mono le_top
  simpa using hΔ.periodic_level

private lemma discriminant_meromorphicAt_cuspFunction_one :
    MeromorphicAt (cuspFunction (1 : ℝ) discriminant) 0 := by
  have hΔ : IsWeakForm (Gamma 1) 12 discriminant :=
    isWeakForm_discriminant.mono le_top
  convert hΔ.meromorphicAt_cuspFunction_level using 1
  norm_num

private lemma discriminant_laurentQExpansion_pnat (w : ℕ+) :
    UpperHalfPlane.laurentQExpansion (w : ℝ) discriminant =
      LaurentSeries.expand ℂ w
        (UpperHalfPlane.laurentQExpansion (1 : ℝ) discriminant) := by
  simpa using UpperHalfPlane.laurentQExpansion_pnat_mul discriminant_periodic_one
    discriminant_meromorphicAt_cuspFunction_one w

/-- At positive integral width `w`, the discriminant has exact Laurent order `w`. -/
theorem discriminant_laurentQExpansion_orderTop (w : ℕ) (hw : 0 < w) :
    (UpperHalfPlane.laurentQExpansion (w : ℝ) discriminant).orderTop =
      ((w : ℤ) : WithTop ℤ) := by
  let wp : ℕ+ := ⟨w, hw⟩
  have hΔan : AnalyticAt ℂ (cuspFunction (1 : ℝ) discriminant) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL
  rw [show (w : ℝ) = (wp : ℝ) by rfl, discriminant_laurentQExpansion_pnat wp,
    LaurentSeries.orderTop_expand, UpperHalfPlane.laurentQExpansion_of_analyticAt hΔan,
    PowerSeries.orderTop_coe, ModularForm.discriminant_qExpansion_order]
  simp [wp]

/-- At positive integral width `w`, the coefficient of `q_w ^ w` in `Δ` is one. -/
theorem discriminant_laurentQExpansion_coeff_width (w : ℕ) (hw : 0 < w) :
    (UpperHalfPlane.laurentQExpansion (w : ℝ) discriminant).coeff (w : ℤ) = 1 := by
  let wp : ℕ+ := ⟨w, hw⟩
  have hΔan : AnalyticAt ℂ (cuspFunction (1 : ℝ) discriminant) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL
  rw [show (w : ℝ) = (wp : ℝ) by rfl, discriminant_laurentQExpansion_pnat wp,
    show (w : ℤ) = (wp : ℤ) * (1 : ℤ) by simp [wp], LaurentSeries.coeff_expand_mul,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hΔan]
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num,
    HahnSeries.ofPowerSeries_apply_coeff]
  exact ModularForm.discriminant_qExpansion_coeff_one

/-- At positive integral width, the discriminant's Laurent leading coefficient is one. -/
theorem discriminant_laurentQExpansion_leadingCoeff (w : ℕ) (hw : 0 < w) :
    (UpperHalfPlane.laurentQExpansion (w : ℝ) discriminant).leadingCoeff = 1 := by
  let D := UpperHalfPlane.laurentQExpansion (w : ℝ) discriminant
  have hcoeff : D.coeff (w : ℤ) = 1 :=
    discriminant_laurentQExpansion_coeff_width w hw
  have hDne : D ≠ 0 := by
    intro hD
    rw [hD] at hcoeff
    simp at hcoeff
  have horder : D.order = (w : ℤ) := by
    apply WithTop.coe_injective
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hDne]
    exact discriminant_laurentQExpansion_orderTop w hw
  rw [HahnSeries.leadingCoeff_eq, horder]
  exact hcoeff

/-- An explicit pole bound `p ≤ m * w` makes `f * Δ ^ m` holomorphic at a cusp of width `w`. -/
theorem orderTop_laurentQExpansion_mul_discriminant_pow_nonneg
    {f : ℍ → ℂ} (w p m : ℕ) (hw : 0 < w)
    (hfmer : MeromorphicAt (cuspFunction (w : ℝ) f) 0)
    (hpole : ((-(p : ℤ) : ℤ) : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion (w : ℝ) f).orderTop)
    (hclear : p ≤ m * w) :
    0 ≤ (UpperHalfPlane.laurentQExpansion (w : ℝ)
      (f * discriminant ^ m)).orderTop := by
  let A := UpperHalfPlane.laurentQExpansion (w : ℝ) f
  let D := UpperHalfPlane.laurentQExpansion (w : ℝ) discriminant
  let wp : ℕ+ := ⟨w, hw⟩
  have hΔmer : MeromorphicAt (cuspFunction (w : ℝ) discriminant) 0 := by
    simpa [wp] using UpperHalfPlane.meromorphicAt_cuspFunction_pnat_mul one_pos
      discriminant_periodic_one discriminant_meromorphicAt_cuspFunction_one wp
  have hseries : UpperHalfPlane.laurentQExpansion (w : ℝ) (f * discriminant ^ m) =
      A * D ^ m := by
    dsimp [A, D]
    rw [UpperHalfPlane.laurentQExpansion_mul hfmer
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow hΔmer m),
      UpperHalfPlane.laurentQExpansion_pow hΔmer m]
  have hD : D.orderTop = ((w : ℤ) : WithTop ℤ) := by
    exact discriminant_laurentQExpansion_orderTop w hw
  have hDpow : (D ^ m).orderTop = (((m : ℤ) * (w : ℤ)) : WithTop ℤ) := by
    rw [HahnSeries.orderTop_pow, hD]
    norm_cast
  rw [hseries, HahnSeries.orderTop_mul, hDpow]
  cases hA : A.orderTop using WithTop.recTopCoe with
  | top => simp
  | coe a =>
      rw [hA] at hpole
      norm_cast at hpole ⊢
      omega

/-- The explicit local pole inequality makes the discriminant-cleared function bounded at the
cusp.  This statement includes the case `f = 0`, whose Laurent order is `⊤`. -/
theorem isBoundedAtImInfty_mul_discriminant_pow_of_cuspPoleBound
    {f : ℍ → ℂ} (w p m : ℕ) (hw : 0 < w)
    (hfper : Periodic (f ∘ ofComplex) (w : ℝ))
    (hfmer : MeromorphicAt (cuspFunction (w : ℝ) f) 0)
    (hpole : ((-(p : ℤ) : ℤ) : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion (w : ℝ) f).orderTop)
    (hclear : p ≤ m * w) :
    IsBoundedAtImInfty (f * discriminant ^ m) := by
  have hnonneg := orderTop_laurentQExpansion_mul_discriminant_pow_nonneg
    w p m hw hfmer hpole hclear
  let wp : ℕ+ := ⟨w, hw⟩
  have hΔmer : MeromorphicAt (cuspFunction (w : ℝ) discriminant) 0 := by
    simpa [wp] using UpperHalfPlane.meromorphicAt_cuspFunction_pnat_mul one_pos
      discriminant_periodic_one discriminant_meromorphicAt_cuspFunction_one wp
  have hΔper : Periodic (discriminant ∘ ofComplex) (w : ℝ) := by
    convert discriminant_periodic_one.nsmul w using 1
    norm_num [nsmul_eq_mul]
  have hΔpowper : Periodic (((discriminant ^ m : ℍ → ℂ) ∘ ofComplex)) (w : ℝ) := by
    intro z
    exact congrArg (· ^ m) (hΔper z)
  have hprodper : Periodic (((f * discriminant ^ m) : ℍ → ℂ) ∘ ofComplex) (w : ℝ) := by
    intro z
    exact congrArg₂ (· * ·) (hfper z) (hΔpowper z)
  have hprodmer : MeromorphicAt (cuspFunction (w : ℝ) (f * discriminant ^ m)) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_mul hfmer
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow hΔmer m)
  have ht := UpperHalfPlane.tendsto_laurentQExpansion_coeff_zero
    (by exact_mod_cast hw) hprodper hprodmer hnonneg
  exact Tendsto.isBigO_one ℝ ht

/-- Explicit pole bounds at every cusp produce the all-cusp boundedness hypothesis used by the
native scalar modular-form and VVMF comparison APIs. -/
theorem forall_isBoundedAtImInfty_slash_mul_discriminant_pow_of_cuspPoleBounds
    {k : ℤ} {f : ℍ → ℂ} (m : ℕ) (w p : SL(2, ℤ) → ℕ)
    (hw : ∀ g, 0 < w g)
    (hperiodic : ∀ g, Periodic (((f ∣[k] g) : ℍ → ℂ) ∘ ofComplex) (w g : ℝ))
    (hmeromorphic : ∀ g, MeromorphicAt (cuspFunction (w g : ℝ) (f ∣[k] g)) 0)
    (hpole : ∀ g, ((-(p g : ℤ) : ℤ) : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion (w g : ℝ) (f ∣[k] g)).orderTop)
    (hclear : ∀ g, p g ≤ m * w g) :
    ∀ g : SL(2, ℤ), IsBoundedAtImInfty
      ((((f * discriminant ^ m) : ℍ → ℂ) ∣[k + 12 * (m : ℤ)] g)) := by
  have hΔm := isWeakForm_discriminant.pow m
  have hweight : k + 12 * (m : ℤ) = k + (m : ℤ) * 12 := by ring
  intro g
  rw [hweight, mul_slash_SL2, hΔm.slash_eq g (Subgroup.mem_top g)]
  exact isBoundedAtImInfty_mul_discriminant_pow_of_cuspPoleBound
    (w g) (p g) m (hw g) (hperiodic g) (hmeromorphic g) (hpole g) (hclear g)

/-- Fixed-exponent all-cusp pole clearing.  No nonnegativity assumption on the resulting weight
is needed: the native modular-form construction works in every integral weight. -/
theorem IsWeakForm.exists_modularForm_coe_eq_mul_discriminant_pow_of_cuspPoleBounds
    {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ k f) (m : ℕ) (w p : SL(2, ℤ) → ℕ)
    (hw : ∀ g, 0 < w g)
    (hperiodic : ∀ g, Periodic (((f ∣[k] g) : ℍ → ℂ) ∘ ofComplex) (w g : ℝ))
    (hmeromorphic : ∀ g, MeromorphicAt (cuspFunction (w g : ℝ) (f ∣[k] g)) 0)
    (hpole : ∀ g, ((-(p g : ℤ) : ℤ) : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion (w g : ℝ) (f ∣[k] g)).orderTop)
    (hclear : ∀ g, p g ≤ m * w g) :
    ∃ F : ModularForm Γ (k + 12 * m), ⇑F = f * discriminant ^ m := by
  have hΔm := isWeakForm_discriminant.pow m
  have hprod : IsWeakForm Γ (k + 12 * m) (f * discriminant ^ m) := by
    convert hf.mul (hΔm.mono (le_top : Γ ≤ ⊤)) using 1
    ring
  exact exists_modularForm_coe_eq_iff.mpr ⟨hprod,
    forall_isBoundedAtImInfty_slash_mul_discriminant_pow_of_cuspPoleBounds
      m w p hw hperiodic hmeromorphic hpole hclear⟩

/-- The modular form obtained by fixed-exponent pole clearing recovers the weak form after
division by `Δ ^ m`, since the discriminant does not vanish on the upper half-plane. -/
theorem IsWeakForm.exists_modularForm_and_eq_div_discriminant_pow_of_cuspPoleBounds
    {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} [Γ.FiniteIndex]
    (hf : IsWeakForm Γ k f) (m : ℕ) (w p : SL(2, ℤ) → ℕ)
    (hw : ∀ g, 0 < w g)
    (hperiodic : ∀ g, Periodic (((f ∣[k] g) : ℍ → ℂ) ∘ ofComplex) (w g : ℝ))
    (hmeromorphic : ∀ g, MeromorphicAt (cuspFunction (w g : ℝ) (f ∣[k] g)) 0)
    (hpole : ∀ g, ((-(p g : ℤ) : ℤ) : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion (w g : ℝ) (f ∣[k] g)).orderTop)
    (hclear : ∀ g, p g ≤ m * w g) :
    ∃ F : ModularForm Γ (k + 12 * m),
      ⇑F = f * discriminant ^ m ∧ ∀ τ, f τ = F τ / discriminant τ ^ m := by
  obtain ⟨F, hF⟩ := hf.exists_modularForm_coe_eq_mul_discriminant_pow_of_cuspPoleBounds
    m w p hw hperiodic hmeromorphic hpole hclear
  refine ⟨F, hF, fun τ ↦ ?_⟩
  rw [hF]
  exact (mul_div_cancel_right₀ (f τ) (pow_ne_zero m (discriminant_ne_zero τ))).symm

end TauCeti
