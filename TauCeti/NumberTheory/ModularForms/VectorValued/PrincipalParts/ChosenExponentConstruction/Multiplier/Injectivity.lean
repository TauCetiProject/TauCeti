/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.Multiplier.Inputs

/-!
# Independent high-decay injectivity from a nonvanishing scalar multiplier

A nonvanishing actual weak form with a gauged nonzero limit reduces high-decay kernel elements
to holomorphic invariant functions of weight zero tending to zero. The native level-one constant
function theorem then kills them. This argument assumes no initial principal-map surjectivity.
-/

noncomputable section
public section

open Function UpperHalfPlane
open TauCeti.PrincipalPartsOfVectorValuedModularForms
open scoped MatrixGroups Manifold Topology

namespace TauCeti.ModularForm.VectorValued

/-- Integral compatible high gauges kill all nonpositive coefficients in the initial gauge. -/
theorem kernel_nonpositive_coeff_of_re_le {d : ℕ} {k : ℤ} {ρ : Representation d}
    (e μ : Exponent ρ) (hμ : ∀ j, (e.value j).re ≤ (μ.value j).re)
    (F : (actualPrincipalFamily k ρ).Kernel μ) :
    ∀ j n, n ≤ (0 : ℤ) → gaugeCoeff e.value F.val.val j n = 0 := by
  let S := actualPrincipalFamily k ρ
  let g := ActualPrincipalFamily.integerGauge e μ
  have hvalues : μ.value = e.value + fun j ↦ (g.shift j : ℂ) := funext g.value_eq
  intro j n hn
  have hshift : 0 ≤ g.shift j := by
    have h := hμ j
    rw [g.value_eq j] at h
    have hr : (0 : ℝ) ≤ (g.shift j : ℝ) := by simpa using h
    exact_mod_cast hr
  let m := (g.shift j - n).toNat
  have hm : -(m : ℤ) + g.shift j = n := by dsimp [m]; omega
  have h := DFunLike.congr_fun (congrFun F.property j) m
  rw [S.principalMap_apply, S.coeff_eq_native, hvalues] at h
  rw [gaugeCoeff_add_intCast
    (((S.exact_weakSpace _).mp F.val.property).meromorphicAt_cuspFunction_gaugeComponent
      e.translation_eq j) g.shift, hm] at h
  exact h

/-- Vanishing inclusive coefficients force the actual gauged weak form to tend to zero. -/
theorem gauge_tendsto_zero_of_nonpositive_coeff {k : ℤ} {ρ : Representation 1}
    (e : Exponent ρ) (F : (actualPrincipalFamily k ρ).weakSpace)
    (hcoeff : ∀ n ≤ (0 : ℤ), gaugeCoeff e.value F.val 0 n = 0) :
    Filter.Tendsto (gaugeComponent e.value F.val 0) atImInfty (𝓝 0) := by
  let S := actualPrincipalFamily k ρ
  have hw := (S.exact_weakSpace _).mp F.property
  have hmer := hw.meromorphicAt_cuspFunction_gaugeComponent e.translation_eq 0
  have hper := hw.periodic_gaugeComponent e.translation_eq 0
  have horder : 0 ≤ (UpperHalfPlane.laurentQExpansion 1
      (gaugeComponent e.value F.val 0)).orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    intro n hn
    simpa only [gaugeCoeff_def] using hcoeff n (WithTop.coe_lt_coe.mp hn).le
  have hlimit := TauCeti.UpperHalfPlane.tendsto_laurentQExpansion_coeff_zero
    Real.zero_lt_one hper hmer horder
  have hzero : (UpperHalfPlane.laurentQExpansion 1
      (gaugeComponent e.value F.val 0)).coeff 0 = 0 := by
    simpa only [gaugeCoeff_def] using hcoeff 0 le_rfl
  simpa only [hzero] using hlimit

private theorem scalar_weak_quotient_invariant {k : ℤ} {ρ : Representation 1}
    (F G : (actualPrincipalFamily k ρ).weakSpace) (hG : ∀ τ, G.val τ 0 ≠ 0)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    F.val (γ • τ) 0 / G.val (γ • τ) 0 = F.val τ 0 / G.val τ 0 := by
  let S := actualPrincipalFamily k ρ
  have hF := congrFun (((S.exact_weakSpace _).mp F.property).slash_eq γ 0) τ
  have hGslash := congrFun (((S.exact_weakSpace _).mp G.property).slash_eq γ 0) τ
  rw [_root_.ModularForm.SL_slash_apply] at hF hGslash
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one] at hF hGslash
  apply (div_eq_div_iff (hG _) (hG _)).mpr
  have hden := zpow_ne_zero (-k) (UpperHalfPlane.denom_ne_zero γ τ)
  apply mul_right_cancel₀ hden
  linear_combination (G.val τ 0) * hF - (F.val τ 0) * hGslash

private theorem scalar_weak_quotient_eq_gauge {k : ℤ} {ρ : Representation 1}
    (e : Exponent ρ) (F G : (actualPrincipalFamily k ρ).weakSpace) (τ : ℍ) :
    F.val τ 0 / G.val τ 0 =
      gaugeComponent e.value F.val 0 τ / gaugeComponent e.value G.val 0 τ := by
  rw [gaugeComponent_apply, gaugeComponent_apply]
  exact (mul_div_mul_left _ _ (Complex.exp_ne_zero _)).symm

/-- A nonvanishing scalar multiplier with nonzero gauge limit kills high-decay kernel elements. -/
theorem kernel_eq_zero_of_nonvanishing_multiplier {k : ℤ} {ρ : Representation 1}
    (e μ : Exponent ρ) (hμ : ∀ j, (e.value j).re ≤ (μ.value j).re)
    (G : (actualPrincipalFamily k ρ).weakSpace) (hG : ∀ τ, G.val τ 0 ≠ 0)
    (c : ℂ) (hc : c ≠ 0)
    (hlimit : Filter.Tendsto (gaugeComponent e.value G.val 0) atImInfty (𝓝 c))
    (F : (actualPrincipalFamily k ρ).Kernel μ) : F.val = 0 := by
  let S := actualPrincipalFamily k ρ
  have hF := gauge_tendsto_zero_of_nonpositive_coeff e F.val
    (kernel_nonpositive_coeff_of_re_le e μ hμ F 0)
  have ht : Filter.Tendsto (fun τ ↦ F.val.val τ 0 / G.val τ 0) atImInfty (𝓝 0) := by
    simp_rw [scalar_weak_quotient_eq_gauge e F.val G]
    have heq : (fun τ ↦ gaugeComponent e.value F.val.val 0 τ /
        gaugeComponent e.value G.val 0 τ) =
        gaugeComponent e.value F.val.val 0 / gaugeComponent e.value G.val 0 := by
      funext τ
      rw [Pi.div_apply]
    rw [heq]
    simpa only [zero_div] using hF.div hlimit hc
  have hmd := (((S.exact_weakSpace _).mp F.val.property).mdifferentiable 0).div
    (((S.exact_weakSpace _).mp G.property).mdifferentiable 0) hG
  have hz := TauCeti.ModularForm.levelOne_eq_of_tendsto_atImInfty hmd
    (scalar_weak_quotient_invariant F.val G hG) ht
  apply Subtype.ext
  funext τ j
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  exact (div_eq_zero_iff.mp (hz τ)).resolve_right (hG τ)

/-- Independent high-decay injectivity for a nonvanishing actual scalar multiplier. -/
theorem principalMap_high_injective_of_nonvanishing_multiplier {k : ℤ} {ρ : Representation 1}
    (e : Exponent ρ) (G : (actualPrincipalFamily k ρ).weakSpace)
    (hG : ∀ τ, G.val τ 0 ≠ 0) (c : ℂ) (hc : c ≠ 0)
    (hlimit : Filter.Tendsto (gaugeComponent e.value G.val 0) atImInfty (𝓝 c))
    (μ : Exponent ρ) (hμ : ∀ j, (e.value j).re ≤ (μ.value j).re) :
    Injective ((actualPrincipalFamily k ρ).principalMap μ) := by
  let S := actualPrincipalFamily k ρ
  intro F H hFH
  change S.principalMap μ F = S.principalMap μ H at hFH
  let K : S.Kernel μ := ⟨F - H, by
    change S.principalMap μ (F - H) = 0
    rw [map_sub, hFH, sub_self]⟩
  exact sub_eq_zero.mp (kernel_eq_zero_of_nonvanishing_multiplier e μ hμ G hG c hc hlimit K)

end TauCeti.ModularForm.VectorValued
