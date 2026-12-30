/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Algebra.Support

/-!
# Vanishing from estimates with a large exponential weight

A Carleman estimate bounds `R ∫ exp(R φ) a` by `C ∫ exp(R φ) q` for all large `R`, where `a` is the
square of the norm of a map and `q` that of its image under an operator. Suppose that `q ≤ L a + g`,
where `φ ≤ b` wherever the error `g` does not vanish. The term `L a` is absorbed for large `R`, and
the error contributes at most `exp(R b) ∫ |g|`. On a set `V` with `φ ≥ b` the weight is at least
`exp(R b)`, so `R ∫_V a` is bounded as `R → ∞`, and `a` vanishes almost everywhere on `V`
(`TauCeti.ae_restrict_eq_zero_of_mul_integral_exp_le`). If `a = ‖v‖ ^ 2` for a continuous map `v`
with compact support and `V` is open, then `v` vanishes on `V`
(`TauCeti.eqOn_zero_of_mul_integral_exp_mul_norm_sq_le`). This is the last step in the proof that a
Carleman estimate implies unique continuation across a level set of the weight function; there `g`
is the error made by a cutoff.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ a q g : X → ℝ} {V : Set X}
  {C L b : ℝ}

/-- The estimate at one large parameter `R`, after dividing by `exp(R b)`. The remaining weight
`exp(S (φ - b))` with `S ≤ R` is at least one on `V`. -/
private theorem mul_setIntegral_le_of_mul_integral_exp_le {R S : ℝ} (hR : 0 ≤ R) (hSR : S ≤ R)
    (hRL : 2 * (C * L) ≤ R) (hC : 0 ≤ C)
    (hest : R * ∫ x, Real.exp (R * φ x) * a x ∂μ ≤ C * ∫ x, Real.exp (R * φ x) * q x ∂μ)
    (hi : Integrable (fun x ↦ Real.exp (R * φ x) * a x) μ) (ha : 0 ≤ᵐ[μ] a) (hq : 0 ≤ᵐ[μ] q)
    (hg : Integrable g μ) (hqle : ∀ᵐ x ∂μ, q x ≤ L * a x + g x)
    (hgφ : ∀ᵐ x ∂μ, g x ≠ 0 → φ x ≤ b) (hφV : ∀ᵐ x ∂μ.restrict V, b ≤ φ x) :
    R * ∫ x in V, Real.exp (S * (φ x - b)) * a x ∂μ ≤ 2 * (C * ∫ x, |g x| ∂μ) := by
  set N := ∫ x, Real.exp (R * φ x) * a x ∂μ
  have hea : 0 ≤ᵐ[μ] fun x ↦ Real.exp (R * φ x) * a x :=
    ha.mono fun x hx ↦ mul_nonneg (Real.exp_nonneg _) hx
  have hN0 : 0 ≤ N := integral_nonneg_of_ae hea
  have hq' : ∫ x, Real.exp (R * φ x) * q x ∂μ ≤ L * N + Real.exp (R * b) * ∫ x, |g x| ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi.const_mul L) (hg.abs.const_mul (Real.exp (R * b)))]
    refine integral_mono_of_nonneg (hq.mono fun x hx ↦ mul_nonneg (Real.exp_nonneg _) hx)
      ((hi.const_mul L).add (hg.abs.const_mul (Real.exp (R * b)))) ?_
    filter_upwards [hqle, hgφ] with x hqx hgx
    refine (mul_le_mul_of_nonneg_left hqx (Real.exp_nonneg _)).trans ?_
    rw [mul_add, mul_left_comm]
    refine add_le_add_right ?_ _
    by_cases hx : g x = 0
    · simp [hx]
    · have := hgx hx
      exact (mul_le_mul_of_nonneg_left (le_abs_self (g x)) (Real.exp_nonneg _)).trans (by gcongr)
  have hJ : Real.exp (R * b) * ∫ x in V, Real.exp (S * (φ x - b)) * a x ∂μ ≤ N := by
    rw [← integral_const_mul]
    refine (integral_mono_of_nonneg ((ae_restrict_of_ae ha).mono fun x hx ↦
      mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) hx)) hi.integrableOn ?_).trans
      (setIntegral_le_integral hi hea)
    filter_upwards [hφV, ae_restrict_of_ae ha] with x hx hax
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hax
    linarith [mul_nonneg (sub_nonneg.2 hSR) (sub_nonneg.2 hx)]
  have h3 := hest.trans (mul_le_mul_of_nonneg_left hq' hC)
  have h4 := mul_le_mul_of_nonneg_right hRL hN0
  have h5 := mul_le_mul_of_nonneg_left hJ hR
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (R * b))
  nlinarith

/-- **Vanishing from an estimate with a large exponential weight.** Let `a` and `q` be nonnegative
functions with `R ∫ exp(R φ) a ≤ C ∫ exp(R φ) q` for all `R ≥ R₀`, and let `q ≤ L a + g` for an
integrable `g` with `φ ≤ b` where `g ≠ 0`. Then `a` vanishes almost everywhere on every set on which
`b ≤ φ`. All pointwise hypotheses need only hold almost everywhere. -/
theorem ae_restrict_eq_zero_of_mul_integral_exp_le {R₀ : ℝ}
    (hest : ∀ R ≥ R₀, R * ∫ x, Real.exp (R * φ x) * a x ∂μ ≤ C * ∫ x, Real.exp (R * φ x) * q x ∂μ)
    (hi : ∀ R ≥ R₀, Integrable (fun x ↦ Real.exp (R * φ x) * a x) μ) (ha : 0 ≤ᵐ[μ] a)
    (hq : 0 ≤ᵐ[μ] q) (hg : Integrable g μ) (hqle : ∀ᵐ x ∂μ, q x ≤ L * a x + g x)
    (hgφ : ∀ᵐ x ∂μ, g x ≠ 0 → φ x ≤ b) (hφV : ∀ᵐ x ∂μ.restrict V, b ≤ φ x) :
    a =ᵐ[μ.restrict V] 0 := by
  have hest' (R) (hR : R ≥ R₀) : R * ∫ x, Real.exp (R * φ x) * a x ∂μ ≤
      max C 0 * ∫ x, Real.exp (R * φ x) * q x ∂μ :=
    (hest R hR).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (integral_nonneg_of_ae (hq.mono fun x hx ↦ mul_nonneg (Real.exp_nonneg _) hx)))
  set D := max C 0
  set I := ∫ x, |g x| ∂μ
  have : 0 ≤ I := integral_nonneg fun x ↦ abs_nonneg _
  -- It suffices that the product with the positive weight `exp(R₀ (φ - b))` vanishes on `V`.
  have hiV : IntegrableOn (fun x ↦ Real.exp (R₀ * (φ x - b)) * a x) V μ := by
    refine (((hi R₀ le_rfl).const_mul (Real.exp (-(R₀ * b)))).congr
      (.of_forall fun x ↦ ?_)).integrableOn
    simp only [← mul_assoc, ← Real.exp_add]
    ring_nf
  have h0 : 0 ≤ᵐ[μ.restrict V] fun x ↦ Real.exp (R₀ * (φ x - b)) * a x :=
    (ae_restrict_of_ae ha).mono fun x hx ↦ mul_nonneg (Real.exp_nonneg _) hx
  suffices hJ : ∫ x in V, Real.exp (R₀ * (φ x - b)) * a x ∂μ = 0 from
    ((setIntegral_eq_zero_iff_of_nonneg_ae h0 hiV).1 hJ).mono fun x hx ↦
      (mul_eq_zero.1 hx).resolve_left (Real.exp_ne_zero _)
  refine le_antisymm (not_lt.1 fun hpos ↦ ?_) (integral_nonneg_of_ae h0)
  set J := ∫ x in V, Real.exp (R₀ * (φ x - b)) * a x ∂μ
  set R := max (max R₀ (2 * (D * L))) (2 * (D * I) / J + 1)
  have hR1 : 2 * (D * I) / J + 1 ≤ R := le_max_right _ _
  have hD : 0 ≤ D := le_max_right _ _
  have hR₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have h1 := mul_setIntegral_le_of_mul_integral_exp_le (le_trans (by positivity) hR1) hR₀
    ((le_max_right _ _).trans (le_max_left _ _)) hD (hest' R hR₀) (hi R hR₀) ha hq hg hqle hgφ hφV
  have h2 := (le_div_iff₀ hpos).2 h1
  linarith

/-- **Vanishing of a continuous map from an estimate with a large exponential weight.** Let `v` be a
continuous map with compact support such that `R ∫ exp(R φ) ‖v‖² ≤ C ∫ exp(R φ) q` for all `R ≥ R₀`,
and let `q ≤ L ‖v‖² + g` for an integrable `g` with `φ ≤ b` where `g ≠ 0`. Then `v` vanishes on
every open set on which `b ≤ φ`. -/
theorem eqOn_zero_of_mul_integral_exp_mul_norm_sq_le {F : Type*} [NormedAddCommGroup F]
    [TopologicalSpace X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] {v : X → F} {R₀ : ℝ}
    (hest : ∀ R ≥ R₀, R * ∫ x, Real.exp (R * φ x) * ‖v x‖ ^ 2 ∂μ ≤
      C * ∫ x, Real.exp (R * φ x) * q x ∂μ)
    (hv : Continuous v) (hvc : HasCompactSupport v) (hφ : Continuous φ) (hq : ∀ x, 0 ≤ q x)
    (hg : Integrable g μ) (hqle : ∀ x, q x ≤ L * ‖v x‖ ^ 2 + g x)
    (hgφ : ∀ x, g x ≠ 0 → φ x ≤ b) (hV : IsOpen V) (hφV : ∀ x ∈ V, b ≤ φ x) : EqOn v 0 V := by
  have hi (R : ℝ) : Integrable (fun x ↦ Real.exp (R * φ x) * ‖v x‖ ^ 2) μ :=
    ((Real.continuous_exp.comp (continuous_const.mul hφ)).mul
      (hv.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.mono_of_eq_zero hvc fun x hx ↦ by simp [hx])
  have hae := ae_restrict_eq_zero_of_mul_integral_exp_le hest (fun R _ ↦ hi R)
    (.of_forall fun x ↦ sq_nonneg _) (.of_forall hq) hg (.of_forall hqle) (.of_forall hgφ)
    ((ae_restrict_mem hV.measurableSet).mono hφV)
  have hon := Measure.eqOn_open_of_ae_eq hae hV (hv.norm.pow 2).continuousOn continuousOn_const
  exact fun x hx ↦ by simpa using hon hx

end TauCeti
