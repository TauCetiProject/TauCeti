/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Basic
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.SchurBound

/-!
# Schur's bound on a quotient

Let `μ` be a measure on a second countable topological group `G`, invariant under left
translations and inversion (hence under right translations), `ψ` an idempotent kernel, and `H` a
group acting on `G` on the left, commuting with right multiplication, with an s-finite
inversion-invariant measure `ρ` for which the action has an orbit cutoff. Integrals over `H \ G`
are taken against `ν = ρ.cutoffMeasure μ`; for a closed unimodular subgroup `H` with Haar measure
the cutoff formula identifies them with integrals for the quotient measure (for a discrete
subgroup, `Subgroup.measurePreserving_quotient_mk_cutoffMeasure`). Write
`(F ⋆ x) y = ∫ a, x a⁻¹ • F (y * a) ∂μ`. For bounded strongly measurable `ν`-integrable `F` with
`F (h • y) = c h • F y`, `‖c h‖ = 1` and `F ⋆ ψ = F`, the right translates of `F` have inner
products `ψ (a⁻¹ * b) / ψ 1 * ∫ ‖F‖² ∂ν` in `L²(ν)`, and Schur's bound
(`TauCeti.IsIdempotentKernel.eNorm_integral_smul_sq_le`) for them bounds
`(F ⋆ x) ⋆ z (·⁻¹)` in `L²(ν)`.

## Main results

* `TauCeti.IsIdempotentKernel.integral_cutoffMeasure_inner_mul_right_eq`: the inner products of the
  right translates of `F` in `L²(ν)`.
* `TauCeti.IsIdempotentKernel.lintegral_eNorm_sq_integral_cutoffMeasure_inner_mul_right`: the
  `L²(G)` norm squared of the matrix coefficient `g ↦ ∫ ⟪F y, F (y * g)⟫ ∂ν` is
  `‖ψ 1‖⁻¹ * (∫⁻ ‖F‖ₑ² ∂ν)²`.
* `TauCeti.IsIdempotentKernel.lintegral_cutoffMeasure_eNorm_sq_le`: Schur's bound in `L²(H \ G)`.

## References

* The statement follows `New.IsBoundedMeasurable.lintegral_sq_convolve_convolve_le` in
  `grh/src/Lib/DiscreteSeries/Bessel/SchurBound.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), stated there
  for a Haar measure, a subgroup `H` and a bounded kernel. The proofs closely adapt that file:
  `integrable_prod_smul_mul_right` and `integral_inner_integral_smul` adapt
  `New.IsBoundedMeasurable.integrable_prod_translate` and
  `New.IsBoundedMeasurable.integral_inner_convolve`; `integral_cutoffMeasure_inner_mul_right_eq`
  adapts `New.IsBoundedMeasurable.integral_inner_translate` (its minimality step is
  `TauCeti.IsIdempotentKernel.eq_div_mul_of_integral_mul_eq` here, and the continuity of the
  autocorrelation is `TauCeti.continuous_integral_smul_apply_mul`); the main theorem follows the
  pairing argument of `New.IsBoundedMeasurable.lintegral_sq_convolve_convolve_le`.
  `TauCeti.IsIdempotentKernel.lintegral_eNorm_sq_integral_cutoffMeasure_inner_mul_right` adapts
  `New.IsBesselFunction.lintegral_enorm_sq_integral_inner_translate` in
  `grh/src/New/Spanning/Bessel/SchurBound.lean` (revision `72fead1`), generalized from the
  discrete-series kernel to any idempotent kernel `ψ`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace TauCeti

namespace IsIdempotentKernel

variable {G H E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsMulLeftInvariant] [μ.IsInvInvariant] [SFinite μ]
  [Group H] [MeasurableSpace H] [MeasurableInv H] [MulAction H G] [MeasurableSMul₂ H G]
  [IsScalarTower H G G] {ρ : Measure H} [SFinite ρ] [ρ.IsInvInvariant] [HasOrbitCutoff ρ G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {c : H → ℂ} {F : G → E} {ψ x : G → ℂ}

variable (hc : ∀ h, ‖c h‖ = 1) (hF : StronglyMeasurable F)
  (hFν : Integrable F (ρ.cutoffMeasure μ)) (hFc : ∀ (h : H) y, F (h • y) = c h • F y)

attribute [local instance] Measure.isMulRightInvariant_of_isInvInvariant
  Measure.smulInvariantMeasure_of_isScalarTower

include hc hF hFν hFc

omit [SecondCountableTopology G] [CompleteSpace E] hFν in
/-- Right translation preserves the law of `‖F‖` under `ν`. -/
private theorem identDistrib_norm_mul_right (b : G) : ProbabilityTheory.IdentDistrib
    (fun y => ‖F (y * b)‖) (fun y => ‖F y‖) (ρ.cutoffMeasure μ) (ρ.cutoffMeasure μ) :=
  identDistrib_cutoffMeasure_mul_right b (F := fun y => ‖F y‖) hF.norm.measurable fun h y => by
    rw [hFc, norm_smul, hc, one_mul]

omit [SecondCountableTopology G] [CompleteSpace E] in
/-- The right translates of `F` are `ν`-integrable. -/
private theorem integrable_comp_mul_right (b : G) :
    Integrable (fun y => F (y * b)) (ρ.cutoffMeasure μ) :=
  (integrable_norm_iff (hF.comp_measurable (measurable_mul_const b)).aestronglyMeasurable).1
    ((identDistrib_norm_mul_right hc hF hFc b).integrable_iff.2 hFν.norm)

omit [CompleteSpace E] in
/-- The integrand of `y ↦ (F ⋆ x) (y * b)` is integrable for `ν × μ`. -/
private theorem integrable_prod_smul_mul_right (hx : Integrable x μ) (b : G) :
    Integrable (fun p : G × G => x p.2⁻¹ • F (p.1 * b * p.2)) ((ρ.cutoffMeasure μ).prod μ) := by
  refine (integrable_prod_iff' (hx.comp_inv.1.comp_snd.smul (hF.comp_measurable
    ((measurable_fst.mul_const b).mul measurable_snd)).aestronglyMeasurable)).2
    ⟨Eventually.of_forall fun a => Integrable.smul (x a⁻¹) ?_, ?_⟩
  · simpa only [Function.comp_def, Pi.mul_apply, mul_assoc] using
      integrable_comp_mul_right hc hF hFν hFc (b * a)
  · refine (hx.comp_inv.norm.mul_const (∫ y, ‖F y‖ ∂ρ.cutoffMeasure μ)).congr
      (Eventually.of_forall fun a => ?_)
    rw [← (identDistrib_norm_mul_right hc hF hFc (b * a)).integral_eq]
    simp only [Pi.smul_apply', Function.comp_apply, Pi.mul_apply, norm_smul, mul_assoc,
      integral_const_mul]

omit [CompleteSpace E] in
/-- The function `F ⋆ x` is `ν`-integrable. -/
private theorem integrable_integral_smul_mul (hx : Integrable x μ) :
    Integrable (fun y => ∫ a, x a⁻¹ • F (y * a) ∂μ) (ρ.cutoffMeasure μ) := by
  simpa only [mul_one] using
    (integrable_prod_smul_mul_right hc hF hFν hFc hx 1).integral_prod_left

/-- The `L^∞(ν)`–`L¹(ν)` pairing of a bounded `h` with `y ↦ (F ⋆ x) (y * b)` is
`∫ a, x a⁻¹ * ⟪h, F (· * b * a)⟫`, by Fubini's theorem. -/
private theorem integral_inner_integral_smul (hx : Integrable x μ) {h : G → E}
    (hh : AEStronglyMeasurable h (ρ.cutoffMeasure μ)) {D : ℝ} (hD : ∀ y, ‖h y‖ ≤ D) (b : G) :
    ∫ y, ⟪h y, ∫ a, x a⁻¹ • F (y * b * a) ∂μ⟫_ℂ ∂ρ.cutoffMeasure μ =
      ∫ a, x a⁻¹ * ∫ y, ⟪h y, F (y * b * a)⟫_ℂ ∂ρ.cutoffMeasure μ ∂μ := by
  have hP := integrable_prod_smul_mul_right hc hF hFν hFc hx b
  have hI : Integrable (fun p : G × G => ⟪h p.1, x p.2⁻¹ • F (p.1 * b * p.2)⟫_ℂ)
      ((ρ.cutoffMeasure μ).prod μ) :=
    (memLp_top_of_bound hh.comp_fst D (Eventually.of_forall fun p => hD p.1)
      ).integrable_inner_of_holderConjugate (memLp_one_iff_integrable.2 hP)
  calc _ = ∫ y, ∫ a, ⟪h y, x a⁻¹ • F (y * b * a)⟫_ℂ ∂μ ∂ρ.cutoffMeasure μ := by
        refine integral_congr_ae (hP.prod_right_ae.mono fun y hy => ?_)
        exact (integral_inner hy (h y)).symm
    _ = ∫ a, ∫ y, ⟪h y, x a⁻¹ • F (y * b * a)⟫_ℂ ∂ρ.cutoffMeasure μ ∂μ :=
        integral_integral_swap hI
    _ = _ := by simp only [inner_smul_right, integral_const_mul]

omit [SecondCountableTopology G] [CompleteSpace E] hFν in
/-- Right translation preserves the law of `⟪F, F (· * g)⟫` under `ν`, so the inner product of two
right translates of `F` depends only on the quotient of the translations. -/
private theorem integral_inner_mul_right_eq (s t : G) :
    ∫ y, ⟪F (y * s), F (y * t)⟫_ℂ ∂ρ.cutoffMeasure μ =
      ∫ y, ⟪F y, F (y * (s⁻¹ * t))⟫_ℂ ∂ρ.cutoffMeasure μ := by
  have h := (identDistrib_cutoffMeasure_mul_right (ν := ρ) (μ := μ) s
    (F := fun y => ⟪F y, F (y * (s⁻¹ * t))⟫_ℂ)
    (hF.inner (hF.comp_measurable (measurable_mul_const _))).measurable fun h y => by
      simp only [smul_mul_assoc, hFc, inner_smul_left, inner_smul_right, ← mul_assoc,
        Complex.mul_conj', hc, one_pow, Complex.ofReal_one, one_mul]).integral_eq
  simpa only [mul_assoc, mul_inv_cancel_left] using h

variable [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

omit [SFinite μ] in
/-- **The right translates of `F` in `L²(H \ G)`.** If `F` is bounded, strongly measurable and
`ν`-integrable for `ν = ρ.cutoffMeasure μ`, with `F (h • y) = c h • F y` for `‖c h‖ = 1`, and
`F ⋆ ψ = F` for an idempotent kernel `ψ`, then
`∫ ⟪F (y * a), F (y * b)⟫ ∂ν = ψ (a⁻¹ * b) / ψ 1 * ∫ ‖F‖² ∂ν`. -/
theorem integral_cutoffMeasure_inner_mul_right_eq (hψ : IsIdempotentKernel ψ μ) {C : ℝ}
    (hFb : ∀ y, ‖F y‖ ≤ C) (hFψ : ∀ y, ∫ a, ψ a⁻¹ • F (y * a) ∂μ = F y) (a b : G) :
    ∫ y, ⟪F (y * a), F (y * b)⟫_ℂ ∂ρ.cutoffMeasure μ =
      ψ (a⁻¹ * b) / ψ 1 * ((∫ y, ‖F y‖ ^ 2 ∂ρ.cutoffMeasure μ : ℝ) : ℂ) := by
  -- The autocorrelation `k` is continuous, bounded and reproduced by `star ψ` on both sides.
  set k : G → ℂ := fun g => ∫ y, ⟪F y, F (y * g)⟫_ℂ ∂ρ.cutoffMeasure μ with hk
  have shift (s t : G) : ∫ y, ⟪F (y * s), F (y * t)⟫_ℂ ∂ρ.cutoffMeasure μ = k (s⁻¹ * t) :=
    integral_inner_mul_right_eq hc hF hFc s t
  have hkinv (g : G) : k g⁻¹ = conj (k g) := by
    rw [← mul_one g⁻¹, ← shift, ← integral_conj]
    simp only [inner_conj_symm, mul_one]
  have hkb (g : G) : ‖k g‖ ≤ ∫ y, ‖F y‖ * C ∂ρ.cutoffMeasure μ :=
    norm_integral_le_of_norm_le (hFν.norm.mul_const C) (Eventually.of_forall fun y =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hFb _) (norm_nonneg _)))
  set e : G → ℂ := fun t => conj (ψ t)
  have he : IsIdempotentKernel e μ := hψ.star
  have hR (g : G) : k g = ∫ t, e t * k (g * t) ∂μ := by
    calc k g = ∫ y, ⟪F (y * g⁻¹), F (y * 1)⟫_ℂ ∂ρ.cutoffMeasure μ := by
          rw [shift, inv_inv, mul_one]
      _ = ∫ y, ⟪F (y * g⁻¹), ∫ a, ψ a⁻¹ • F (y * a) ∂μ⟫_ℂ ∂ρ.cutoffMeasure μ := by
        simp only [mul_one, hFψ]
      _ = _ := by
        have h := (integral_inner_integral_smul hc hF hFν hFc hψ.integrable
          (h := fun y => F (y * g⁻¹))
          (hF.comp_measurable (measurable_mul_const g⁻¹)).aestronglyMeasurable (fun y => hFb _) 1)
        simp only [mul_one] at h
        rw [h]
        simp only [shift, inv_inv, hψ.apply_inv, e]
  have hL (g : G) : k g = ∫ s, e s * k (s * g) ∂μ := by
    rw [← integral_inv_eq_self, ← Complex.conj_conj (k g), ← hkinv, hR, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [e, map_mul, ← hkinv, mul_inv_rev, inv_inv, hψ.apply_inv]
  have hkc : Continuous k := (continuous_integral_smul_apply_mul he.integrable
    (memLp_top_of_bound (StronglyMeasurable.integral_prod_right'
      (f := fun p : G × G => ⟪F p.2, F (p.2 * p.1)⟫_ℂ)
      ((hF.comp_measurable measurable_snd).inner
        (hF.comp_measurable (measurable_snd.mul measurable_fst)))).aestronglyMeasurable
      _ (ae_of_all _ hkb))).congr fun g => (hR g).symm
  have he1 : e 1 = ψ 1 := by
    simpa only [e, inv_one] using (hψ.apply_inv 1).symm
  have hk1 : k 1 = ((∫ y, ‖F y‖ ^ 2 ∂ρ.cutoffMeasure μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp [hk, inner_self_eq_norm_sq_to_K]
  rw [shift, he.eq_div_mul_of_integral_mul_eq hkc hkb hL hR, he1, hk1]
  simp only [e, hψ.apply_inv, Complex.conj_conj]

omit [SFinite μ] [CompleteSpace E] in
/-- **The squared `L²(G)` norm of the matrix coefficient of `F` in `L²(H \ G)`.** Under the
hypotheses of `TauCeti.IsIdempotentKernel.integral_cutoffMeasure_inner_mul_right_eq`,
`∫⁻ g, ‖∫ y, ⟪F y, F (y * g)⟫ ∂ν‖ₑ² ∂μ = ‖ψ 1‖⁻¹ * (∫⁻ y, ‖F y‖ₑ² ∂ν)²`. -/
theorem lintegral_eNorm_sq_integral_cutoffMeasure_inner_mul_right (hψ : IsIdempotentKernel ψ μ)
    {C : ℝ} (hFb : ∀ y, ‖F y‖ ≤ C) (hFψ : ∀ y, ∫ a, ψ a⁻¹ • F (y * a) ∂μ = F y) :
    ∫⁻ g, ‖∫ y, ⟪F y, F (y * g)⟫_ℂ ∂ρ.cutoffMeasure μ‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal ‖ψ 1‖⁻¹ * (∫⁻ y, ‖F y‖ₑ ^ 2 ∂ρ.cutoffMeasure μ) ^ 2 := by
  by_cases hE : CompleteSpace E
  swap
  · have hF0 : ∀ y, F y = 0 := fun y => by rw [← hFψ y, integral_of_not_completeSpace hE]
    simp [hF0]
  set ν := ρ.cutoffMeasure μ
  have hF2 : MemLp F 2 ν :=
    (memLp_one_iff_integrable.2 hFν).of_le_of_le
      (memLp_top_of_bound hFν.1 C (ae_of_all _ hFb)) one_ne_zero one_le_two le_top
  have hψ1 : 0 < ‖ψ 1‖ := norm_pos_iff.2 hψ.apply_one_ne_zero
  have hcoeff (g : G) : ∫ y, ⟪F y, F (y * g)⟫_ℂ ∂ν =
      ψ g * ((ψ 1)⁻¹ * ((∫ y, ‖F y‖ ^ 2 ∂ν : ℝ) : ℂ)) := by
    simpa only [mul_one, inv_one, one_mul, div_eq_mul_inv, mul_assoc] using
      integral_cutoffMeasure_inner_mul_right_eq hc hF hFν hFc hψ hFb hFψ 1 g
  set q : ℝ := ∫ y, ‖F y‖ ^ 2 ∂ν
  have hq_nonneg : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
  have hreal : ‖ψ 1‖ * (‖ψ 1‖⁻¹ * q) ^ 2 = ‖ψ 1‖⁻¹ * q ^ 2 := by
    field_simp [hψ1.ne']
  calc ∫⁻ g, ‖∫ y, ⟪F y, F (y * g)⟫_ℂ ∂ν‖ₑ ^ 2 ∂μ
      = ∫⁻ g, ‖ψ g‖ₑ ^ 2 * (‖(ψ 1)⁻¹‖ₑ * ‖(q : ℂ)‖ₑ) ^ 2 ∂μ := by
        simp_rw [hcoeff, eNorm_mul, mul_pow]
    _ = (∫⁻ g, ‖ψ g‖ₑ ^ 2 ∂μ) * (‖(ψ 1)⁻¹‖ₑ * ‖(q : ℂ)‖ₑ) ^ 2 :=
        lintegral_mul_const' _ _ (ENNReal.pow_ne_top (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top))
    _ = ENNReal.ofReal ‖ψ 1‖ * ENNReal.ofReal ((‖ψ 1‖⁻¹ * q) ^ 2) := by
        rw [← hψ.memLp_two.ofReal_integral_norm_sq_eq_lintegral_enorm,
          ← hψ.norm_apply_one_eq_integral_norm_sq, ← ofReal_norm, ← ofReal_norm,
          norm_inv, Complex.norm_of_nonneg hq_nonneg,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    _ = ENNReal.ofReal (‖ψ 1‖⁻¹ * q ^ 2) := by
        rw [← ENNReal.ofReal_mul hψ1.le, hreal]
    _ = ENNReal.ofReal ‖ψ 1‖⁻¹ * (∫⁻ y, ‖F y‖ₑ ^ 2 ∂ν) ^ 2 := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq_nonneg,
          hF2.ofReal_integral_norm_sq_eq_lintegral_enorm]

omit [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
/-- For `w a` in `L²(ν)` representing `F (· * a)` with `⟪w a, w b⟫ = ψ (a⁻¹ * b) / ψ 1 * q`, the
function `Φ = (F ⋆ x) ⋆ z (·⁻¹)` is in `L²(ν)` and `⟪Φ, Φ⟫ = ⟪Φ, ∫ b, z b • (w ⋆ x) b⟫`. -/
private theorem exists_memLp_inner_eq (hψ : IsIdempotentKernel ψ μ) {C : ℝ}
    (hFb : ∀ y, ‖F y‖ ≤ C) (hx : Integrable x μ) (hxψ : ∀ y, ∫ a, x a⁻¹ * ψ (y * a) ∂μ = x y)
    {z : G → ℂ} (hz : Integrable z μ) {w : G → Lp E 2 (ρ.cutoffMeasure μ)}
    (hwF : ∀ a, w a =ᵐ[ρ.cutoffMeasure μ] fun y => F (y * a)) {q : ℝ}
    (hw : ∀ a b, ⟪w a, w b⟫_ℂ = ψ (a⁻¹ * b) / ψ 1 * q) :
    ∃ hΦ : MemLp (fun y => ∫ b, z b • ∫ a, x a⁻¹ • F (y * b * a) ∂μ ∂μ) 2 (ρ.cutoffMeasure μ),
      ⟪hΦ.toLp _, hΦ.toLp _⟫_ℂ = ⟪hΦ.toLp _, ∫ b, z b • ∫ a, x a⁻¹ • w (b * a) ∂μ ∂μ⟫_ℂ := by
  -- `Ψ = F ⋆ x` and `Φ = Ψ ⋆ z (·⁻¹)` are bounded, strongly measurable and `ν`-integrable, and two
  -- applications of the Fubini lemma compute `⟪Φ, Φ⟫`.
  set Ψ : G → E := fun y => ∫ a, x a⁻¹ • F (y * a) ∂μ
  have hΨm : StronglyMeasurable Ψ := StronglyMeasurable.integral_prod_right'
    (f := fun p : G × G => x p.2⁻¹ • F (p.1 * p.2))
    (((hψ.continuous_of_convolution_eq hx hxψ).comp
      (continuous_inv.comp continuous_snd)).stronglyMeasurable.smul
      (hF.comp_measurable measurable_mul))
  have hΨb (y : G) : ‖Ψ y‖ ≤ ∫ a, ‖x a⁻¹‖ * C ∂μ :=
    norm_integral_le_of_norm_le (hx.comp_inv.norm.mul_const C) (Eventually.of_forall fun a => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hFb _) (norm_nonneg _))
  have hΨc (h : H) (y : G) : Ψ (h • y) = c h • Ψ y := by
    simp only [Ψ, smul_mul_assoc, hFc, smul_comm (x _) (c h), integral_smul]
  have hΨν : Integrable Ψ (ρ.cutoffMeasure μ) := integrable_integral_smul_mul hc hF hFν hFc hx
  set Φ : G → E := fun y => ∫ b, z b • Ψ (y * b) ∂μ
  obtain ⟨D, hD⟩ : ∃ D, ∀ y, ‖Φ y‖ ≤ D := ⟨_, fun y => norm_integral_le_of_norm_le
    (hz.norm.mul_const _) (Eventually.of_forall fun b => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hΨb (y * b)) (norm_nonneg _))⟩
  have hΦν : Integrable Φ (ρ.cutoffMeasure μ) := by
    simpa only [inv_inv] using integrable_integral_smul_mul hc hΨm hΨν hΨc hz.comp_inv
  have hΦ2 : MemLp Φ 2 (ρ.cutoffMeasure μ) := (memLp_one_iff_integrable.2 hΦν).of_le_of_le
    (memLp_top_of_bound hΦν.1 D (ae_of_all _ hD)) one_ne_zero one_le_two le_top
  refine ⟨hΦ2, ?_⟩
  have h2 := integral_inner_integral_smul hc hΨm hΨν hΨc hz.comp_inv
    hΦ2.aestronglyMeasurable hD 1
  simp only [mul_one, inv_inv] at h2
  rw [L2.toLp_inner_of_ae_eq hΦ2 hΦ2.coeFn_toLp]
  refine h2.trans (Eq.trans (integral_congr_ae (Eventually.of_forall fun b => ?_))
    (integral_inner (hψ.integrable_smul_integral_smul hx hw hz) _))
  rw [inner_smul_right]
  refine congrArg _ ((integral_inner_integral_smul hc hF hFν hFc hx hΦ2.aestronglyMeasurable
    hD b).trans (Eq.trans (integral_congr_ae (Eventually.of_forall fun a => ?_))
      (integral_inner (hψ.integrable_smul hx hw b) _)))
  simp only [inner_smul_right, L2.toLp_inner_of_ae_eq hΦ2 (hwF _), mul_assoc]

omit [SFinite μ] in
/-- **Schur's bound in `L²(H \ G)`.** For `ν`, `ψ` and `F` as in
`TauCeti.IsIdempotentKernel.integral_cutoffMeasure_inner_mul_right_eq`, `x` integrable with
`ψ ⋆ x = x` and `z` integrable, `((F ⋆ x) ⋆ z (·⁻¹)) y = ∫ b, z b • ∫ a, x a⁻¹ • F (y * b * a)` has
`∫⁻ ‖((F ⋆ x) ⋆ z (·⁻¹)) y‖ₑ² ∂ν ≤ ∫ ‖x‖² / ‖ψ 1‖ * (‖ψ 1‖⁻¹ * ∫⁻ ‖F‖ₑ² ∂ν) * ∫⁻ ‖z‖ₑ² ∂μ`. -/
theorem lintegral_cutoffMeasure_eNorm_sq_le (hψ : IsIdempotentKernel ψ μ) {C : ℝ}
    (hFb : ∀ y, ‖F y‖ ≤ C) (hFψ : ∀ y, ∫ a, ψ a⁻¹ • F (y * a) ∂μ = F y) (hx : Integrable x μ)
    (hxψ : ∀ y, ∫ a, x a⁻¹ * ψ (y * a) ∂μ = x y) {z : G → ℂ} (hz : Integrable z μ) :
    ∫⁻ y, ‖∫ b, z b • ∫ a, x a⁻¹ • F (y * b * a) ∂μ ∂μ‖ₑ ^ 2 ∂ρ.cutoffMeasure μ ≤
      ENNReal.ofReal ((∫ g, ‖x g‖ ^ 2 ∂μ) / ‖ψ 1‖) *
        (ENNReal.ofReal ‖ψ 1‖⁻¹ * ∫⁻ y, ‖F y‖ₑ ^ 2 ∂ρ.cutoffMeasure μ) *
          ∫⁻ g, ‖z g‖ₑ ^ 2 ∂μ := by
  -- Schur's bound applies to `V = ∫ b, z b • (w ⋆ x) b` for the translates `w a = F (· * a)` in
  -- `L²(ν)`, and the function `Φ` on the left satisfies `⟪Φ, Φ⟫ = ⟪Φ, V⟫`, so `‖Φ‖ ≤ ‖V‖`.
  set ν := ρ.cutoffMeasure μ
  have hFr := integrable_comp_mul_right hc hF hFν hFc
  have hw0 (a : G) : MemLp (fun y => F (y * a)) 2 ν :=
    (memLp_one_iff_integrable.2 (hFr a)).of_le_of_le
      (memLp_top_of_bound (hFr a).1 C (ae_of_all _ fun y => hFb _)) one_ne_zero one_le_two le_top
  set w : G → Lp E 2 ν := fun a => (hw0 a).toLp _
  have hw (a b : G) : ⟪w a, w b⟫_ℂ = ψ (a⁻¹ * b) / ψ 1 * ((∫ y, ‖F y‖ ^ 2 ∂ν : ℝ) : ℂ) :=
    (L2.toLp_inner_of_ae_eq (hw0 a) (hw0 b).coeFn_toLp).trans
      (integral_cutoffMeasure_inner_mul_right_eq hc hF hFν hFc hψ hFb hFψ a b)
  obtain ⟨hΦ2, hΦV⟩ := exists_memLp_inner_eq hc hF hFν hFc hψ hFb hx hxψ hz
    (fun a => (hw0 a).coeFn_toLp) hw
  set Φ : G → E := fun y => ∫ b, z b • ∫ a, x a⁻¹ • F (y * b * a) ∂μ ∂μ
  set V := ∫ b, z b • ∫ a, x a⁻¹ • w (b * a) ∂μ ∂μ
  have hle : ‖hΦ2.toLp Φ‖ ≤ ‖V‖ := by
    have h : ‖hΦ2.toLp Φ‖ * ‖hΦ2.toLp Φ‖ ≤ ‖hΦ2.toLp Φ‖ * ‖V‖ := by
      rw [← inner_self_eq_norm_mul_norm (𝕜 := ℂ), hΦV]
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    nlinarith [norm_nonneg (hΦ2.toLp Φ), norm_nonneg V]
  have h1 := hψ.norm_integral_smul_sq hx hxψ hw 1
  simp only [one_mul] at h1
  calc ∫⁻ y, ‖Φ y‖ₑ ^ 2 ∂ν = ENNReal.ofReal (‖hΦ2.toLp Φ‖ ^ 2) := by
        rw [← hΦ2.ofReal_integral_norm_sq_eq_lintegral_enorm, hΦ2.norm_toLp_sq]
    _ ≤ ‖V‖ₑ ^ 2 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      gcongr
    _ ≤ _ := hψ.eNorm_integral_smul_sq_le hx hxψ hw z
    _ = _ := by
      rw [h1, ← (by simpa only [mul_one] using hw0 1 : MemLp F 2 ν
          ).ofReal_integral_norm_sq_eq_lintegral_enorm,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

end IsIdempotentKernel

end TauCeti
