/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Basic
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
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
* `TauCeti.IsIdempotentKernel.lintegral_cutoffMeasure_eNorm_sq_le`: Schur's bound in `L²(H \ G)`.

## References

* The statement follows `New.IsBoundedMeasurable.lintegral_sq_convolve_convolve_le` in
  `grh/src/Lib/DiscreteSeries/Bessel/SchurBound.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), stated there
  for a Haar measure, a subgroup `H` and a bounded kernel. The proofs closely adapt that file:
  `integral_inner_integral_smul` adapts `New.IsBoundedMeasurable.integrable_prod_translate` and
  `New.IsBoundedMeasurable.integral_inner_convolve`; `integral_cutoffMeasure_inner_mul_right_eq`
  adapts `New.IsBoundedMeasurable.integral_inner_translate` (its minimality step is
  `TauCeti.IsIdempotentKernel.eq_div_mul_of_integral_mul_eq` here, and the continuity of the
  autocorrelation follows `New.IsBoundedMeasurable.continuous_convolve`); the main theorem follows
  the pairing argument of `New.IsBoundedMeasurable.lintegral_sq_convolve_convolve_le`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace TauCeti

namespace IsIdempotentKernel

/-- A bounded `ν`-integrable function is in `L²(ν)`. -/
private theorem memLp_two_of_bound {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {ν : Measure α} {f : α → E} (hf : Integrable f ν) {D : ℝ} (hD : ∀ y, ‖f y‖ ≤ D) :
    MemLp f 2 ν :=
  (memLp_two_iff_integrable_sq_norm hf.1).2 <| by
    simpa only [sq] using hf.norm.mul_bdd hf.1.norm
      (Eventually.of_forall fun y => by simpa only [norm_norm] using hD y)

/-- The inner product in `L²(ν)` of representatives of `f` and `g`. -/
private theorem inner_eq_integral {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ν : Measure α} {f g : α → E} {u v : Lp E 2 ν} (hu : u =ᵐ[ν] f)
    (hv : v =ᵐ[ν] g) : ⟪u, v⟫_ℂ = ∫ y, ⟪f y, g y⟫_ℂ ∂ν :=
  integral_congr_ae (hu.comp₂ _ hv)

variable {G H E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsMulLeftInvariant] [μ.IsInvInvariant] [SFinite μ]
  [Group H] [MeasurableSpace H] [MeasurableInv H] [MulAction H G] [MeasurableSMul₂ H G]
  [IsScalarTower H G G] {ρ : Measure H} [SFinite ρ] [ρ.IsInvInvariant] [SMulInvariantMeasure H G μ]
  [HasOrbitCutoff ρ G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {c : H → ℂ} {F : G → E} {ψ x : G → ℂ}

omit [SecondCountableTopology G] [μ.IsInvInvariant] [SFinite μ] in
/-- A bounded strongly measurable `k` with `k g = ∫ t, e t * k (g * t) ∂μ` for an integrable `e` is
continuous: `k g = ∫ u, e (g⁻¹ * u) * k u` pairs a translate of `e` in `L¹` with `k` in `L^∞`,
and translation is continuous in `L¹(μ)`. -/
private theorem continuous_of_eq_integral_mul [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {e k : G → ℂ} (he : Integrable e μ) (hkm : StronglyMeasurable k)
    {D : ℝ} (hkb : ∀ g, ‖k g‖ ≤ D) (hR : ∀ g, k g = ∫ t, e t * k (g * t) ∂μ) : Continuous k := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  let kL := (memLp_top_of_bound (μ := μ) hkm.aestronglyMeasurable _ (ae_of_all _ hkb)).toLp k
  refine (((ContinuousLinearMap.lsmul ℂ ℂ).lpPairing μ 1 ∞).continuous₂.comp₂
    (continuous_smul.comp ((DomMulAct.continuous_mk.comp continuous_inv).prodMk
      (continuous_const (y := he.toL1)))) (continuous_const (y := kL))).congr fun g => ?_
  have h_ae : (fun u => (DomMulAct.mk g⁻¹ • he.toL1) u • kL u) =ᵐ[μ]
      fun u => e (g⁻¹ * u) • k u :=
    (AEEqFun.coeFn_mk ..).smul (MemLp.coeFn_toLp _)
  simp only [Function.uncurry_apply_pair, Function.comp_apply,
    ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.lsmul_apply]
  rw [integral_congr_ae h_ae, hR g, ← integral_mul_left_eq_self _ g]
  simp only [inv_mul_cancel_left, smul_eq_mul]

variable (hc : ∀ h, ‖c h‖ = 1) (hF : StronglyMeasurable F)
  (hFν : Integrable F (ρ.cutoffMeasure μ)) (hFc : ∀ (h : H) y, F (h • y) = c h • F y)
omit [SecondCountableTopology G] [SFinite μ] in
/-- A left and inversion invariant measure is right invariant. -/
private theorem isMulRightInvariant : μ.IsMulRightInvariant := by
  rw [← μ.inv_eq_self]
  infer_instance

attribute [local instance] isMulRightInvariant

include hc hF hFν hFc

/-- The pairing in `L²(ν)` of a bounded `h` with `y ↦ (F ⋆ x) (y * b)` is
`∫ a, x a⁻¹ * ⟪h, F (· * b * a)⟫`, by Fubini's theorem: right translation preserves the law of
`‖F‖` under `ν`. -/
private theorem integral_inner_integral_smul (hx : Integrable x μ) {h : G → E}
    (hh : AEStronglyMeasurable h (ρ.cutoffMeasure μ)) {D : ℝ} (hD : ∀ y, ‖h y‖ ≤ D) (b : G) :
    Integrable (fun y => ∫ a, x a⁻¹ • F (y * b * a) ∂μ) (ρ.cutoffMeasure μ) ∧
      ∫ y, ⟪h y, ∫ a, x a⁻¹ • F (y * b * a) ∂μ⟫_ℂ ∂ρ.cutoffMeasure μ =
        ∫ a, x a⁻¹ * ∫ y, ⟪h y, F (y * b * a)⟫_ℂ ∂ρ.cutoffMeasure μ ∂μ := by
  have hlaw (a : G) := identDistrib_cutoffMeasure_mul_right (ν := ρ) (μ := μ) a
    (F := fun y => ‖F y‖) hF.norm.measurable fun h y => by rw [hFc, norm_smul, hc, one_mul]
  have hP : Integrable (fun p : G × G => x p.2⁻¹ • F (p.1 * b * p.2))
      ((ρ.cutoffMeasure μ).prod μ) := by
    refine (integrable_prod_iff' (hx.comp_inv.1.comp_snd.smul (hF.comp_measurable
      ((measurable_fst.mul_const b).mul measurable_snd)).aestronglyMeasurable)).2
      ⟨Eventually.of_forall fun a => Integrable.smul (x a⁻¹) ?_, ?_⟩
    · simpa only [Function.comp_def, Pi.mul_apply, mul_assoc] using (integrable_norm_iff
        (hF.comp_measurable (measurable_mul_const (b * a))).aestronglyMeasurable).1
          ((hlaw (b * a)).integrable_iff.2 hFν.norm)
    · refine (hx.comp_inv.norm.mul_const (∫ y, ‖F y‖ ∂ρ.cutoffMeasure μ)).congr
        (Eventually.of_forall fun a => ?_)
      rw [← (hlaw (b * a)).integral_eq]
      simp only [Pi.smul_apply', Function.comp_apply, Pi.mul_apply, norm_smul, mul_assoc,
        integral_const_mul]
  refine ⟨hP.integral_prod_left, ?_⟩
  have hI : Integrable (fun p : G × G => ⟪h p.1, x p.2⁻¹ • F (p.1 * b * p.2)⟫_ℂ)
      ((ρ.cutoffMeasure μ).prod μ) :=
    (hP.norm.const_mul D).mono' (hh.comp_fst.inner hP.1) (Eventually.of_forall fun p =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)))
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
          (hF.comp_measurable (measurable_mul_const g⁻¹)).aestronglyMeasurable (fun y => hFb _) 1).2
        simp only [mul_one] at h
        rw [h]
        simp only [shift, inv_inv, hψ.apply_inv, e]
  have hL (g : G) : k g = ∫ s, e s * k (s * g) ∂μ := by
    rw [← integral_inv_eq_self, ← Complex.conj_conj (k g), ← hkinv, hR, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [e, map_mul, ← hkinv, mul_inv_rev, inv_inv, hψ.apply_inv]
  have hkc : Continuous k := continuous_of_eq_integral_mul he.integrable
    (StronglyMeasurable.integral_prod_right' (f := fun p : G × G => ⟪F p.2, F (p.2 * p.1)⟫_ℂ)
      ((hF.comp_measurable measurable_snd).inner
        (hF.comp_measurable (measurable_snd.mul measurable_fst)))) hkb hR
  have he1 : e 1 = ψ 1 := by
    change conj (ψ 1) = ψ 1
    rw [← hψ.ofReal_norm_apply_one, Complex.conj_ofReal]
  have hk1 : k 1 = ((∫ y, ‖F y‖ ^ 2 ∂ρ.cutoffMeasure μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp [hk, inner_self_eq_norm_sq_to_K]
  rw [shift, he.eq_div_mul_of_integral_mul_eq hkc hkb hL hR, he1, hk1]
  simp only [e, hψ.apply_inv, Complex.conj_conj]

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
  have h0 : ∀ y : G, ‖(0 : G → E) y‖ ≤ 0 := fun y => by simp
  have hΨν : Integrable Ψ (ρ.cutoffMeasure μ) := by
    simpa only [mul_one] using
      (integral_inner_integral_smul hc hF hFν hFc hx aestronglyMeasurable_const h0 1).1
  set Φ : G → E := fun y => ∫ b, z b • Ψ (y * b) ∂μ
  obtain ⟨D, hD⟩ : ∃ D, ∀ y, ‖Φ y‖ ≤ D := ⟨_, fun y => norm_integral_le_of_norm_le
    (hz.norm.mul_const _) (Eventually.of_forall fun b => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hΨb (y * b)) (norm_nonneg _))⟩
  have hΦ2 : MemLp Φ 2 (ρ.cutoffMeasure μ) := memLp_two_of_bound (by simpa only [mul_one, inv_inv]
    using (integral_inner_integral_smul hc hΨm hΨν hΨc hz.comp_inv aestronglyMeasurable_const
      h0 1).1) hD
  refine ⟨hΦ2, ?_⟩
  have hint (b : G) : Integrable (fun a => x a⁻¹ • w (b * a)) μ :=
    hx.comp_inv.smul_bdd √q ((hψ.continuous_of_inner_eq hw).comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable (Eventually.of_forall fun a => by
        rw [← hψ.norm_sq_of_inner_eq hw (b * a), Real.sqrt_sq (norm_nonneg _)])
  have h2 := (integral_inner_integral_smul hc hΨm hΨν hΨc hz.comp_inv
    hΦ2.aestronglyMeasurable hD 1).2
  simp only [mul_one, inv_inv] at h2
  rw [inner_eq_integral hΦ2.coeFn_toLp hΦ2.coeFn_toLp]
  refine h2.trans (Eq.trans (integral_congr_ae (Eventually.of_forall fun b => ?_))
    (integral_inner (hψ.integrable_smul_integral_smul hx hw hz) _))
  rw [inner_smul_right]
  refine congrArg _ ((integral_inner_integral_smul hc hF hFν hFc hx hΦ2.aestronglyMeasurable
    hD b).2.trans (Eq.trans (integral_congr_ae (Eventually.of_forall fun a => ?_))
      (integral_inner (hint b) _)))
  simp only [inner_smul_right, inner_eq_integral hΦ2.coeFn_toLp (hwF _), mul_assoc]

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
  have hlin {f : G → E} (hf : MemLp f 2 ν) :
      ∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν = ENNReal.ofReal (∫ y, ‖f y‖ ^ 2 ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
      (ae_of_all _ fun _ => by positivity)]
    exact lintegral_congr fun y => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hFr (b : G) : Integrable (fun y => F (y * b)) ν :=
    (integrable_norm_iff (hF.comp_measurable (measurable_mul_const b)).aestronglyMeasurable).1
      ((identDistrib_cutoffMeasure_mul_right b (F := fun y => ‖F y‖) hF.norm.measurable
        fun h y => by rw [hFc, norm_smul, hc, one_mul]).integrable_iff.2 hFν.norm)
  have hw0 (a : G) : MemLp (fun y => F (y * a)) 2 ν := memLp_two_of_bound (hFr a) fun y => hFb _
  set w : G → Lp E 2 ν := fun a => (hw0 a).toLp _
  have hw (a b : G) : ⟪w a, w b⟫_ℂ = ψ (a⁻¹ * b) / ψ 1 * ((∫ y, ‖F y‖ ^ 2 ∂ν : ℝ) : ℂ) :=
    (inner_eq_integral (hw0 a).coeFn_toLp (hw0 b).coeFn_toLp).trans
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
  have hΦn : ∫ y, ‖Φ y‖ ^ 2 ∂ν = ‖hΦ2.toLp Φ‖ ^ 2 := by
    refine Complex.ofReal_injective ?_
    simpa [inner_self_eq_norm_sq_to_K, ← integral_complex_ofReal] using
      (inner_eq_integral hΦ2.coeFn_toLp hΦ2.coeFn_toLp).symm
  have h1 := hψ.norm_integral_smul_sq hx hxψ hw 1
  simp only [one_mul] at h1
  calc ∫⁻ y, ‖Φ y‖ₑ ^ 2 ∂ν = ENNReal.ofReal (‖hΦ2.toLp Φ‖ ^ 2) := by rw [hlin hΦ2, hΦn]
    _ ≤ ‖V‖ₑ ^ 2 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      gcongr
    _ ≤ _ := hψ.eNorm_integral_smul_sq_le hx hxψ hw z
    _ = _ := by
      rw [h1, hlin (memLp_two_of_bound hFν hFb), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

end IsIdempotentKernel

end TauCeti
