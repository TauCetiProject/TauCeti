/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Space
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.EssentiallyBounded

/-!
# Calderón–Zygmund operators as bounded maps from `L^∞` to BMO

Let `T` be an operator on `L²` with a standard kernel `K` on a finite-dimensional space `V`. For an
essentially bounded `f` the image `T f` is defined as a function of bounded mean oscillation up to
an additive constant, by the relation `TauCeti.IsApplyModConst T K f g`. So the value of `T` on
`L^∞` is an element of BMO modulo constants, the Banach space `SeparationQuotient (BMO F volume)`.
This file packages the relation as a continuous linear map.

## Main declarations

* `TauCeti.HasStandardKernel.lpTopToBMO`: the extension of `T` to a continuous linear map from
  `L^∞` to BMO modulo constants.
* `TauCeti.HasStandardKernel.lpTopToBMO_eq_mk_iff`: its value at `f` is the class of `g` if and only
  if `g` represents `T f` modulo constants.
* `TauCeti.HasStandardKernel.lpTopToBMO_toLp`: on `L² ∩ L^∞` it is given by `T`.
* `TauCeti.HasStandardKernel.eNorm_lpTopToBMO_apply_le`,
  `TauCeti.HasStandardKernel.eNorm_lpTopToBMO_le`: its norm is at most `2 (2^{n/2} ‖T‖ + B)`, with
  `B = C |B(0, 1)| 2ⁿ / (2^δ - 1)`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Chapter IV, §4.1.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 250, Springer,
  2014, Section 4.1.3.
-/

public noncomputable section

open MeasureTheory Metric
open scoped ENNReal NNReal

namespace TauCeti.HasStandardKernel

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {T : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V)}
  {K : V → V → ℂ} {C : ℝ≥0} {δ : ℝ}

/-- Two functions representing `T f` modulo constants have the same class in BMO modulo
constants. -/
private theorem mk_toBMO_eq {f g₁ g₂ : V → F} (hf : MemLp f ∞ volume)
    (h₁ : IsApplyModConst T K f g₁) (h₂ : IsApplyModConst T K f g₂) (hg₁ : MemBMO g₁ volume)
    (hg₂ : MemBMO g₂ volume) :
    SeparationQuotient.mk (hg₁.toBMO g₁) = SeparationQuotient.mk (hg₂.toBMO g₂) := by
  obtain ⟨b, hb⟩ := h₁.exists_ae_eq_add_const (fun R => by
    have : IsFiniteMeasure ((volume : Measure V).restrict (ball 0 R)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact (hf.restrict _).mono_exponent le_top) h₂
  refine BMO.separationQuotientMk_eq_mk_iff.2 ⟨b, ?_⟩
  filter_upwards [hb, hg₁.coeFn_toBMO, hg₂.coeFn_toBMO] with x hx h1 h2
  rw [h1, h2, hx]

/-- The class of any function representing `T f` modulo constants, for `f ∈ L^∞`. -/
private def lpTopToBMOFun (h : HasStandardKernel T K C δ) (f : Lp F ∞ (volume : Measure V)) :
    SeparationQuotient (BMO F (volume : Measure V)) :=
  SeparationQuotient.mk <|
    ((h.exists_isApplyModConst (Lp.memLp f)).choose_spec.memBMO h (Lp.memLp f)).toBMO _

private theorem lpTopToBMOFun_eq (h : HasStandardKernel T K C δ) {f : Lp F ∞ (volume : Measure V)}
    {g : V → F} (hg : IsApplyModConst T K f g) :
    h.lpTopToBMOFun f = SeparationQuotient.mk ((hg.memBMO h (Lp.memLp f)).toBMO g) :=
  mk_toBMO_eq (Lp.memLp f) (h.exists_isApplyModConst (Lp.memLp f)).choose_spec hg _ _

omit [CompleteSpace F] in
variable (T C δ) in
/-- The bound `2 (2^{n/2} ‖T‖ + B)` of `TauCeti.IsApplyModConst.bmoSeminorm_le` is finite. -/
private theorem bound_ne_top :
    2 * ((2 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T‖ₑ + C * volume (ball (0 : V) 1) *
      ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))) ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofNat_ne_top <| ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)) eNorm_ne_top,
      coe_mul_volume_ball_mul_ofReal_ne_top V C δ⟩

private theorem eNorm_lpTopToBMOFun_le (h : HasStandardKernel T K C δ)
    (f : Lp F ∞ (volume : Measure V)) :
    ‖h.lpTopToBMOFun f‖ₑ ≤
      2 * ((2 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T‖ₑ + C * volume (ball (0 : V) 1) *
        ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))) * ‖f‖ₑ := by
  obtain ⟨g, hg⟩ := h.exists_isApplyModConst (Lp.memLp f)
  rw [h.lpTopToBMOFun_eq hg, ← ofReal_norm, SeparationQuotient.norm_mk, ofReal_norm, BMO.eNorm_def,
    bmoSeminorm_congr_ae (MemBMO.coeFn_toBMO _), Lp.eNorm_def]
  exact hg.bmoSeminorm_le h (Lp.memLp f)

/-- **Calderón–Zygmund operators map `L^∞` to BMO.** The extension of an operator `T` on `L²` with a
standard kernel `K` to a continuous linear map from `L^∞` to BMO modulo constants. Its value at `f`
is the class of any function representing `T f` modulo constants
(`TauCeti.HasStandardKernel.lpTopToBMO_eq_mk_iff`), and its norm is bounded in
`TauCeti.HasStandardKernel.eNorm_lpTopToBMO_le`. -/
def lpTopToBMO (h : HasStandardKernel T K C δ) :
    Lp F ∞ (volume : Measure V) →L[ℂ] SeparationQuotient (BMO F (volume : Measure V)) :=
  LinearMap.mkContinuous
    { toFun := h.lpTopToBMOFun
      map_add' f₁ f₂ := by
        obtain ⟨g₁, hg₁⟩ := h.exists_isApplyModConst (Lp.memLp f₁)
        obtain ⟨g₂, hg₂⟩ := h.exists_isApplyModConst (Lp.memLp f₂)
        have hg := (hg₁.add hg₂ h (Lp.memLp f₁) (Lp.memLp f₂)).congr_ae_left
          (Lp.coeFn_add f₁ f₂).symm
        rw [h.lpTopToBMOFun_eq hg₁, h.lpTopToBMOFun_eq hg₂, h.lpTopToBMOFun_eq hg,
          MemBMO.toBMO_add, SeparationQuotient.mk_add]
      map_smul' z f := by
        obtain ⟨g, hg⟩ := h.exists_isApplyModConst (Lp.memLp f)
        have hzg := (hg.smul z).congr_ae_left (Lp.coeFn_smul z f).symm
        rw [h.lpTopToBMOFun_eq hg, h.lpTopToBMOFun_eq hzg, MemBMO.toBMO_const_smul,
          SeparationQuotient.mk_smul, RingHom.id_apply] }
    (2 * ((2 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T‖ₑ + C * volume (ball (0 : V) 1) *
      ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1)))).toReal fun f => by
    rw [LinearMap.coe_mk, AddHom.coe_mk, ← toReal_eNorm, ← toReal_eNorm f, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (bound_ne_top T C δ) eNorm_ne_top)
      (h.eNorm_lpTopToBMOFun_le f)

/-- The value of `TauCeti.HasStandardKernel.lpTopToBMO` at `f` is the class of any function `g`
representing `T f` modulo constants. -/
theorem lpTopToBMO_eq_mk (h : HasStandardKernel T K C δ) {f : Lp F ∞ (volume : Measure V)}
    {g : V → F} (hg : IsApplyModConst T K f g) (hgb : MemBMO g volume) :
    h.lpTopToBMO f = SeparationQuotient.mk (hgb.toBMO g) :=
  h.lpTopToBMOFun_eq hg

/-- The value of `TauCeti.HasStandardKernel.lpTopToBMO` at `f` is the class of `g` if and only if
`g` represents `T f` modulo constants. -/
theorem lpTopToBMO_eq_mk_iff (h : HasStandardKernel T K C δ) {f : Lp F ∞ (volume : Measure V)}
    {g : BMO F (volume : Measure V)} :
    h.lpTopToBMO f = SeparationQuotient.mk g ↔ IsApplyModConst T K f g := by
  refine ⟨fun hfg => ?_, fun hg => ?_⟩
  · obtain ⟨g', hg'⟩ := h.exists_isApplyModConst (Lp.memLp f)
    have hb := hg'.memBMO h (Lp.memLp f)
    rw [h.lpTopToBMO_eq_mk hg' hb, eq_comm, BMO.separationQuotientMk_eq_mk_iff] at hfg
    obtain ⟨b, hb'⟩ := hfg
    refine (hg'.add_const b).congr_ae ?_
    filter_upwards [hb', hb.coeFn_toBMO] with x hx hx'
    rw [hx, hx']
  · rw [h.lpTopToBMO_eq_mk hg (BMO.memBMO g), MemBMO.toBMO_coeFn]

/-- On `L² ∩ L^∞` the map `TauCeti.HasStandardKernel.lpTopToBMO` is given by the operator `T`. -/
theorem lpTopToBMO_toLp (h : HasStandardKernel T K C δ) (f : Lp F 2 (volume : Measure V))
    (hf : MemLp f ∞ volume) :
    h.lpTopToBMO (hf.toLp f) =
      SeparationQuotient.mk ((h.memBMO hf.eLpNorm_ne_top).toBMO (T f)) :=
  h.lpTopToBMO_eq_mk ((h.isApplyModConst_apply f).congr_ae_left hf.coeFn_toLp.symm) _

/-- The `L^∞ → BMO` bound: `‖T f‖_{BMO} ≤ 2 (2^{n/2} ‖T‖ + B) ‖f‖_∞`, where `n` is the dimension of
`V` and `B = C |B(0, 1)| 2ⁿ / (2^δ - 1)`. -/
theorem eNorm_lpTopToBMO_apply_le (h : HasStandardKernel T K C δ)
    (f : Lp F ∞ (volume : Measure V)) :
    ‖h.lpTopToBMO f‖ₑ ≤
      2 * ((2 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T‖ₑ + C * volume (ball (0 : V) 1) *
        ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))) * ‖f‖ₑ :=
  h.eNorm_lpTopToBMOFun_le f

/-- The operator norm of the extension of `T` to a map from `L^∞` to BMO modulo constants is at most
`2 (2^{n/2} ‖T‖ + B)`, where `n` is the dimension of `V` and `B = C |B(0, 1)| 2ⁿ / (2^δ - 1)`. -/
theorem eNorm_lpTopToBMO_le (h : HasStandardKernel T K C δ) :
    ‖h.lpTopToBMO‖ₑ ≤
      2 * ((2 ^ Module.finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ‖T‖ₑ + C * volume (ball (0 : V) 1) *
        ENNReal.ofReal (2 ^ (Module.finrank ℝ V : ℝ) / (2 ^ δ - 1))) := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_of_le_toReal
    (LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _)

end TauCeti.HasStandardKernel
