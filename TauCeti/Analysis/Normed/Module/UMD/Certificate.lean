/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Probability.Martingale.Burkholder.Envelope
import TauCeti.Probability.Martingale.Burkholder.PaleyWalsh
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Burkholder certificates for cube bounds

A finite positive-exponent cube bound is equivalent to the existence of a zigzag-concave
majorant of the power difference, normalized to vanish at the origin. The forward direction
constructs the majorant as the supremum of expected terminal payoffs over all finite trees.
The reverse direction telescopes conditional Jensen along the finite cube.

This characterizes admissible constants without an a priori continuity assumption on a
certificate. The construction here does not assert homogeneity or separate phase invariance.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, Theorem 4.5.6, pp. 332–336.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace TauCeti.UMD

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] {p : ℝ≥0∞} {C : ℝ≥0}

omit [NormedSpace ℝ E] in
/-- Every zero-start power-difference payoff is nonpositive under an admissible cube bound. -/
theorem CubeBound.paleyWalshPayoffs_nonpos (h : CubeBound 𝕜 E p C) (hp : p ≠ 0)
    (hptop : p ≠ ∞) {a : ℝ}
    (ha : a ∈ paleyWalshPayoffs 𝕜 (fun x y : E ↦
      ‖y‖ ^ p.toReal - (C : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal) 0 0) : a ≤ 0 := by
  obtain ⟨n, v, c, hc, rfl⟩ := mem_paleyWalshPayoffs_iff.mp ha
  let f := paleyWalshCube (0 : E) v n
  let g := paleyWalshCube (0 : E) (fun k e ↦ c k • v k e) n
  have hf : MemLp f p (uniformOn univ) := .of_discrete
  have hg : MemLp g p (uniformOn univ) := .of_discrete
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp hptop
  have hI : 0 ≤ ∫ e, ‖f e‖ ^ p.toReal ∂uniformOn univ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have heq : (eLpNorm f p (uniformOn univ)).toReal ^ p.toReal =
      ∫ e, ‖f e‖ ^ p.toReal ∂uniformOn univ := by
    have he := congrArg ENNReal.toReal
      (hf.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ) hp hptop)
    simpa [ENNReal.toReal_rpow, Real.eNorm_eq_ofReal hI, ENNReal.toReal_ofReal hI] using he
  have hmoment := integral_norm_rpow_le_toReal_rpow_of_eLpNorm_le (f := g)
    (μ := uniformOn univ) (B := (C : ℝ≥0∞) * eLpNorm f p (uniformOn univ)) hq
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hf.eLpNorm_ne_top)
    (by simpa only [ENNReal.ofReal_toReal hptop] using cubeBound_iff.mp h n v c hc)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.mul_rpow C.coe_nonneg
    ENNReal.toReal_nonneg, heq] at hmoment
  rw [← TauCeti.Probability.integral_uniformOn_univ_eq_expect,
    integral_sub (hg.integrable_norm_rpow hp hptop)
      ((hf.integrable_norm_rpow hp hptop).const_mul _), integral_const_mul]
  exact sub_nonpos.mpr hmoment

variable [CharZero 𝕜]

/-- The explicit power-difference envelope of an admissible cube bound is zigzag-concave,
vanishes at the origin, and majorizes the power difference. -/
theorem CubeBound.paleyWalshEnvelope_spec (h : CubeBound 𝕜 E p C)
    (hp : p ≠ 0) (hptop : p ≠ ∞) :
    let U := paleyWalshEnvelope 𝕜 (fun x y : E ↦
      ‖y‖ ^ p.toReal - (C : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal)
    ZigzagConcave 𝕜 U ∧ U 0 0 = 0 ∧
      ∀ x y, ‖y‖ ^ p.toReal - (C : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal ≤ U x y := by
  let φ : E → E → ℝ := fun x y ↦
    ‖y‖ ^ p.toReal - (C : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal
  have hb : BddAbove (paleyWalshPayoffs 𝕜 φ 0 0) :=
    ⟨0, fun _ ha ↦ h.paleyWalshPayoffs_nonpos hp hptop ha⟩
  have hφ : Continuous (Function.uncurry φ) := by
    exact (continuous_snd.norm.rpow_const (fun _ ↦ Or.inr ENNReal.toReal_nonneg)).sub
      (continuous_const.mul (continuous_fst.norm.rpow_const (fun _ ↦ Or.inr ENNReal.toReal_nonneg)))
  refine ⟨zigzagConcave_paleyWalshEnvelope hφ hb, ?_, le_paleyWalshEnvelope_self hb⟩
  apply le_antisymm (paleyWalshEnvelope_le fun _ ha ↦ h.paleyWalshPayoffs_nonpos hp hptop ha)
  have hφ0 : φ 0 0 = 0 := by simp [φ, Real.zero_rpow (ENNReal.toReal_pos hp hptop).ne']
  simpa only [hφ0] using le_paleyWalshEnvelope_self hb 0 0

/-- An admissible cube bound has a zigzag-concave power majorant that vanishes at the
origin. The exponent is positive and finite; no completeness or nonzero-fibre assumption
is required. -/
theorem CubeBound.exists_zigzagConcave_majorant (h : CubeBound 𝕜 E p C)
    (hp : p ≠ 0) (hptop : p ≠ ∞) :
    ∃ U : E → E → ℝ, ZigzagConcave 𝕜 U ∧ U 0 0 = 0 ∧
      ∀ x y, ‖y‖ ^ p.toReal - (C : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal ≤ U x y :=
  ⟨_, h.paleyWalshEnvelope_spec hp hptop⟩

omit [CharZero 𝕜] in
/-- A normalized zigzag-concave power majorant supplies every finite cube test with the
same constant. No regularity of the majorant is required. -/
theorem cubeBound_of_zigzagConcave_majorant {U : E → E → ℝ}
    (hU : ZigzagConcave 𝕜 U) (hptop : p ≠ ∞) (hzero : U 0 0 ≤ 0)
    (hdom : ∀ x y, ‖y‖ ^ p.toReal - (C : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal ≤ U x y) :
    CubeBound 𝕜 E p C := by
  rw [cubeBound_iff]
  intro n v c hc
  let r := finiteWordBits n
  have hr (i : Fin n) : r i = fun e ↦ e i := by
    funext e
    simp [r, i.isLt]
  have hi : iIndepFun (fun i : Fin n ↦ r i) (uniformOn univ) := by
    rw [TauCeti.Probability.uniformOn_univ_pi]
    simpa only [hr] using iIndepFun_pi
      (μ := fun _ : Fin n ↦ (uniformOn univ : Measure Bool))
      (X := fun _ (b : Bool) ↦ b) (fun _ ↦ aemeasurable_id)
  have hfair (i : Fin n) (b : Bool) :
      (uniformOn univ : Measure (Fin n → Bool)) (r i ⁻¹' {b}) = 2⁻¹ := by
    rw [hr, TauCeti.Probability.uniformOn_univ_pi]
    have hpres := measurePreserving_eval
      (fun _ : Fin n ↦ (uniformOn univ : Measure Bool)) i
    rw [hpres.measure_preimage (measurableSet_singleton b).nullMeasurableSet]
    rw [uniformOn_univ]
    simp
  have he := hU.eLpNorm_paleyWalshProcess_le hptop C hdom hzero
    (r := r) (fun _ ↦ measurable_of_finite _) hi hfair v (fun k _ ↦ c k) (fun k _ _ ↦ hc k)
  have hlaw : (uniformOn univ : Measure (Fin n → Bool)).map (bitPrefix r n) =
      uniformOn univ := map_bitPrefix_finiteWordBits n
  rwa [eLpNorm_paleyWalshProcess_eq_cube _ _ _ _ (measurable_of_finite _).aemeasurable hlaw,
    eLpNorm_paleyWalshProcess_eq_cube _ _ _ _ (measurable_of_finite _).aemeasurable hlaw] at he

/-- **Burkholder's certificate theorem:** a positive finite-exponent cube bound is
equivalent to a zigzag-concave power majorant normalized to vanish at the origin. -/
theorem cubeBound_iff_exists_zigzagConcave_majorant (hp : p ≠ 0) (hptop : p ≠ ∞) :
    CubeBound 𝕜 E p C ↔
      ∃ U : E → E → ℝ, ZigzagConcave 𝕜 U ∧ U 0 0 = 0 ∧
        ∀ x y, ‖y‖ ^ p.toReal - (C : ℝ) ^ p.toReal * ‖x‖ ^ p.toReal ≤ U x y := by
  refine ⟨fun h ↦ h.exists_zigzagConcave_majorant hp hptop, ?_⟩
  rintro ⟨U, hU, hzero, hdom⟩
  exact cubeBound_of_zigzagConcave_majorant hU hptop hzero.le hdom

end TauCeti.UMD
