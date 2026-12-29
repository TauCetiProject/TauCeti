/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.MeasureTheory.Function.Lp.Integral.Caratheodory
public import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Topology.Semicontinuity.Sequences

/-!
# Sobolev integral functionals, relaxation, and the Lavrentiev gap

For a real-valued Sobolev function `w ∈ W^{1,p}(U)` on an open subset `U` of a real inner product
space `E` and a gradient integrand `F : E → E → ℝ`, the extended-real integral functional is

`ℱ(w, U) = ∫⁻ x in U, ENNReal.ofReal (F x (∇w x)) ∂μ ∈ [0, ∞]`

(`TauCeti.integralFunctional`), reading `F` through its positive part so that the lower Lebesgue
integral is defined for every real-valued integrand.

For a second exponent `q`, the Lebesgue–Serrin–Marcellini relaxation
`TauCeti.relaxedFunctional` is the infimum of `liminf ℱ(vⱼ, U)` over sequences
`vⱼ ∈ W^{1,p}(U) ∩ W^{1,q}(U)` converging weakly to `w` in `W^{1,p}(U)`, with the convention
`inf ∅ = ∞`. The Lavrentiev gap functional
`ℒ(w, U)` (`TauCeti.lavrentievGap`) is the extended-real difference
`relaxedFunctional q F U w - integralFunctional F U w` when `ℱ(w, U) < ∞`, and `0` when
`ℱ(w, U) = ∞`.

When `F` is a Carathéodory integrand that is convex in its gradient variable almost everywhere on
`U`, `ℱ` is weakly lower semicontinuous on `W^{1,p}(U)`
(`TauCeti.lowerSemicontinuous_integralFunctional_comp_toWeakSpace_symm`) because the weak gradient
is a continuous linear map into `Lᵖ` and convex Carathéodory integrals are weakly lower
semicontinuous there. Consequently `integralFunctional F U w ≤ relaxedFunctional q F U w`
(`TauCeti.integralFunctional_le_relaxedFunctional`) and `ℒ(w, U) ≥ 0`
(`TauCeti.lavrentievGap_nonneg`). On `W^{1,p}(U) ∩ W^{1,q}(U)` the constant sequence gives the
reverse inequality `relaxedFunctional ≤ integralFunctional`, so the gap vanishes; in particular it
vanishes identically for
`F(x, z) = ‖z‖ ^ r` (`1 ≤ r`) when `q = p` (`TauCeti.lavrentievGap_norm_rpow_eq_zero`).

Basic monotonicity properties under integrand comparison, lowering the exponent `q` (on finite
measure domains), restricting to smaller open sets, and shifting by constants are also proved.

## References

* C. De Filippis and G. Mingione, *The sharp growth rate in nonuniformly elliptic Schauder theory*,
  Duke Math. J. 174 (2025), 1775–1848, arXiv:2401.07160, Definition 2, (1.10), (1.14), and (1.15).
-/

public section

noncomputable section

open Filter _root_.MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Integral functionals on `W^{1,p}(U)` -/

/-- The extended-real integral functional `∫⁻ x in U, ENNReal.ofReal (F x (∇w x)) ∂μ` of a
real-valued Sobolev function `w ∈ W^{1,p}(U)`. -/
def integralFunctional (F : E → E → ℝ) (U : Opens E) (w : W1p μ U p) : ℝ≥0∞ :=
  ∫⁻ x in (U : Set E), ENNReal.ofReal (F x (W1p.gradient w x)) ∂μ

/-- The defining formula of `TauCeti.integralFunctional`. -/
theorem integralFunctional_def (F : E → E → ℝ) (U : Opens E) (w : W1p μ U p) :
    integralFunctional F U w =
      ∫⁻ x in (U : Set E), ENNReal.ofReal (F x (W1p.gradient w x)) ∂μ :=
  (rfl)

/-- Almost-everywhere comparison of integrands on `U` induces comparison of integral
functionals. -/
theorem integralFunctional_mono {F G : E → E → ℝ}
    (hFG : ∀ᵐ x ∂μ.restrict (U : Set E), ∀ z, F x z ≤ G x z) (w : W1p μ U p) :
    integralFunctional F U w ≤ integralFunctional G U w :=
  lintegral_mono_ae (hFG.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal (hx _))

/-- The integral functional at the zero Sobolev function integrates `x ↦ F x 0`. -/
@[simp]
theorem integralFunctional_zero (F : E → E → ℝ) (U : Opens E) :
    integralFunctional F U (0 : W1p μ U p) = ∫⁻ x in (U : Set E), ENNReal.ofReal (F x 0) ∂μ := by
  rw [integralFunctional_def]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_zero E p (μ.restrict (U : Set E))] with x hx
  rw [map_zero, hx, Pi.zero_apply]

/-- For a convex Carathéodory integrand, `TauCeti.integralFunctional` is weakly lower
semicontinuous on `W^{1,p}(U)`. -/
theorem lowerSemicontinuous_integralFunctional_comp_toWeakSpace_symm {F : E → E → ℝ}
    (hF_meas : ∀ z, AEStronglyMeasurable (fun x ↦ F x z) (μ.restrict (U : Set E)))
    (hF_cont : ∀ᵐ x ∂μ.restrict (U : Set E), Continuous (F x))
    (hF_conv : ∀ᵐ x ∂μ.restrict (U : Set E), ConvexOn ℝ univ (F x)) :
    LowerSemicontinuous (fun w : WeakSpace ℝ (W1p μ U p) ↦
      integralFunctional F U ((toWeakSpace ℝ (W1p μ U p)).symm w)) := by
  have hlsc :=
    (Measure.AbsolutelyContinuous.rfl (μ := μ.restrict (U : Set E)))
      |>.lowerSemicontinuous_lintegral_ofReal_apply_toWeakSpace_symm
        (p := p) hF_meas hF_cont hF_conv
  have hmap (w : WeakSpace ℝ (W1p μ U p)) :
      WeakSpace.map (W1p.gradient (mu := μ) (Omega := U) (p := p)) w =
        toWeakSpace ℝ (Lp E p (μ.restrict (U : Set E)))
          (W1p.gradient ((toWeakSpace ℝ (W1p μ U p)).symm w)) :=
    WeakSpace.map_apply (W1p.gradient (mu := μ) (Omega := U) (p := p)) w
  simpa only [Function.comp_def, hmap, LinearEquiv.symm_apply_apply,
    integralFunctional_def] using
    hlsc.comp (WeakSpace.map (W1p.gradient (mu := μ) (Omega := U) (p := p))).continuous

/-! ### The Lebesgue–Serrin–Marcellini relaxation -/

/-- The Lebesgue–Serrin–Marcellini relaxation of `TauCeti.integralFunctional`: the infimum of
`liminf ℱ(vⱼ, U)` over sequences `vⱼ ∈ W^{1,p}(U)` whose values and weak gradients lie in `L^q(U)`
and which converge weakly to `w` in `W^{1,p}(U)`. The infimum of the empty set is `∞`. -/
def relaxedFunctional (q : ℝ≥0∞) (F : E → E → ℝ) (U : Opens E) (w : W1p μ U p) : ℝ≥0∞ :=
  ⨅ (v : ℕ → W1p μ U p)
    (_ : ∀ j, MemLp (W1p.value (v j)) q (μ.restrict (U : Set E)) ∧
      MemLp (W1p.gradient (v j)) q (μ.restrict (U : Set E)))
    (_ : ∀ ℓ : W1p μ U p →L[ℝ] ℝ, Tendsto (fun j ↦ ℓ (v j)) atTop (𝓝 (ℓ w))),
    liminf (fun j ↦ integralFunctional F U (v j)) atTop

/-- The defining formula of `TauCeti.relaxedFunctional`. -/
theorem relaxedFunctional_def (q : ℝ≥0∞) (F : E → E → ℝ) (U : Opens E) (w : W1p μ U p) :
    relaxedFunctional q F U w =
      ⨅ (v : ℕ → W1p μ U p)
        (_ : ∀ j, MemLp (W1p.value (v j)) q (μ.restrict (U : Set E)) ∧
          MemLp (W1p.gradient (v j)) q (μ.restrict (U : Set E)))
        (_ : ∀ ℓ : W1p μ U p →L[ℝ] ℝ, Tendsto (fun j ↦ ℓ (v j)) atTop (𝓝 (ℓ w))),
        liminf (fun j ↦ integralFunctional F U (v j)) atTop :=
  (rfl)

/-- Every admissible weakly convergent `W^{1,q}(U)` sequence bounds the relaxed functional from
above by the lower limit of its energies. -/
theorem relaxedFunctional_le_liminf {q : ℝ≥0∞} {F : E → E → ℝ} {w : W1p μ U p}
    (v : ℕ → W1p μ U p)
    (hvq : ∀ j, MemLp (W1p.value (v j)) q (μ.restrict (U : Set E)) ∧
      MemLp (W1p.gradient (v j)) q (μ.restrict (U : Set E)))
    (hvw : ∀ ℓ : W1p μ U p →L[ℝ] ℝ, Tendsto (fun j ↦ ℓ (v j)) atTop (𝓝 (ℓ w))) :
    relaxedFunctional q F U w ≤ liminf (fun j ↦ integralFunctional F U (v j)) atTop :=
  iInf_le_of_le v (iInf_le_of_le hvq (iInf_le _ hvw))

/-- Lower-bound characterization of `TauCeti.relaxedFunctional`. -/
theorem le_relaxedFunctional_iff {q : ℝ≥0∞} {F : E → E → ℝ} {w : W1p μ U p} {c : ℝ≥0∞} :
    c ≤ relaxedFunctional q F U w ↔
      ∀ (v : ℕ → W1p μ U p),
        (∀ j, MemLp (W1p.value (v j)) q (μ.restrict (U : Set E)) ∧
          MemLp (W1p.gradient (v j)) q (μ.restrict (U : Set E))) →
        (∀ ℓ : W1p μ U p →L[ℝ] ℝ, Tendsto (fun j ↦ ℓ (v j)) atTop (𝓝 (ℓ w))) →
        c ≤ liminf (fun j ↦ integralFunctional F U (v j)) atTop := by
  simp only [relaxedFunctional_def, le_iInf_iff]

/-- Almost-everywhere comparison of integrands on `U` induces comparison of relaxed
functionals. -/
theorem relaxedFunctional_mono {F G : E → E → ℝ}
    (hFG : ∀ᵐ x ∂μ.restrict (U : Set E), ∀ z, F x z ≤ G x z) (q : ℝ≥0∞) (w : W1p μ U p) :
    relaxedFunctional q F U w ≤ relaxedFunctional q G U w :=
  le_relaxedFunctional_iff.2 fun v hvq hvw ↦
    (relaxedFunctional_le_liminf v hvq hvw).trans <|
      liminf_le_liminf (.of_forall fun j ↦ integralFunctional_mono hFG (v j))

/-- On `W^{1,p}(U) ∩ W^{1,q}(U)`, the relaxed functional is at most the original functional, via
the constant approximating sequence. -/
theorem relaxedFunctional_le_integralFunctional {q : ℝ≥0∞} {F : E → E → ℝ} {w : W1p μ U p}
    (hv : MemLp (W1p.value w) q (μ.restrict (U : Set E)))
    (hg : MemLp (W1p.gradient w) q (μ.restrict (U : Set E))) :
    relaxedFunctional q F U w ≤ integralFunctional F U w := by
  simpa only [liminf_const] using
    relaxedFunctional_le_liminf (F := F) (fun _ ↦ w) (fun _ ↦ ⟨hv, hg⟩)
      (fun _ ↦ tendsto_const_nhds)

/-- **No negative Lavrentiev gap for convex Carathéodory integrands.** If `F` is a Carathéodory
integrand that is convex in its gradient variable almost everywhere on `U`, then
`integralFunctional F U w ≤ relaxedFunctional q F U w` for every `w ∈ W^{1,p}(U)` and every
exponent `q`. -/
theorem integralFunctional_le_relaxedFunctional (q : ℝ≥0∞) {F : E → E → ℝ}
    (hF_meas : ∀ z, AEStronglyMeasurable (fun x ↦ F x z) (μ.restrict (U : Set E)))
    (hF_cont : ∀ᵐ x ∂μ.restrict (U : Set E), Continuous (F x))
    (hF_conv : ∀ᵐ x ∂μ.restrict (U : Set E), ConvexOn ℝ univ (F x))
    (w : W1p μ U p) :
    integralFunctional F U w ≤ relaxedFunctional q F U w := by
  have hlsc := lowerSemicontinuous_integralFunctional_comp_toWeakSpace_symm (p := p)
    hF_meas hF_cont hF_conv
  refine le_relaxedFunctional_iff.2 fun v _ hvw ↦ ?_
  have hweak : Tendsto (fun j ↦ toWeakSpace ℝ (W1p μ U p) (v j)) atTop
      (𝓝 (toWeakSpace ℝ (W1p μ U p) w)) :=
    tendsto_toWeakSpace_iff_forall_eval_tendsto.2 hvw
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
    hlsc.seqLowerSemicontinuous.le_liminf _ hweak

/-- For a convex Carathéodory integrand, the relaxed functional agrees with the original functional
on `W^{1,p}(U) ∩ W^{1,q}(U)`. -/
theorem relaxedFunctional_eq_integralFunctional_of_convex {q : ℝ≥0∞} {F : E → E → ℝ}
    (hF_meas : ∀ z, AEStronglyMeasurable (fun x ↦ F x z) (μ.restrict (U : Set E)))
    (hF_cont : ∀ᵐ x ∂μ.restrict (U : Set E), Continuous (F x))
    (hF_conv : ∀ᵐ x ∂μ.restrict (U : Set E), ConvexOn ℝ univ (F x))
    {w : W1p μ U p} (hv : MemLp (W1p.value w) q (μ.restrict (U : Set E)))
    (hg : MemLp (W1p.gradient w) q (μ.restrict (U : Set E))) :
    relaxedFunctional q F U w = integralFunctional F U w :=
  le_antisymm (relaxedFunctional_le_integralFunctional hv hg)
    (integralFunctional_le_relaxedFunctional q hF_meas hF_cont hF_conv w)

/-! ### The Lavrentiev gap functional -/

/-- The Lavrentiev gap functional `relaxedFunctional q F U w - integralFunctional F U w` in `EReal`
when `integralFunctional F U w < ∞`, and `0` by convention when `integralFunctional F U w = ∞`. -/
def lavrentievGap (q : ℝ≥0∞) (F : E → E → ℝ) (U : Opens E) (w : W1p μ U p) : EReal :=
  if integralFunctional F U w = ∞ then 0
  else (relaxedFunctional q F U w : EReal) - (integralFunctional F U w : EReal)

/-- The defining formula of `TauCeti.lavrentievGap`. -/
theorem lavrentievGap_def (q : ℝ≥0∞) (F : E → E → ℝ) (U : Opens E) (w : W1p μ U p) :
    lavrentievGap q F U w =
      if integralFunctional F U w = ∞ then 0
      else (relaxedFunctional q F U w : EReal) - (integralFunctional F U w : EReal) :=
  (rfl)

/-- When the integral functional is `∞`, the Lavrentiev gap is `0` by convention. -/
@[simp]
theorem lavrentievGap_of_eq_top {q : ℝ≥0∞} {F : E → E → ℝ} {w : W1p μ U p}
    (h : integralFunctional F U w = ∞) :
    lavrentievGap q F U w = 0 := by
  simp only [lavrentievGap, h, ite_true]

/-- When the integral functional is finite, the Lavrentiev gap is the extended-real difference
`relaxedFunctional q F U w - integralFunctional F U w`. -/
theorem lavrentievGap_of_ne_top {q : ℝ≥0∞} {F : E → E → ℝ} {w : W1p μ U p}
    (h : integralFunctional F U w ≠ ∞) :
    lavrentievGap q F U w =
      (relaxedFunctional q F U w : EReal) - (integralFunctional F U w : EReal) := by
  simp only [lavrentievGap, h, ite_false]

/-- If `integralFunctional F U w ≤ relaxedFunctional q F U w`, then the Lavrentiev gap is
nonnegative. -/
theorem lavrentievGap_nonneg_of_le {q : ℝ≥0∞} {F : E → E → ℝ} {w : W1p μ U p}
    (h : integralFunctional F U w ≤ relaxedFunctional q F U w) :
    0 ≤ lavrentievGap q F U w := by
  by_cases htop : integralFunctional F U w = ∞
  · simp [htop]
  · rw [lavrentievGap_of_ne_top htop,
      EReal.sub_nonneg (Or.inr (EReal.coe_ennreal_eq_top_iff.not.2 htop))
        (Or.inr (EReal.coe_ennreal_ne_bot _))]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h

/-- If `relaxedFunctional q F U w ≤ integralFunctional F U w`, then the Lavrentiev gap is
nonpositive. -/
theorem lavrentievGap_nonpos_of_le {q : ℝ≥0∞} {F : E → E → ℝ} {w : W1p μ U p}
    (h : relaxedFunctional q F U w ≤ integralFunctional F U w) :
    lavrentievGap q F U w ≤ 0 := by
  by_cases htop : integralFunctional F U w = ∞
  · simp [htop]
  · rw [lavrentievGap_of_ne_top htop, EReal.sub_nonpos]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h

/-- Equality of the relaxed and original functionals implies zero Lavrentiev gap. -/
theorem lavrentievGap_eq_zero_of_eq {q : ℝ≥0∞} {F : E → E → ℝ} {w : W1p μ U p}
    (h : relaxedFunctional q F U w = integralFunctional F U w) :
    lavrentievGap q F U w = 0 :=
  le_antisymm (lavrentievGap_nonpos_of_le h.le) (lavrentievGap_nonneg_of_le h.ge)

/-- When the integral functional is finite, the Lavrentiev gap vanishes if and only if the
relaxed and original functionals agree. -/
theorem lavrentievGap_eq_zero_iff {q : ℝ≥0∞} {F : E → E → ℝ} {w : W1p μ U p}
    (h : integralFunctional F U w ≠ ∞) :
    lavrentievGap q F U w = 0 ↔ relaxedFunctional q F U w = integralFunctional F U w := by
  refine ⟨fun hgap ↦ le_antisymm ?_ ?_, lavrentievGap_eq_zero_of_eq⟩
  · rw [← EReal.coe_ennreal_le_coe_ennreal_iff, ← EReal.sub_nonpos, ← lavrentievGap_of_ne_top h]
    exact hgap.le
  · rw [← EReal.coe_ennreal_le_coe_ennreal_iff,
      ← EReal.sub_nonneg (Or.inr (EReal.coe_ennreal_eq_top_iff.not.2 h))
        (Or.inr (EReal.coe_ennreal_ne_bot _)),
      ← lavrentievGap_of_ne_top h]
    exact hgap.ge

/-- The Lavrentiev gap of a convex Carathéodory integrand is nonnegative. -/
theorem lavrentievGap_nonneg (q : ℝ≥0∞) {F : E → E → ℝ}
    (hF_meas : ∀ z, AEStronglyMeasurable (fun x ↦ F x z) (μ.restrict (U : Set E)))
    (hF_cont : ∀ᵐ x ∂μ.restrict (U : Set E), Continuous (F x))
    (hF_conv : ∀ᵐ x ∂μ.restrict (U : Set E), ConvexOn ℝ univ (F x))
    (w : W1p μ U p) :
    0 ≤ lavrentievGap q F U w :=
  lavrentievGap_nonneg_of_le
    (integralFunctional_le_relaxedFunctional q hF_meas hF_cont hF_conv w)

/-- For a convex Carathéodory integrand, the Lavrentiev gap vanishes on
`W^{1,p}(U) ∩ W^{1,q}(U)`. -/
theorem lavrentievGap_eq_zero_of_convex {q : ℝ≥0∞} {F : E → E → ℝ}
    (hF_meas : ∀ z, AEStronglyMeasurable (fun x ↦ F x z) (μ.restrict (U : Set E)))
    (hF_cont : ∀ᵐ x ∂μ.restrict (U : Set E), Continuous (F x))
    (hF_conv : ∀ᵐ x ∂μ.restrict (U : Set E), ConvexOn ℝ univ (F x))
    {w : W1p μ U p} (hv : MemLp (W1p.value w) q (μ.restrict (U : Set E)))
    (hg : MemLp (W1p.gradient w) q (μ.restrict (U : Set E))) :
    lavrentievGap q F U w = 0 :=
  lavrentievGap_eq_zero_of_eq
    (relaxedFunctional_eq_integralFunctional_of_convex hF_meas hF_cont hF_conv hv hg)

/-- For `F(x, z) = ‖z‖ ^ r` with `1 ≤ r` and matching exponents `q = p`, the Lavrentiev gap
vanishes identically on `W^{1,p}(U)`. -/
theorem lavrentievGap_norm_rpow_eq_zero {r : ℝ} (hr : 1 ≤ r) (w : W1p μ U p) :
    lavrentievGap p (fun _ z ↦ ‖z‖ ^ r) U w = 0 :=
  lavrentievGap_eq_zero_of_convex (F := fun _ z ↦ ‖z‖ ^ r) (fun _ ↦ aestronglyMeasurable_const)
    (ae_of_all _ fun _ ↦ continuous_norm.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hr))
    (ae_of_all _ fun _ ↦ convexOn_norm_rpow hr)
    (Lp.memLp (W1p.value w)) (Lp.memLp (W1p.gradient w))

/-! ### Exponent monotonicity on domains of finite measure -/

/-- On a domain of finite measure, raising the approximating exponent `q` can only increase the
relaxed functional. -/
theorem relaxedFunctional_mono_exponent [IsFiniteMeasure (μ.restrict (U : Set E))]
    {q₁ q₂ : ℝ≥0∞} (hq : q₁ ≤ q₂) (F : E → E → ℝ) (w : W1p μ U p) :
    relaxedFunctional q₁ F U w ≤ relaxedFunctional q₂ F U w :=
  le_relaxedFunctional_iff.2 fun v hvq hvw ↦
    relaxedFunctional_le_liminf v
      (fun j ↦ ⟨(hvq j).1.mono_exponent hq, (hvq j).2.mono_exponent hq⟩) hvw

/-! ### Restriction and constant shifts -/

section Restriction

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- Restricting a Sobolev function to a smaller open set cannot increase the integral functional. -/
theorem integralFunctional_restrictL_le {V : Opens E} (hV : V ≤ U) (F : E → E → ℝ)
    (w : W1p μ U p) :
    integralFunctional F V (W1p.restrictL hV w) ≤ integralFunctional F U w := by
  rw [integralFunctional_def, integralFunctional_def]
  have hcongr : (∫⁻ x in (V : Set E), ENNReal.ofReal (F x (W1p.gradient (W1p.restrictL hV w) x))
      ∂μ) = ∫⁻ x in (V : Set E), ENNReal.ofReal (F x (W1p.gradient w x)) ∂μ :=
    lintegral_congr_ae <| (W1p.gradient_restrictL_ae hV w).mono fun x hx ↦ by
      dsimp only
      rw [hx]
  rw [hcongr]
  exact lintegral_mono_set (SetLike.coe_subset_coe.mpr hV)

/-- Restricting a Sobolev function to a smaller open set cannot increase the relaxed functional. -/
theorem relaxedFunctional_restrictL_le {V : Opens E} (hV : V ≤ U) (q : ℝ≥0∞) (F : E → E → ℝ)
    (w : W1p μ U p) :
    relaxedFunctional q F V (W1p.restrictL hV w) ≤ relaxedFunctional q F U w := by
  have hμ : μ.restrict (V : Set E) ≤ μ.restrict (U : Set E) :=
    Measure.restrict_mono_set μ (SetLike.coe_subset_coe.mpr hV)
  refine le_relaxedFunctional_iff.2 fun v hvq hvw ↦ ?_
  have hvq' (j : ℕ) :
      MemLp (W1p.value (W1p.restrictL hV (v j))) q (μ.restrict (V : Set E)) ∧
        MemLp (W1p.gradient (W1p.restrictL hV (v j))) q (μ.restrict (V : Set E)) :=
    ⟨((hvq j).1.mono_measure hμ).ae_eq (W1p.value_restrictL_ae hV (v j)).symm,
      ((hvq j).2.mono_measure hμ).ae_eq (W1p.gradient_restrictL_ae hV (v j)).symm⟩
  have hvw' (ℓ : W1p μ V p →L[ℝ] ℝ) :
      Tendsto (fun j ↦ ℓ (W1p.restrictL hV (v j))) atTop (𝓝 (ℓ (W1p.restrictL hV w))) :=
    hvw (ℓ.comp (W1p.restrictL hV))
  exact (relaxedFunctional_le_liminf (fun j ↦ W1p.restrictL hV (v j)) hvq' hvw').trans <|
    liminf_le_liminf (.of_forall fun j ↦ integralFunctional_restrictL_le hV F (v j))

section Const

variable [IsFiniteMeasure (μ.restrict (U : Set E))]

/-- Adding a constant to a Sobolev function leaves the integral functional unchanged. -/
@[simp]
theorem integralFunctional_add_const (F : E → E → ℝ) (w : W1p μ U p) (c : ℝ) :
    integralFunctional F U (w + W1p.const c) = integralFunctional F U w := by
  rw [integralFunctional_def, integralFunctional_def, W1p.gradient_add_const]

/-- On a domain of finite measure, adding a constant to a Sobolev function leaves the relaxed
functional unchanged. -/
@[simp]
theorem relaxedFunctional_add_const (q : ℝ≥0∞) (F : E → E → ℝ) (w : W1p μ U p) (c : ℝ) :
    relaxedFunctional q F U (w + W1p.const c) = relaxedFunctional q F U w := by
  have hle (u : W1p μ U p) (d : ℝ) :
      relaxedFunctional q F U (u + W1p.const d) ≤ relaxedFunctional q F U u := by
    refine le_relaxedFunctional_iff.2 fun v hvq hvw ↦ ?_
    have hvq' (j : ℕ) :
        MemLp (W1p.value (v j + W1p.const d)) q (μ.restrict (U : Set E)) ∧
          MemLp (W1p.gradient (v j + W1p.const d)) q (μ.restrict (U : Set E)) :=
      ⟨((hvq j).1.add (memLp_const d)).ae_eq
          ((W1p.value_add_const_ae (v j) d).mono fun _ h ↦ h.symm), by
        simpa only [W1p.gradient_add_const] using (hvq j).2⟩
    have hvw' (ℓ : W1p μ U p →L[ℝ] ℝ) :
        Tendsto (fun j ↦ ℓ (v j + W1p.const d)) atTop (𝓝 (ℓ (u + W1p.const d))) := by
      simpa only [map_add] using (hvw ℓ).add_const (ℓ (W1p.const d))
    have hstep := relaxedFunctional_le_liminf (q := q) (F := F) (w := u + W1p.const d)
      (fun j ↦ v j + W1p.const d) hvq' hvw'
    have hfn : (fun j ↦ integralFunctional F U (v j + W1p.const d)) =
        fun j ↦ integralFunctional F U (v j) :=
      funext fun j ↦ integralFunctional_add_const F (v j) d
    exact hstep.trans_eq (congrArg (fun f ↦ liminf f atTop) hfn)
  refine le_antisymm (hle w c) ?_
  have hcancel : w + W1p.const c + W1p.const (-c) = w := by
    refine W1p.ext_value_ae ?_
    filter_upwards [W1p.value_add_const_ae (w + W1p.const c) (-c),
      W1p.value_add_const_ae w c] with x h1 h2
    rw [h1, h2, add_neg_cancel_right]
  have hback := hle (w + W1p.const c) (-c)
  rwa [hcancel] at hback

/-- On a domain of finite measure, adding a constant to a Sobolev function leaves the Lavrentiev
gap unchanged. -/
@[simp]
theorem lavrentievGap_add_const (q : ℝ≥0∞) (F : E → E → ℝ) (w : W1p μ U p) (c : ℝ) :
    lavrentievGap q F U (w + W1p.const c) = lavrentievGap q F U w := by
  simp only [lavrentievGap_def, integralFunctional_add_const, relaxedFunctional_add_const]

end Const

end Restriction

end TauCeti
