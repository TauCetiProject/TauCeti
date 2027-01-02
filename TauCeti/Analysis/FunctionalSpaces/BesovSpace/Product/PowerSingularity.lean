/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Product
public import TauCeti.Analysis.Holder.Zygmund.Basic
public import TauCeti.Topology.MetricSpace.BallCutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.PowerSingularity
import TauCeti.Analysis.SpecialFunctions.Pow.Holder
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.MetricSpace.Holder

/-!
# The product of a power singularity with a cusp

The Bony product `𝒞^α × 𝒞^β → 𝒞^α` of the Hölder–Zygmund spaces `𝒞^s = B^s_{∞,∞}`, defined for
`α < 0 < α + β` (`TauCeti.BesovSpace.smulL`), is the pointwise product when both factors are
functions (`TauCeti.BesovSpace.toDistr_smulL_of_toDistr_eq`). This file works out the model case
`α = -1/4`, `β = 1/2` on a finite-dimensional real inner product space `E`, with the cut-off
`c = TauCeti.ballCutoff 0 (1/2)`, which is `1` for `‖x‖ ≤ 1/2` and `0` for `‖x‖ ≥ 1`:

* the power singularity `f x = ‖x‖ ^ (-1/4) c x` is an integrable function in `𝒞^{-1/4}`
  (`MeasureTheory.Lp.memBesov_of_norm_le_rpow`);
* the cusp `g x = min (‖x‖ ^ (1/2)) 1` is a bounded `1/2`-Hölder function, so it lies in
  `𝒞^{1/2}` (`TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_holderWith`);
* their product is the cut-off cusp `f x g x = ‖x‖ ^ (1/4) c x`, a bounded `1/4`-Hölder function,
  so the product `f g ∈ 𝒞^{-1/4}` lies in the smaller space `𝒞^{1/4}`
  (`TauCeti.BesovSpace.exists_smulL_eq_inclusion_norm_rpow`).

The regularity `-1/4` of the product given by the product theorem is consistent with, and here
improved by, the actual regularity `1/4 = -1/4 + 1/2` of `f g`: the singularity of `f` at the
origin is tamed by the vanishing of `g` there. On the line this is the product of
`|x| ^ (-1/4)`, cut off by `c`, and `|x| ^ (1/2)`, truncated at height `1`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.8.
-/

public section

noncomputable section

open MeasureTheory Set Filter TemperedDistribution BoundedContinuousFunction Metric
open scoped ENNReal NNReal SchwartzMap

namespace TauCeti.BesovSpace

section Cusp

variable {E : Type*} [NormedAddCommGroup E]

/-- The truncated cusp `‖x‖ ^ (1/2)` and the cut-off power singularity `‖x‖ ^ (-1/4)` multiply to
the cut-off cusp `‖x‖ ^ (1/4)`. -/
private theorem rpow_neg_mul_ballCutoff_mul_min_rpow (x : E) :
    ‖x‖ ^ (-(1 / 4) : ℝ) * ballCutoff 0 (1 / 2) x * min (‖x‖ ^ (1 / 2 : ℝ)) 1 =
      ‖x‖ ^ (1 / 4 : ℝ) * ballCutoff 0 (1 / 2) x := by
  rcases lt_or_ge ‖x‖ 1 with hx | hx
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    rw [min_eq_left (Real.rpow_le_one hpos.le hx.le (by norm_num)), mul_right_comm,
      ← Real.rpow_add hpos]
    norm_num
  · rw [ballCutoff_eq_zero_of_two_mul_le_dist (by norm_num) (by rw [dist_zero_right]; linarith),
      mul_zero, zero_mul, mul_zero]

end Cusp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A real `a`-Hölder function `k` bounded by `1`, `a > 0`, is a bounded continuous complex
function which represents an element of `𝒞^s` for `s = a`; the exponent is given as a real
number. -/
private theorem exists_toDistr_eq_toLpTop (φ : ContDiffBump (0 : E)) {a : ℝ≥0} (ha : 0 < a)
    {s : ℝ} (hs : (a : ℝ) = s) {k : E → ℝ} {H : ℝ≥0} (hk : HolderWith H a k)
    (hk1 : ∀ x, |k x| ≤ 1) :
    ∃ (g : E →ᵇ ℂ) (v : BesovSpace ℂ φ s ∞ ∞), v.toDistr = toLpTop volume ℂ g ∧
      ∀ x, g x = (k x : ℂ) := by
  subst hs
  have hG := Complex.isometry_ofReal.comp_holderWith hk
  set g : E →ᵇ ℂ := ofNormedAddCommGroup _ (hG.continuous ha) 1 fun x ↦ by
    simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hk1 x
  obtain ⟨C, -, hC⟩ := exists_toDistr_eq_and_norm_le_of_holderWith (F := ℂ) φ a
  obtain ⟨v, hv, -⟩ := hC g hG
  exact ⟨g, v, hv, fun x ↦ congrFun (coe_ofNormedAddCommGroup ..) x⟩

/-- **The product of the power singularity `‖x‖ ^ (-1/4)` and the cusp `‖x‖ ^ (1/2)`.** Let
`c = TauCeti.ballCutoff 0 (1/2)`, which is `1` for `‖x‖ ≤ 1/2` and `0` for `‖x‖ ≥ 1`. The cut-off
power singularity `f x = ‖x‖ ^ (-1/4) c x` is an integrable function representing an element `u`
of `𝒞^{-1/4}`, and the truncated cusp
`g x = min (‖x‖ ^ (1/2)) 1` is a bounded continuous function representing an element `v` of
`𝒞^{1/2}`. Their product `u v ∈ 𝒞^{-1/4}` under the product map `𝒞^{-1/4} × 𝒞^{1/2} → 𝒞^{-1/4}`
is the image, under the inclusion `𝒞^{1/4} ⊆ 𝒞^{-1/4}`, of the element `w ∈ 𝒞^{1/4}` represented
by the bounded continuous function `x ↦ ‖x‖ ^ (1/4) c x`, which is the pointwise product
`f g`. -/
theorem exists_smulL_eq_inclusion_norm_rpow (φ : ContDiffBump (0 : E)) :
    ∃ (u : BesovSpace ℂ φ (-(1 / 4)) ∞ ∞) (v : BesovSpace ℂ φ (1 / 2) ∞ ∞)
      (w : BesovSpace ℂ φ (1 / 4) ∞ ∞),
      (∃ f : Lp ℂ 1 (volume : Measure E), u.toDistr = f ∧
        f =ᵐ[volume] fun x ↦ ((‖x‖ ^ (-(1 / 4) : ℝ) * ballCutoff 0 (1 / 2) x : ℝ) : ℂ)) ∧
      (∃ g : E →ᵇ ℂ, v.toDistr = toLpTop volume ℂ g ∧
        ∀ x, g x = ((min (‖x‖ ^ (1 / 2 : ℝ)) 1 : ℝ) : ℂ)) ∧
      (∃ h : E →ᵇ ℂ, w.toDistr = toLpTop volume ℂ h ∧
        ∀ x, h x = ((‖x‖ ^ (1 / 4 : ℝ) * ballCutoff 0 (1 / 2) x : ℝ) : ℂ)) ∧
      smulL ∞ (by norm_num) (by norm_num) u v = inclusion ℂ φ ∞ (by norm_num) le_rfl w := by
  have e2 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have e4 : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  -- The power singularity: in dimension `0` it vanishes, and otherwise `1/4 < n`.
  set F : E → ℂ := fun x ↦ ((‖x‖ ^ (-(1 / 4) : ℝ) * ballCutoff 0 (1 / 2) x : ℝ) : ℂ)
  have hF : Integrable F := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · convert integrable_zero E ℂ volume using 1
      ext x
      simp [F, norm_of_subsingleton]
    refine (TauCeti.integrable_norm_rpow_mul_of_support_subset_ball (R := 1) (C := 1) (by
      have : (1 : ℝ) ≤ Module.finrank ℝ E := Nat.one_le_cast.2 Module.finrank_pos
      linarith) (lipschitzWith_ballCutoff 0 _).continuous.aestronglyMeasurable
      (.of_forall (norm_ballCutoff_le 0 _)) fun x hx ↦ ?_).ofReal
    by_contra hx'
    exact hx (ballCutoff_eq_zero_of_two_mul_le_dist (by norm_num)
      (by simpa [mem_ball_zero_iff, dist_zero_right] using hx'))
  set f : Lp ℂ 1 (volume : Measure E) := hF.toL1 F
  have hf : f =ᵐ[volume] F := hF.coeFn_toL1
  have hfm : (f : 𝓢'(E, ℂ)).MemBesov φ (-(1 / 4)) ∞ ∞ :=
    Lp.memBesov_of_norm_le_rpow φ f (C := 1) (by norm_num) <| by
      filter_upwards [hf] with x hx
      rw [hx, one_mul, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (by positivity) (ballCutoff_nonneg _ _ x))]
      exact mul_le_of_le_one_right (by positivity) (ballCutoff_le_one _ _ x)
  -- The truncated cusp and the cut-off cusp, bounded Hölder functions.
  have hG := TauCeti.holderWith_min_norm_rpow_one (E := E) (α := 1 / 2) (by norm_num)
  rw [e2] at hG
  obtain ⟨g, v, hv, hg⟩ := exists_toDistr_eq_toLpTop φ (by norm_num) e2 hG
    (TauCeti.abs_min_norm_rpow_one_le_one _)
  have hH := TauCeti.holderWith_norm_rpow_mul_ballCutoff (E := E) (α := 1 / 4) (by norm_num)
    le_rfl (div_le_one_of_le₀ (by norm_num) (by norm_num))
  rw [e4] at hH
  obtain ⟨h, w, hw, hh⟩ := exists_toDistr_eq_toLpTop φ (by norm_num) e4 hH fun x ↦ by
    rw [TauCeti.norm_rpow_mul_ballCutoff_eq_min_mul (by norm_num) le_rfl (by norm_num), abs_mul,
      ← Real.norm_eq_abs (ballCutoff _ _ _)]
    exact (mul_le_mul (TauCeti.abs_min_norm_rpow_one_le_one _ x)
      (norm_ballCutoff_le _ _ x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  refine ⟨hfm.toBesovSpace, v, w, ⟨f, hfm.toDistr_toBesovSpace, hf⟩, ⟨g, hv, hg⟩, ⟨h, hw, hh⟩,
    ext ?_⟩
  -- The product is the pointwise product `f g`, which is `h`.
  rw [toDistr_smulL_of_toDistr_eq 1 (by norm_num) (by norm_num) ENNReal.one_ne_top
    hfm.toDistr_toBesovSpace hv, toDistr_inclusion, hw]
  refine Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 1) f (toLpTop volume ℂ g), hf,
    coeFn_toLpTop (𝕜 := ℂ) volume g, coeFn_toLpTop (𝕜 := ℂ) volume h] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.smul_apply', h₂, h₃, h₄, hh, hg]
  simp only [F, smul_eq_mul, ← Complex.ofReal_mul, rpow_neg_mul_ballCutoff_mul_min_rpow]

end TauCeti.BesovSpace
