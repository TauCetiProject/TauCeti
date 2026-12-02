/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Product
public import TauCeti.Analysis.Holder.Zygmund.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.PowerSingularity
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.MetricSpace.Holder

/-!
# The product of a power singularity with a cusp

The Bony product `𝒞^α × 𝒞^β → 𝒞^α` of the Hölder–Zygmund spaces `𝒞^s = B^s_{∞,∞}`, defined for
`α < 0 < α + β` (`TauCeti.BesovSpace.smulL`), is the pointwise product when both factors are
functions (`TauCeti.BesovSpace.toDistr_smulL_of_toDistr_eq`). This file works out the model case
`α = -1/4`, `β = 1/2` on a finite-dimensional real inner product space `E`, with the cut-off
`c x = max (1 - ‖x‖) 0`:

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
`|x| ^ (-1/4)`, cut off by `max (1 - |x|) 0`, and `|x| ^ (1/2)`, truncated at height `1`.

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

/-- The values of the cut-off `max (1 - ‖x‖) 0` lie in `[0, 1]`. -/
private theorem max_one_sub_norm_mem_Icc (x : E) : max (1 - ‖x‖) 0 ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_right _ _, max_le (by linarith [norm_nonneg x]) zero_le_one⟩

/-- On the support of the cut-off, the cusp `‖x‖ ^ a`, `a ≥ 0`, is its truncation at height
one. -/
private theorem rpow_mul_max_eq_min_rpow_mul_max {a : ℝ} (ha : 0 ≤ a) (x : E) :
    ‖x‖ ^ a * max (1 - ‖x‖) 0 = min (‖x‖ ^ a) 1 * max (1 - ‖x‖) 0 := by
  rcases lt_or_ge ‖x‖ 1 with hx | hx
  · rw [min_eq_left (Real.rpow_le_one (norm_nonneg x) hx.le ha)]
  · simp [max_eq_right (by linarith : 1 - ‖x‖ ≤ 0)]

/-- For `a ≤ 1`, the cut-off cusp `x ↦ ‖x‖ ^ a max (1 - ‖x‖) 0` is a bounded continuous complex
function which is `a`-Hölder, the product of the truncated cusp and the cut-off. -/
private theorem exists_holderWith_rpow_mul_max {a : ℝ≥0} (ha₀ : 0 < a) (ha : a ≤ 1) :
    ∃ (h : E →ᵇ ℂ) (H : ℝ≥0), HolderWith H a h ∧
      ∀ x, h x = ((‖x‖ ^ (a : ℝ) * max (1 - ‖x‖) 0 : ℝ) : ℂ) := by
  set k : E → ℝ := fun x ↦ min (‖x‖ ^ (a : ℝ)) 1
  set c : E → ℝ := fun x ↦ max (1 - ‖x‖) 0
  have hk1 (x : E) : ‖k x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (le_min (by positivity) zero_le_one)]
    exact min_le_right _ _
  have hc1 (x : E) : ‖c x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (max_one_sub_norm_mem_Icc x).1]
    exact (max_one_sub_norm_mem_Icc x).2
  -- The product of two bounded `a`-Hölder functions is `a`-Hölder.
  have hkc : MemHolder a (k * c) := by
    refine eHolderNorm_lt_top.1 <| (TauCeti.eHolderNorm_mul_le (A := 1) (B := 1)
      (fun x ↦ by exact_mod_cast hk1 x) (fun x ↦ by exact_mod_cast hc1 x)).trans_lt ?_
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top
      ((TauCeti.holderWith_max_one_sub_norm ha).eHolderNorm_le.trans_lt ENNReal.coe_lt_top),
      ENNReal.mul_lt_top ENNReal.coe_lt_top
        ((TauCeti.holderWith_min_norm_rpow_one ha).eHolderNorm_le.trans_lt ENNReal.coe_lt_top)⟩
  have hH := Complex.isometry_ofReal.comp_holderWith hkc.holderWith
  refine ⟨ofNormedAddCommGroup _ (hH.continuous ha₀) 1 fun x ↦ ?_, _, hH, fun x ↦ ?_⟩
  · rw [Function.comp_apply, Complex.norm_real, Pi.mul_apply, norm_mul, ← one_mul (1 : ℝ)]
    exact mul_le_mul (hk1 x) (hc1 x) (norm_nonneg _) zero_le_one
  · simp only [coe_ofNormedAddCommGroup, Function.comp_apply, Pi.mul_apply, k, c]
    rw [rpow_mul_max_eq_min_rpow_mul_max a.coe_nonneg]

/-- The truncated cusp `‖x‖ ^ (1/2)` and the cut-off power singularity `‖x‖ ^ (-1/4)` multiply to
the cut-off cusp `‖x‖ ^ (1/4)`. -/
private theorem rpow_neg_mul_max_mul_min_rpow (x : E) :
    ‖x‖ ^ (-(1 / 4) : ℝ) * max (1 - ‖x‖) 0 * min (‖x‖ ^ (1 / 2 : ℝ)) 1 =
      ‖x‖ ^ (1 / 4 : ℝ) * max (1 - ‖x‖) 0 := by
  rcases lt_or_ge ‖x‖ 1 with hx | hx
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    rw [min_eq_left (Real.rpow_le_one hpos.le hx.le (by norm_num)), mul_right_comm,
      ← Real.rpow_add hpos]
    norm_num
  · simp [max_eq_right (by linarith : 1 - ‖x‖ ≤ 0)]

end Cusp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A bounded `a`-Hölder complex function lies in `𝒞^s` for `s = a`; the exponent is given as a
real number. -/
private theorem exists_toDistr_eq_toLpTop (φ : ContDiffBump (0 : E)) {a : ℝ≥0} {s : ℝ}
    (hs : (a : ℝ) = s) (g : E →ᵇ ℂ) {H : ℝ≥0} (hg : HolderWith H a g) :
    ∃ v : BesovSpace ℂ φ s ∞ ∞, v.toDistr = toLpTop volume ℂ g := by
  subst hs
  obtain ⟨C, -, hC⟩ := exists_toDistr_eq_and_norm_le_of_holderWith (F := ℂ) φ a
  obtain ⟨v, hv, -⟩ := hC g hg
  exact ⟨v, hv⟩

/-- **The product of the power singularity `‖x‖ ^ (-1/4)` and the cusp `‖x‖ ^ (1/2)`.** Let
`c x = max (1 - ‖x‖) 0`. The cut-off power singularity `f x = ‖x‖ ^ (-1/4) c x` is an integrable
function representing an element `u` of `𝒞^{-1/4}`, and the truncated cusp
`g x = min (‖x‖ ^ (1/2)) 1` is a bounded continuous function representing an element `v` of
`𝒞^{1/2}`. Their product `u v ∈ 𝒞^{-1/4}` under the product map `𝒞^{-1/4} × 𝒞^{1/2} → 𝒞^{-1/4}`
is the image, under the inclusion `𝒞^{1/4} ⊆ 𝒞^{-1/4}`, of the element `w ∈ 𝒞^{1/4}` represented
by the bounded continuous function `x ↦ ‖x‖ ^ (1/4) c x`, which is the pointwise product
`f g`. -/
theorem exists_smulL_eq_inclusion_norm_rpow (φ : ContDiffBump (0 : E)) :
    ∃ (u : BesovSpace ℂ φ (-(1 / 4)) ∞ ∞) (v : BesovSpace ℂ φ (1 / 2) ∞ ∞)
      (w : BesovSpace ℂ φ (1 / 4) ∞ ∞),
      (∃ f : Lp ℂ 1 (volume : Measure E), u.toDistr = f ∧
        f =ᵐ[volume] fun x ↦ ((‖x‖ ^ (-(1 / 4) : ℝ) * max (1 - ‖x‖) 0 : ℝ) : ℂ)) ∧
      (∃ g : E →ᵇ ℂ, v.toDistr = toLpTop volume ℂ g ∧
        ∀ x, g x = ((min (‖x‖ ^ (1 / 2 : ℝ)) 1 : ℝ) : ℂ)) ∧
      (∃ h : E →ᵇ ℂ, w.toDistr = toLpTop volume ℂ h ∧
        ∀ x, h x = ((‖x‖ ^ (1 / 4 : ℝ) * max (1 - ‖x‖) 0 : ℝ) : ℂ)) ∧
      smulL ∞ (by norm_num) (by norm_num) u v = inclusion ℂ φ ∞ (by norm_num) le_rfl w := by
  have e2 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have e4 : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  -- The power singularity: in dimension `0` it vanishes, and otherwise `1/4 < n`.
  set F : E → ℂ := fun x ↦ ((‖x‖ ^ (-(1 / 4) : ℝ) * max (1 - ‖x‖) 0 : ℝ) : ℂ)
  have hF : Integrable F := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · convert integrable_zero E ℂ volume using 1
      ext x
      simp [F, norm_of_subsingleton]
    exact (TauCeti.integrable_norm_rpow_mul_max_one_sub_norm (by
      have : (1 : ℝ) ≤ Module.finrank ℝ E := Nat.one_le_cast.2 Module.finrank_pos
      linarith)).ofReal
  set f : Lp ℂ 1 (volume : Measure E) := hF.toL1 F
  have hf : f =ᵐ[volume] F := hF.coeFn_toL1
  have hfm : (f : 𝓢'(E, ℂ)).MemBesov φ (-(1 / 4)) ∞ ∞ :=
    Lp.memBesov_of_norm_le_rpow φ f (C := 1) (by norm_num) <| by
      filter_upwards [hf] with x hx
      rw [hx, one_mul, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (by positivity) (max_one_sub_norm_mem_Icc x).1)]
      exact mul_le_of_le_one_right (by positivity) (max_one_sub_norm_mem_Icc x).2
  -- The truncated cusp and the cut-off cusp, bounded Hölder functions.
  have hG := Complex.isometry_ofReal.comp_holderWith
    (TauCeti.holderWith_min_norm_rpow_one (E := E) (α := 1 / 2) (by norm_num))
  rw [e2] at hG
  set g : E →ᵇ ℂ := ofNormedAddCommGroup _ (hG.continuous (by norm_num)) 1 fun x ↦ by
    rw [Function.comp_apply, Complex.norm_real,
      Real.norm_of_nonneg (le_min (by positivity) zero_le_one)]
    exact min_le_right _ _
  obtain ⟨v, hv⟩ := exists_toDistr_eq_toLpTop φ e2 g hG
  obtain ⟨h, H, hH, hh⟩ :=
    exists_holderWith_rpow_mul_max (E := E) (a := 1 / 4) (by norm_num)
      (div_le_one_of_le₀ (by norm_num) (by norm_num))
  obtain ⟨w, hw⟩ := exists_toDistr_eq_toLpTop φ e4 h hH
  refine ⟨hfm.toBesovSpace, v, w, ⟨f, hfm.toDistr_toBesovSpace, hf⟩,
    ⟨g, hv, fun x ↦ by simp only [g, coe_ofNormedAddCommGroup, Function.comp_apply]⟩,
    ⟨h, hw, by simpa only [e4] using hh⟩, ext ?_⟩
  -- The product is the pointwise product `f g`, which is `h`.
  rw [toDistr_smulL_of_toDistr_eq 1 (by norm_num) (by norm_num) ENNReal.one_ne_top
    hfm.toDistr_toBesovSpace hv, toDistr_inclusion, hw]
  refine Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 1) f (toLpTop volume ℂ g), hf,
    coeFn_toLpTop (𝕜 := ℂ) volume g, coeFn_toLpTop (𝕜 := ℂ) volume h] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.smul_apply', h₂, h₃, h₄, hh, e4]
  simp only [F, g, coe_ofNormedAddCommGroup, Function.comp_apply, smul_eq_mul,
    ← Complex.ofReal_mul, rpow_neg_mul_max_mul_min_rpow]

end TauCeti.BesovSpace
