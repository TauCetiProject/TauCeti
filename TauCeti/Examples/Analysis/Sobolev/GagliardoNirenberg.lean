/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.Local.LogLogExample
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# The exponents of the `L²`-based Gagliardo–Nirenberg inequality

The `L²`-based Gagliardo–Nirenberg inequality on a space `E` of dimension `d` reads

`‖u‖_q ≤ C ‖u‖₂ ^ (1 - θ) ‖∇u‖₂ ^ θ`,  `θ = d (1/2 - 1/q)`,

for `2 ≤ q ≤ 2d / (d - 2)` when `d ≥ 3` and `2 ≤ q < ∞` when `d = 2`. Two facts fix its
exponents; the first is proved in `TauCeti.Analysis.Sobolev.GagliardoNirenberg.Basic`, and this
file proves the second.

* **Scaling forces `θ`.** Replacing `u` by its dilate `u (r⁻¹ •)` multiplies `‖u‖_q` by
  `r ^ (d / q)`, `‖u‖₂` by `r ^ (d / 2)` and `‖∇u‖₂` by `r ^ (d / 2 - 1)`
  (`MeasureTheory.Measure.eLpNorm_comp_inv_smul`,
  `MeasureTheory.Measure.eLpNorm_fderiv_comp_inv_smul`). If the inequality held, for some `θ`
  and some constant, for all compactly supported smooth functions, then applying it to the
  dilates of one bump function would bound `r ^ (d / q - d / 2 + θ)` uniformly in `r > 0`, so
  that exponent vanishes and `θ = d / 2 - d / q`
  (`TauCeti.eq_of_forall_eLpNorm_le_mul_rpow_mul_rpow`, in
  `TauCeti.Analysis.Sobolev.GagliardoNirenberg.Basic`). This holds for every exponent `q ≠ 0`,
  `q = ∞` included, on every nontrivial finite-dimensional real normed space with an additive
  Haar measure.
* **In dimension two the endpoint `q = ∞` is excluded.** In a two-dimensional real inner product
  space, the function `log log (4 / ‖x‖)`, multiplied by a smooth cutoff equal to `1` near the
  origin, lies in `W^{1,2}` of the whole space but is not essentially bounded
  (`exists_w1p_value_eq_log_log_not_memLp_top_of_finrank_eq_two`). Hence no inequality
  `‖u‖_∞ ≤ C ‖u‖₂ ^ (1 - θ) ‖∇u‖₂ ^ θ` with `0 ≤ θ ≤ 1` holds on `W^{1,2}`
  (`not_exists_eLpNorm_w1p_value_top_le_of_finrank_eq_two`), although scaling alone allows
  `θ = 1` there. The function is transported from the planar example `TauCeti.logLogInterior`
  on `ℂ` along a linear isometry onto `ℂ`, and it is unbounded by
  `TauCeti.not_memLp_top_of_ae_eq_log_log`.

## References

* O. A. Ladyzhenskaya, *The Mathematical Theory of Viscous Incompressible Flow*, 2nd ed., Gordon
  and Breach, 1969, Chapter 1, §1.
* J. Bedrossian and V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, Graduate Studies in Mathematics 225, American
  Mathematical Society, 2022, Theorem A.26.
* L. C. Evans, *Partial Differential Equations*, §5.6.3 (the example `log log (1 / |x|)` of an
  unbounded `W^{1,n}` function).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti.Examples.GagliardoNirenberg

section Endpoint

/-- The planar example `log log (4 / ‖z‖)` agrees on the closed unit disc with an element of
`W^{1,2}(ℂ)`: cut off and extended by zero, it lies in `W^{1,2}` of the whole plane. -/
private theorem exists_w1p_value_eq_logLogInterior :
    ∃ w : W1p (volume : Measure ℂ) ⊤ 2,
      ∀ᵐ z ∂volume, z ∈ closedBall (0 : ℂ) 1 → W1p.value w z = logLogInterior z := by
  obtain ⟨v, hv, -⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn (p := 2)
    (Omega := ⟨ball (0 : ℂ) 2, isOpen_ball⟩)
    (memLp_logLogInterior (by norm_num) ENNReal.ofNat_ne_top)
    (memLp_fderiv_logLogInterior (by norm_num))
    (hasWeakFDerivOn_logLogInterior.mono fun z hz ↦ ball_subset_ball (by norm_num) hz)
  obtain ⟨w, hw, -⟩ := W1p.exists_top_value_gradient_ae_eq_on_of_isCompact (by norm_num) v
    (isCompact_closedBall (0 : ℂ) 1) (closedBall_subset_ball (by norm_num))
  refine ⟨w, ?_⟩
  have hv' := (ae_restrict_iff' measurableSet_ball).1 hv
  filter_upwards [hw, hv'] with z h1 h2 hz
  rw [h1 hz, h2 (closedBall_subset_ball (by norm_num) hz)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **`W^{1,2}` in dimension two contains unbounded functions.** In a two-dimensional real inner
product space `E`, some `u ∈ W^{1,2}(E)` equals `log log (4 / ‖x‖)` almost everywhere on the closed
unit ball and is not essentially bounded. So `W^{1,2}(E)` is not contained in `L^∞(E)`. -/
theorem exists_w1p_value_eq_log_log_not_memLp_top_of_finrank_eq_two (hE : finrank ℝ E = 2) :
    ∃ u : W1p (volume : Measure E) ⊤ 2,
      (∀ᵐ x ∂volume, ‖x‖ ≤ 1 → W1p.value u x = Real.log (Real.log (4 / ‖x‖))) ∧
        ¬ MemLp (W1p.value u) ∞ volume := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  obtain ⟨w, hw⟩ := exists_w1p_value_eq_logLogInterior
  -- Transport the planar example to `E` along a linear isometry `E ≃ ℂ`.
  let l : E ≃ₗᵢ[ℝ] ℂ := ((stdOrthonormalBasis ℝ E).reindex (finCongr hE)).repr.trans
    Complex.orthonormalBasisOneI.repr.symm
  let u := W1p.compAffineIsometryEquivL l.toAffineIsometryEquiv
    (U := (⊤ : Opens E)) (V := (⊤ : Opens ℂ)) (by simp) w
  have hval := W1p.value_compAffineIsometryEquivL_ae l.toAffineIsometryEquiv
    (U := (⊤ : Opens E)) (V := (⊤ : Opens ℂ)) (by simp) w
  have hval' := (ae_restrict_iff' (⊤ : Opens E).isOpen.measurableSet).1 hval
  have hpull := l.measurePreserving.quasiMeasurePreserving.ae hw
  have hu : ∀ᵐ x ∂volume, ‖x‖ ≤ 1 → W1p.value u x = Real.log (Real.log (4 / ‖x‖)) := by
    filter_upwards [hval', hpull] with x h1 h2 hx
    have hnorm : ‖l x‖ = ‖x‖ := l.norm_map x
    rw [h1 (by simp), LinearIsometryEquiv.coe_toAffineIsometryEquiv,
      h2 (mem_closedBall_zero_iff.2 (hnorm ▸ hx)), logLogInterior_def, hnorm]
  exact ⟨u, hu, not_memLp_top_of_ae_eq_log_log four_ne_zero (closedBall_mem_nhds 0 one_pos)
    (by simpa only [mem_closedBall_zero_iff] using hu)⟩

/-- **The endpoint `q = ∞` of the Gagliardo–Nirenberg inequality fails in dimension two.** In a
two-dimensional real inner product space `E` there is no constant `C` and no `θ ∈ [0, 1]` with

`‖u‖_∞ ≤ C ‖u‖₂ ^ (1 - θ) ‖∇u‖₂ ^ θ`

for every `u ∈ W^{1,2}(E)`: the right side is always finite, while
`exists_w1p_value_eq_log_log_not_memLp_top_of_finrank_eq_two` supplies an element of `W^{1,2}(E)`
that is not essentially bounded. By `TauCeti.eq_of_forall_eLpNorm_le_mul_rpow_mul_rpow`, `θ = 1`
is the only exponent that scaling allows at `q = ∞` in dimension two. -/
theorem not_exists_eLpNorm_w1p_value_top_le_of_finrank_eq_two (hE : finrank ℝ E = 2) :
    ¬ ∃ (C : ℝ≥0) (θ : ℝ), 0 ≤ θ ∧ θ ≤ 1 ∧ ∀ u : W1p (volume : Measure E) ⊤ 2,
      eLpNorm (W1p.value u) ∞ volume ≤
        C * (eLpNorm (W1p.value u) 2 volume ^ (1 - θ) *
          eLpNorm (W1p.gradient u) 2 volume ^ θ) := by
  rintro ⟨C, θ, hθ0, hθ1, h⟩
  obtain ⟨u, -, hu⟩ := exists_w1p_value_eq_log_log_not_memLp_top_of_finrank_eq_two hE
  have hμ : (volume : Measure E) ≤ volume.restrict ((⊤ : Opens E) : Set E) := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hv := (Lp.memLp (W1p.value u)).mono_measure hμ
  have hg := (Lp.memLp (W1p.gradient u)).mono_measure hμ
  refine hu ((memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 ((h u).trans_lt ?_))
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) hv.eLpNorm_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg hθ0 hg.eLpNorm_ne_top))

end Endpoint

end TauCeti.Examples.GagliardoNirenberg
