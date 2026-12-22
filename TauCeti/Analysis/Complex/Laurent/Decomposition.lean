/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.SeparationOfSingularities
import TauCeti.Topology.MetricSpace.EBall

/-!
# The Laurent decomposition on an annulus

A function `f` holomorphic on the open annulus `r < |z - c| < R`, where `0 ≤ r` and `R ≤ ∞`, is the
sum of a function `f₊` holomorphic on the whole disc `|z - c| < R` and a function `f₋` holomorphic
on the whole exterior `|z - c| > r` that tends to zero at infinity. The two parts are the sums of
the nonnegative and of the negative powers in the Laurent series of `f`, they are given by Cauchy
integrals over circles in the annulus, and they are the only such pair. The limit condition is what
makes the pair unique: a constant can otherwise be moved from one part to the other.

The summed series are `TauCeti.laurentPosPart` and `TauCeti.laurentNegPart`. This file collects
their description as the two parts of `f`; convergence and analyticity of each part are in
`TauCeti.Analysis.Complex.Laurent.Series`. The case `r = 0` is that of an isolated singularity, for
which see `TauCeti.Analysis.Complex.Laurent.IsolatedSingularity`.

## Main results

* `DifferentiableOn.exists_laurent_decomposition`: existence of the decomposition, with the series
  of both parts.
* `TauCeti.HasLaurentSeriesOnAnnulus.eqOn_laurentPosPart_and_eqOn_laurentNegPart`: uniqueness.
* `TauCeti.HasLaurentSeriesOnAnnulus.laurentPosPart_eq_circleIntegral` and
  `TauCeti.HasLaurentSeriesOnAnnulus.laurentNegPart_eq_neg_circleIntegral`: the two parts as outer
  and inner Cauchy integrals.
* `TauCeti.HasLaurentSeriesOnAnnulus.norm_laurentNegPart_le`: the decay of the negative part.

## References

* John B. Conway, *Functions of One Complex Variable I*, Graduate Texts in Mathematics 11,
  Springer, 2nd edition, 1978, Chapter V, §1.
* A. Rainer, *Advanced Complex Analysis*, lecture notes, Theorem 7.4 and Corollary 7.5.
-/

public section

open Complex Set Metric Filter
open scoped Real ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : ℂ → E} {a : ℤ → E} {c w : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}

namespace HasLaurentSeriesOnAnnulus

/-- A function with a Laurent series on an open annulus is integrable on the circles in it. -/
theorem circleIntegrable (h : HasLaurentSeriesOnAnnulus f a c r R) (hrρ : r < ρ)
    (hρR : ENNReal.ofReal ρ < R) : CircleIntegrable f c ρ :=
  (h.continuousOn.mono (sphere_subset_eball_sdiff_closedBall hrρ hρR)).circleIntegrable
    (h.r_nonneg.trans hrρ.le)

/-- Inside a circle in the annulus, the nonnegative part of a Laurent series is the Cauchy integral
of the function over that circle. -/
theorem laurentPosPart_eq_circleIntegral (h : HasLaurentSeriesOnAnnulus f a c r R) (hrρ : r < ρ)
    (hρR : ENNReal.ofReal ρ < R) (hw : w ∈ ball c ρ) :
    laurentPosPart a c w = (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, ρ), (z - w)⁻¹ • f z := by
  rw [laurentPosPart_def,
    ← (hasSum_circleLaurentCoeff_natCast (h.circleIntegrable hrρ hρR) hw).tsum_eq]
  simp only [h.circleLaurentCoeff_eq hrρ hρR]

/-- Outside a circle in the annulus, the negative part of a Laurent series is minus the Cauchy
integral of the function over that circle. -/
theorem laurentNegPart_eq_neg_circleIntegral (h : HasLaurentSeriesOnAnnulus f a c r R) (hrρ : r < ρ)
    (hρR : ENNReal.ofReal ρ < R) (hw : ρ < dist w c) :
    laurentNegPart a c w = -((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, ρ), (z - w)⁻¹ • f z) := by
  rw [laurentNegPart_def, ← (hasSum_circleLaurentCoeff_neg_add_one (h.r_nonneg.trans_lt hrρ)
    (h.circleIntegrable hrρ hρR) hw).tsum_eq]
  simp only [h.circleLaurentCoeff_eq hrρ hρR]

/-- If `‖f‖ ≤ M` on the circle of radius `ρ` in the annulus, then at distance `d > ρ` from the
center the negative part of the Laurent series of `f` has norm at most `M ρ / (d - ρ)`. -/
theorem norm_laurentNegPart_le (h : HasLaurentSeriesOnAnnulus f a c r R) (hrρ : r < ρ)
    (hρR : ENNReal.ofReal ρ < R) {M : ℝ} (hM : ∀ z ∈ sphere c ρ, ‖f z‖ ≤ M) (hw : ρ < dist w c) :
    ‖laurentNegPart a c w‖ ≤ M * ρ / (dist w c - ρ) := by
  have hρ : 0 ≤ ρ := h.r_nonneg.trans hrρ.le
  rw [h.laurentNegPart_eq_neg_circleIntegral hrρ hρR hw, norm_neg]
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ
    (C := (dist w c - ρ)⁻¹ * M) fun z hz => ?_).trans_eq (by ring)
  have hd : dist w c - ρ ≤ ‖z - w‖ := by
    have := dist_triangle w z c
    rw [mem_sphere.1 hz, dist_comm w z, dist_eq_norm z w] at this
    linarith
  rw [norm_smul, norm_inv]
  have := sub_pos.2 hw
  gcongr
  exact hM z hz

/-- **Uniqueness of the Laurent decomposition.** Let `f = g + h` on an annulus on which `f` has a
Laurent series. If `g` is holomorphic on the whole disc, and `h` is holomorphic on the whole
exterior and tends to zero at infinity, then `g` and `h` are the sums of the nonnegative and of the
negative powers of the Laurent series. -/
theorem eqOn_laurentPosPart_and_eqOn_laurentNegPart (hf : HasLaurentSeriesOnAnnulus f a c r R)
    {g h : ℂ → E} (hg : DifferentiableOn ℂ g (eball c R))
    (hh : DifferentiableOn ℂ h (closedBall c r)ᶜ) (hlim : Tendsto h (cocompact ℂ) (𝓝 0))
    (hfgh : EqOn f (g + h) (eball c R \ closedBall c r)) :
    EqOn g (laurentPosPart a c) (eball c R) ∧ EqOn h (laurentNegPart a c) (closedBall c r)ᶜ := by
  have key := (isCompact_closedBall c r).eqOn_zero_of_eqOn_of_tendsto_cocompact isOpen_eball
    (closedBall_subset_eball hf.r_lt)
    (hg.sub hf.differentiableOn_laurentPosPart) (hf.differentiableOn_laurentNegPart.sub hh)
    (fun w hw => ?_) (by simpa using! hf.tendsto_laurentNegPart_cocompact.sub hlim)
  · exact ⟨fun w hw => sub_eq_zero.1 (key.1 hw), fun w hw => (sub_eq_zero.1 (key.2 hw)).symm⟩
  · have := (hfgh hw).symm.trans (hf.eq_laurentPosPart_add_laurentNegPart hw)
    rw [Pi.add_apply] at this
    rw [Pi.sub_apply, Pi.sub_apply, sub_eq_sub_iff_add_eq_add, this, add_comm]

end HasLaurentSeriesOnAnnulus

/-- **Laurent decomposition on an annulus.** Let `f` be holomorphic on the annulus
`r < |z - c| < R`, where `0 ≤ r` and `R ≤ ∞`, and let `r < ρ < R`. With the coefficients
`aₙ = circleLaurentCoeff f c ρ n`, the series `∑_{n ≥ 0} aₙ (z - c)ⁿ` converges on the disc
`|z - c| < R` to a holomorphic function `f₊`, the series `∑_{k ≥ 1} a₋ₖ (z - c)⁻ᵏ` converges on
`|z - c| > r` to a holomorphic function `f₋` that tends to zero at infinity, and `f = f₊ + f₋` on
the annulus. The parts are unique by
`TauCeti.HasLaurentSeriesOnAnnulus.eqOn_laurentPosPart_and_eqOn_laurentNegPart`. -/
theorem _root_.DifferentiableOn.exists_laurent_decomposition
    (hf : DifferentiableOn ℂ f (eball c R \ closedBall c r)) (hr : 0 ≤ r) (hrρ : r < ρ)
    (hρR : ENNReal.ofReal ρ < R) :
    ∃ fp fm : ℂ → E, DifferentiableOn ℂ fp (eball c R) ∧ DifferentiableOn ℂ fm (closedBall c r)ᶜ ∧
      Tendsto fm (cocompact ℂ) (𝓝 0) ∧
      (∀ z ∈ eball c R, HasSum (fun n : ℕ => (z - c) ^ n • circleLaurentCoeff f c ρ n) (fp z)) ∧
      (∀ z ∈ (closedBall c r)ᶜ, HasSum (fun k : ℕ =>
        (z - c) ^ (-((k : ℤ) + 1)) • circleLaurentCoeff f c ρ (-((k : ℤ) + 1))) (fm z)) ∧
      EqOn f (fp + fm) (eball c R \ closedBall c r) :=
  have h := hf.hasLaurentSeriesOnAnnulus hr hrρ hρR
  ⟨_, _, h.differentiableOn_laurentPosPart, h.differentiableOn_laurentNegPart,
    h.tendsto_laurentNegPart_cocompact, fun _ hz => h.hasSum_laurentPosPart hz,
    fun _ hz => h.hasSum_laurentNegPart hz, fun _ hz => h.eq_laurentPosPart_add_laurentNegPart hz⟩

end TauCeti
