/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.Calculus.BumpFunction.MeanOscillation
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Ball
import TauCeti.MeasureTheory.Function.MemLpLoc.Ball
import TauCeti.MeasureTheory.Integral.Average.InfEDist
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Mean oscillation of critical local Sobolev maps on small balls

Let `E` be a real normed space of finite dimension `d`, with an additive Haar measure `μ`, and let
`F` be a real normed space. A map `u : E → F` with a weak derivative `Du` has, on every ball `B` in
its domain,

`⨍_B ‖u - u_B‖ ≤ C ‖Du‖_{Lᵈ(B)}`,

with `C` depending only on `E` and `μ`, not on the radius of `B`
(`TauCeti.HasWeakFDerivOn.setLAverage_enorm_sub_setAverage_ball_le_eLpNorm_finrank`).

For `u ∈ W^{1,d}_loc(Ω; F)` the right side tends to `0` with the radius, uniformly for centres in a
compact subset of `Ω`, so `u` has vanishing mean oscillation on compact sets, although it need not
be continuous. Only the weak derivative has to be locally `Lᵈ`; no integrability of `u` beyond local
integrability is used.

The value at the centre of `B` of a mollification `φ ⋆ u`, where the bump `φ` has outer radius that
of `B` and at most `K` times its inner radius, is a weighted average of `u` over `B`. The mean over
`B` of the distance from `u` to it is therefore at most `1 + K ^ d` times the mean oscillation,
and it also tends to `0` with the radius.

Suppose now that `u` takes values in a set `K ⊆ F` almost everywhere. An average of `u` with a
weight `ρ` of integral one, vanishing off a ball `B` and bounded by `c / μ(B)` there, such as a
mollification of `u` at a point, lies near `K`:

`infEDist (∫ ρ u) K ≤ (1 + c) C ‖Du‖_{Lᵈ(B)}`.

Hence all such averages over small enough balls centred in a compact set lie in a prescribed
neighbourhood of `K`. For a compact submanifold `K`, the mollifications of `u` therefore lie in a
tubular neighbourhood of `K`, where the nearest-point retraction onto `K` is smooth; composing with
it gives `K`-valued maps, the candidates for smooth approximations of `u`.

## Main declarations

* `TauCeti.HasWeakFDerivOn.exists_pos_forall_setLAverage_enorm_sub_setAverage_ball_le`: the mean
  oscillation on small balls centred in a compact set is uniformly small.
* `TauCeti.HasWeakFDerivOn.setLAverage_enorm_sub_normed_convolution_le`: for
  `1 ≤ p ≤ ∞`, the oscillation about a mollification is at most a multiple of
  `r ^ (1 - d/p) ‖Du‖_{Lᵖ(B)}`.
* `TauCeti.HasWeakFDerivOn.exists_pos_forall_setLAverage_enorm_sub_normed_convolution_le`: at
  `p = d` it is uniformly small for small balls centred in a compact set.
* `TauCeti.exists_infEDist_integral_smul_le`: weighted averages over a ball of a map with values
  in `K` lie within a multiple of `‖Du‖_{Lᵈ(B)}` of `K`.
* `TauCeti.HasWeakFDerivOn.exists_pos_forall_infEDist_integral_smul_lt`: weighted averages over
  small balls centred in a compact set are uniformly close to `K`.

## References

* R. Schoen and K. Uhlenbeck, *Boundary regularity and the Dirichlet problem for harmonic maps*,
  J. Differential Geom. 18 (1983), 253–268, §4.
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemma 3.2.
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Metric Module Set TopologicalSpace
open scoped Convolution ENNReal NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {u : E → F} {Du : E → E →L[ℝ] F}

/-- **Vanishing mean oscillation at the critical exponent.** Let `u` have a weak derivative on `Ω`
which is locally `Lᵈ`, where `d` is the dimension of the source, and let `S ⊆ Ω` be compact. For
every `ε > 0`, all small enough balls with centre in `S` lie in `Ω`, and the mean oscillation of `u`
on them is at most `ε`. The decay comes from the absolute continuity of the integral of
`‖Du‖ᵈ`. -/
theorem HasWeakFDerivOn.exists_pos_forall_setLAverage_enorm_sub_setAverage_ball_le
    (h : HasWeakFDerivOn μ Ω u Du) (hDu : MemLpLoc (finrank ℝ E) Ω Du μ) {S : Set E}
    (hS : IsCompact S) (hSΩ : S ⊆ Ω) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ x ∈ S, ∀ r ≤ r₀, ball x r ⊆ Ω ∧
      ⨍⁻ y in ball x r, ‖u y - ⨍ z in ball x r, u z ∂μ‖ₑ ∂μ ≤ ε := by
  obtain ⟨δ, hδ, hδΩ⟩ := hS.exists_forall_closedBall_subset_of_isOpen Ω.isOpen hSΩ
  have hA : 2 ^ (finrank ℝ E + 1) * μ (ball (0 : E) 1) ^ (-(finrank ℝ E : ℝ)⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (μ.addHaar_ball_rpow_ne_top 0 one_pos _)
  obtain ⟨r₁, hr₁, hsmall⟩ := hDu.exists_pos_forall_eLpNorm_finrank_restrict_ball_le Ω.isOpen hS hSΩ
    (ENNReal.div_pos hε.ne' hA)
  refine ⟨min δ r₁, lt_min hδ hr₁, fun x hx r hr ↦ ?_⟩
  have hB : ball x r ⊆ Ω := ball_subset_closedBall.trans <|
    (closedBall_subset_closedBall (hr.trans (min_le_left _ _))).trans
      (hδΩ x (self_subset_cthickening S hx))
  refine ⟨hB, (h.setLAverage_enorm_sub_setAverage_ball_le_eLpNorm_finrank hB).trans ?_⟩
  exact (mul_le_mul_right (hsmall x hx r (hr.trans (min_le_right _ _))) _).trans
    ENNReal.mul_div_le

/-- **Oscillation about the mollification.** Let `φ` be a smooth bump centred at `0` with outer
radius `ε = φ.rOut ≤ K φ.rIn`, and let `u` have a weak derivative `Du` on an open set containing the
ball `B = B(x, ε)`. For `1 ≤ p ≤ ∞` the mean over `B` of the distance from `u` to `(φ ⋆ u) x` is at
most `C ε ^ (1 - n/p) ‖Du‖_{Lᵖ(B)}`, with `C = (1 + K ^ n) 2 ^ (n + 1) μ(B(0, 1)) ^ (-1/p)`, where
`n` is the dimension of the source and `n/p = 0` for `p = ∞`. -/
theorem HasWeakFDerivOn.setLAverage_enorm_sub_normed_convolution_le
    (h : HasWeakFDerivOn μ Ω u Du) {x : E} {p : ℝ≥0∞} (φ : ContDiffBump (0 : E)) {K : ℝ}
    (hK : φ.rOut ≤ K * φ.rIn)
    (hB : ball x φ.rOut ⊆ Ω) (hp : 1 ≤ p) :
    ⨍⁻ y in ball x φ.rOut, ‖u y - (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x‖ₑ ∂μ ≤
      ENNReal.ofReal (1 + K ^ finrank ℝ E) * 2 ^ (finrank ℝ E + 1) *
        μ (ball (0 : E) 1) ^ (-p.toReal⁻¹) *
          ENNReal.ofReal (φ.rOut ^ (1 - finrank ℝ E / p.toReal)) *
            eLpNorm Du p (μ.restrict (ball x φ.rOut)) := by
  refine (φ.setLAverage_enorm_sub_normed_convolution_le hK u x).trans ?_
  simp only [mul_assoc]
  gcongr
  simpa only [mul_assoc] using h.setLAverage_enorm_sub_setAverage_ball_le hB hp

/-- **Vanishing oscillation about the mollifications at the critical exponent.** If the weak
derivative of `u` on `Ω` is locally `Lⁿ`, where `n` is the dimension of the source, then the mean
oscillation of `u` about its mollifications tends to `0` with the radius, uniformly for centres in a
compact subset of `Ω` and for bumps with `φ.rOut ≤ K φ.rIn`. No power of the radius appears in the
bound. -/
theorem HasWeakFDerivOn.exists_pos_forall_setLAverage_enorm_sub_normed_convolution_le
    (h : HasWeakFDerivOn μ Ω u Du) (hDu : MemLpLoc (finrank ℝ E) Ω Du μ) {S : Set E}
    (hS : IsCompact S) (hSΩ : S ⊆ Ω) (K : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ x ∈ S, ∀ φ : ContDiffBump (0 : E), φ.rOut ≤ r₀ → φ.rOut ≤ K * φ.rIn →
      ⨍⁻ y in ball x φ.rOut, ‖u y - (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x‖ₑ ∂μ ≤ ε := by
  obtain ⟨r₀, hr₀, hosc⟩ := h.exists_pos_forall_setLAverage_enorm_sub_setAverage_ball_le hDu hS hSΩ
    (ENNReal.div_pos hε.ne' (ENNReal.ofReal_ne_top (r := 1 + K ^ finrank ℝ E)))
  refine ⟨r₀, hr₀, fun x hx φ hφ hK ↦ ?_⟩
  exact (φ.setLAverage_enorm_sub_normed_convolution_le hK u x).trans
    ((mul_le_mul_right (hosc x hx _ hφ).2 _).trans ENNReal.mul_div_le)

/-- **Weighted averages of a critical Sobolev map lie near its values.** There is a constant `C`,
depending only on `E` and `μ`, with the following property. Let `u : E → F` have a weak
derivative `D` on an open set `Ω`, let `B = B(x, r) ⊆ Ω` be a ball, and let `u` take values in a set
`K` almost everywhere on `B`. If the weight `ρ` has integral `1`, vanishes off `B` and satisfies
`|ρ| ≤ c / μ(B)` on `B`, then the weighted average `∫ ρ u` lies within `(1 + c) C ‖D‖_{Lᵈ(B)}` of
`K`, where `d` is the dimension of `E`. -/
theorem exists_infEDist_integral_smul_le :
    ∃ C : ℝ≥0, ∀ {Ω : Opens E} {u : E → F} {D : E → E →L[ℝ] F} {K : Set F} {x : E} {r : ℝ}
      {ρ : E → ℝ} {c : ℝ≥0}, ball x r ⊆ Ω → HasWeakFDerivOn μ Ω u D →
      (∀ᵐ y ∂μ.restrict (ball x r), u y ∈ K) → (∀ y ∉ ball x r, ρ y = 0) →
      (∀ y ∈ ball x r, ‖ρ y‖ ≤ c / μ.real (ball x r)) → ∫ y, ρ y ∂μ = 1 →
      infEDist (∫ y, ρ y • u y ∂μ) K ≤
        (1 + c) * C * eLpNorm D (finrank ℝ E) (μ.restrict (ball x r)) := by
  have hA : 2 ^ (finrank ℝ E + 1) * μ (ball (0 : E) 1) ^ (-(finrank ℝ E : ℝ)⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (μ.addHaar_ball_rpow_ne_top 0 one_pos _)
  refine ⟨(2 ^ (finrank ℝ E + 1) * μ (ball (0 : E) 1) ^ (-(finrank ℝ E : ℝ)⁻¹)).toNNReal,
    fun {Ω u D K x r ρ c} hB hD huK hρs hρc hρ1 => ?_⟩
  refine (infEDist_integral_smul_le measurableSet_ball huK hρs hρc hρ1).trans ?_
  rw [ENNReal.coe_toNNReal hA, mul_assoc]
  gcongr
  exact hD.setLAverage_enorm_sub_setAverage_ball_le_eLpNorm_finrank hB

/-- **Weighted averages over small balls of a critical Sobolev map lie near its values.** Let `u`
have a weak derivative on `Ω` which is locally `Lᵈ`, where `d` is the dimension of `E`, and take
values in a set `K` almost everywhere on `Ω`. Let `S ⊆ Ω` be compact. For every `c ≥ 0` and
`ε > 0` there is `r₀ > 0` such that, for every ball `B = B(x, r)` with centre `x ∈ S` and radius
`r ≤ r₀`, every average `∫ ρ u` with a weight `ρ` of integral `1` that vanishes off `B` and
satisfies `|ρ| ≤ c / μ(B)` on `B` lies within `ε` of `K`. -/
theorem HasWeakFDerivOn.exists_pos_forall_infEDist_integral_smul_lt {K : Set F}
    (h : HasWeakFDerivOn μ Ω u Du) (hDu : MemLpLoc (finrank ℝ E) Ω Du μ)
    (huK : ∀ᵐ y ∂μ.restrict Ω, u y ∈ K) {S : Set E} (hS : IsCompact S) (hSΩ : S ⊆ Ω) (c : ℝ≥0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ x ∈ S, ∀ r ≤ r₀, ∀ ρ : E → ℝ, (∀ y ∉ ball x r, ρ y = 0) →
      (∀ y ∈ ball x r, ‖ρ y‖ ≤ c / μ.real (ball x r)) → ∫ y, ρ y ∂μ = 1 →
      infEDist (∫ y, ρ y • u y ∂μ) K < ε := by
  obtain ⟨η, hη, hηε⟩ := ENNReal.exists_pos_mul_lt (a := 1 + c) (b := ε) (by simp) hε.ne'
  obtain ⟨r₀, hr₀, hosc⟩ :=
    h.exists_pos_forall_setLAverage_enorm_sub_setAverage_ball_le hDu hS hSΩ hη
  refine ⟨r₀, hr₀, fun x hx r hr ρ hρs hρc hρ1 ↦ ?_⟩
  obtain ⟨hB, hle⟩ := hosc x hx r hr
  calc infEDist (∫ y, ρ y • u y ∂μ) K
      ≤ (1 + c) * ⨍⁻ y in ball x r, ‖u y - ⨍ z in ball x r, u z ∂μ‖ₑ ∂μ :=
        infEDist_integral_smul_le measurableSet_ball
          (ae_restrict_of_ae_restrict_of_subset hB huK) hρs hρc hρ1
    _ ≤ (1 + c) * η := by gcongr
    _ < ε := by rwa [mul_comm]

end TauCeti
