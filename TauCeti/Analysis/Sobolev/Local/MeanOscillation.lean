/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Poincare
import TauCeti.MeasureTheory.Function.MemLpLoc.Ball
import TauCeti.MeasureTheory.Integral.Average.InfEDist
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Mean oscillation of critical local Sobolev maps on small balls

Let `E` be a real normed space of finite dimension `d`, with an additive Haar measure `μ`, and let
`F` be a real normed space. A map `u : E → F` with a weak derivative `Du` has, on every ball `B` in
its domain,

`⨍_B ‖u - u_B‖ ≤ C ‖Du‖_{Lᵈ(B)}`,

with `C` depending only on `E` and `μ`, not on the radius of `B`
(`TauCeti.HasWeakFDerivOn.setLAverage_enorm_sub_setAverage_ball_le_finrank`).

Suppose now that `u` takes values in a set `K ⊆ F` almost everywhere. An average of `u` with a
weight `ρ` of integral one, vanishing off a ball `B` and bounded by `c / μ(B)` there, such as a
mollification of `u` at a point, lies near `K`:

`infEDist (∫ ρ u) K ≤ (1 + c) C ‖Du‖_{Lᵈ(B)}`

(`TauCeti.exists_infEDist_integral_smul_le`). For `u ∈ W^{1,d}_loc(Ω; F)` the right side tends to
`0` with the radius, uniformly for centres in a compact subset of `Ω`
(`TauCeti.MemLpLoc.exists_pos_forall_eLpNorm_restrict_ball_le`). Hence all such averages over
small enough balls centred in a compact set lie in a prescribed neighbourhood of `K`
(`TauCeti.MemW1pLoc.exists_pos_forall_infEDist_integral_smul_lt`). This holds although `u` need
not be continuous at the critical exponent. For a compact submanifold `K`, the mollifications of
`u` therefore lie in a tubular neighbourhood of `K`, where the nearest-point retraction onto `K`
is smooth; composing with it gives `K`-valued maps, the candidates for smooth approximations of
`u` (smoothness of the mollifications and convergence to `u` are not proved here).

## Main declarations

* `TauCeti.exists_infEDist_integral_smul_le`: weighted averages over a ball of a map with values
  in `K` lie within a multiple of `‖Du‖_{Lᵈ(B)}` of `K`.
* `TauCeti.MemW1pLoc.exists_pos_forall_infEDist_integral_smul_lt`: for `u ∈ W^{1,d}_loc`, weighted
  averages over small balls centred in a compact set are uniformly close to `K`.

## References

* R. Schoen and K. Uhlenbeck, *Boundary regularity and the Dirichlet problem for harmonic maps*,
  J. Differential Geom. 18 (1983), 253–268, §4.
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemma 3.2.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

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
  have hC : 2 ^ (finrank ℝ E + 1) * μ (ball (0 : E) 1) ^ (-(finrank ℝ E : ℝ)⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_ne_zero
      (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne)
  refine ⟨(2 ^ (finrank ℝ E + 1) * μ (ball (0 : E) 1) ^ (-(finrank ℝ E : ℝ)⁻¹)).toNNReal,
    fun {Ω u D K x r ρ c} hB hD huK hρs hρc hρ1 => ?_⟩
  refine (infEDist_integral_smul_le measurableSet_ball huK hρs hρc hρ1).trans ?_
  rw [ENNReal.coe_toNNReal hC, mul_assoc]
  gcongr
  exact hD.setLAverage_enorm_sub_setAverage_ball_le_finrank hB

/-- **Weighted averages over small balls of a `W^{1,d}_loc` map lie near its values.** Let
`u ∈ W^{1,d}_loc(Ω; F)`, where `d` is the dimension of `E`, take values in a set `K` almost
everywhere on `Ω`, and let `S ⊆ Ω` be compact. For every `c ≥ 0` and `ε > 0` there is `r₀ > 0`
such that, for every ball `B = B(x, r)` with centre `x ∈ S` and radius `r ≤ r₀`, every average
`∫ ρ u` with a weight `ρ` of integral `1` that vanishes off `B` and satisfies `|ρ| ≤ c / μ(B)` on
`B` lies within `ε` of `K`. -/
theorem MemW1pLoc.exists_pos_forall_infEDist_integral_smul_lt {Ω : Opens E} {u : E → F}
    {K : Set F} (hu : MemW1pLoc (finrank ℝ E) Ω u μ) (huK : ∀ᵐ y ∂μ.restrict Ω, u y ∈ K)
    {S : Set E} (hS : IsCompact S) (hSΩ : S ⊆ Ω) (c : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ x ∈ S, ∀ r ≤ r₀, ∀ ρ : E → ℝ, (∀ y ∉ ball x r, ρ y = 0) →
      (∀ y ∈ ball x r, ‖ρ y‖ ≤ c / μ.real (ball x r)) → ∫ y, ρ y ∂μ = 1 →
      infEDist (∫ y, ρ y • u y ∂μ) K < ε := by
  obtain ⟨C, hC⟩ := exists_infEDist_integral_smul_le (μ := μ) (E := E) (F := F)
  obtain ⟨D, hD, hDp⟩ := hu.exists_hasWeakFDerivOn
  -- Choose `η > 0` with `(1 + c) C η < ε`.
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, (1 + c) * C * η < ε := by
    obtain ⟨η, hη, h⟩ := ENNReal.exists_pos_mul_lt (a := (1 + c) * C) (b := ε)
      (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top) hε.ne'
    exact ⟨η, hη, by rwa [mul_comm] at h⟩
  obtain ⟨V, -, δ, hδ, -, hVΩ, hδV⟩ := hS.exists_isOpen_closedBall_subset Ω.isOpen hSΩ
  obtain ⟨r₁, hr₁, hr₁η⟩ : ∃ r₁ > 0, ∀ x ∈ S, ∀ r ≤ r₁,
      eLpNorm D (finrank ℝ E) (μ.restrict (ball x r)) ≤ η := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · -- In dimension zero the derivative vanishes.
      obtain rfl : D = 0 := Subsingleton.elim _ _
      exact ⟨1, one_pos, fun x _ r _ => (eLpNorm_zero (ε := E →L[ℝ] F)).trans_le zero_le⟩
    · exact hDp.exists_pos_forall_eLpNorm_restrict_ball_le (by exact_mod_cast finrank_pos)
        (ENNReal.natCast_ne_top _) Ω.isOpen hS hSΩ hη
  refine ⟨min δ r₁, lt_min hδ hr₁, fun x hx r hrr₀ ρ hρs hρc hρ1 => ?_⟩
  have hBΩ : ball x r ⊆ Ω := ball_subset_closedBall.trans <|
    (hδV x hx r (hrr₀.trans (min_le_left _ _))).trans (subset_closure.trans hVΩ)
  calc infEDist (∫ y, ρ y • u y ∂μ) K
      ≤ (1 + c) * C * eLpNorm D (finrank ℝ E) (μ.restrict (ball x r)) :=
        hC hBΩ hD (ae_restrict_of_ae_restrict_of_subset hBΩ huK) hρs hρc hρ1
    _ ≤ (1 + c) * C * η := by
        gcongr
        exact hr₁η x hx r (hrr₀.trans (min_le_right _ _))
    _ < ε := hηε

end TauCeti
