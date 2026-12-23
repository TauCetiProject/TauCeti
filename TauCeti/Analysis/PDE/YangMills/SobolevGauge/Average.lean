/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Basic
import TauCeti.Analysis.Sobolev.Local.MeanOscillation

/-!
# Averages of critical gauge transformations over small balls lie near `G`

Let `G` be a closed subgroup of `U(n)` and let `O ∈ G^{1,d}_loc(Ω)` on an open subset `Ω` of a
`d`-dimensional real normed space. Such an `O` need not be continuous, and its
mollifications need not take values in `G`. They do lie close to `G`: for a compact `S ⊆ Ω` and
`ε > 0`, every weighted average `∫ ρ O` over a small enough ball `B` centred in `S`, with a weight
`ρ` of integral one vanishing off `B` and bounded by a fixed multiple of `1 / μ(B)`, lies within
`ε` of `G` (`ClosedSubgroup.MemWkpLoc.exists_pos_forall_integral_smul_mem_thickening`). The
mollification `O_δ(x) = ∫ ζ(y) O(x - δ h(x) y) dy` at a point `x` with `δ h(x) > 0` is such an
average over `B(x, δ h(x))` when the mollifier `ζ` vanishes off the unit ball.

The bound behind this is the scale-invariant mean oscillation estimate
`TauCeti.HasWeakFDerivOn.infEDist_integral_smul_le`, `dist(∫ ρ O, G) ≲ ‖∂O‖_{Lᵈ(B)}`, together with
the uniform smallness of `‖∂O‖_{Lᵈ(B)}` on small balls. Taking `ε` such that the nearest-point
retraction `ClosedSubgroup.matrixNearestPoint` is smooth on the `ε`-neighbourhood of `G`
(`ClosedSubgroup.exists_pos_contDiffOn_matrixNearestPoint`), mollifications of `O` at small
enough scales take values in that neighbourhood, so composing them with the retraction gives
`G`-valued maps. On every open `U` whose closure is compact and contained in `Ω`, `O` is the
`W^{1,d}(U)`-limit of `G`-valued maps that are smooth on `U`, obtained in this way along a
subsequence of scales (`ClosedSubgroup.MemWkpLoc.exists_seq_contDiffOn_tendsto`).

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemma 3.2.
* R. Schoen and K. Uhlenbeck, *Boundary regularity and the Dirichlet problem for harmonic maps*,
  J. Differential Geom. 18 (1983), 253–268, §4.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Matrix.Norms.Frobenius

namespace ClosedSubgroup

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}
  {Ω : Opens E} {O : E → Matrix n n 𝕜}

/-- **Averages of a critical gauge transformation over small balls lie near `G`.** Let
`O ∈ G^{1,d}_loc(Ω)`, where `d` is the dimension, and let `S ⊆ Ω` be compact. For every `c ≥ 0`
and `ε > 0` there is `r₀ > 0` such that, for every ball `B = B(x, r)` with centre `x ∈ S` and
radius `r ≤ r₀`, every average `∫ ρ O` with a weight `ρ` of integral `1` that vanishes off `B`
and satisfies `|ρ| ≤ c / μ(B)` on `B` lies in the `ε`-neighbourhood of `G` in the matrices. -/
theorem MemWkpLoc.exists_pos_forall_integral_smul_mem_thickening
    (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ) {S : Set E} (hS : IsCompact S) (hSΩ : S ⊆ Ω)
    (c : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ x ∈ S, ∀ r ≤ r₀, ∀ ρ : E → ℝ, (∀ y ∉ ball x r, ρ y = 0) →
      (∀ y ∈ ball x r, ‖ρ y‖ ≤ c / μ.real (ball x r)) → ∫ y, ρ y ∂μ = 1 →
        ∫ y, ρ y • O y ∂μ ∈ thickening ε (((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) := by
  obtain ⟨D, hD, hDp⟩ := (h.memW1pLoc le_rfl).exists_hasWeakFDerivOn
  obtain ⟨r₀, hr₀, hr₀ε⟩ := hD.exists_pos_forall_infEDist_integral_smul_lt hDp
    h.ae_mem hS hSΩ c (ENNReal.ofReal_pos.2 hε)
  exact ⟨r₀, hr₀, fun x hx r hrr₀ ρ hρs hρc hρ1 =>
    mem_thickening_iff_infEDist_lt.2 (hr₀ε x hx r hrr₀ ρ hρs hρc hρ1)⟩

end ClosedSubgroup
