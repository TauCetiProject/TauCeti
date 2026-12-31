/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Strict.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.MeasureTheory.Function.Lp.Operator.IndicatorTail

/-!
# Semi-Fredholm operators on spaces of `Lᵖ` classes are controlled away from the tails

Let `S` be a subspace of `Lᵖ(μ; E)` for `p < ∞`, let `D : S → F` be a strict continuous linear map
(`Topology.IsStrictMap`) with finite-dimensional kernel, for instance a Fredholm operator, and let
`s i` be a decreasing family of measurable sets with empty intersection, the *tails*. Then there is
a constant `C` such that for every late enough index `i`,

`‖x‖ ≤ C (‖D x‖ + ‖1_{(s i)ᶜ} x‖)` for all `x ∈ S`

(`ContinuousLinearMap.exists_eventually_norm_le_mul_add_indicatorMultiplication_of_isStrictMap`).

The distance from `x` to the kernel of `D` is at most a constant times `‖D x‖`
(`ContinuousLinearMap.exists_mem_ker_norm_sub_le_of_isStrictMap`), and since the kernel is
finite-dimensional its elements have uniformly small tails
(`MeasureTheory.Lp.eventually_forall_norm_indicatorMultiplication_le_mul`), so an element of the
kernel is controlled by its part outside a tail.

For first-order operators on the strip `ℝ × [0, 1]`, with the tails `{R ≤ |s|}`, this is the
semi-Fredholm estimate that `TauCeti.Analysis.Sobolev.Strip.LowerExponent` uses.
-/

public section

open MeasureTheory Filter Topology

namespace ContinuousLinearMap

variable {α 𝕜 E F ι : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ENNReal} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [Preorder ι] [IsCountablyGenerated (atTop : Filter ι)]

/-- **The semi-Fredholm estimate away from the tails.** For `p < ∞`, a strict continuous linear
map `D` with finite-dimensional kernel on a space `S` of `Lᵖ` classes, and a decreasing family of
measurable sets `s i` with empty intersection, there is a constant `C` such that
`‖x‖ ≤ C (‖D x‖ + ‖1_{(s i)ᶜ} x‖)` for all `x ∈ S`, for every late enough `i`. -/
theorem exists_eventually_norm_le_mul_add_indicatorMultiplication_of_isStrictMap (hp : p ≠ ⊤)
    {S : Submodule 𝕜 (Lp E p μ)} {D : S →L[𝕜] F} (hD : IsStrictMap D)
    [FiniteDimensional 𝕜 D.ker] {s : ι → Set α}
    (hs : ∀ i, MeasurableSet (s i)) (hanti : Antitone s) (hempty : ⋂ i, s i = ∅) :
    ∃ C ≥ 0, ∀ᶠ i in atTop, ∀ x : S,
      ‖x‖ ≤ C * (‖D x‖ + ‖Lp.indicatorMultiplication 𝕜 p (hs i).compl (x : Lp E p μ)‖) := by
  obtain ⟨K, hK, hKx⟩ := exists_mem_ker_norm_sub_le_of_isStrictMap hD
  refine ⟨3 * K + 2, by positivity, ?_⟩
  filter_upwards [Lp.eventually_forall_norm_indicatorMultiplication_le_mul hp
    (D.ker.map S.subtype) hs hanti hempty one_half_pos] with i hi x
  set P := Lp.indicatorMultiplication (E := E) (μ := μ) 𝕜 p (hs i).compl
  -- `k` lies in the kernel, and `x - k` is controlled by `D x`.
  obtain ⟨k, hk, hxk⟩ := hKx x
  have hker : ‖k‖ ≤ 2 * ‖P k‖ := by
    have h₁ := hi _ (Submodule.mem_map_of_mem hk)
    have h₂ := norm_add_le (Lp.indicatorMultiplication 𝕜 p (hs i) (k : Lp E p μ)) (P k)
    rw [Lp.indicatorMultiplication_add_compl (𝕜 := 𝕜) (p := p) (hs i)] at h₂
    simp only [Submodule.subtype_apply, Submodule.norm_coe] at h₁ h₂
    linarith
  have hP : ‖P k‖ ≤ ‖P x‖ + ‖x - k‖ := by
    have h : P k = P x - P (x - k : S) := by rw [Submodule.coe_sub, map_sub, sub_sub_cancel]
    rw [h]
    exact (norm_sub_le _ _).trans (by
      gcongr; exact Lp.norm_indicatorMultiplication_apply_le _ _)
  have hx : ‖x‖ ≤ ‖x - k‖ + ‖k‖ := by simpa using norm_add_le (x - k) k
  nlinarith [norm_nonneg (P x), norm_nonneg (D x), mul_nonneg hK (norm_nonneg (P x))]

end ContinuousLinearMap
