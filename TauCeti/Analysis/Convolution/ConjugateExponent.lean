/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.MeasureTheory.Function.MemLpLoc
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Holder
import TauCeti.Topology.Algebra.Support.Div

/-!
# Convolutions of functions with conjugate exponents

Let `G` be a topological additive group, not necessarily commutative, with its Borel sets, and `μ` a
left- and negation-invariant measure on `G`. If `μ` is moreover locally finite and inner regular for
compact sets, then the convolution of `f ∈ Lᵖ` and `g ∈ L^q`, for conjugate exponents
`1 ≤ p, q ≤ ∞`, is continuous. One of the two exponents is finite. If it is `q`, then the functions
`t ↦ g (x - t)` move continuously with `x` in `L^q`, and Hölder's inequality pairs them continuously
with the fixed function `f`. If it is `p`, the substitution `t = -u + x` moves the variable `x` to
`f`, and the same argument applies.

If `f` has compact support, then the values of the convolution on a compact set of observation
points only involve the values of `g` on a compact set, so it is enough that `g` is locally `L^q`.
This applies to kernels that are locally but not globally `L^q`, such as the logarithmic and Riesz
kernels.

## Main declarations

* `MeasureTheory.MemLp.continuous_convolution`: the convolution of `f ∈ Lᵖ` and `g ∈ L^q` is
  continuous.
* `HasCompactSupport.convolutionExists_of_memLpLoc`: for `f ∈ Lᵖ` with compact support and `g`
  locally `L^q`, the convolution exists at every point.
* `HasCompactSupport.continuous_convolution_of_memLpLoc`: if moreover `G` is weakly locally compact
  and `μ` is locally finite and inner regular for compact sets, it is continuous.
-/

public section

open MeasureTheory Set TauCeti Topology
open scoped Convolution ENNReal

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {p q : ℝ≥0∞} [p.HolderConjugate q] {f : G → E} {g : G → E'}

namespace MeasureTheory

variable [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

/-- **Continuity of the convolution for conjugate exponents.** If `f ∈ Lᵖ` and `g ∈ L^q` with
`1/p + 1/q = 1` and `1 ≤ p, q ≤ ∞`, then `f ⋆[L] g` is continuous. -/
theorem MemLp.continuous_convolution (L : E →L[𝕜] E' →L[𝕜] F) (hf : MemLp f p μ)
    (hg : MemLp g q μ) : Continuous (f ⋆[L, μ] g) := by
  by_cases hq : q = ∞
  · have hp : p ≠ ∞ := by
      rw [(ENNReal.HolderConjugate.eq_top_iff_eq_one q p).1 hq]
      exact ENNReal.one_ne_top
    -- Substitute `t = -(-x + u) = -u + x`, so that `x - t = u`.
    refine (hg.continuous_integral_comp_of_ne_top L.flip hp hf
      (T := fun x u ↦ -(-x + u)) (by fun_prop) (μ.measurePreserving_add_right_neg <| -·)).congr
      fun x ↦ ?_
    rw [convolution_def, ← integral_sub_left_eq_self _ μ x]
    simp [sub_eq_add_neg]
  · exact hf.continuous_integral_comp_of_ne_top L hq hg (T := fun x t ↦ x - t) (by fun_prop)
      μ.measurePreserving_sub_left

end MeasureTheory

namespace HasCompactSupport

omit [NormedSpace ℝ F] in
/-- The convolution of a compactly supported `Lᵖ` function and a locally `L^q` function, for
conjugate exponents, exists at every point. -/
theorem convolutionExists_of_memLpLoc (L : E →L[𝕜] E' →L[𝕜] F) (hfc : HasCompactSupport f)
    (hf : MemLp f p μ) (hg : MemLpLoc q univ g μ) : ConvolutionExists f g L μ := by
  intro x
  obtain ⟨S, hS, hSc, h⟩ := hfc.exists_isCompact_forall_sub_mem (isCompact_singleton (x := x))
  have hgS : MemLp (S.indicator g) q μ :=
    (memLp_indicator_iff_restrict hSc.measurableSet.nullMeasurableSet).2
      (memLpLoc_iff.1 hg S (subset_univ S) hS)
  refine (memLp_one_iff_integrable.1 (L.memLp_of_bilin 1 hf
    (hgS.comp_measurePreserving (μ.measurePreserving_sub_left x)))).congr (.of_forall fun t ↦ ?_)
  by_cases ht : f t = 0
  · simp [ht]
  · simp only [Function.comp_apply, indicator_of_mem (h x rfl t ht)]

/-- **Continuity of the convolution with a locally `L^q` function.** If `f ∈ Lᵖ` has compact
support and `g` is locally `L^q`, with `1/p + 1/q = 1` and `1 ≤ p, q ≤ ∞`, then `f ⋆[L] g` is
continuous. -/
theorem continuous_convolution_of_memLpLoc [WeaklyLocallyCompactSpace G]
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] (L : E →L[𝕜] E' →L[𝕜] F)
    (hfc : HasCompactSupport f) (hf : MemLp f p μ) (hg : MemLpLoc q univ g μ) :
    Continuous (f ⋆[L, μ] g) := by
  refine continuous_iff_continuousAt.2 fun w ↦ ?_
  obtain ⟨W, hW, hwW⟩ := exists_compact_mem_nhds w
  obtain ⟨S, hS, hSc, h⟩ := hfc.exists_isCompact_forall_sub_mem hW
  have hgS : MemLp (S.indicator g) q μ :=
    (memLp_indicator_iff_restrict hSc.measurableSet.nullMeasurableSet).2
      (memLpLoc_iff.1 hg S (subset_univ S) hS)
  exact ((hf.continuous_convolution L hgS).continuousOn.congr fun x hx ↦
    (convolution_indicator_eq_of_forall_sub_mem L (h x hx)).symm).continuousAt hwW

end HasCompactSupport
