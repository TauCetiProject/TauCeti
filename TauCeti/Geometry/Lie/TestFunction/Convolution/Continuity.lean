/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Convolution.Deriv
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Geometry.Lie.TestFunction.Continuity

/-!
# Continuity of convolution on fixed-support spaces

For test functions on a real Lie group, convolution maps the spaces supported in `C` and `D`
to the space supported in `C * D`. For a left-invariant measure, all the left derivatives
can be taken on the first factor. Thus each derivative seminorm of the output is bounded by
the same seminorm of the first factor times the sup norm of the second and the measure of `C`.

* `TauCeti.LieTestFunction.FixedSupport.continuous_convolution` gives joint continuity in the
  derivative topologies when `C` has finite measure. In particular this applies to compact
  supports, as needed to convolve the archimedean factors of adelic test functions.
* `TauCeti.LieTestFunction.continuous_convolution_left` and
  `TauCeti.LieTestFunction.continuous_convolution_right` give separate continuity for the
  locally convex final topology on all test functions.

## References

* J. R. Getz, *An introduction to automorphic representations*, §3.3.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Manifold Pointwise

namespace TauCeti.LieTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
  {C D : Set G}

namespace FixedSupport

/-- Convolution as a bilinear map between fixed-support spaces, with output supported in the
product of the two prescribed sets in the given order. -/
def convolution : FixedSupport I G C →ₗ[ℂ] FixedSupport I G D →ₗ[ℂ] FixedSupport I G (C * D) :=
  LinearMap.mk₂ ℂ
    (fun a b ↦ mk (LieTestFunction.convolution μ (inclusion I G C a) (inclusion I G D b))
      ((tsupport_convolution_subset μ _ _).trans
        (mul_subset_mul (tsupport_inclusion_subset a) (tsupport_inclusion_subset b))))
    (fun _ _ _ ↦ ext (by simp))
    (fun _ _ _ ↦ ext (by simp))
    (fun _ _ _ ↦ ext (by simp))
    (fun _ _ _ ↦ ext (by simp))

@[simp]
theorem inclusion_convolution (a : FixedSupport I G C) (b : FixedSupport I G D) :
    inclusion I G (C * D) (convolution μ a b) =
      LieTestFunction.convolution μ (inclusion I G C a) (inclusion I G D b) :=
  inclusion_mk _ _

end FixedSupport

variable [CompleteSpace E] [I.Boundaryless] [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- Each derivative seminorm of a convolution is controlled by the corresponding seminorm on
the first factor and the sup norm on the second, uniformly for first supports in `C`. -/
theorem fixedSupportSeminorm_convolution_le (w : List (GroupLieAlgebra I G))
    (a b : LieTestFunction I G) (ha : tsupport a ⊆ C) (hC : μ C < ⊤) :
    fixedSupportSeminorm w (convolution μ a b) ≤
      fixedSupportSeminorm w a * fixedSupportSeminorm [] b * μ.real C := by
  refine (fixedSupportSeminorm_le_iff _ _ (mul_nonneg
    (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) measureReal_nonneg)).2 fun g ↦ ?_
  have hs := (tsupport_leftDerivWord_subset w a).trans ha
  rw [leftDerivWord_convolution, convolution_apply,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C) fun x hx ↦
      mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h))) _]
  refine norm_setIntegral_le_of_norm_le_const hC fun x _ ↦ ?_
  rw [norm_mul]
  refine mul_le_mul (norm_leftDerivWord_le w a x) ?_ (norm_nonneg _) (apply_nonneg _ _)
  simpa using norm_leftDerivWord_le [] b (x⁻¹ * g)

namespace FixedSupport

/-- Convolution is jointly continuous into the fixed-support space of `C * D` whenever the
first support set has finite measure. There is no size restriction on `D`. -/
theorem continuous_convolution (hC : μ C < ⊤) :
    Continuous fun p : FixedSupport I G C × FixedSupport I G D ↦ convolution μ p.1 p.2 := by
  refine (withSeminorms I G C).continuous_bilinear_of_seminorm_le (withSeminorms I G D)
    (withSeminorms I G (C * D)) (convolution μ) fun w ↦ ⟨{w}, {[]}, μ.real C, fun a b ↦ ?_⟩
  rw [Finset.sum_singleton, Finset.sum_singleton, mul_assoc, mul_comm (μ.real C)]
  simp only [seminormFamily_apply, inclusion_convolution]
  exact fixedSupportSeminorm_convolution_le μ w _ _ (tsupport_inclusion_subset a) hC

end FixedSupport

/-- With the second factor fixed, convolution is continuous for the LF topology. -/
theorem continuous_convolution_left (b : LieTestFunction I G) :
    Continuous fun a ↦ convolution μ a b := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  refine continuous_of_fixedSupport_lift ((convolution μ).flip b) fun C ↦
    ⟨⟨(C : Set G) * tsupport b, C.isCompact.mul b.hasCompactSupport.isCompact⟩,
      ⟨(FixedSupport.convolution μ).flip (FixedSupport.mk b (Subset.refl _)),
        (FixedSupport.continuous_convolution μ C.isCompact.measure_lt_top).comp
          (.prodMk_left _)⟩, fun a ↦ ?_⟩
  refine (FixedSupport.inclusion_convolution μ a (FixedSupport.mk b (Subset.refl _))).trans ?_
  rw [FixedSupport.inclusion_mk, LinearMap.flip_apply]

/-- With the first factor fixed, convolution is continuous for the LF topology. -/
theorem continuous_convolution_right (a : LieTestFunction I G) :
    Continuous (convolution μ a) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  refine continuous_of_fixedSupport_lift (convolution μ a) fun D ↦
    ⟨⟨tsupport a * (D : Set G), a.hasCompactSupport.isCompact.mul D.isCompact⟩,
      ⟨FixedSupport.convolution μ (FixedSupport.mk a (Subset.refl _)),
        (FixedSupport.continuous_convolution μ a.hasCompactSupport.isCompact.measure_lt_top).comp
          (.prodMk_right _)⟩, fun b ↦ ?_⟩
  simp

end TauCeti.LieTestFunction
