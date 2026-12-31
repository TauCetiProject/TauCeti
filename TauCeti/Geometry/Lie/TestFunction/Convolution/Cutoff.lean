/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.InvariantVectorField.Deriv
public import TauCeti.Geometry.Lie.TestFunction.Basic
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.TestFunction.ApproximateIdentity
import TauCeti.Geometry.Lie.TestFunction.Convolution.Deriv
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Cutoff functions with uniformly bounded invariant derivatives

Let `G` be a finite-dimensional real Lie group. Every compact set `K ⊆ G` has a test function that
is `1` on `K`. This file shows that these cutoffs can be chosen with bounds for all iterated
invariant derivatives `L_w R_v χ` that do not depend on `K`
(`TauCeti.LieTestFunction.exists_forall_isCompact_eqOn_one`).

The cutoff is `χ = φ * (a * φ^∨)` for a left Haar measure, where `φ` is a nonnegative test function
of integral one, `φ^∨ x = φ x⁻¹`, and `a` is a cutoff with values in `[0, 1]` that is `1` on the
compact set `(supp φ)⁻¹ K (supp φ)`. The derivatives fall on the outer factors,
`L_w R_v χ = L_w φ * (a * R_v φ^∨)`, so their bounds do not involve the derivatives of `a`.

## Main results

* `TauCeti.LieTestFunction.exists_forall_isCompact_eqOn_one`: cutoffs with uniformly bounded
  invariant derivatives.
-/

public section

open Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Pointwise

namespace TauCeti.LieTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- If `a = 1` on `(supp φ)⁻¹ K (supp φ)` and `φ` has integral one, then `φ * (a * φ^∨)` is `1` on
`K`. -/
private theorem convolution_convolution_inversion_eq_one [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {φ a : LieTestFunction I G}
    (hφ : ∫ x, φ x ∂μ = 1) {K : Set G}
    (ha : ∀ y ∈ (tsupport φ)⁻¹ * K * tsupport φ, a y = 1) {g : G} (hg : g ∈ K) :
    convolution μ φ (convolution μ a (inversion φ)) g = 1 := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have h {x : G} (hx : x ∈ tsupport φ) : convolution μ a (inversion φ) (x⁻¹ * g) = 1 := by
    rw [convolution_apply, ← hφ, ← integral_mul_left_eq_self φ (x⁻¹ * g)⁻¹]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hy : (y⁻¹ * (x⁻¹ * g))⁻¹ = (x⁻¹ * g)⁻¹ * y := by group
    simp only [inversion_apply, hy]
    by_cases hs : (x⁻¹ * g)⁻¹ * y ∈ tsupport φ
    · rw [ha y ⟨x⁻¹ * g, mul_mem_mul (inv_mem_inv.2 hx) hg, _, hs, mul_inv_cancel_left _ _⟩,
        one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero]
  rw [convolution_apply, ← hφ]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport φ
  · simp only [h hx, mul_one]
  · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]

variable [FiniteDimensional ℝ E]

variable (I G) in
/-- **Cutoffs with uniformly bounded derivatives.** On a finite-dimensional Lie group every compact
set `K` has a test function `χ` with `χ = 1` on `K` such that all iterated invariant derivatives
`L_w R_v χ` are bounded by constants that do not depend on `K`. -/
theorem exists_forall_isCompact_eqOn_one :
    ∃ C : List (GroupLieAlgebra I G) → List (GroupLieAlgebra I G) → ℝ, ∀ K : Set G, IsCompact K →
      ∃ χ : LieTestFunction I G, EqOn χ 1 K ∧ ∀ w v g, ‖invariantDeriv w v χ g‖ ≤ C w v := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := I.t2Space_of_lieGroup ∞ (G := G)
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  have := FiniteDimensional.completeSpace ℝ E
  borelize G
  let μ : Measure G := Measure.haar
  let φ := smoothApproximateIdentity I μ ⊤
  refine ⟨fun w v ↦ (∫ x, ‖leftDerivWord w φ x‖ ∂μ) *
    (1 * ∫ x, ‖rightDerivWord v (inversion φ) x⁻¹‖ ∂μ), fun K hK ↦ ?_⟩
  have hφ := φ.hasCompactSupport.isCompact
  obtain ⟨σ, hσ, hσ1, hσc, -, hσI⟩ := ((hφ.inv.mul hK).mul hφ)
    |>.exists_contMDiff_one_nhds_tsupport_subset I isOpen_univ (subset_univ _)
  let a : LieTestFunction I G := ⟨fun x ↦ (σ x : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hσ,
    hσc.comp_left Complex.ofReal_zero⟩
  have haσ (x : G) : a x = σ x := congrFun coe_mk x
  have ha (x : G) : ‖a x‖ ≤ 1 := by
    simpa [haσ, abs_of_nonneg (hσI x).1] using (hσI x).2
  refine ⟨convolution μ φ (convolution μ a (inversion φ)), fun g hg ↦
    convolution_convolution_inversion_eq_one μ (integral_smoothApproximateIdentity I μ ⊤)
      (fun y hy ↦ by simp [haσ, hσ1.self_of_nhdsSet y hy]) hg, fun w v g ↦ ?_⟩
  rw [invariantDeriv_convolution, rightDerivWord_convolution]
  exact norm_convolution_le_integral_norm_mul μ _
    (norm_convolution_le_mul_integral_norm_inv μ ha _) g

end TauCeti.LieTestFunction
