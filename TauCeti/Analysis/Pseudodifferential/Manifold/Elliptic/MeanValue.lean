/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Parametrix
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
import TauCeti.Analysis.Pseudodifferential.Manifold.Kernel
import TauCeti.Geometry.Manifold.Measure.PositiveDensity
import TauCeti.Geometry.Manifold.PartitionOfUnity.Complex

/-!
# Mean value property of the solutions of an elliptic equation

Let `P` be a properly supported elliptic classical pseudodifferential operator on a σ-compact
manifold `M` modelled on `ℝⁿ`, with a smooth positive measure `μ`. For every point `x` this file
constructs a compactly supported smooth function `α` such that

`∫ α u dμ = u x` for every smooth `u` with `P u = 0`

(`TauCeti.IsClassicalElliptic.exists_forall_integral_mul_eq`). No growth of `u` is assumed, since
the function `α` does not depend on `u`. For the Laplace operator this follows from the mean value
property of harmonic functions, with a radial `α`.

If `Q` is a parametrix of `P`, then `R = Q P - 1` is properly supported and of order `-∞`, so
`φ R` has a compactly supported smooth kernel for a cutoff `φ` equal to `1` near `x`, and
`R u = -u` for a solution `u`. In dimension zero every operator is elliptic, and `α` is a multiple
of a point mass.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (parametrices of elliptic operators).
-/

public section

open Function MeasureTheory Set

open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  {m : ℝ} {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- On a discrete manifold, the normalized point mass at `x` is a smooth function. -/
private theorem exists_forall_integral_mul_eq_of_discreteTopology [DiscreteTopology M]
    [μ.IsOpenPosMeasure] (x : M) :
    ∃ α : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport α ∧
      ∀ u : M → ℂ, ∫ y, α y * u y ∂μ = u x := by
  classical
  have h0 : (μ.real {x} : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    ((measureReal_ne_zero_iff isCompact_singleton.measure_lt_top.ne).2
      ((isOpen_discrete _).measure_pos μ (singleton_nonempty _)).ne')
  refine ⟨⟨fun y ↦ if y = x then (μ.real {x} : ℂ)⁻¹ else 0, contMDiff_of_discreteTopology⟩,
    .intro isCompact_singleton fun y hy ↦ ite_eq_right hy, fun u ↦ ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x}) fun y hy ↦ by
    simp [show y ≠ x from hy]]
  simp [← measureReal_def, h0]

/-- **Mean value property for an elliptic operator.** Let `P` be a properly supported elliptic
pseudodifferential operator on a manifold with a smooth positive measure `μ`. For every point `x`
there is a compactly supported smooth function `α` with `∫ α u dμ = u x` for every smooth solution
`u` of `P u = 0`. -/
theorem IsClassicalElliptic.exists_forall_integral_mul_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hPe : IsClassicalElliptic m P) (hPs : IsProperlySupported P) (x : M) :
    ∃ α : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport α ∧
      ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, P u = 0 → ∫ y, α y * u y ∂μ = u x := by
  rcases eq_or_ne n 0 with rfl | hn
  · have : DiscreteTopology M := ChartedSpace.discreteTopology (CoordinateSpace 0) M
    have : BorelSpace M := ⟨le_antisymm
      (le_top.trans_eq borel_eq_top_of_discrete.symm) OpensMeasurableSpace.borel_le⟩
    have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
    obtain ⟨α, hα, h⟩ := exists_forall_integral_mul_eq_of_discreteTopology (n := 0) (μ := μ) x
    exact ⟨α, hα, fun u _ ↦ h u⟩
  have : NeZero n := ⟨hn⟩
  obtain ⟨Q, -, -, hR⟩ :=
    hPe.exists_comp_sub_id_mem_smoothingPseudodifferentialOperators hPs
  have hRs : IsProperlySupported (Q ∘ₗ P - LinearMap.id) :=
    (mem_classicalPseudodifferentialOperators_iff.1
      (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators 0 hR)).1
  obtain ⟨φ, hφc, hφ⟩ :=
    (isCompact_singleton (x := x)).exists_contMDiffMap_complex_one_nhds_hasCompactSupport
      𝓘(ℝ, CoordinateSpace n)
  obtain ⟨θ, hθc, hθ⟩ := hRs.exists_hasCompactSupport_mulLeft_comp_comp_mulLeft_eq hφc
  obtain ⟨K, hK, hKc, hKu⟩ :=
    exists_contMDiff_forall_mul_apply_mul_eq_integral_of_hasCompactSupport
      (fun e he ↦ (hasSmoothPositiveDensity_iff.1 hμ e he).imp fun ρ h ↦
        ⟨h.1, fun y hy ↦ (h.2.1 y hy).ne', h.2.2⟩) hR hφc hθc
  have hx : φ x = 1 := by simpa using hφ.self_of_nhdsSet x rfl
  refine ⟨⟨fun y ↦ -K (x, y), (hK.comp (contMDiff_const.prodMk contMDiff_id)).neg⟩,
    .intro (hKc.isCompact.image continuous_snd) fun y hy ↦ ?_, fun u hu ↦ ?_⟩
  · exact neg_eq_zero.2 (image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨_, h, rfl⟩)
  · -- `φ (Q P - 1) (θ u) = φ (Q P - 1) u = -φ u`, evaluated at `x`.
    have h := congrArg (fun T ↦ T u x) hθ
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul,
      Pi.mul_apply, hKu] at h
    simp [integral_neg, h, hu, hx]

end TauCeti
