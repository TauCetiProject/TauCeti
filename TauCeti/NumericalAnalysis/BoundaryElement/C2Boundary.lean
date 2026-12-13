/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain
public import TauCeti.NumericalAnalysis.BoundaryElement.LayerPotential
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Layer potentials on a `C²` boundary

Let `Ω ⊆ ℝ × E` be a `C²` domain with compact boundary `Γ = ∂Ω`, in the plane or in space
(`dim E = 1` or `2`), with surface measure `σ = TauCeti.boundaryMeasure Ω` and outer unit normal
`ν = Set.outerUnitNormal Ω`. For a continuous density `φ` on `Γ`, extended by `0` off the boundary
(`TauCeti.extendBoundary φ`), the single- and double-layer potentials `S φ` and `D φ` are harmonic
off the boundary, and `S φ` is continuous on the whole space (Kress, Definition 6.14 and the
remark after it, and Theorem 6.15).

These are main's theorems on layer potentials against a measure carried by a compact set, once
their hypotheses are checked for the surface measure. A `C²` domain is a Lipschitz domain, so
small balls centred on the boundary carry surface measure at most `C r^(d - 1)`, `d = dim ℝ × E`
(`Set.IsLipschitzDomainWith.exists_boundaryMeasure_closedBall_le`, from the growth bound of
`TauCeti/Analysis/Sobolev/LipschitzDomain/SurfaceMeasure/Growth.lean`); this exponent exceeds
`d - 2`, as the continuity of `S φ` requires, and makes `σ` finite. The extended density is
bounded and continuous on `Γ`, and the outer normal is a continuous unit vector field on `Γ`, so
`φ` and `φ ν` are bounded and measurable for `σ`.

## Main definitions

* `TauCeti.extendBoundary φ`: a function on a subset `Γ`, extended by `0`.

## Main results

* `Set.IsLipschitzDomainWith.exists_boundaryMeasure_closedBall_le`: the surface measure of a
  Lipschitz domain with compact frontier has the growth bound `C r^(d - 1)` on small balls centred
  on the boundary.
* `TauCeti.harmonicOnNhd_layerPotentials`: on a `C²` domain with compact boundary the layer
  potentials are harmonic off the boundary, and the single-layer potential is continuous.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014: Definition 6.14 and the remark
  after it, Theorem 6.15.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Module Set
open scoped ENNReal NNReal

/-! ### Boundary densities extended by zero -/

section ExtendBoundary

variable {X : Type*} [TopologicalSpace X] {Γ : Set X}

/-- A density `φ` on a boundary `Γ`, extended by `0` off `Γ`. -/
def extendBoundary (φ : C(Γ, ℝ)) : X → ℝ :=
  Function.extend Subtype.val φ 0

theorem extendBoundary_def (φ : C(Γ, ℝ)) : extendBoundary φ = Function.extend Subtype.val φ 0 :=
  (rfl)

@[simp]
theorem extendBoundary_coe (φ : C(Γ, ℝ)) (x : Γ) : extendBoundary φ x = φ x :=
  Subtype.val_injective.extend_apply _ _ _

theorem extendBoundary_of_notMem (φ : C(Γ, ℝ)) {x : X} (hx : x ∉ Γ) : extendBoundary φ x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)

/-- The extension of a boundary density is continuous on the boundary. -/
theorem continuousOn_extendBoundary (φ : C(Γ, ℝ)) :
    ContinuousOn (extendBoundary φ) Γ := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert φ.continuous using 1
  funext x
  exact extendBoundary_coe φ x

/-- The extension of a density on a compact boundary is bounded by the sup norm. -/
theorem abs_extendBoundary_le [CompactSpace Γ] (φ : C(Γ, ℝ)) (x : X) :
    |extendBoundary φ x| ≤ ‖φ‖ := by
  by_cases hx : x ∈ Γ
  · lift x to Γ using hx
    rw [extendBoundary_coe, ← Real.norm_eq_abs]
    exact φ.norm_coe_le_norm x
  · rw [extendBoundary_of_notMem φ hx, abs_zero]
    exact norm_nonneg _

end ExtendBoundary

/-! ### Layer potentials on a `C²` boundary -/

section C2Boundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}

/-- The surface measure of `Ω` is carried by the frontier. -/
theorem boundaryMeasure_compl_frontier (Ω : Set (WithLp 2 (ℝ × E))) :
    boundaryMeasure Ω (frontier Ω)ᶜ = 0 := by
  rw [boundaryMeasure_def, Measure.restrict_apply' isClosed_frontier.measurableSet,
    compl_inter_self, measure_empty]

/-- **Growth of the surface measure** of a Lipschitz domain with compact frontier: balls of
radius `r ≤ R` centred on the frontier carry surface measure at most `C r^(d - 1)`, where `d` is
the dimension of the ambient space. -/
theorem _root_.Set.IsLipschitzDomainWith.exists_boundaryMeasure_closedBall_le {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hc : IsCompact (frontier Ω)) :
    ∃ C : ℝ≥0, ∃ R > 0, ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ R →
      boundaryMeasure Ω (closedBall x r) ≤ C * ENNReal.ofReal (r ^ (finrank ℝ E : ℝ)) := by
  obtain ⟨R, hR, h⟩ := hΩ.exists_euclideanHausdorffMeasure_frontier_inter_closedBall_le hc
  have hvol : volume (closedBall (0 : E) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  refine ⟨((L + 1 : ℝ≥0) : ℝ≥0∞).toNNReal ^ finrank ℝ E *
    (volume (closedBall (0 : E) 1)).toNNReal, R, hR, fun x hx r hr hrR ↦ ?_⟩
  have hdim : finrank ℝ (WithLp 2 (ℝ × E)) - 1 = finrank ℝ E := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq, finrank_prod, finrank_self]
    omega
  rw [boundaryMeasure_def, Measure.restrict_apply measurableSet_closedBall, inter_comm, hdim,
    Real.rpow_natCast]
  refine (h x hx r hr hrR).trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_toNNReal ENNReal.coe_ne_top,
    ENNReal.coe_toNNReal hvol]

/-- **Layer potentials on a `C²` boundary** in the plane and in space: for a continuous density
`φ` on the compact boundary of a `C²` domain `Ω ⊆ ℝ × E`, extended by `0`, the single- and
double-layer potentials against the surface measure (the latter with the outer unit normal) are
harmonic off the boundary, and the single-layer potential is continuous on the whole space
(Kress, Definition 6.14 and the remark after it, and Theorem 6.15). -/
theorem harmonicOnNhd_layerPotentials (hΩ : Ω.IsC2Domain)
    (hdim : finrank ℝ E = 1 ∨ finrank ℝ E = 2) [CompactSpace (frontier Ω)]
    (φ : C(frontier Ω, ℝ)) :
    HarmonicOnNhd (singleLayerPotential (boundaryMeasure Ω) (extendBoundary φ)) (frontier Ω)ᶜ ∧
      HarmonicOnNhd
        (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal (extendBoundary φ))
        (frontier Ω)ᶜ ∧
      Continuous (singleLayerPotential (boundaryMeasure Ω) (extendBoundary φ)) := by
  have hK : IsCompact (frontier Ω) := isCompact_iff_compactSpace.2 ‹_›
  have hσ := boundaryMeasure_compl_frontier Ω
  have hdimF : finrank ℝ (WithLp 2 (ℝ × E)) = finrank ℝ E + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq, finrank_prod, finrank_self, add_comm]
  have hF : finrank ℝ (WithLp 2 (ℝ × E)) = 2 ∨ finrank ℝ (WithLp 2 (ℝ × E)) = 3 := by
    omega
  obtain ⟨C, R, hR, hball⟩ :=
    (hΩ.isLipschitzDomainWith one_pos).exists_boundaryMeasure_closedBall_le hK
  have hα : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 2 < finrank ℝ E := by
    rw [hdimF]
    push_cast
    linarith
  have := hK.isFiniteMeasure_of_measure_closedBall_le hσ ENNReal.coe_ne_top hR hball
  have hmeas : MeasurableSet (frontier Ω) := isClosed_frontier.measurableSet
  -- The extended density is bounded and continuous on the boundary carrying the measure.
  have hφ : MemLp (extendBoundary φ) ∞ (boundaryMeasure Ω) := by
    rw [boundaryMeasure_def]
    exact memLp_top_of_bound ((continuousOn_extendBoundary φ).aestronglyMeasurable hmeas) ‖φ‖
        (.of_forall fun x ↦ (abs_extendBoundary_le φ x))
  have hφν : MemLp (fun y ↦ extendBoundary φ y • Ω.outerUnitNormal y) ∞ (boundaryMeasure Ω) := by
    rw [boundaryMeasure_def]
    refine memLp_top_of_bound (((continuousOn_extendBoundary φ).smul
      hΩ.continuousOn_outerUnitNormal).aestronglyMeasurable hmeas) ‖φ‖ ?_
    refine (ae_restrict_iff' hmeas).2 (.of_forall fun x hx ↦ ?_)
    rw [norm_smul, hΩ.norm_outerUnitNormal hx, mul_one, Real.norm_eq_abs]
    exact abs_extendBoundary_le φ x
  exact ⟨harmonicOnNhd_singleLayerPotential hF hK hσ (hφ.integrable le_top),
    harmonicOnNhd_doubleLayerPotential hK hσ (hφν.integrable le_top),
    continuous_singleLayerPotential hF hK hσ hα hR hball hφ⟩

end C2Boundary

end TauCeti
