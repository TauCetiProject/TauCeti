/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Tangent
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Trace
import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Projection
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Tangential traces on Lipschitz boundaries

For a Lipschitz domain `Ω`, `Set.tangentialTrace` restricts forms to the approximate
tangent planes of `frontier Ω` in dimension `finrank ℝ V - 1`. For forms continuous up to
a bounded boundary the trace belongs to every surface Lᵖ space. Almost everywhere on the
boundary equality of traces is equivalent to equality after wedging with the outer normal
covector.
-/

public noncomputable section

open MeasureTheory Module TauCeti
open scoped ENNReal

namespace Set.IsLipschitzDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k : ℕ} {Ω : Set V}

/-- A form continuous on the bounded boundary of a Lipschitz domain has tangential
trace in every Lᵖ space for surface measure. -/
theorem memLp_tangentialTrace (hΩ : Ω.IsLipschitzDomain E) (hb : Bornology.IsBounded (frontier Ω))
    {u : V → Covector V k} (hu : ContinuousOn u (frontier Ω)) (p : ℝ≥0∞) :
    MemLp ((frontier Ω).tangentialTrace (finrank ℝ V - 1) u) p
      (μHE[finrank ℝ V - 1].restrict (frontier Ω)) := by
  have : IsFiniteMeasure (μHE[finrank ℝ V - 1].restrict (frontier Ω)) :=
    isFiniteMeasure_restrict.mpr (hΩ.euclideanHausdorffMeasure_frontier_lt_top hb).ne
  have hK := Metric.isCompact_of_isClosed_isBounded isClosed_frontier hb
  exact hΩ.countablyRectifiable_frontier.memLp_tangentialTrace
    isClosed_frontier.measurableSet.nullMeasurableSet
    ((hu.memLp_top_restrict_of_subset_isCompact hK isClosed_frontier.measurableSet
      Subset.rfl).mono_exponent le_top)

/-- The tangential trace is obtained by contracting the normal wedge with the outer normal,
almost everywhere for surface measure. -/
theorem ae_tangentialTrace_eq_curryLeft_wedgeCovector (hΩ : Ω.IsLipschitzDomain E)
    (u : V → Covector V k) :
    ∀ᵐ x ∂μHE[finrank ℝ V - 1].restrict (frontier Ω),
      ((frontier Ω).tangentialTrace (finrank ℝ V - 1) u x).ofCovector =
        (wedgeCovector (outerNormal volume ⊤ Ω x) k (u x).ofCovector).curryLeft
          (outerNormal volume ⊤ Ω x) := by
  filter_upwards [hΩ.ae_norm_outerNormal_eq_one_and_approximateTangentPlane_eq] with x hx
  rw [ofCovector_tangentialTrace, approximateTangentProjection_eq, hx.2,
    curryLeft_wedgeCovector_self, hx.1, one_pow, one_smul]

/-- The tangential traces of two forms coincide precisely when wedging their difference
with the outward conormal gives zero. The pointwise equivalence holds off a single
surface-null set, so it also applies on any boundary patch. -/
theorem ae_tangentialTrace_eq_iff_wedgeCovector_sub_eq_zero (hΩ : Ω.IsLipschitzDomain E)
    (u v : V → Covector V k) :
    ∀ᵐ x ∂μHE[finrank ℝ V - 1].restrict (frontier Ω),
      (frontier Ω).tangentialTrace (finrank ℝ V - 1) u x =
        (frontier Ω).tangentialTrace (finrank ℝ V - 1) v x ↔
      wedgeCovector (outerNormal volume ⊤ Ω x) k (u x - v x).ofCovector = 0 := by
  filter_upwards [hΩ.ae_norm_outerNormal_eq_one_and_approximateTangentPlane_eq] with x hx
  have hν := norm_ne_zero_iff.mp (hx.1.trans_ne one_ne_zero)
  rw [← (Covector.ofCovectorL V k).injective.eq_iff]
  simp only [Covector.ofCovectorL_apply, ofCovector_tangentialTrace,
    approximateTangentProjection_eq, hx.2,
    comp_starProjection_orthogonal_eq_iff_wedgeCovector_eq hν,
    Covector.ofCovector_sub, map_sub, sub_eq_zero]

end Set.IsLipschitzDomain
