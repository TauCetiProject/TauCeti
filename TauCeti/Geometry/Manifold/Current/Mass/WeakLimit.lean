/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import TauCeti.Geometry.Manifold.Current.Mass
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak limits of currents dominated by measures

Let currents `T i` on a manifold with a Riemannian metric converge to `T₀` on every test form. If
the local mass of `T i` is dominated by a finite measure `μ i` on compact sets, and the measures
`μ i` converge weakly to `ν`, then the local mass of `T₀` is dominated by `ν` on every set
(`TauCeti.Current.localMass_le_of_tendsto`). Indeed a test form `s` of comass at most one has
compact support `K`, and `|T₀ s| = lim |T i s| ≤ limsup μ i K ≤ ν K` by the portmanteau theorem.

This localizes the limit: `T₀` vanishes on the test forms supported in an open set that `ν` does not
charge.

## References

* H. Federer, *Geometric Measure Theory*, Springer, 1969, §4.1.7 (mass and weak convergence of
  currents).
-/

public section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Current

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]

/-- **Measures dominating currents pass to weak limits.** Let currents `T i` converge to `T₀` on
every test form, and finite measures `μ i` converge weakly to `ν`. If eventually the local mass of
`T i` on every compact set is at most its `μ i`-measure, then the local mass of `T₀` on every set is
at most its `ν`-measure. -/
theorem localMass_le_of_tendsto [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [OpensMeasurableSpace M] [HasOuterApproxClosed M]
    {T : ι → Current I M k} {T₀ : Current I M k} {μ : ι → FiniteMeasure M} {ν : FiniteMeasure M}
    (hT : ∀ s, Tendsto (fun i ↦ T i s) l (𝓝 (T₀ s))) (hμ : Tendsto μ l (𝓝 ν))
    (h : ∀ᶠ i in l, ∀ K, IsCompact K → localMass (T i) K ≤ (μ i : Measure M) K) (U : Set M) :
    localMass T₀ U ≤ (ν : Measure M) U := by
  refine localMass_le_iff.2 fun s hsU hs ↦ ?_
  calc ‖T₀ s‖ₑ = limsup (fun i ↦ ‖T i s‖ₑ) l := (hT s).eNorm.limsup_eq.symm
    _ ≤ limsup (fun i ↦ (μ i : Measure M) (closure {x | s x ≠ 0})) l :=
        limsup_le_limsup (h.mono fun i hi ↦
          (localMass_le_iff.1 le_rfl s subset_rfl hs).trans (hi _ s.isCompact_tsupport))
    _ ≤ (ν : Measure M) (closure {x | s x ≠ 0}) :=
        FiniteMeasure.limsup_measure_closed_le_of_tendsto hμ isClosed_closure
    _ ≤ (ν : Measure M) U := measure_mono hsU

end TauCeti.Current
