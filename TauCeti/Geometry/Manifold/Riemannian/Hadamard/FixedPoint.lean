/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Covering.CartanHadamard
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.Topology.MetricSpace.IsometricSMul
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Hadamard.Basic
import TauCeti.MeasureTheory.Measure.FrechetMean.CenterOfMass
import TauCeti.Topology.MetricSpace.CATZero.Circumcenter

/-!
# Cartan's fixed point theorem on Hadamard manifolds

A compact group acting continuously by isometries on a Hadamard manifold, that is a complete simply
connected Riemannian manifold of nonpositive sectional curvature, has a fixed point. Cartan's fixed
point is the centre of mass of an orbit: the unique point `c` minimizing the mean squared distance
`x ↦ ∫ l, d(x, l • q)² dl` for the invariant measure of the group.

A Hadamard manifold is a complete CAT(0) space (`TauCeti.Manifold.cartanHadamard_isCATZeroSpace`),
so the centre of mass is the one of `TauCeti.MeasureTheory.Measure.FrechetMean.CenterOfMass`. The
existence of a fixed point alone needs no measure: it is the theorem of Bruhat and Tits, applied
to a bounded orbit (`TauCeti.exists_forall_smul_eq_of_isBounded_orbit`).

## Main results

* `TauCeti.Manifold.cartanHadamard_exists_isMinOn_integral_dist_smul_sq`: the mean squared
  distance to an orbit has a unique minimizer, which is a fixed point.
* `TauCeti.Manifold.exists_forall_smul_eq_of_sectionalCurvature_nonpos`: **Cartan's fixed point
  theorem**.

## References

* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Academic Press (1978),
  Chapter I, §13.
-/

public section

open Bundle CovariantDerivative Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {L : Type*} [Group L] [TopologicalSpace L] [CompactSpace L]

/-- **The centre of mass of an orbit in a Hadamard manifold.** Let a compact group `L` with a
nonzero finite left-invariant measure act continuously by isometries on a complete simply connected
Riemannian manifold of nonpositive sectional curvature. For every point `q`, the mean squared
distance `x ↦ ∫ l, d(x, l • q)² dμ` has exactly one minimizer, and `L` fixes it. -/
theorem cartanHadamard_exists_isMinOn_integral_dist_smul_sq
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0)
    [MeasurableSpace L] [OpensMeasurableSpace L] [MeasurableMul L]
    [MulAction L M] [ContinuousSMul L M] [IsIsometricSMul L M]
    (μ : Measure L) [IsFiniteMeasure μ] [NeZero μ] [μ.IsMulLeftInvariant] (q : M) :
    ∃ c : M, (∀ l : L, l • c = c) ∧
      ∀ x : M, IsMinOn (fun x ↦ ∫ l : L, dist x (l • q) ^ 2 ∂μ) univ x ↔ x = c := by
  have := cartanHadamard_isCATZeroSpace hK
  have hq : Continuous fun l : L ↦ l • q := continuous_id.smul continuous_const
  have hqm : AEStronglyMeasurable (fun l : L ↦ l • q) μ := hq.aestronglyMeasurable_of_compactSpace
  have hint : Integrable (fun l : L ↦ dist q (l • q) ^ 2) μ :=
    ((continuous_const.dist hq).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨c, hc, huniq⟩ := existsUnique_isMinOn_integral_dist_sq hqm hint
  exact ⟨c, hc.smul_eq_of_integral_dist_smul_sq hqm hint, fun x ↦ ⟨huniq x, fun h ↦ h ▸ hc⟩⟩

/-- **Cartan's fixed point theorem.** A compact group acting continuously by isometries on a
complete simply connected Riemannian manifold of nonpositive sectional curvature has a fixed
point. The distance on `M` is the Riemannian distance (`IsRiemannianManifold`). -/
theorem exists_forall_smul_eq_of_sectionalCurvature_nonpos
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0)
    [MulAction L M] [ContinuousSMul L M] [IsIsometricSMul L M] :
    ∃ x : M, ∀ l : L, l • x = x := by
  -- Simple connectivity makes the Riemannian distance finite, so `M` is a metric space with the
  -- same extended distance and uniformity.
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  let : MetricSpace M := EMetricSpace.toMetricSpace fun x y ↦
    (IsRiemannianManifold.out (I := I) x y).symm ▸ riemannianEDist_ne_top I x y
  have := cartanHadamard_isCATZeroSpace hK
  obtain ⟨q⟩ : Nonempty M := inferInstance
  exact exists_forall_smul_eq_of_isBounded_orbit (x₀ := q)
    (isCompact_range (continuous_id.smul continuous_const)).isBounded

end TauCeti.Manifold
