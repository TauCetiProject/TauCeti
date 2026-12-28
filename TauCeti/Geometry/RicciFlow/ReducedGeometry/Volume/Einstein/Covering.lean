/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Covering
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Einstein.Basic

/-!
# Reduced volume on finite covers of compact Einstein manifolds

The pullback of an Einstein metric family gives a reduced-volume lower bound downstairs,
after division by the covering degree. For a compact preconnected base with Einstein constant
`c > 0`, the backward reduced-volume limit is `(c / (2 π e))^(dim / 2)` times the reference
volume of the cover divided by that degree. This holds for every terminal time before extinction.
-/

public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

namespace IsQuotientCoveringMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M] [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]
  [CompactSpace N] {G : Type*} [Group G] [Finite G] [MulAction G M] {q : M → N}
  {g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)} {c T : ℝ}

omit [J.Boundaryless] [CompactSpace N] in
/-- At every backward time, the reduced volume for the pullback Einstein family divided by
the covering degree is a lower bound for the reduced volume of the base. -/
theorem reducedVolume_einsteinFlow_pullback_div_card_le [LindelofSpace N] {S : Set ℝ}
    (hq : IsQuotientCoveringMap q G) (hf : IsLocalDiffeomorph I J ((∞ : ℕ∞ω) + 1) q)
    (p : M) (τ : ℝ) :
    let g' := g.pullback q hf.contMDiff (fun x ↦ (hf.isInvertible_mfderiv (by simp) x).injective)
    reducedVolume I (g'.einsteinFlow c) S T p τ / Nat.card G ≤
      reducedVolume J (g.einsteinFlow c) S T (q p) τ := by
  have hvol := hq.reducedVolume_pullback_le_card_mul
    (g := g.einsteinFlow c) (S := S) (T := T) (τ := τ) (p := p) hf
  dsimp only at hvol ⊢
  simp only [ContMDiffRiemannianMetric.pullback_einsteinFlow] at hvol
  exact ENNReal.div_le_of_le_mul' hvol

omit [T2Space M] in
/-- For a compact preconnected base with Einstein constant `c > 0` and terminal time before
extinction, the backward reduced-volume limit is `(c / (2 π e))^(dim / 2)` times the reference
volume of the finite cover divided by the covering degree. -/
theorem tendsto_reducedVolume_einsteinFlow_atTop_div_card [PreconnectedSpace N]
    (hq : IsQuotientCoveringMap q G) (hf : IsLocalDiffeomorph I J ((∞ : ℕ∞ω) + 1) q)
    (hRic : ∀ x : N, letI : RiemannianBundle (fun y : N ↦ TangentSpace J y) :=
      ⟨g.toRiemannianMetric⟩;
      (leviCivitaConnection J N).ricciTensor x = c • innerₗ (TangentSpace J x))
    (hc : 0 < c) (hT : 2 * c * T < 1) (p : N) :
    let g' := g.pullback q hf.contMDiff (fun x ↦ (hf.isInvertible_mfderiv (by simp) x).injective)
    Tendsto (fun τ ↦ reducedVolume J (g.einsteinFlow c) {t | 2 * c * t < 1} T p τ) atTop
      (𝓝 (ENNReal.ofReal ((c / (2 * Real.pi * Real.exp 1)) ^ ((Module.finrank ℝ F : ℝ) / 2)) *
        (riemannianVolume I (WithMetric g') univ / Nat.card G))) := by
  let _ : RiemannianBundle (fun x : N ↦ TangentSpace J x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle F (fun x : N ↦ TangentSpace J x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let _ : EMetricSpace N := .ofRiemannianMetric J N
  have hlim := tendsto_reducedVolume_einsteinFlow_atTop_of_preconnectedSpace
    (g₀ := g) (p := p) (fun _ v ↦ real_inner_self_eq_norm_sq v) hRic hc hT
  have hvol := hq.riemannianVolume_univ_withMetric_pullback hf g
  dsimp only at hvol ⊢
  have hG : (Nat.card G : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [hvol, mul_comm (Nat.card G : ℝ≥0∞),
    ENNReal.mul_div_cancel_right hG (ENNReal.natCast_ne_top (Nat.card G))]
  exact hlim

end IsQuotientCoveringMap
