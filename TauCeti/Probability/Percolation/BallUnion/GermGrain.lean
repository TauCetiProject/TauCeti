/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.BooleanLaw
public import TauCeti.Probability.RandomClosedSet.BooleanModel.Basic
public import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The Boolean model of closed balls as a union of balls

A Boolean model in the sense of stochastic geometry (`TauCeti.IsBooleanModel`) is a Poisson process
of germs `X n` with independent compact grains `G n`, and its union set is the union of the
translated grains `X n + G n`. Percolation is studied on configurations of centres and radii, with
open balls (`TauCeti.booleanLaw`). This file shows that the two descriptions agree when the grains
are closed balls about the origin with random radii.

Let the grain law be the image of a law `ν` of radii under `r ↦ closedBall 0 (max r 0)`, in
dimension `d ≥ 1`, and let `ν` give no mass to `(-∞, 0]`. The radius of a grain is its Hausdorff
distance to `{0}`. Reading off the radii turns the germ-grain measure into a configuration with law
`booleanLaw d γ ν`, and almost surely the union set is the closure of the ball union of that
configuration. Both hypotheses are needed. On a point all closed balls agree, so the radii are lost;
and a grain of radius `0` adds its germ to the union set but gives an empty open ball.

## Main definitions

* `TauCeti.ballGrain E r`: the closed ball `closedBall 0 (max r 0)` of `E` as a grain.
* `TauCeti.grainRadius K`: the Hausdorff distance from the grain `K` to `{0}`.

## Main results

* `TauCeti.grainRadius_ballGrain`: the radius read off `ballGrain E r` is `max r 0` when `E` is a
  nontrivial real normed space.
* `TauCeti.IsBooleanModel.hasLaw_map_grainRadius`: the configuration of the germs and the radii has
  law `booleanLaw d γ ν`.
* `TauCeti.IsBooleanModel.ae_booleanSet_eq_closure_ballUnion`: almost surely the union set is the
  closure of the ball union of that configuration.
* `TauCeti.isBooleanModel_ballGrain`: both statements together.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Definition 17.1 for the Boolean model and Theorem 5.1 for the mapping theorem.
-/

public section

open MeasureTheory Measure Metric ProbabilityTheory Set TauCeti.Probability TopologicalSpace
open scoped ENNReal NNReal Pointwise

attribute [local instance] TauCeti.compactsMeasurableSpace

namespace TauCeti

/-! ### Balls as grains, and the radius of a grain -/

section Grain

variable {E : Type*} [NormedAddCommGroup E]

/-- The closed ball `closedBall 0 (max r 0)` as a grain. -/
def ballGrain (E : Type*) [NormedAddCommGroup E] [ProperSpace E] (r : ℝ) : NonemptyCompacts E :=
  ⟨⟨closedBall 0 (max r 0), isCompact_closedBall 0 _⟩, nonempty_closedBall.2 (le_max_right r 0)⟩

@[simp]
theorem coe_ballGrain [ProperSpace E] (r : ℝ) :
    (ballGrain E r : Set E) = closedBall 0 (max r 0) := (rfl)

/-- The radius read off a grain: its Hausdorff distance to `{0}`. -/
noncomputable def grainRadius (K : NonemptyCompacts E) : ℝ :=
  hausdorffDist (K : Set E) {0}

theorem grainRadius_def (K : NonemptyCompacts E) :
    grainRadius K = hausdorffDist (K : Set E) {0} := (rfl)

theorem grainRadius_nonneg (K : NonemptyCompacts E) : 0 ≤ grainRadius K := hausdorffDist_nonneg

/-- The radius of a grain is a `1`-Lipschitz function of the grain. -/
theorem lipschitzWith_grainRadius : LipschitzWith 1 (grainRadius : NonemptyCompacts E → ℝ) :=
  LipschitzWith.dist_left ({0} : NonemptyCompacts E)

@[fun_prop]
theorem measurable_grainRadius : Measurable (grainRadius : NonemptyCompacts E → ℝ) :=
  have : BorelSpace (NonemptyCompacts E) := ⟨rfl⟩
  lipschitzWith_grainRadius.continuous.measurable

variable [NormedSpace ℝ E] [ProperSpace E]

/-- The radius read off the closed ball `ballGrain E r` is `max r 0`. The space must be nontrivial:
on a point the radius is always `0`. -/
@[simp]
theorem grainRadius_ballGrain [Nontrivial E] (r : ℝ) : grainRadius (ballGrain E r) = max r 0 := by
  rw [grainRadius_def, coe_ballGrain]
  refine le_antisymm (hausdorffDist_le_of_mem_dist (le_max_right r 0)
    (fun x hx ↦ ⟨0, rfl, hx⟩) fun x hx ↦ ⟨0, mem_closedBall_self (le_max_right r 0), ?_⟩) ?_
  · rw [mem_singleton_iff.1 hx, dist_self]
    exact le_max_right r 0
  · obtain ⟨x, hx⟩ := _root_.exists_norm_eq E (le_max_right r 0)
    have h := infDist_le_hausdorffDist_of_mem (s := closedBall (0 : E) (max r 0)) (t := {0})
      (x := x) (by simp [hx]) (hausdorffEDist_ne_top_of_nonempty_of_bounded
        ⟨x, by simp [hx]⟩ (singleton_nonempty 0) isBounded_closedBall Bornology.isBounded_singleton)
    rwa [infDist_singleton, dist_zero_right, hx] at h

/-- The grain `ballGrain E r` is a `1`-Lipschitz function of `r`. -/
theorem lipschitzWith_ballGrain : LipschitzWith 1 (ballGrain E) := by
  refine LipschitzWith.of_dist_le_mul fun r s ↦ ?_
  rw [NNReal.coe_one, one_mul, TopologicalSpace.NonemptyCompacts.dist_eq, coe_ballGrain,
    coe_ballGrain]
  -- A point of the ball of radius `a` is moved into the ball of radius `b` along its ray.
  have key (a b : ℝ) (hb : 0 ≤ b) (x : E) (hx : x ∈ closedBall 0 a) :
      ∃ y ∈ closedBall (0 : E) b, dist x y ≤ |a - b| := by
    rw [mem_closedBall_zero_iff] at hx
    rcases le_or_gt ‖x‖ b with h | h
    · exact ⟨x, by simpa using h, by simp⟩
    have hx0 : 0 < ‖x‖ := hb.trans_lt h
    refine ⟨(b / ‖x‖) • x, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hx0.ne']
    · have h1 : x - (b / ‖x‖) • x = (1 - b / ‖x‖) • x := by module
      have h2 : 0 ≤ 1 - b / ‖x‖ := sub_nonneg.2 ((div_le_one hx0).2 h.le)
      rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg h2, sub_mul, one_mul,
        div_mul_cancel₀ _ hx0.ne']
      exact (sub_le_sub_right hx b).trans (le_abs_self _)
  have hle : |max r 0 - max s 0| ≤ dist r s := by
    rw [Real.dist_eq]
    exact abs_max_sub_max_le_abs r s 0
  refine hausdorffDist_le_of_mem_dist dist_nonneg (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨y, hy, hxy⟩ := key _ _ (le_max_right s 0) x hx
    exact ⟨y, hy, hxy.trans hle⟩
  · obtain ⟨y, hy, hxy⟩ := key _ _ (le_max_right r 0) x hx
    exact ⟨y, hy, hxy.trans (abs_sub_comm (max r 0) _ ▸ hle)⟩

@[fun_prop]
theorem measurable_ballGrain : Measurable (ballGrain E) :=
  have : BorelSpace (NonemptyCompacts E) := ⟨rfl⟩
  lipschitzWith_ballGrain.continuous.measurable

end Grain

/-! ### The two descriptions of the model -/

section Union

variable {Ω E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {κ : Ω → ℕ∞} {X : Ω → ℕ → E} {G : Ω → ℕ → NonemptyCompacts E} {ω : Ω}

omit [SecondCountableTopology E] in
/-- The ball union of the germs and the radii of the grains is the union of the open balls about the
germs. -/
theorem ballUnion_map_germGrainMeasure :
    ((germGrainMeasure κ X G ω).map (fun p ↦ (p.1, grainRadius p.2))).ballUnion =
      ⋃ n : {n : ℕ // (n : ℕ∞) < κ ω}, ball (X ω n) (grainRadius (G ω n)) := by
  have hf : Measurable fun p : E × NonemptyCompacts E ↦ (p.1, grainRadius p.2) := by fun_prop
  rw [germGrainMeasure_def, map_sum hf.aemeasurable, ballUnion_sum, iUnion_subtype]
  refine iUnion_congr fun n ↦ ?_
  by_cases hn : (n : ℕ∞) < κ ω
  · simp [hn, map_dirac' hf]
  · simp [hn]

omit [SecondCountableTopology E] in
/-- If the union set is closed and each present grain is the closed ball about the origin with the
radius read off it, which is positive, then the union set is the closure of the ball union of the
germs and the radii. -/
theorem booleanSet_eq_closure_ballUnion [NormedSpace ℝ E] (hcl : IsClosed (booleanSet κ X G ω))
    (hG : ∀ n : ℕ, (n : ℕ∞) < κ ω →
      0 < grainRadius (G ω n) ∧ (G ω n : Set E) = closedBall 0 (grainRadius (G ω n))) :
    booleanSet κ X G ω = closure
      ((germGrainMeasure κ X G ω).map (fun p ↦ (p.1, grainRadius p.2))).ballUnion := by
  have hset : booleanSet κ X G ω =
      ⋃ n : {n : ℕ // (n : ℕ∞) < κ ω}, closedBall (X ω n) (grainRadius (G ω n)) := by
    rw [booleanSet_def, iUnion_subtype]
    refine iUnion₂_congr fun n hn ↦ ?_
    conv_lhs => rw [(hG n hn).2]
    rw [Metric.vadd_closedBall, vadd_eq_add, add_zero]
  rw [ballUnion_map_germGrainMeasure]
  refine subset_antisymm ?_ (closure_minimal ?_ hcl)
  · rw [hset]
    refine iUnion_subset fun n ↦ ?_
    rw [← closure_ball _ (hG n n.property).1.ne']
    exact closure_mono (subset_iUnion (fun n : {n : ℕ // (n : ℕ∞) < κ ω} ↦
      ball (X ω n) (grainRadius (G ω n))) n)
  · rw [hset]
    exact iUnion_mono fun n ↦ ball_subset_closedBall

end Union

section Model

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {κ : Ω → ℕ∞} {X : Ω → ℕ → EuclideanSpace ℝ (Fin d)}
  {G : Ω → ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin d))} {γ : ℝ} {ν : Measure ℝ}
  [SigmaFinite ν]

/-- **Reading off the radii.** In dimension `d ≥ 1`, a Boolean model whose grains are closed balls
about the origin with radius law `ν`, `ν (Iio 0) = 0`, gives a configuration of germs and radii with
law `booleanLaw d γ ν`. -/
theorem IsBooleanModel.hasLaw_map_grainRadius (hd : 1 ≤ d) (hν : ν (Iio 0) = 0)
    (h : IsBooleanModel P κ X G γ (ν.map (ballGrain (EuclideanSpace ℝ (Fin d))))) :
    HasLaw (fun ω ↦ (germGrainMeasure κ X G ω).map (fun p ↦ (p.1, grainRadius p.2)))
      (booleanLaw d γ.toNNReal ν) P := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hf : Measurable fun p : EuclideanSpace ℝ (Fin d) ×
      NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ↦ (p.1, grainRadius p.2) := by fun_prop
  -- The radii read off have law `ν`, which gives no mass to `(-∞, 0)`.
  have hmap : (ν.map (ballGrain (EuclideanSpace ℝ (Fin d)))).map grainRadius = ν := by
    rw [map_map measurable_grainRadius measurable_ballGrain]
    have hae : grainRadius ∘ ballGrain (EuclideanSpace ℝ (Fin d)) =ᵐ[ν] id := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν] with r hr
      simpa using hr
    rw [map_congr hae, map_id]
  have hN := h.poisson.map hf
  have hΛ : ((ENNReal.ofReal γ • (volume : Measure (EuclideanSpace ℝ (Fin d)))).prod
      (ν.map (ballGrain (EuclideanSpace ℝ (Fin d))))).map (fun p ↦ (p.1, grainRadius p.2)) =
        γ.toNNReal • (volume : Measure (EuclideanSpace ℝ (Fin d))).prod ν := by
    have := h.isProbabilityMeasure_grain
    have : SigmaFinite ((ν.map (ballGrain (EuclideanSpace ℝ (Fin d)))).map grainRadius) := by
      rwa [hmap]
    have h1 := map_prod_map (ENNReal.ofReal γ • (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν.map (ballGrain (EuclideanSpace ℝ (Fin d)))) measurable_id measurable_grainRadius
    rw [map_id, hmap, prod_smul_left] at h1
    exact h1.symm
  rw [hΛ] at hN
  exact (isPoissonRandomMeasure_iff_hasLaw_booleanLaw d _ ν hN.measurable).1 hN

/-- **Open and closed balls.** In dimension `d ≥ 1`, the union set of a Boolean model whose grains
are closed balls about the origin with radius law `ν`, `ν (Iic 0) = 0`, is almost surely the closure
of the ball union of its germs and radii. -/
theorem IsBooleanModel.ae_booleanSet_eq_closure_ballUnion (hd : 1 ≤ d) (hν : ν (Iic 0) = 0)
    (h : IsBooleanModel P κ X G γ (ν.map (ballGrain (EuclideanSpace ℝ (Fin d))))) :
    ∀ᵐ ω ∂P, booleanSet κ X G ω = closure
      ((germGrainMeasure κ X G ω).map (fun p ↦ (p.1, grainRadius p.2))).ballUnion := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : BorelSpace (NonemptyCompacts (EuclideanSpace ℝ (Fin d))) := ⟨rfl⟩
  -- The grains which are not closed balls of positive radius have intensity `0`.
  let B : Set (NonemptyCompacts (EuclideanSpace ℝ (Fin d))) :=
    {K | 0 < grainRadius K ∧ K = ballGrain _ (grainRadius K)}ᶜ
  have hB : MeasurableSet B := ((measurableSet_lt measurable_const measurable_grainRadius).inter
    (isClosed_eq continuous_id (lipschitzWith_ballGrain.continuous.comp
      lipschitzWith_grainRadius.continuous)).measurableSet).compl
  have hB0 : ν.map (ballGrain (EuclideanSpace ℝ (Fin d))) B = 0 := by
    rw [map_apply measurable_ballGrain hB]
    refine measure_mono_null (fun r hr ↦ ?_) hν
    by_contra hr0
    rw [mem_Iic, not_le] at hr0
    exact hr (by simp [hr0, hr0.le])
  have h0 : ∀ᵐ ω ∂P, germGrainMeasure κ X G ω (univ ×ˢ B) = 0 :=
    h.poisson.ae_eq_zero (by
      have := h.isProbabilityMeasure_grain
      rw [prod_prod, hB0, mul_zero])
  filter_upwards [h.ae_isClosed_booleanSet, h0] with ω hcl hω
  refine booleanSet_eq_closure_ballUnion hcl fun n hn ↦ ?_
  have hG := (germGrainMeasure_apply_eq_zero_iff (MeasurableSet.univ.prod hB)).1 hω n hn
  simp only [B, mem_prod, mem_univ, true_and, mem_compl_iff, not_not, mem_ofPred_eq] at hG
  refine ⟨hG.1, ?_⟩
  conv_lhs => rw [hG.2]
  rw [coe_ballGrain, max_eq_left hG.1.le]

/-- **The Boolean model of closed balls.** In dimension `d ≥ 1`, let the grains of a Boolean model
be closed balls about the origin with radius law `ν`, `ν (Iic 0) = 0`. Reading off the radii gives a
configuration with law `booleanLaw d γ ν`, and almost surely the union set is the closure of the
ball union of that configuration. -/
theorem isBooleanModel_ballGrain (hd : 1 ≤ d) (hν : ν (Iic 0) = 0)
    (h : IsBooleanModel P κ X G γ (ν.map (ballGrain (EuclideanSpace ℝ (Fin d))))) :
    HasLaw (fun ω ↦ (germGrainMeasure κ X G ω).map (fun p ↦ (p.1, grainRadius p.2)))
        (booleanLaw d γ.toNNReal ν) P ∧
      ∀ᵐ ω ∂P, booleanSet κ X G ω = closure
        ((germGrainMeasure κ X G ω).map (fun p ↦ (p.1, grainRadius p.2))).ballUnion :=
  ⟨h.hasLaw_map_grainRadius hd (measure_mono_null Iio_subset_Iic_self hν),
    h.ae_booleanSet_eq_closure_ballUnion hd hν⟩

end Model

end TauCeti
