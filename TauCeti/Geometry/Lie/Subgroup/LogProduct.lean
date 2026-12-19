/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Analysis.Normed.Algebra.BCH.Local
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# A common domain for logarithms of products

A product of two small exponentials in a closed subgroup has a logarithm
in its tangent space. Analytic continuation gives a neighborhood that is
independent of the subgroup. A bound on the coordinate maps gives a
norm bound and a Lipschitz bound for the projected logarithm.
-/

public section

open Set Filter Topology NormedSpace
open scoped Manifold ContDiff NNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

open TauCeti.Lie

namespace Subgroup

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

private theorem eventually_logProduct_mem_linearLieAlgebra {K : Subgroup Rˣ}
    (hK : IsClosed (K : Set Rˣ)) {x y : R} (hx : x ∈ K.linearLieAlgebra)
    (hy : y ∈ K.linearLieAlgebra) :
    ∀ᶠ t : ℝ in 𝓝 0, log (exp (t • x) * exp (t • y)) ∈ K.linearLieAlgebra := by
  let f (t : ℝ) : K := ⟨TauCeti.expUnit (t • x) * TauCeti.expUnit (t • y),
    K.mul_mem (Subgroup.mem_linearLieAlgebra_iff.mp hx t)
      (Subgroup.mem_linearLieAlgebra_iff.mp hy t)⟩
  have hc : Continuous f :=
    ((TauCeti.continuous_expUnit.comp (continuous_id.smul continuous_const)).mul
      (TauCeti.continuous_expUnit.comp (continuous_id.smul continuous_const))).subtype_mk _
  have h0 : f 0 = 1 := by apply Subtype.ext; simp [f]
  have ht := hc.tendsto 0
  rw [h0] at ht
  filter_upwards [ht.eventually (eventually_log_mem_linearLieAlgebra_of_isClosed hK)] with t h
  simpa only [f, Units.val_mul, TauCeti.expUnit_coe] using h

end Subgroup

namespace TauCeti

/-- The logarithm of a product of small exponentials is tangent to every
closed subgroup whose tangent space contains the two arguments. The radius
is independent of the subgroup. A bound on the coordinate maps gives a
norm bound and a Lipschitz bound for the projected logarithm. -/
theorem eventually_log_exp_mul_exp_mem_linearLieSubalgebra
    (R : Type*) [NormedRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] :
    ∀ᶠ p : R × R in 𝓝 0, ∀ K : Subgroup Rˣ, IsClosed (K : Set Rˣ) →
      p.1 ∈ K.linearLieSubalgebra → p.2 ∈ K.linearLieSubalgebra →
      log (exp p.1 * exp p.2) ∈ K.linearLieSubalgebra := by
  obtain ⟨r, hr, ha⟩ := Metric.eventually_nhds_iff.mp
    (analyticAt_localBCH_representative R ℝ).eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds (0 : R × R) hr] with p hp
  intro K hK hx hy
  let W := K.linearLieSubalgebra.toSubmodule
  have : IsClosed (W : Set R) := W.isClosed_of_finiteDimensional
  let Q := LinearMap.toContinuousLinearMap W.mkQ
  have hQ (x : R) : Q x = 0 ↔ x ∈ W := by
    unfold Q
    rw [LinearMap.coe_toContinuousLinearMap', Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let f (t : ℝ) := Q (log (exp ((t • p).1) * exp ((t • p).2)))
  have hf : AnalyticOnNhd ℝ f (Icc 0 1) := by
    intro t ht
    have ht' : dist (t • p) 0 < r := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.mp hp)
    have hs : AnalyticAt ℝ (fun s : ℝ ↦ s • p) t := analyticAt_id.smul analyticAt_const
    exact (Q.analyticAt _).comp ((ha ht').comp (f := fun s : ℝ ↦ s • p) hs)
  have hz : f =ᶠ[𝓝 0] 0 := by
    filter_upwards [Subgroup.eventually_logProduct_mem_linearLieAlgebra hK
      ((Subgroup.mem_linearLieSubalgebra_iff hK).mp hx)
      ((Subgroup.mem_linearLieSubalgebra_iff hK).mp hy)] with t ht
    exact (hQ _).mpr
      ((Subgroup.mem_linearLieSubalgebra_iff hK).mpr ht)
  have he : f 1 = 0 := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_Icc (left_mem_Icc.mpr zero_le_one) hz (right_mem_Icc.mpr zero_le_one)
  unfold f at he
  rw [one_smul] at he
  exact (hQ _).mp he

/-- One radius and one Lipschitz constant control the multiplication
in exponential coordinates for every closed subgroup of the unit group. -/
theorem exists_log_exp_mul_exp_bounds (R : Type*) [NormedRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] :
    ∃ (r : ℝ) (L : ℝ≥0), 0 < r ∧ 1 ≤ L ∧
      (∀ x : R, ‖x‖ ≤ r → log (exp x) = x) ∧
      LipschitzOnWith L (fun p : R × R ↦ log (exp p.1 * exp p.2))
        (Metric.closedBall 0 r) ∧
      ∀ p : R × R, ‖p‖ ≤ r → exp (log (exp p.1 * exp p.2)) = exp p.1 * exp p.2 ∧
        ∀ K : Subgroup Rˣ, IsClosed (K : Set Rˣ) →
        p.1 ∈ K.linearLieSubalgebra → p.2 ∈ K.linearLieSubalgebra →
          log (exp p.1 * exp p.2) ∈ K.linearLieSubalgebra := by
  let L := ‖fderiv ℝ (fun p : R × R ↦ log (exp p.1 * exp p.2)) 0‖₊ + 1
  obtain ⟨S, hs, hl⟩ := (analyticAt_localBCH_representative R ℝ).hasStrictFDerivAt
    |>.exists_lipschitzOnWith_of_nnNorm_lt L (lt_add_one _)
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (eventually_log_exp R)
  have hexp : ∀ᶠ p : R × R in 𝓝 0, exp (log (exp p.1 * exp p.2)) = exp p.1 * exp p.2 := by
    have h := localBCH_map_exp R
    rw [localBCH_def, Germ.map_coe, Germ.coe_eq] at h
    exact h
  have he := hexp.and (eventually_log_exp_mul_exp_mem_linearLieSubalgebra R)
  obtain ⟨s, hsp, hsp'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hs he)
  refine ⟨min r s, L, lt_min hr hsp, le_add_self, ?_, ?_, ?_⟩
  · exact fun x hx ↦ hr' (mem_closedBall_zero_iff.mpr (hx.trans (min_le_left ..)))
  · exact hl.mono fun _ hp ↦ (hsp' (Metric.closedBall_subset_closedBall
      (min_le_right ..) hp)).1
  exact fun p hp ↦ (hsp' (mem_closedBall_zero_iff.mpr (hp.trans (min_le_right ..)))).2

open Metric

section

variable {R E : Type*} [NormedRing R] [NormedAlgebra ℝ R]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the local logarithm of the product of exponentials is Lipschitz on a ball,
bounded linear changes of coordinates give a norm bound and a Lipschitz bound
for the first coordinate. The common constant is `N * (L * N)`. -/
theorem log_exp_mul_exp_projection_bounds
    {B : E →L[ℝ] R} {P : R →L[ℝ] E}
    {N L : ℝ≥0} {r d : ℝ} (hr : 0 ≤ r) (hb : ‖B‖ ≤ N) (hp : ‖P‖ ≤ N)
    (hL : LipschitzOnWith L (fun p : R × R ↦ log (exp p.1 * exp p.2)) (closedBall 0 r))
    (hm : ∀ {z w}, ‖z‖ ≤ d → ‖w‖ ≤ d → (B z, B w) ∈ closedBall (0 : R × R) r) :
    (∀ {v w}, ‖v‖ ≤ d → ‖w‖ ≤ d →
      ‖P (log (exp (B v) * exp (B w)))‖ ≤ (↑(N * (L * N)) : ℝ) * max ‖v‖ ‖w‖) ∧
    (∀ {w}, ‖w‖ ≤ d →
      LipschitzOnWith (N * (L * N)) (fun v ↦ P (log (exp (B v) * exp (B w))))
        (closedBall 0 d)) := by
  constructor
  · intro v w hv hw
    have hbv : ‖(B v, B w)‖ ≤ N * max ‖v‖ ‖w‖ := by
      rw [Prod.norm_def, mul_max_of_nonneg _ _ N.coe_nonneg]
      exact max_le_max (B.le_of_opNorm_le hb _) (B.le_of_opNorm_le hb _)
    have hh := hL.norm_sub_le (hm hv hw) (mem_closedBall_self hr)
    simp only [Prod.fst_zero, Prod.snd_zero, exp_zero, mul_one, log_one, sub_zero] at hh
    refine (P.le_of_opNorm_le hp _).trans ((mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_left hbv L.coe_nonneg)) N.coe_nonneg).trans_eq ?_)
    simp [mul_assoc]
  · intro w hw
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv u hu
    have hh := hL.dist_le_mul _ (hm (mem_closedBall_zero_iff.mp hv) hw)
      _ (hm (mem_closedBall_zero_iff.mp hu) hw)
    simp only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at hh
    rw [dist_eq_norm, ← map_sub]
    rw [dist_eq_norm, dist_eq_norm, ← map_sub] at hh
    refine (P.le_of_opNorm_le hp _).trans ((mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_left (B.le_of_opNorm_le hb _) L.coe_nonneg))
        N.coe_nonneg).trans_eq ?_)
    simp [dist_eq_norm, mul_assoc]

end

end TauCeti
