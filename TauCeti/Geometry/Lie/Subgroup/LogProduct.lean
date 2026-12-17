/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LinearTangent
public import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import TauCeti.Geometry.Lie.Exponential.Generation
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# A common domain for logarithms of products

A product of two small exponentials in a closed subgroup has a logarithm
in its tangent space. Analytic continuation gives a neighborhood that is
independent of the subgroup.
-/

public section

open Set Filter Topology NormedSpace
open scoped Manifold ContDiff NNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

open TauCeti.Lie

namespace Subgroup

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

private theorem eventually_log_mem_linearLieAlgebra_of_data
    {K : Subgroup Rˣ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d : EmbeddedLieSubgroupData 𝓘(ℝ, R) K E) :
    ∀ᶠ u : K in 𝓝 1, log u.val.val ∈ K.linearLieAlgebra := by
  let _ : ChartedSpace E K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E) ∞ K := d.lieGroup
  let L := unitsLieAlgebraEquiv.toLinearMap ∘ₗ d.lieMapSubtypeVal.toLinearMap
  have ht : Tendsto (fun u : K ↦ L (lieLog (I := 𝓘(ℝ, E)) u)) (𝓝 1) (𝓝 0) := by
    simpa only [Function.comp_def, lieLog_one, map_zero] using
      L.continuous_of_finiteDimensional.continuousAt.tendsto.comp
      (contMDiffAt_lieLog_one (I := 𝓘(ℝ, E)) (G := K)).continuousAt.tendsto
  filter_upwards [eventually_lieExp_lieLog (I := 𝓘(ℝ, E)) (G := K),
    ht.eventually (eventually_log_exp R)] with u hu hlog
  let X := lieLog (I := 𝓘(ℝ, E)) u
  have he : u.val.val = exp (L X) := by
    simpa only [one_smul, X, hu, d.subtypeVal_apply, L, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LieHom.coe_toLinearMap] using d.coe_lieExp_smul X 1
  rw [he, show log (exp (L X)) = L X from hlog]
  rw [Subgroup.mem_linearLieAlgebra_iff_forall_exp]
  intro t
  refine ⟨_, (lieExp (t • X) : K).property, ?_⟩
  have ht' := d.coe_lieExp_smul X t
  rw [d.subtypeVal_apply] at ht'
  exact ht'

/-- The local logarithm takes values in the linear Lie algebra of any
closed subgroup near the identity. -/
theorem eventually_log_mem_linearLieAlgebra_of_isClosed {K : Subgroup Rˣ}
    (hK : IsClosed (K : Set Rˣ)) :
    ∀ᶠ u : K in 𝓝 1, log u.val.val ∈ K.linearLieAlgebra := by
  obtain ⟨d⟩ :=
    nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed (I := 𝓘(ℝ, R)) hK
  exact eventually_log_mem_linearLieAlgebra_of_data d

/-- The product in exponential coordinates. -/
noncomputable def logProduct (p : R × R) : R := log (exp p.1 * exp p.2)

omit [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] in
theorem logProduct_apply (x y : R) : logProduct (x, y) = log (exp x * exp y) := by rfl

omit [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] in
@[simp] theorem logProduct_zero : logProduct (0 : R × R) = 0 := by simp [logProduct]

/-- The product in exponential coordinates is analytic at zero. -/
theorem analyticAt_logProduct : AnalyticAt ℝ (logProduct : R × R → R) 0 := by
  have h₁ := (ContinuousLinearMap.fst ℝ R R).analyticAt 0
  have h₂ := (ContinuousLinearMap.snd ℝ R R).analyticAt 0
  exact (analyticAt_log_one ℝ R).comp_of_eq
    (((exp_analytic _).comp h₁).mul ((exp_analytic _).comp h₂)) (by simp)

private theorem eventually_logProduct_mem_linearLieAlgebra {K : Subgroup Rˣ}
    (hK : IsClosed (K : Set Rˣ)) {x y : R} (hx : x ∈ K.linearLieAlgebra)
    (hy : y ∈ K.linearLieAlgebra) :
    ∀ᶠ t : ℝ in 𝓝 0, logProduct (t • (x, y)) ∈ K.linearLieAlgebra := by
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
  change log (exp (t • x) * exp (t • y)) ∈ K.linearLieAlgebra
  simpa only [f, Units.val_mul, TauCeti.expUnit_coe] using h

/-- The logarithm of a product of small exponentials is tangent to every
closed subgroup whose tangent space contains the two arguments. The radius
is independent of the subgroup. -/
theorem eventually_logProduct_mem_linearTangent (R : Type*) [NormedRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] :
    ∀ᶠ p : R × R in 𝓝 0, ∀ K : Subgroup Rˣ, IsClosed (K : Set Rˣ) →
      p.1 ∈ K.linearLieSubalgebra.toSubmodule → p.2 ∈ K.linearLieSubalgebra.toSubmodule →
      logProduct p ∈ K.linearLieSubalgebra.toSubmodule := by
  obtain ⟨r, hr, ha⟩ := Metric.eventually_nhds_iff.mp
    (analyticAt_logProduct (R := R)).eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds (0 : R × R) hr] with p hp
  intro K hK hx hy
  let W := K.linearLieSubalgebra.toSubmodule
  have : IsClosed (W : Set R) := W.isClosed_of_finiteDimensional
  let Q := LinearMap.toContinuousLinearMap W.mkQ
  let f (t : ℝ) := Q (logProduct (t • p))
  have hf : AnalyticOnNhd ℝ f (Icc 0 1) := by
    intro t ht
    have ht' : dist (t • p) 0 < r := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.mp hp)
    have hs : AnalyticAt ℝ (fun s : ℝ ↦ s • p) t := analyticAt_id.smul analyticAt_const
    exact (Q.analyticAt _).comp ((ha ht').comp (f := fun s : ℝ ↦ s • p) hs)
  have hz : f =ᶠ[𝓝 0] 0 := by
    filter_upwards [eventually_logProduct_mem_linearLieAlgebra hK
      ((Subgroup.mem_linearLieSubalgebra_iff hK).mp hx)
      ((Subgroup.mem_linearLieSubalgebra_iff hK).mp hy)] with t ht
    exact (Submodule.Quotient.mk_eq_zero W).mpr
      ((Subgroup.mem_linearLieSubalgebra_iff hK).mpr ht)
  have he : f 1 = 0 := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_Icc (left_mem_Icc.mpr zero_le_one) hz (right_mem_Icc.mpr zero_le_one)
  unfold f at he
  rw [one_smul] at he
  exact (Submodule.Quotient.mk_eq_zero W).mp he

/-- One radius and one Lipschitz constant control the multiplication
in exponential coordinates for every closed subgroup of the unit group. -/
theorem exists_logProduct_bounds (R : Type*) [NormedRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] :
    ∃ (r : ℝ) (L : ℝ≥0), 0 < r ∧ 1 ≤ L ∧
      (∀ x : R, ‖x‖ ≤ r → log (exp x) = x) ∧
      LipschitzOnWith L logProduct (Metric.closedBall (0 : R × R) r) ∧
      ∀ p : R × R, ‖p‖ ≤ r → exp (logProduct p) = exp p.1 * exp p.2 ∧
        ∀ K : Subgroup Rˣ, IsClosed (K : Set Rˣ) →
        p.1 ∈ K.linearLieSubalgebra.toSubmodule → p.2 ∈ K.linearLieSubalgebra.toSubmodule →
          logProduct p ∈ K.linearLieSubalgebra.toSubmodule := by
  let L := ‖fderiv ℝ (logProduct : R × R → R) 0‖₊ + 1
  obtain ⟨S, hs, hl⟩ := (analyticAt_logProduct (R := R)).hasStrictFDerivAt
    |>.exists_lipschitzOnWith_of_nnNorm_lt L (lt_add_one _)
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (eventually_log_exp R)
  have ht : Tendsto (fun p : R × R ↦ exp p.1 * exp p.2) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun p : R × R ↦ exp p.1 * exp p.2) :=
      (exp_continuous.comp continuous_fst).mul (exp_continuous.comp continuous_snd)
    simpa using hc.tendsto 0
  have he := (ht.eventually (eventually_exp_log R)).and
    (eventually_logProduct_mem_linearTangent R)
  obtain ⟨s, hsp, hsp'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hs he)
  refine ⟨min r s, L, lt_min hr hsp, le_add_self, ?_, ?_, ?_⟩
  · exact fun x hx ↦ hr' (mem_closedBall_zero_iff.mpr (hx.trans (min_le_left ..)))
  · exact hl.mono fun _ hp ↦ (hsp' (Metric.closedBall_subset_closedBall
      (min_le_right ..) hp)).1
  exact fun p hp ↦ (hsp' (mem_closedBall_zero_iff.mpr (hp.trans (min_le_right ..)))).2

/-- Logarithms of subgroup elements near one belong to the tangent space
in the chosen representation. -/
theorem eventually_log_mem_linearTangent {G : Type*} [Group G] [TopologicalSpace G]
    {ρ : G →* Rˣ} (hρ : IsClosedEmbedding ρ) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∀ᶠ u : H in 𝓝 1, log (ρ u.val).val ∈ linearTangent ρ H := by
  let f (u : H) : H.map ρ := ⟨ρ u.val, u.val, u.property, rfl⟩
  have hc : Continuous f := (hρ.continuous.comp continuous_subtypeVal).subtype_mk _
  have ht := hc.tendsto 1
  rw [show f 1 = 1 by apply Subtype.ext; simp [f]] at ht
  have hk : IsClosed (H.map ρ : Set Rˣ) := hρ.isClosedMap _ hH
  filter_upwards [ht.eventually (eventually_log_mem_linearLieAlgebra_of_isClosed hk)] with u hu
  exact (Subgroup.mem_linearLieSubalgebra_iff hk).mpr hu

end Subgroup
