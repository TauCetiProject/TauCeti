/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Geometry.Lie.PowerMap
public import TauCeti.Topology.Algebra.Group.Profinite.PAdicAnalytic
import Mathlib.Topology.InductiveDimension.Functions
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Separation.Regular
import TauCeti.Analysis.Normed.Field.Ultra
import TauCeti.Geometry.Lie.Subgroup.Ultrametric
import TauCeti.Geometry.Lie.TransContinuousLinearEquiv
import TauCeti.Geometry.Manifold.ChartedSpace.ZeroDimensional
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.ModelWithCorners.Boundaryless

/-!
# Open uniform subgroups of compact p-adic Lie groups

`ModelWithCorners.isCompactPAdicAnalytic` passes from a compact analytic Lie group over the
p-adics to the group-theoretic description by an open normal uniform pro-p subgroup.

Compactness gives finite dimensionality, so we first transport the model to a coordinate
space with the ultrametric sup norm. In this model the left translation formula shows
that sufficiently small chart balls are subgroups. The power map shrinks
their radii by the norm of the exponent. For exponent p this gives both convergence of
iterated powers and openness of the Frattini subgroup. Commutators shrink the radius
even faster, giving powerfulness with fourth powers at 2. Normality and uniformity
then follow from `TauCeti.IsPowerful.exists_openNormalSubgroup_isUniform_subset`.

## References

* P. Schneider, *p-Adic Lie Groups*, Theorem 27.1.
* K. Ardakov and K. A. Brown, *Ring-theoretic properties of Iwasawa algebras*, §2.3.
-/

public section

open TauCeti Filter Set Metric Topology
open scoped ContDiff Pointwise commutatorElement

namespace ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ω G]

local notation "B" => fun r : ℝ ↦
  PartialEquiv.symm (extChartAt I (1 : G)) '' closedBall (extChartAt I (1 : G) 1) r

section Ultra
include I

variable [IsUltrametricDist E]

variable {p : ℕ} [IsTopologicalGroup G]

/-- Small chart balls are powerful pro-p groups when `p` is nonzero in the base field
and `‖p‖ < 1`. -/
theorem eventually_exists_isPowerful_isProP [CompleteSpace E]
    (hp : (p : 𝕜) ≠ 0) (hlt : ‖(p : 𝕜)‖ < 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ U : OpenSubgroup G, (U : Set G) = B r ∧
      IsPowerful p U.toSubgroup ∧ IsProP p U.toSubgroup := by
  let q := if p = 2 then 4 else p
  have hq : (q : 𝕜) ≠ 0 := by
    unfold q
    split
    · subst p
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.cast_pow]
      exact pow_ne_zero _ hp
    · exact hp
  have ht := I.eventually_tendsto_pow_pow G hlt
  have hs := extChartAt_preimage_mem_nhds (I := I) ht
  filter_upwards [eventually_exists_openSubgroup_eq_extChartAt_symm_closedBall I G,
    eventually_nhdsWithin_of_eventually_nhds (eventually_closedBall_subset hs),
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_exists_pow_eq_commutatorElement I G hq)] with r ⟨U, hU⟩ hr hc
  rw [← hU] at hc
  refine ⟨U, hU, ?_, isProP_of_tendsto_pow_pow fun g ↦ tendsto_subtype_rng.mpr ?_⟩
  · rw [isPowerful_iff, commutator_def, Subgroup.commutator_le]
    intro x _ y _
    obtain ⟨z, hz, he⟩ := hc x x.property y y.property
    have he' : (⟨z, hz⟩ : U.toSubgroup) ^ q = ⁅x, y⁆ := Subtype.ext he
    rw [← he']
    exact pow_mem_closedPowerSubgroup _
  · have hu : (g : G) ∈ B r := by dsimp only; rw [← hU]; exact g.property
    exact image_subset_iff.mpr hr hu

/-- A compact analytic group with an ultrametric model in characteristic zero
has an open normal uniform pro-p subgroup if the norm of p is less than one. -/
theorem isCompactPAdicAnalytic_of_isUltrametricDist [CharZero 𝕜] [Fact p.Prime]
    [CompactSpace G] (hlt : ‖(p : 𝕜)‖ < 1) : IsCompactPAdicAnalytic p G := by
  have := LocallyCompactSpace.of_locallyCompact_manifold G I
  have := IsLeftUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace E
  have : ZeroDimensionalSpace H :=
    I.isClosedEmbedding.isInducing.hasSmallInductiveDimensionLT
      (inferInstance : ZeroDimensionalSpace E)
  have := I.t1Space G
  have := ChartedSpace.zeroDimensionalSpace H G
  have hp : (p : 𝕜) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨r, ⟨U, hU, hpow, hpro⟩, hr, him⟩ :=
    ((eventually_exists_isPowerful_isProP I G hp hlt).and
      (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
        (eventually_image_pow_extChartAt_symm_closedBall I G hp)))).exists
  have hfg : IsTopologicallyFinitelyGenerated U.toSubgroup := by
    rw [hpro.isTopologicallyFinitelyGenerated_iff_isOpen_proPFrattini]
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    have hnh : (fun g : G ↦ g ^ p) '' (U : Set G) ∈ 𝓝 (1 : G) := by
      rw [hU, him]
      exact extChartAt_symm_image_closedBall_mem_nhds (mul_pos (norm_pos_iff.mpr hp) hr)
    refine mem_of_superset (continuous_subtypeVal.continuousAt.preimage_mem_nhds hnh) ?_
    rintro g ⟨x, hx, hxg⟩
    have hxg' : (⟨x, hx⟩ : U.toSubgroup) ^ p = g := Subtype.ext hxg
    rw [← hxg']
    exact pow_mem_proPFrattini _
  obtain ⟨W, hW, -⟩ := hpow.exists_openNormalSubgroup_isUniform_subset U.isOpen hpro hfg
    (univ_mem : univ ∈ 𝓝 (1 : G))
  exact ⟨inferInstance, inferInstance, W, hW⟩

end Ultra

include I in
/-- Over a complete normed field of characteristic zero with `‖p‖ < 1`, a compact
analytic Lie group has an open normal uniform pro-p subgroup for any model norm. -/
theorem isCompactPAdicAnalytic_of_norm_lt_one {p : ℕ} [Fact p.Prime] [CompleteSpace 𝕜]
    [CharZero 𝕜] [IsTopologicalGroup G] [CompactSpace G]
    (hlt : ‖(p : 𝕜)‖ < 1) : IsCompactPAdicAnalytic p G := by
  have : IsUltrametricDist 𝕜 :=
    IsUltrametricDist.isUltrametricDist_of_norm_natCast_le_one (Fact.out : p.Prime).one_lt hlt.le
  have := FiniteDimensional.of_locallyCompact_manifold G I
  -- Use the sup norm as in the change of model for Haar measure in Lie.Haar.LocalField.
  let f : E ≃L[𝕜] (Fin (Module.finrank 𝕜 E) → 𝕜) := .ofFinrankEq (by simp)
  exact isCompactPAdicAnalytic_of_isUltrametricDist (I.transContinuousLinearEquiv f) G hlt

/-- A compact analytic Lie group over the p-adics has an open normal uniform pro-p
subgroup, with the fourth-power convention at 2. The model norm need not be ultrametric. -/
theorem isCompactPAdicAnalytic {p : ℕ} [Fact p.Prime] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℚ_[p] V] (J : ModelWithCorners ℚ_[p] V H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup J ω G] [IsTopologicalGroup G] [CompactSpace G] : IsCompactPAdicAnalytic p G :=
  J.isCompactPAdicAnalytic_of_norm_lt_one G Padic.norm_p_lt_one

end ModelWithCorners
