/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Geometry.Lie.PowerMap
public import TauCeti.Topology.Algebra.Group.Profinite.PAdicAnalytic
import Mathlib.Topology.MetricSpace.Ultra.Pi
import TauCeti.Geometry.Lie.Haar.Ultrametric
import TauCeti.Geometry.Lie.TransContinuousLinearEquiv
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.ModelWithCorners.Boundaryless

/-!
# Open uniform subgroups of compact p-adic Lie groups

`TauCeti.Lie.isCompactPAdicAnalytic` passes from a compact analytic Lie group over the
p-adics to the group-theoretic description by an open normal uniform pro-p subgroup.

Small chart balls are subgroups by the left translation formula. The power map shrinks
their radii by the norm of the exponent. For exponent p this gives both convergence of
iterated powers and openness of the Frattini subgroup. Commutators shrink the radius
even faster, giving powerfulness with fourth powers at 2. Normality and uniformity
then follow from `TauCeti.IsPowerful.exists_openNormalSubgroup_isUniform_subset`.

## References

* P. Schneider, *p-Adic Lie Groups*, Theorem 27.1.
* K. Ardakov and K. A. Brown, *Ring-theoretic properties of Iwasawa algebras*, §2.3.
-/

public section

open Filter Set Metric Topology
open scoped ContDiff Pointwise commutatorElement

namespace TauCeti.Lie

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ω G]

local notation "B" => fun r : ℝ ↦
  PartialEquiv.symm (extChartAt I (1 : G)) '' closedBall (extChartAt I (1 : G) 1) r

section Ultra
include I

variable [IsUltrametricDist E]

/-- In an ultrametric analytic Lie group, all sufficiently small closed chart balls
of positive radius around the identity are open subgroups. -/
theorem eventually_exists_openSubgroup_eq_extChartAt_symm_closedBall :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ U : OpenSubgroup G, (U : Set G) = B r := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ω
  obtain ⟨s, hs, -, h⟩ := exists_smul_image_extChartAt_symm_closedBall I G
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds hs)] with r hr hrs
  have hB : B r ∈ 𝓝 (1 : G) := extChartAt_symm_image_closedBall_mem_nhds hr
  have heq : (MulAction.stabilizer G (B r) : Set G) = B r := by
    ext g
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    constructor
    · intro hg
      have hg' := Set.smul_mem_smul_set (a := g) (mem_of_mem_nhds hB)
      rwa [hg, smul_eq_mul, mul_one] at hg'
    · rintro ⟨a, ha, rfl⟩
      exact (h a (closedBall_subset_closedBall hrs ha) r hrs).trans
        (congrArg _ (IsUltrametricDist.closedBall_eq_of_mem ha).symm)
  exact ⟨⟨_, Subgroup.isOpen_of_mem_nhds _ (heq.symm ▸ hB)⟩, heq⟩

/-- An analytic Lie group with an ultrametric model is totally disconnected. -/
theorem totallyDisconnectedSpace_of_isUltrametricDist : TotallyDisconnectedSpace G := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ω
  obtain ⟨r, ⟨U, hU⟩, hr⟩ := ((eventually_exists_openSubgroup_eq_extChartAt_symm_closedBall
    I G).and (eventually_nhdsWithin_of_eventually_nhds (eventually_closedBall_subset
      (extChartAt_target_mem_nhds (I := I) (1 : G))))).exists
  have hs : connectedComponent (1 : G) ⊆ (extChartAt I (1 : G)).source := by
    refine (isPreconnected_connectedComponent.subset_isClopen U.isClopen
      ⟨1, mem_connectedComponent, U.one_mem⟩).trans ?_
    rw [hU]
    exact image_subset_iff.mpr fun _ ha ↦ (extChartAt I (1 : G)).map_target (hr ha)
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  refine Set.Subsingleton.eq_singleton_of_mem ?_ mem_connectedComponent
  have hd := (isPreconnected_connectedComponent.image _
    ((continuousOn_extChartAt (1 : G)).mono hs)).subsingleton
  exact fun _ hx _ hy ↦ (extChartAt I (1 : G)).injOn (hs hx) (hs hy)
    (hd (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))

variable [CompleteSpace E]

/-- If the norm of `p` is strictly between zero and one, every element sufficiently
close to the identity tends to the identity under iteration of the p-th power map. -/
theorem eventually_tendsto_pow_pow {p : ℕ} (hp : (p : 𝕜) ≠ 0) (hlt : ‖(p : 𝕜)‖ < 1) :
    ∀ᶠ g : G in 𝓝 1, Tendsto (fun n : ℕ ↦ g ^ p ^ n) atTop (𝓝 1) := by
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp
    (eventually_image_pow_extChartAt_symm_closedBall I G hp)
  filter_upwards [extChartAt_symm_image_closedBall_mem_nhds (I := I) (x := (1 : G)) hr]
    with g hg
  have hmem (n : ℕ) : g ^ p ^ n ∈ B (‖(p : 𝕜)‖ ^ n * r) := by
    induction n with
    | zero => simpa using hg
    | succ n ih =>
      have hbound : ‖(p : 𝕜)‖ ^ n * r ∈ closedBall (0 : ℝ) r := by
        rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left hr.le (pow_le_one₀ (norm_nonneg _) hlt.le)
      dsimp only
      rw [pow_succ p, pow_mul, pow_succ', mul_assoc, ← h hbound]
      exact mem_image_of_mem _ ih
  have ht : Tendsto (fun n : ℕ ↦ ‖(p : 𝕜)‖ ^ n * r) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).mul_const r
  refine tendsto_def.mpr fun s hs ↦ ?_
  have hc := continuousAt_extChartAt_symm (I := I) (1 : G)
  have hs' := hc.preimage_mem_nhds (t := s) (by rwa [extChartAt_to_inv])
  filter_upwards [ht.eventually (eventually_closedBall_subset hs')] with n hn
  exact image_subset_iff.mpr hn (hmem n)

variable {p : ℕ} [IsTopologicalGroup G]

/-- Small chart balls are powerful pro-p groups when the base field has characteristic
zero and `‖p‖ < 1`. -/
theorem eventually_exists_isPowerful_isProP [CharZero 𝕜] [Fact p.Prime]
    (hlt : ‖(p : 𝕜)‖ < 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ U : OpenSubgroup G, (U : Set G) = B r ∧
      IsPowerful p U.toSubgroup ∧ IsProP p U.toSubgroup := by
  let q := if p = 2 then 4 else p
  have hq : (q : 𝕜) ≠ 0 := by
    have : q ≠ 0 := by unfold q; split <;> simp [Nat.Prime.ne_zero (Fact.out : p.Prime)]
    exact_mod_cast this
  have hp : (p : 𝕜) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have ht := eventually_tendsto_pow_pow I G hp hlt
  have hs := (continuousAt_extChartAt_symm (I := I) (1 : G)).preimage_mem_nhds
    (by rw [extChartAt_to_inv]; exact ht)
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

/-- A compact analytic group with a complete ultrametric model in characteristic zero
has an open normal uniform pro-p subgroup if the norm of p is less than one. -/
theorem isCompactPAdicAnalytic_of_isUltrametricDist [CharZero 𝕜] [Fact p.Prime]
    [CompactSpace G] (hlt : ‖(p : 𝕜)‖ < 1) : IsCompactPAdicAnalytic p G := by
  have : TotallyDisconnectedSpace G := totallyDisconnectedSpace_of_isUltrametricDist I G
  have hp : (p : 𝕜) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨r, ⟨U, hU, hpow, hpro⟩, hr, him⟩ :=
    ((eventually_exists_isPowerful_isProP I G hlt).and
      (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
        (eventually_image_pow_extChartAt_symm_closedBall I G hp)))).exists
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.mp U.isClosed.isCompact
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

/-- A compact analytic Lie group over the p-adics has an open normal uniform pro-p
subgroup, with the fourth-power convention at 2. The model norm need not be ultrametric. -/
theorem isCompactPAdicAnalytic {p : ℕ} [Fact p.Prime] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℚ_[p] V] (J : ModelWithCorners ℚ_[p] V H)
    [LieGroup J ω G] [IsTopologicalGroup G] [CompactSpace G] : IsCompactPAdicAnalytic p G := by
  have := FiniteDimensional.of_locallyCompact_manifold G J
  -- Use the sup norm as in the change of model for Haar measure in Lie.Haar.LocalField.
  let f : V ≃L[ℚ_[p]] (Fin (Module.finrank ℚ_[p] V) → ℚ_[p]) := .ofFinrankEq (by simp)
  exact isCompactPAdicAnalytic_of_isUltrametricDist (J.transContinuousLinearEquiv f) G
    Padic.norm_p_lt_one

end TauCeti.Lie
