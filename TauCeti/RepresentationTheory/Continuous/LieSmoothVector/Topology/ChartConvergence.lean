/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Complete
import TauCeti.Geometry.Manifold.VectorField.Frame.ChartJet
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Orbit

/-!
# The smooth-vector topology is compact convergence of chart derivatives

The chart jet of a smooth orbit map at the identity determines convergence of all
words of the derived action. The uniform bounds on compact chart sets give the
reverse implication.
-/

open Filter Set Topology
open scoped ContDiff Manifold

namespace ContRepresentation.LieSmoothSpace

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {ι A : Type*} [Fintype ι]
  {X : ι → LeftInvariantDerivation I G} {l : Filter A}
  {u : A → LieSmoothSpace I π X} {v : LieSmoothSpace I π X}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

omit [FiniteDimensional ℝ E] [T2Space G] [Fintype ι] in
private theorem orbit_chartJet_sub (x : G) (m : ℕ) {y : E}
    (hy : y ∈ (extChartAt I x).target) (z z' : LieSmoothSpace I π X) :
    iteratedFDerivWithin ℝ m ((fun g ↦ π g ((z - z').toSmooth : V)) ∘ (extChartAt I x).symm)
        (extChartAt I x).target y =
      iteratedFDerivWithin ℝ m ((fun g ↦ π g (z.toSmooth : V)) ∘ (extChartAt I x).symm)
        (extChartAt I x).target y -
      iteratedFDerivWithin ℝ m ((fun g ↦ π g (z'.toSmooth : V)) ∘ (extChartAt I x).symm)
        (extChartAt I x).target y := by
  let ψ := extChartAt I x
  have hreg (a : LieSmoothSpace I π X) : ContDiffWithinAt ℝ m
      ((fun g ↦ π g (a.toSmooth : V)) ∘ ψ.symm) ψ.target y :=
    ((((isLieSmoothVector_iff I π).1 ((mem_lieSmoothVectors I π).1 a.toSmooth.property))
      |>.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
      |>.contDiffWithinAt hy).of_le (by simp)
  rw [← iteratedFDerivWithin_sub_apply (hreg z) (hreg z')
    (isOpen_extChartAt_target x).uniqueDiffOn hy]
  congr 1
  funext t
  simp only [ψ, Function.comp_apply, Pi.sub_apply, toSmooth_sub, Submodule.coe_sub, map_sub]

/-- Pointwise convergence of all chart derivatives of the orbit maps at the identity already
implies convergence in the word-seminorm topology. In particular, compact convergence of all
chart derivatives implies convergence of the smooth vectors. -/
public theorem tendsto_of_tendsto_orbit_chartJet
    (h : ∀ n : ℕ, Tendsto (fun a ↦ iteratedFDerivWithin ℝ n
      ((fun g ↦ π g ((u a).toSmooth : V)) ∘ (extChartAt I (1 : G)).symm)
      (extChartAt I (1 : G)).target (extChartAt I (1 : G) 1)) l
      (𝓝 (iteratedFDerivWithin ℝ n
        ((fun g ↦ π g (v.toSmooth : V)) ∘ (extChartAt I (1 : G)).symm)
        (extChartAt I (1 : G)).target (extChartAt I (1 : G) 1)))) :
    Tendsto u l (𝓝 v) := by
  classical
  let ψ := extChartAt I (1 : G)
  let f a (g : G) := π g ((u a - v).toSmooth : V)
  let W j := mulInvariantVectorField (leftInvariantDerivationEquivGroupLieAlgebra
    (I := I) (G := G) BoundarylessManifold.isInteriorPoint (X j))
  have hs (u' : LieSmoothSpace I π X) :
      ContMDiff I 𝓘(ℝ, V) ∞ (fun g ↦ π g (u'.toSmooth : V)) :=
    (isLieSmoothVector_iff I π).1 ((mem_lieSmoothVectors I π).1 u'.toSmooth.property)
  have hy : ψ 1 ∈ ψ.target := mem_extChartAt_target (I := I) 1
  have hc (n : ℕ) : Tendsto (fun a ↦
      ‖iteratedFDerivWithin ℝ n (f a ∘ ψ.symm) ψ.target (ψ 1)‖) l (𝓝 0) := by
    simpa only [f, ψ, orbit_chartJet_sub 1 n hy] using
      tendsto_iff_norm_sub_tendsto_zero.1 (h n)
  have hw (w : List ι) :
      Tendsto (fun a ↦ ‖(wordAction I π X w (u a - v).toSmooth : V)‖) l (𝓝 0) := by
    have hh := tendsto_chartJet_frameDerivWord (W := W)
      (fun j ↦ contMDiff_mulInvariantVectorField_infty _) (fun a ↦ hs (u a - v)) hy hc w 0
    have hψ : (extChartAt I (1 : G)).symm (ψ 1) = 1 :=
      ψ.left_inv (mem_extChartAt_source (I := I) 1)
    simpa only [norm_iteratedFDerivWithin_zero, Function.comp_apply, hψ, W, f,
      frameDerivWord_orbit, map_one, one_apply_eq_self] using hh
  refine tendsto_nhds.2 fun k ↦ ?_
  simp only [seminormFamily_apply, wordSeminorm_apply]
  rw [show (0 : ℝ) = ∑ _ : BoundedWord ι k, (0 : ℝ) by simp]
  exact tendsto_finsetSum _ fun w _ ↦ hw (List.ofFn w.2)

/-- For a Lie algebra basis, convergence in the word-seminorm topology is equivalent to
uniform convergence on compact subsets of every chart target of all the chart derivatives of
the orbit maps. -/
public theorem tendsto_nhds_iff_tendstoUniformlyOn_orbit_chartJet [CompleteSpace V]
    (hπ : ∀ v, Continuous fun g ↦ π g v)
    (b : Module.Basis ι ℝ (LeftInvariantDerivation I G))
    {u : A → LieSmoothSpace I π b} {v : LieSmoothSpace I π b} :
    Tendsto u l (𝓝 v) ↔
      ∀ (x : G) (m : ℕ) (K : Set E), IsCompact K → K ⊆ (extChartAt I x).target →
        TendstoUniformlyOn (fun a ↦ iteratedFDerivWithin ℝ m
          ((fun g ↦ π g ((u a).toSmooth : V)) ∘ (extChartAt I x).symm) (extChartAt I x).target)
          (iteratedFDerivWithin ℝ m
            ((fun g ↦ π g (v.toSmooth : V)) ∘ (extChartAt I x).symm) (extChartAt I x).target)
          l K := by
  constructor
  · intro hu x m K hK hKT
    obtain ⟨Q, hQ, hbd⟩ := exists_norm_iteratedFDerivWithin_orbit_le hπ b x m hK hKT
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hQδ⟩ := exists_pos_mul_lt hε Q
    have hb := ((withSeminorms I π b).tendsto_nhds u v).1 hu m δ hδ
    filter_upwards [hb] with a ha y hy
    rw [dist_comm, dist_eq_norm, ← orbit_chartJet_sub x m (hKT hy)]
    rw [seminormFamily_apply] at ha
    exact (hbd _ y hy).trans_lt ((mul_le_mul_of_nonneg_left ha.le hQ).trans_lt hQδ)
  · intro h
    refine tendsto_of_tendsto_orbit_chartJet fun n ↦ ?_
    exact tendstoUniformlyOn_singleton_iff_tendsto.1
      (h 1 n {extChartAt I (1 : G) 1} isCompact_singleton
        (singleton_subset_iff.2 (mem_extChartAt_target (I := I) 1)))

end ContRepresentation.LieSmoothSpace
