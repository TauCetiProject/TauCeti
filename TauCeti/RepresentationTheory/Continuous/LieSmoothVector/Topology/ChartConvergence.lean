/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
import TauCeti.Geometry.Manifold.VectorField.Frame.ChartJet
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Orbit

/-!
# The smooth-vector topology is compact convergence of chart derivatives

Convergence of every orbit derivative at the identity suffices for convergence
in the word-seminorm topology. For strongly continuous representations on normed
spaces and a finite spanning family, the bundled orbit map embeds that topology
into the weak Whitney topology of smooth maps.

## Main results

For any representation and any finite family:

* `ContRepresentation.LieSmoothSpace.orbitMap_injective`: the bundled orbit map is injective, and
  `ContRepresentation.LieSmoothSpace.mem_range_orbitMap` describes its range.
* `ContRepresentation.LieSmoothSpace.tendsto_nhds_of_tendsto_orbitMap`: weak Whitney convergence
  of the bundled orbit maps implies convergence in the word seminorms.

For a strongly continuous representation on a normed space and a finite spanning family:

* `LieSmoothSpace.tendsto_nhds_iff_tendstoUniformlyOn_iteratedFDerivWithin_orbit`:
  convergence in the word seminorms is compact convergence of all chart derivatives.
* `ContRepresentation.LieSmoothSpace.tendsto_nhds_iff_tendsto_orbitMap`:
  the same characterization in the weak Whitney topology.
* `ContRepresentation.LieSmoothSpace.isEmbedding_orbitMap`: the bundled orbit map is an embedding.

## References

See Bernstein–Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
[Lemma 2.15](https://www.math.tau.ac.il/~bernstei/Publication_list/publication_texts/Bern-Kroetz-2014.pdf),
and Bruhat, *Sur les représentations induites des groupes de Lie*,
[§2.3](https://numdam.org/articles/10.24033/bsmf.1469/).
-/

open Filter Set Topology
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace ContRepresentation.LieSmoothSpace

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {ι A : Type*} [Fintype ι]
  {X : ι → LeftInvariantDerivation I G} {l : Filter A}
  {u : A → LieSmoothSpace I π X} {v : LieSmoothSpace I π X}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- Pointwise convergence of all chart derivatives of the orbit maps at the identity already
implies convergence in the word-seminorm topology. In particular, compact convergence of all
chart derivatives implies convergence of the smooth vectors. -/
public theorem tendsto_nhds_of_tendsto_iteratedFDerivWithin_orbit_at_one
    (h : ∀ n : ℕ, Tendsto (fun a ↦ iteratedFDerivWithin ℝ n
      ((fun g ↦ π g ((u a).toSmooth : V)) ∘ (extChartAt I (1 : G)).symm)
      (extChartAt I (1 : G)).target (extChartAt I (1 : G) 1)) l
      (𝓝 (iteratedFDerivWithin ℝ n
        ((fun g ↦ π g (v.toSmooth : V)) ∘ (extChartAt I (1 : G)).symm)
        (extChartAt I (1 : G)).target (extChartAt I (1 : G) 1)))) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    Tendsto u l (𝓝 v) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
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
    simpa only [f, ψ, toSmooth_sub, iteratedFDerivWithin_orbit_sub_apply _ _ 1 n hy] using
      tendsto_iff_norm_sub_tendsto_zero.1 (h n)
  have hw (w : List ι) :
      Tendsto (fun a ↦ ‖(wordAction I π X w (u a - v).toSmooth : V)‖) l (𝓝 0) := by
    have hh := tendsto_norm_iteratedFDerivWithin_frameDerivWord_zero (W := W) w 0
      (fun j ↦ (contMDiff_mulInvariantVectorField_infty _).contMDiffOn.of_le (by simp))
      (fun a ↦ (hs (u a - v)).contMDiffOn.of_le (by simp)) hy (fun n _ ↦ hc n)
    have hψ : (extChartAt I (1 : G)).symm (ψ 1) = 1 :=
      ψ.left_inv (mem_extChartAt_source (I := I) 1)
    simpa only [norm_iteratedFDerivWithin_zero, Function.comp_apply, hψ, W, f,
      frameDerivWord_orbit, map_one, one_apply_eq_self] using hh
  refine tendsto_nhds.2 fun k ↦ ?_
  simp only [seminormFamily_apply, wordSeminorm_apply]
  simpa using tendsto_finsetSum (Finset.univ : Finset (BoundedWord ι k))
    (fun w _ ↦ hw (List.ofFn w.2))

/-- For a strongly continuous representation on a normed space and a finite spanning family,
word-seminorm convergence is equivalent to uniform convergence of the orbit derivatives on
compact subsets of every chart target. -/
public theorem tendsto_nhds_iff_tendstoUniformlyOn_iteratedFDerivWithin_orbit
    (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hX : Submodule.span ℝ (range X) = ⊤) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    Tendsto u l (𝓝 v) ↔
      ∀ (x : G) (m : ℕ) (K : Set E), IsCompact K → K ⊆ (extChartAt I x).target →
        TendstoUniformlyOn (fun a ↦ iteratedFDerivWithin ℝ m
          ((fun g ↦ π g ((u a).toSmooth : V)) ∘ (extChartAt I x).symm) (extChartAt I x).target)
          (iteratedFDerivWithin ℝ m
            ((fun g ↦ π g (v.toSmooth : V)) ∘ (extChartAt I x).symm) (extChartAt I x).target)
          l K := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  constructor
  · intro hu x m K hK hKT
    obtain ⟨Q, hQ, hbd⟩ := exists_dist_iteratedFDerivWithin_orbit_le hπ hX x m hK hKT
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hQδ⟩ := exists_pos_mul_lt hε Q
    have hb := ((withSeminorms I π X).tendsto_nhds u v).1 hu m δ hδ
    filter_upwards [hb] with a ha y hy
    rw [seminormFamily_apply, toSmooth_sub] at ha
    rw [dist_comm]
    exact (hbd _ _ y hy).trans_lt ((mul_le_mul_of_nonneg_left ha.le hQ).trans_lt hQδ)
  · intro h
    refine tendsto_nhds_of_tendsto_iteratedFDerivWithin_orbit_at_one fun n ↦ ?_
    exact tendstoUniformlyOn_singleton_iff_tendsto.1
      (h 1 n {extChartAt I (1 : G) 1} isCompact_singleton
        (singleton_subset_iff.2 (mem_extChartAt_target (I := I) 1)))

variable (I π X) in
/-- The smooth orbit map of a vector in the word-seminorm topology. -/
public def orbitMap (v : LieSmoothSpace I π X) : C^∞⟮I, G; 𝓘(ℝ, V), V⟯ :=
  lieSmoothOrbitMap v.toSmooth

omit [FiniteDimensional ℝ E] [I.Boundaryless] [Fintype ι] in
/-- The smooth orbit map of `v` is the bundled orbit map of the underlying smooth vector. -/
public theorem orbitMap_def (v : LieSmoothSpace I π X) :
    orbitMap I π X v = lieSmoothOrbitMap v.toSmooth := by
  rw [orbitMap]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [Fintype ι] in
/-- The smooth orbit map coerces to the original orbit function. -/
public theorem coe_orbitMap (v : LieSmoothSpace I π X) :
    (orbitMap I π X v : G → V) = fun g ↦ π g (v.toSmooth : V) := by
  rw [orbitMap_def, coe_lieSmoothOrbitMap]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [Fintype ι] in
/-- Evaluation of the smooth orbit map is the original action. -/
@[simp]
public theorem orbitMap_apply (v : LieSmoothSpace I π X) (g : G) :
    orbitMap I π X v g = π g (v.toSmooth : V) :=
  congrFun (coe_orbitMap v) g

omit [FiniteDimensional ℝ E] [I.Boundaryless] [Fintype ι] in
/-- The smooth orbit map of the zero vector is zero. -/
@[simp]
public theorem orbitMap_zero : orbitMap I π X 0 = 0 :=
  by simp only [orbitMap_def, toSmooth_zero, lieSmoothOrbitMap_zero]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [Fintype ι] in
/-- The smooth orbit map respects addition. -/
@[simp]
public theorem orbitMap_add (v w : LieSmoothSpace I π X) :
    orbitMap I π X (v + w) = orbitMap I π X v + orbitMap I π X w :=
  by simp only [orbitMap_def, toSmooth_add, lieSmoothOrbitMap_add]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [Fintype ι] in
/-- The smooth orbit map respects negation. -/
@[simp]
public theorem orbitMap_neg (v : LieSmoothSpace I π X) :
    orbitMap I π X (-v) = -orbitMap I π X v :=
  by simp only [orbitMap_def, toSmooth_neg, lieSmoothOrbitMap_neg]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [Fintype ι] in
/-- The smooth orbit map respects subtraction. -/
@[simp]
public theorem orbitMap_sub (v w : LieSmoothSpace I π X) :
    orbitMap I π X (v - w) = orbitMap I π X v - orbitMap I π X w :=
  by simp only [orbitMap_def, toSmooth_sub, lieSmoothOrbitMap_sub]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [Fintype ι] in
/-- The smooth orbit map respects real scalar multiplication. -/
@[simp]
public theorem orbitMap_smul [NormedSpace ℝ 𝕜] [IsScalarTower ℝ 𝕜 V] (r : ℝ)
    (v : LieSmoothSpace I π X) :
    orbitMap I π X (r • v) = r • orbitMap I π X v :=
  by simp only [orbitMap_def, toSmooth_real_smul, lieSmoothOrbitMap_smul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [Fintype ι] in
/-- The smooth orbit map is injective: evaluation at the identity recovers the vector. -/
public theorem orbitMap_injective : Function.Injective (orbitMap I π X) := fun v w h ↦
  LieSmoothSpace.ext (lieSmoothOrbitMap_injective (by simpa only [orbitMap_def] using h))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [Fintype ι] in
/-- A smooth map is a smooth orbit map exactly when it is the orbit of its value at the
identity, `f g = π g (f 1)` for every `g`. -/
public theorem mem_range_orbitMap {f : C^∞⟮I, G; 𝓘(ℝ, V), V⟯} :
    f ∈ range (orbitMap I π X) ↔ ∀ g, f g = π g (f 1) := by
  rw [← mem_range_lieSmoothOrbitMap]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v.toSmooth, by rw [← hv, orbitMap_def]⟩,
    fun ⟨v, hv⟩ ↦ ⟨ofSmooth v, by rw [orbitMap_def, hv]⟩⟩

/-- Weak Whitney convergence of the bundled orbit maps implies convergence in the word-seminorm
topology, for any representation and any finite family. -/
public theorem tendsto_nhds_of_tendsto_orbitMap :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    Tendsto (fun a ↦ orbitMap I π X (u a)) l (𝓝 (orbitMap I π X v)) → Tendsto u l (𝓝 v) := by
  intro _ h
  refine tendsto_nhds_of_tendsto_iteratedFDerivWithin_orbit_at_one fun n ↦ ?_
  have ht := ((continuous_eval_const
    (⟨_, mem_extChartAt_target (I := I) (1 : G)⟩ : (extChartAt I (1 : G)).target)).tendsto _).comp
    (ContMDiffMap.tendsto_manifoldWeakWhitney_iff_chartIteratedFDeriv.1 h 1 n (by simp))
  simpa only [Function.comp_def, ContMDiffMap.chartIteratedFDeriv_self_target_apply,
    coe_orbitMap] using ht

/-- Convergence in the word-seminorm topology is exactly weak Whitney convergence of the
bundled orbit maps. -/
public theorem tendsto_nhds_iff_tendsto_orbitMap
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hX : Submodule.span ℝ (range X) = ⊤) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    Tendsto u l (𝓝 v) ↔ Tendsto (fun a ↦ orbitMap I π X (u a)) l (𝓝 (orbitMap I π X v)) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  refine ⟨fun hu ↦ ?_, tendsto_nhds_of_tendsto_orbitMap⟩
  have h := (tendsto_nhds_iff_tendstoUniformlyOn_iteratedFDerivWithin_orbit hπ hX).1 hu
  rw [ContMDiffMap.tendsto_manifoldWeakWhitney_iff_chartIteratedFDeriv]
  intro x m hm
  refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2 fun K hK ↦ ?_
  have ht := h x m (Subtype.val '' K) (hK.image continuous_subtypeVal)
    (Set.image_subset_iff.2 fun z _ ↦ z.property)
  have hh := (ht.comp (Subtype.val : (extChartAt I x).target → E)).mono
    (fun z hz ↦ mem_image_of_mem _ hz)
  -- The compact-open convergence criterion coerces the bundled chart jets to functions
  -- on the chart target. Expose pointwise evaluation to apply the chart jet formula.
  change TendstoUniformlyOn
    (fun a z ↦ ContMDiffMap.chartIteratedFDeriv (orbitMap I π X (u a)) x m hm z)
    (fun z ↦ ContMDiffMap.chartIteratedFDeriv (orbitMap I π X v) x m hm z) l K
  simpa only [Function.comp_def, ContMDiffMap.chartIteratedFDeriv_self_target_apply,
    coe_orbitMap] using hh

/-- The orbit map is an embedding in the scoped weak Whitney topology. -/
public theorem isEmbedding_orbitMap (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hX : Submodule.span ℝ (range X) = ⊤) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    IsEmbedding (orbitMap I π X) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  refine ⟨isInducing_iff_nhds.2 fun v ↦ le_antisymm ?_ ?_, orbitMap_injective⟩
  · exact (tendsto_nhds_iff_tendsto_orbitMap hπ hX).1 tendsto_id |>.le_comap
  · exact tendsto_nhds_of_tendsto_orbitMap tendsto_comap

end ContRepresentation.LieSmoothSpace
