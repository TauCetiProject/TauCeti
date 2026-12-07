/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Combinatorics.Tiling.Lozenge.PartitionFunction
import TauCeti.Combinatorics.Tiling.Lozenge.Region.Window
import TauCeti.MeasureTheory.Constructions.Cylinder.FullShift
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Basic
import TauCeti.Probability.Gibbs.Dimer.Lozenge.Symmetry

/-!
# Local convergence and local limits of uniform measures on tilings

For measures `μ_k` on configurations `TriEdge → Bool` and vertices `v_k`, indexed along a filter
`l`, the local statistics of `μ_k` around `v_k` converge to a measure `ν`
(`TauCeti.LocalConvergence l μ v ν`) when for every finite window `E` and every pattern `σ`, the
mass under `μ_k` of the configurations with the pattern `σ` on the translated window `v_k +ᵥ E`,
`μ_k {ω | ∀ e ∈ E, ω (v_k +ᵥ e) = σ e}`, tends to `ν {ω | ∀ e ∈ E, ω e = σ e}`. This is the
cylinder form of the weak convergence of the translated measures `τ_{−v_k *} μ_k`
(`TauCeti.localConvergence_iff_map`), Aggarwal's convergence in distribution of the local
statistics.

Local limits of finite measures are unique (`TauCeti.LocalConvergence.unique`), local limits of
probability measures are probability measures (`TauCeti.LocalConvergence.isProbabilityMeasure`),
a constant family converges to itself around the origin (`TauCeti.localConvergence_const`), and
shifting every vertex `v_k` by `w` shifts the limit (`TauCeti.LocalConvergence.add_const`). Since
cylinders are clopen and the space of probability measures on `TriEdge → Bool` is weakly compact,
local convergence of probability measures is the weak convergence of the translated measures
(`TauCeti.localConvergence_iff_tendsto`), in particular weak convergence itself around the origin
(`TauCeti.localConvergence_zero_iff_tendsto`), and local limits always exist along an ultrafilter
finer than `l`, the filter form of a subsequence (`TauCeti.exists_localConvergence`).

If the `μ_k` are carried by the tilings of regions `R_k` and every face eventually lies in
`R_k − v_k`, every local limit is carried by plane tilings
(`TauCeti.LocalConvergence.measure_setOf_not_isTiling`): a face with other than exactly one edge is
eventually seen inside a face of `R_k`, where the `μ_k` see exactly one. If moreover the `R_k` are
finite and tileable and `μ_k` is the uniform measure on the tilings of `R_k`, every local limit is
a lozenge Gibbs measure (`TauCeti.localLimit_isLozengeGibbs`): the cylinder identities hold for
the uniform measure on the tilings of `R_k` on every window whose faces lie in `R_k − v_k`
(`TauCeti.uniformOn_setOf_isTiling_cylinder_eq`), and so pass to the limit. The limit need not be
translation invariant; proving invariance, and identifying the limit, is the content of Aggarwal's
universality theorem.

## Main definitions

* `TauCeti.LocalConvergence l μ v ν`: the local statistics of `μ k` around `v k` converge along
  `l` to `ν`.

## Main statements

* `TauCeti.LocalConvergence.unique`: local limits of finite measures are unique.
* `TauCeti.LocalConvergence.add_const`: shifting the vertices shifts the limit.
* `TauCeti.localConvergence_iff_tendsto`, `TauCeti.localConvergence_zero_iff_tendsto`: local
  convergence of probability measures is weak convergence of the translated measures.
* `TauCeti.exists_localConvergence`: local limits of probability measures exist along an
  ultrafilter finer than `l`.
* `TauCeti.LocalConvergence.measure_setOf_not_isTiling`: local limits of measures carried by the
  tilings of exhausting regions are carried by plane tilings.
* `TauCeti.localLimit_isLozengeGibbs`: local limits of the uniform measures on the tilings of
  finite tileable exhausting regions are lozenge Gibbs measures.

## References

* A. Aggarwal, *Universality for lozenge tiling local statistics*, Ann. of Math. 198 (2023),
  Section 1.2.
* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Section 13.2.
* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Section 5.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology SymbolicDynamics

namespace TauCeti

variable {ι : Type*} {l : Filter ι} {μ : ι → Measure (TriEdge → Bool)} {v : ι → ℤ × ℤ}
  {ν : Measure (TriEdge → Bool)}

/-- **Local convergence.** The local statistics of `μ k` around the vertices `v k` converge along
`l` to `ν`: for every finite window `E` and every pattern `σ`, the mass under `μ k` of the
configurations with the pattern `σ` on the translated window `v k +ᵥ E` tends to the mass under `ν`
of the configurations with the pattern `σ` on `E`. -/
def LocalConvergence (l : Filter ι) (μ : ι → Measure (TriEdge → Bool)) (v : ι → ℤ × ℤ)
    (ν : Measure (TriEdge → Bool)) : Prop :=
  ∀ (E : Finset TriEdge) (σ : TriEdge → Bool),
    Tendsto (fun k => μ k {ω | ∀ e ∈ E, ω (v k +ᵥ e) = σ e}) l (𝓝 (ν {ω | ∀ e ∈ E, ω e = σ e}))

theorem localConvergence_iff :
    LocalConvergence l μ v ν ↔ ∀ (E : Finset TriEdge) (σ : TriEdge → Bool),
      Tendsto (fun k => μ k {ω | ∀ e ∈ E, ω (v k +ᵥ e) = σ e}) l
        (𝓝 (ν {ω | ∀ e ∈ E, ω e = σ e})) :=
  Iff.rfl

/-- The mass of a cylinder under the translate `τ_{−w *} μ` of a measure is the mass under `μ` of
the translated cylinder. -/
theorem map_neg_vadd_setOf_forall_mem_eq (μ : Measure (TriEdge → Bool)) (w : ℤ × ℤ)
    (E : Finset TriEdge) (σ : TriEdge → Bool) :
    μ.map (-w +ᵥ ·) {ω | ∀ e ∈ E, ω e = σ e} = μ {ω | ∀ e ∈ E, ω (w +ᵥ e) = σ e} := by
  have hC : MeasurableSet {ω : TriEdge → Bool | ∀ e ∈ E, ω e = σ e} :=
    FullShift.measurableSet_cylinder E σ
  rw [Measure.map_apply (measurable_const_vadd _) hC]
  congr 1
  ext ω
  simp

/-- **Local convergence is convergence of the cylinder masses of the translated measures**
`τ_{−v k *} μ k`. -/
theorem localConvergence_iff_map :
    LocalConvergence l μ v ν ↔ ∀ (E : Finset TriEdge) (σ : TriEdge → Bool),
      Tendsto (fun k => (μ k).map (-v k +ᵥ ·) {ω | ∀ e ∈ E, ω e = σ e}) l
        (𝓝 (ν {ω | ∀ e ∈ E, ω e = σ e})) := by
  simp only [map_neg_vadd_setOf_forall_mem_eq, localConvergence_iff]

/-- **Local limits are unique**: two finite local limits of the same measures around the same
vertices along a non-trivial filter are equal, since a finite measure is determined by its
cylinders. -/
theorem LocalConvergence.unique [l.NeBot] {ν' : Measure (TriEdge → Bool)} [IsFiniteMeasure ν]
    (h : LocalConvergence l μ v ν) (h' : LocalConvergence l μ v ν') : ν = ν' :=
  FullShift.measure_ext_of_cylinder fun E σ => tendsto_nhds_unique (h E σ) (h' E σ)

/-- **Local limits of probability measures are probability measures**: the empty window gives
the whole space. -/
theorem LocalConvergence.isProbabilityMeasure [l.NeBot] (h : LocalConvergence l μ v ν)
    (hμ : ∀ᶠ k in l, IsProbabilityMeasure (μ k)) : IsProbabilityMeasure ν := by
  have h₁ := h ∅ fun _ => true
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ofPred_true] at h₁
  exact ⟨tendsto_nhds_unique h₁ <| tendsto_const_nhds.congr' <|
    hμ.mono fun k hk => hk.measure_univ.symm⟩

/-- A constant family of measures converges locally to itself around the origin. -/
theorem localConvergence_const (μ : Measure (TriEdge → Bool)) :
    LocalConvergence l (fun _ => μ) (fun _ => 0) μ := fun E σ => by
  simp only [zero_vadd]
  exact tendsto_const_nhds

/-- **Shifting the vertices shifts the limit**: if the local statistics of `μ k` around `v k`
converge to `ν`, then those around `v k + w` converge to the translate `τ_{−w *} ν`, the local
statistics of `ν` around `w`. -/
theorem LocalConvergence.add_const (h : LocalConvergence l μ v ν) (w : ℤ × ℤ) :
    LocalConvergence l μ (fun k => v k + w) (ν.map (-w +ᵥ ·)) := fun E σ => by
  classical
  have hE := h (E.image (w +ᵥ ·)) fun e => σ (-w +ᵥ e)
  simp only [Finset.forall_mem_image, neg_vadd_vadd] at hE
  simpa only [map_neg_vadd_setOf_forall_mem_eq, add_vadd] using hE

/-- Local convergence along a filter implies local convergence along every finer filter. -/
theorem LocalConvergence.mono_left {l' : Filter ι} (h : LocalConvergence l μ v ν) (hl : l' ≤ l) :
    LocalConvergence l' μ v ν := fun E σ =>
  (h E σ).mono_left hl

/-- **Local convergence is weak convergence of the translated measures.** For probability measures
`μ k` and `ν`, the local statistics of `μ k` around `v k` converge to `ν` exactly when the
translated measures `τ_{−v k *} μ k` converge weakly to `ν`. Cylinders are clopen, so weak
convergence gives the convergence of their masses; conversely, the space of probability measures on
`TriEdge → Bool` is weakly compact, and every weak cluster point of the translated measures is a
local limit along an ultrafilter, hence equal to `ν` by uniqueness of local limits. -/
theorem localConvergence_iff_tendsto {μ : ι → ProbabilityMeasure (TriEdge → Bool)}
    {ν : ProbabilityMeasure (TriEdge → Bool)} :
    LocalConvergence l (fun k => μ k) v ν ↔
      Tendsto (fun k => (μ k).map (-v k +ᵥ ·)) l (𝓝 ν) := by
  -- Weak convergence along any filter gives local convergence along it.
  have hloc : ∀ {l' : Filter ι} {ν' : ProbabilityMeasure (TriEdge → Bool)},
      Tendsto (fun k => (μ k).map (-v k +ᵥ ·)) l' (𝓝 ν') →
        LocalConvergence l' (fun k => μ k) v ν' := fun hT =>
    localConvergence_iff_map.2 fun E σ =>
      ((ProbabilityMeasure.continuous_measure_of_isClopen
        ⟨FullShift.isClosed_cylinder E σ, FullShift.isOpen_cylinder E σ⟩).tendsto _).comp hT
  refine ⟨fun h => tendsto_nhds_of_unique_mapClusterPt fun ν' hν' => ?_, hloc⟩
  obtain ⟨U, hU, hT⟩ := mapClusterPt_iff_ultrafilter.1 hν'
  exact ProbabilityMeasure.toMeasure_injective ((hloc hT).unique (h.mono_left hU))

/-- **Around the origin, local convergence is weak convergence.** For probability measures, the
local statistics around the origin converge to `ν` exactly when the measures converge weakly to
`ν`. -/
theorem localConvergence_zero_iff_tendsto {μ : ι → ProbabilityMeasure (TriEdge → Bool)}
    {ν : ProbabilityMeasure (TriEdge → Bool)} :
    LocalConvergence l (fun k => μ k) (fun _ => 0) ν ↔ Tendsto μ l (𝓝 ν) := by
  rw [localConvergence_iff_tendsto]
  refine tendsto_congr fun k => ProbabilityMeasure.toMeasure_injective ?_
  simp

/-- **Local limits exist**: for probability measures `μ k` and vertices `v k` along a non-trivial
filter `l`, there are an ultrafilter finer than `l`, the filter form of a subsequence, and a
probability measure `ν` such that the local statistics of `μ k` around `v k` converge to `ν` along
the ultrafilter: the translated measures `τ_{−v k *} μ k` have a weak cluster point, since the
space of probability measures on `TriEdge → Bool` is weakly compact. -/
theorem exists_localConvergence [l.NeBot] (μ : ι → ProbabilityMeasure (TriEdge → Bool))
    (v : ι → ℤ × ℤ) :
    ∃ (U : Ultrafilter ι) (ν : ProbabilityMeasure (TriEdge → Bool)),
      ↑U ≤ l ∧ LocalConvergence (U : Filter ι) (fun k => μ k) v ν := by
  obtain ⟨ν, hν⟩ := exists_clusterPt_of_compactSpace
    (map (fun k => (μ k).map (-v k +ᵥ ·)) l)
  obtain ⟨U, hU, hT⟩ := mapClusterPt_iff_ultrafilter.1 hν
  exact ⟨U, ν, hU, localConvergence_iff_tendsto.2 hT⟩

/-- **Local limits of measures on tilings of exhausting regions are carried by plane tilings.** If
the measures `μ k` are eventually carried by the tilings of regions `R k`, every face `f` satisfies
`v k +ᵥ f ∈ R k` eventually, and the local statistics of `μ k` around `v k` converge to `ν`, then
the configurations that are not plane tilings are `ν`-null. -/
theorem LocalConvergence.measure_setOf_not_isTiling [l.NeBot] {R : ι → Set TriFace}
    (h : LocalConvergence l μ v ν)
    (hμ : ∀ᶠ k in l, μ k {ω | ¬IsTiling (R k) {e | ω e = true}} = 0)
    (hv : ∀ f : TriFace, ∀ᶠ k in l, v k +ᵥ f ∈ R k) :
    ν {ω | ¬IsTiling univ {e | ω e = true}} = 0 := by
  refine measure_mono_null setOf_not_isTiling_subset ?_
  refine measure_iUnion_null fun f => measure_iUnion_null fun p =>
    measure_iUnion_null fun hp => ?_
  refine tendsto_nhds_unique (h f.edges fun e => p e.k) <| tendsto_const_nhds.congr' <|
    (hμ.and (hv f)).mono fun k ⟨hk, hf⟩ => (measure_mono_null ?_ hk).symm
  -- A tiling of `R k` meets the face `v k +ᵥ f` of `R k` in exactly one edge.
  intro ω hω hωt
  apply hp
  have hval : ∀ j, ω (v k +ᵥ f.edge j) = p j := fun j => by
    simpa using hω _ (f.edge_mem_edges j)
  simpa [hval] using (TriFace.existsUnique_mem_edges_iff _ _).1 (hωt.existsUnique hf)

/-- **Local limits of uniform measures on tilings are Gibbs.** Let `R k` be finite regions,
eventually tileable, and `v k` vertices such that every face `f` satisfies `v k +ᵥ f ∈ R k`
eventually. If the local statistics around `v k` of the uniform measures on the tilings of `R k`
converge to `ν` along a non-trivial filter, then `ν` is a lozenge Gibbs measure. -/
theorem localLimit_isLozengeGibbs [l.NeBot] {R : ι → Finset TriFace}
    (hR : ∀ᶠ k in l, ∃ M, IsTiling (R k : Set TriFace) M)
    (hv : ∀ f : TriFace, ∀ᶠ k in l, v k +ᵥ f ∈ R k)
    (hν : LocalConvergence l
      (fun k => uniformOn {ω : TriEdge → Bool | IsTiling (R k : Set TriFace) {e | ω e = true}})
      v ν) :
    IsLozengeGibbs ν := by
  classical
  refine isLozengeGibbs_iff.2 ⟨hν.isProbabilityMeasure ?_,
    hν.measure_setOf_not_isTiling (Eventually.of_forall fun k =>
      uniformOn_setOf_isTiling_setOf_not_isTiling _) hv,
    fun F E ω ω' hω hω' hF hE => ?_⟩
  · -- A tileable finite region has finitely many tilings, and at least one.
    refine hR.mono fun k ⟨M, hM⟩ => isProbabilityMeasure_uniformOn
      (finite_setOf_isTiling_setOf_eq_true (R k)) ⟨fun e => decide (e ∈ M), ?_⟩
    rwa [mem_ofPred_eq, setOf_decide_mem_eq]
  · -- Eventually every face containing an edge of `F` lies in `R k − v k`.
    have hFR : ∀ᶠ k in l, ∀ e ∈ F, ∀ f : TriFace, e ∈ f.edges → v k +ᵥ f ∈ (R k : Set TriFace) :=
      (F.eventually_all.2 fun e _ => (hv e.whiteFace).and (hv e.blackFace)).mono
        fun k hk e he f hef => by
          rcases TriFace.mem_edges_iff.1 hef with rfl | rfl
          exacts [(hk e he).1, (hk e he).2]
    exact tendsto_nhds_unique (hν E ω) <| (hν E ω').congr' <| hFR.mono fun k hk =>
      (uniformOn_setOf_isTiling_cylinder_eq hω hω' hF hE hk).symm

end TauCeti
