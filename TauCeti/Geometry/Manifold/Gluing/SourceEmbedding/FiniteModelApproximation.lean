/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Geometry.Manifold.Gluing.SourceEmbedding.FiniteSourceModels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-! # Distance approximation from the retained corrected charts

On a compact subset of the comparison domain, finitely many retained chart models
give a uniform estimate for distances to a source chart.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 5.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

open Set Filter Topology TopologicalSpace TauCeti
open scoped NNReal

namespace TauCeti.SourceEmbedding

variable {E Q ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace Q] {U : ι → Opens E} {q : ∀ i, U i → Q}
  {M : ℕ → Type*} [∀ k, MetricSpace (M k)] {e : ∀ k i, U i → M k}

/-- Actual retained chart formulas give compact-uniform approximation by any source chart
represented in the old domain. -/
public theorem HasLocalSourceModels.tendstoUniformlyOn_dist_chart
    {F : ∀ k, Q → M k} {V : Set Q}
    (h : HasLocalSourceModels q e F V) (hq : ∀ i, IsOpenEmbedding (q i))
    (L : ι → ℝ≥0) (he : ∀ i, ∀ᶠ k in atTop, LipschitzWith (L i) (e k i))
    (hpair : ∀ i j, TendstoLocallyUniformly
      (fun k (xy : U i × U j) ↦ dist (e k i xy.1) (e k j xy.2))
      (fun xy ↦ dist (q i xy.1) (q j xy.2)) atTop)
    (i : ι) {K : Set (U i)} (hK : IsCompact K) (hKV : q i '' K ⊆ V) :
    TendstoUniformlyOn (fun k x ↦ dist (F k (q i x)) (e k i x)) (fun _ ↦ 0) atTop K := by
  let : ∀ i, LocallyCompactSpace (U i) := fun i ↦ (U i).isOpen.locallyCompactSpace
  have hVi := (h.isOpen hq).preimage (hq i).continuous
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hVi).mp ?_ K
    (image_subset_iff.mp hKV) hK
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro x hx
  obtain ⟨j, B, hB, hxB, _, a, _, hav, _, hFa⟩ := h.local_model (q i x) hx
  let W := q i ⁻¹' (q j '' B)
  have hW : IsOpen W := ((hq j).isOpenMap _ hB).preimage (hq i).continuous
  obtain ⟨C, ⟨hCn, hC⟩, hCW⟩ := (compact_basis_nhds x).mem_iff.mp (hW.mem_nhds hxB)
  let : Nonempty (U j) := ⟨hxB.choose⟩
  let S := (hq j).toOpenPartialHomeomorph (q j)
  let t := S.symm ∘ q i
  have hCS : MapsTo (q i) C S.target := by
    intro y hy
    rw [(hq j).toOpenPartialHomeomorph_target]
    exact image_subset_range _ _ (hCW hy)
  have hEq (y) (hy : y ∈ C) : q j (t y) = q i y :=
    (hq j).toOpenPartialHomeomorph_right_inv _ (image_subset_range _ _ (hCW hy))
  have hCB (y) (hy : y ∈ C) : t y ∈ B := by
    obtain ⟨z, hz, heq⟩ := hCW hy
    exact ((hq j).injective ((hEq y hy).trans heq.symm)).symm ▸ hz
  have ht : ContinuousOn t C := S.continuousOn_symm.comp (hq i).continuous.continuousOn hCS
  have hGraph : IsCompact ((fun y ↦ (t y, y)) '' C) :=
    hC.image_of_continuousOn (ht.prodMk continuousOn_id)
  refine ⟨C, nhdsWithin_le_nhds hCn, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  let δ : ℝ := (ε / 2) / ((L j : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδL : (L j : ℝ) * δ < ε / 2 := by
    calc
      _ < ((L j : ℝ) + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
      _ = ε / 2 := by dsimp [δ]; field_simp
  have hdist := Metric.tendstoUniformlyOn_iff.mp
    ((hpair j i).tendstoLocallyUniformlyOn.tendstoUniformlyOn hGraph) (ε / 2) (by positivity)
  filter_upwards [hFa, Metric.tendstoUniformlyOn_iff.mp hav δ hδ, hdist, he j]
    with k hk hka hd hej y hy
  obtain ⟨v, hv, hFv⟩ := hk (t y) (hCB y hy)
  have hvt : dist v (t y) < δ := by
    simpa only [Subtype.dist_eq, hv, id_eq, dist_comm] using hka (t y : E) (mem_univ _)
  have hD : dist (e k j (t y)) (e k i y) < ε / 2 := by
    have h := hd (t y, y) (mem_image_of_mem (fun z ↦ (t z, z)) hy)
    simpa only [hEq y hy, dist_self, Real.dist_eq, zero_sub, sub_zero, abs_neg,
      abs_of_nonneg dist_nonneg] using h
  have h₀ := hej.dist_le_mul v (t y)
  have h₁ := mul_le_mul_of_nonneg_left hvt.le (show 0 ≤ (L j : ℝ) from NNReal.coe_nonneg _)
  have h₂ := dist_triangle (e k j v) (e k j (t y)) (e k i y)
  have hlt : dist (e k j v) (e k i y) < ε := by linarith
  rw [← hEq y hy, hFv]
  simpa only [Real.dist_eq, zero_sub, sub_zero, abs_neg, abs_of_nonneg dist_nonneg] using hlt

end TauCeti.SourceEmbedding
