/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.Basic

import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Extending linear maps into a vector bundle from the graph of a map

Let `E` be a vector bundle over `B` and `x : S → B` a map from a compact manifold. A family of
linear maps `A s : G → E (x s)` lives over the graph of `x` in `S × B`. This file extends it to a
family `A' s y : G → E y` of the same regularity over an open neighbourhood of the graph
(`TauCeti.exists_isOpen_contMDiffOn_clm_extension_graph`).

The map `x` need not be injective: the parameter `s` separates the values of `A` at a self-crossing
of `x`. For a loop `x` the family `A'` is a time-dependent family of linear maps near the loop. For
example, a frame of the tangent bundle along a periodic orbit of a time-dependent vector field
extends to a time-dependent frame near the orbit, also when the orbit crosses itself.

The extension is `A' s y = ∑ j, β j s • (e j)_y⁻¹ ∘ (e j)_(x s) ∘ A s`, for finitely many
trivializations `e j` of `E` and a smooth partition of unity `β` on `S` with `x s` in the domain of
`e j` on the support of `β j`. Only `S` is subject to topological hypotheses, whereas the extension
of sections along embeddings (`Topology.IsEmbedding.exists_contMDiffSection_extension`), applied to
the graph, would need `B` to be a σ-compact Hausdorff manifold.
-/

public section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
  [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S]
  [IsManifold IS ∞ S] [T2Space S] [CompactSpace S]
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] [∀ y, TopologicalSpace (E y)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ∞} [ContMDiffVectorBundle n F E IB]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [FiniteDimensional ℝ ES] [IsManifold IS ∞ S] [T2Space S] [CompactSpace S] in
/-- One summand of the extension: transporting `A s` from the fibre at `x s` to the fibre at `y` in
an atlas trivialization `e` is `Cⁿ` where both points lie in the domain of `e`. -/
private theorem contMDiffOn_symmL_continuousLinearMapAt
    (e : Trivialization F (TotalSpace.proj : TotalSpace F E → B)) [MemTrivializationAtlas e]
    {x : S → B} {A : ∀ s, G →L[ℝ] E (x s)}
    (hA : ContMDiff (IS.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
      fun q : S × G ↦ TotalSpace.mk' F (x q.1) (A q.1 q.2)) :
    ContMDiffOn ((IS.prod IB).prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
      (fun q : (S × B) × G ↦ TotalSpace.mk' F q.1.2
        (e.symmL ℝ q.1.2 (e.continuousLinearMapAt ℝ (x q.1.1) (A q.1.1 q.2))))
      {q | x q.1.1 ∈ e.baseSet ∧ q.1.2 ∈ e.baseSet} := by
  refine e.contMDiffOn_symmL_comp (contMDiff_snd.comp contMDiff_fst).contMDiffOn ?_ fun q hq ↦ hq.2
  have hAq : ContMDiff ((IS.prod IB).prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
      fun q : (S × B) × G ↦ TotalSpace.mk' F (x q.1.1) (A q.1.1 q.2) :=
    hA.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
  have he : ContMDiffOn ((IS.prod IB).prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
      (fun q : (S × B) × G ↦ e (TotalSpace.mk' F (x q.1.1) (A q.1.1 q.2)))
      {q | x q.1.1 ∈ e.baseSet ∧ q.1.2 ∈ e.baseSet} :=
    (Trivialization.contMDiffOn (n := n) (IB := IB) e).comp hAq.contMDiffOn
      fun _ hq ↦ e.mem_source.2 hq.1
  refine (contMDiff_snd.comp_contMDiffOn he).congr fun q hq ↦ ?_
  rw [e.continuousLinearMapAt_apply ℝ, e.coe_linearMapAt_of_mem hq.1, Function.comp_apply]

omit [FiniteDimensional ℝ ES] [IsManifold IS ∞ S] [T2Space S] [CompactSpace S] in
/-- One summand of the extension, weighted by a function `β` on `S`, is `Cⁿ` at `((s, y), v)` if
`x s` and `y` lie in the domain of `e` whenever `s` lies in the support of `β`. -/
private theorem contMDiffAt_smul_symmL_continuousLinearMapAt
    (e : Trivialization F (TotalSpace.proj : TotalSpace F E → B)) [MemTrivializationAtlas e]
    {x : S → B} (hx : Continuous x) {A : ∀ s, G →L[ℝ] E (x s)}
    (hA : ContMDiff (IS.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
      fun q : S × G ↦ TotalSpace.mk' F (x q.1) (A q.1 q.2))
    {β : S → ℝ} (hβ : ContMDiff IS 𝓘(ℝ) n β) {s : S} {y : B} (v : G)
    (hs : s ∈ tsupport β → x s ∈ e.baseSet ∧ y ∈ e.baseSet) :
    ContMDiffAt ((IS.prod IB).prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
      (fun q : (S × B) × G ↦ TotalSpace.mk' F q.1.2
        (β q.1.1 • e.symmL ℝ q.1.2 (e.continuousLinearMapAt ℝ (x q.1.1) (A q.1.1 q.2))))
      ((s, y), v) := by
  by_cases hsβ : s ∈ tsupport β
  · have hβ' : ContMDiff ((IS.prod IB).prod 𝓘(ℝ, G)) 𝓘(ℝ) n fun q : (S × B) × G ↦ β q.1.1 :=
      hβ.comp (contMDiff_fst.comp contMDiff_fst)
    have hAe := (contMDiffOn_symmL_continuousLinearMapAt e hA).contMDiffAt <|
      ((e.open_baseSet.preimage (hx.comp (continuous_fst.comp continuous_fst))).inter
        (e.open_baseSet.preimage (continuous_snd.comp continuous_fst))).mem_nhds
          (x := ((s, y), v)) (hs hsβ)
    exact hβ'.contMDiffAt.smul_totalSpace hAe
  · -- Off the support of `β` the summand is locally the zero section.
    have := VectorBundle.continuousSMul ℝ F E
    refine ((contMDiff_zeroSection ℝ E (IB := IB) (n := n)).comp
      (contMDiff_snd.comp contMDiff_fst)).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [((isClosed_tsupport β).isOpen_compl.preimage
      (continuous_fst.comp continuous_fst)).mem_nhds hsβ] with q hq
    have h0 : β q.1.1 = 0 := image_eq_zero_of_notMem_tsupport hq
    simp [h0, zeroSection]

/-- **Extension from the graph of a map.** Let `x : S → B` be a map from a compact manifold, `E` a
vector bundle over `B`, and `A s : G → E (x s)` a family of continuous linear maps which is `Cⁿ`
into the total space as a function of `(s, v) ∈ S × G`. Then there are an open neighbourhood `W` of
the graph of `x` in `S × B` and linear maps `A' s y : G → E y`, `Cⁿ` into the total space as a
function of `((s, y), v) ∈ W × G`, with `A' s (x s) = A s`. -/
theorem exists_isOpen_contMDiffOn_clm_extension_graph {x : S → B} {A : ∀ s, G →L[ℝ] E (x s)}
    (hA : ContMDiff (IS.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
      fun q : S × G ↦ TotalSpace.mk' F (x q.1) (A q.1 q.2)) :
    ∃ W : Set (S × B), IsOpen W ∧ (∀ s, (s, x s) ∈ W) ∧ ∃ A' : S → ∀ y, G →L[ℝ] E y,
      ContMDiffOn ((IS.prod IB).prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
        (fun q : (S × B) × G ↦ TotalSpace.mk' F q.1.2 (A' q.1.1 q.1.2 q.2)) (W ×ˢ univ) ∧
      ∀ s, A' s (x s) = A s := by
  have := VectorBundle.isTopologicalAddGroup ℝ F E
  have := VectorBundle.continuousSMul ℝ F E
  have hx : Continuous x := (FiberBundle.continuous_proj F E).comp
    (hA.continuous.comp (continuous_id.prodMk continuous_const) :
      Continuous fun s ↦ TotalSpace.mk' F (x s) (A s 0))
  -- Finitely many trivializations `e j` cover `x`, with a subordinate partition of unity `β`.
  let U (s : S) : Set S := x ⁻¹' (trivializationAt F E (x s)).baseSet
  have hUo (s : S) : IsOpen (U s) := (trivializationAt F E (x s)).open_baseSet.preimage hx
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U fun s ↦
    (hUo s).mem_nhds (FiberBundle.mem_baseSet_trivializationAt F E (x s))
  let e (j : t) := trivializationAt F E (x j)
  obtain ⟨β, hβ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IS isClosed_univ
    (fun j : t ↦ U j) (fun j ↦ hUo j) fun s _ ↦ by
      obtain ⟨j, hj, hs⟩ := mem_iUnion₂.1 (ht.ge (mem_univ s))
      exact mem_iUnion.2 ⟨⟨j, hj⟩, hs⟩
  let W : Set (S × B) := ⋂ j : t, {p | p.1 ∈ tsupport (β j) → p.2 ∈ (e j).baseSet}
  have hW : IsOpen W := isOpen_iInter_of_finite fun j ↦ by
    simp only [imp_iff_not_or, ofPred_or]
    exact ((isClosed_tsupport _).isOpen_compl.preimage continuous_fst).union
      ((e j).open_baseSet.preimage continuous_snd)
  let A' (s : S) (y : B) : G →L[ℝ] E y := ∑ j : t,
    β j s • ((e j).symmL ℝ y ∘L (e j).continuousLinearMapAt ℝ (x s) ∘L A s)
  refine ⟨W, hW, fun s ↦ mem_iInter.2 fun j hj ↦ hβ j hj, A', ?_, fun s ↦ ?_⟩
  · rintro ⟨⟨s, y⟩, v⟩ ⟨hp, -⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    simp only [A', _root_.sum_apply]
    exact ContMDiffAt.sum_sectionAlong _ _ (contMDiff_snd.comp contMDiff_fst).contMDiffAt fun j _ ↦
      contMDiffAt_smul_symmL_continuousLinearMapAt (e j) hx hA
        ((β j).contMDiff.of_le (mod_cast le_top)) v fun hj ↦ ⟨hβ j hj, mem_iInter.1 hp j hj⟩
  · -- On the graph the summands are `β j s • A s`.
    have hsum : ∑ j : t, β j s = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact β.sum_eq_one (mem_univ s)
    rw [← one_smul ℝ (A s), ← hsum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : s ∈ tsupport (β j)
    · congr 1
      ext v
      exact (e j).symmL_continuousLinearMapAt (hβ j hj) _
    · rw [image_eq_zero_of_notMem_tsupport hj, zero_smul, zero_smul]

end TauCeti
