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

Let `E` be a vector bundle over `B` and `x : S → B` a map from a σ-compact Hausdorff manifold. A
family of linear maps `A s : G → E (x s)` lives over the graph of `x` in `S × B`. This file extends
it to a family `A' s y : G → E y` of the same regularity over an open neighbourhood of the graph
(`TauCeti.exists_isOpen_contMDiffOn_clm_extension_graph`).

The map `x` need not be injective: the parameter `s` separates the values of `A` at a self-crossing
of `x`. For a loop `x` the family `A'` is a time-dependent family of linear maps near the loop. For
example, a frame of the tangent bundle along a periodic orbit of a time-dependent vector field
extends to a time-dependent family of linear maps near the orbit, also when the orbit crosses
itself. The theorem does not assert that these maps are invertible away from the orbit; on a
finite-dimensional manifold they are isomorphisms on a smaller neighbourhood.

The extension is `A' s y = ∑ j, β j s • (e j)_y⁻¹ ∘ (e j)_(x s) ∘ A s`, a locally finite sum, for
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
  [IsManifold IS ∞ S] [T2Space S] [SigmaCompactSpace S]
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] [∀ y, TopologicalSpace (E y)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ∞} [ContMDiffVectorBundle n F E IB]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [FiniteDimensional ℝ ES] [IsManifold IS ∞ S] [T2Space S] [SigmaCompactSpace S] in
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

omit [FiniteDimensional ℝ ES] [IsManifold IS ∞ S] [T2Space S] [SigmaCompactSpace S] in
/-- One summand of the extension, weighted by a function `β` on `S`, is `Cⁿ` at `((s, y), v)` if
`x s` and `y` lie in the domain of `e`. -/
private theorem contMDiffAt_smul_symmL_continuousLinearMapAt
    (e : Trivialization F (TotalSpace.proj : TotalSpace F E → B)) [MemTrivializationAtlas e]
    {x : S → B} (hx : Continuous x) {A : ∀ s, G →L[ℝ] E (x s)}
    (hA : ContMDiff (IS.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
      fun q : S × G ↦ TotalSpace.mk' F (x q.1) (A q.1 q.2))
    {β : S → ℝ} (hβ : ContMDiff IS 𝓘(ℝ) n β) {s : S} {y : B} (v : G)
    (hs : x s ∈ e.baseSet) (hy : y ∈ e.baseSet) :
    ContMDiffAt ((IS.prod IB).prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
      (fun q : (S × B) × G ↦ TotalSpace.mk' F q.1.2
        (β q.1.1 • e.symmL ℝ q.1.2 (e.continuousLinearMapAt ℝ (x q.1.1) (A q.1.1 q.2))))
      ((s, y), v) := by
  have hβ' : ContMDiff ((IS.prod IB).prod 𝓘(ℝ, G)) 𝓘(ℝ) n fun q : (S × B) × G ↦ β q.1.1 :=
    hβ.comp (contMDiff_fst.comp contMDiff_fst)
  have hAe := (contMDiffOn_symmL_continuousLinearMapAt e hA).contMDiffAt <|
    ((e.open_baseSet.preimage (hx.comp (continuous_fst.comp continuous_fst))).inter
      (e.open_baseSet.preimage (continuous_snd.comp continuous_fst))).mem_nhds
        (x := ((s, y), v)) ⟨hs, hy⟩
  exact hβ'.contMDiffAt.smul_totalSpace hAe

/-- **Extension from the graph of a map.** Let `x : S → B` be a map from a σ-compact Hausdorff
manifold, `E` a vector bundle over `B`, and `A s : G → E (x s)` a family of continuous linear maps
which is `Cⁿ` into the total space as a function of `(s, v) ∈ S × G`. Then there are an open
neighbourhood `W` of the graph of `x` in `S × B` and linear maps `A' s y : G → E y`, `Cⁿ` into the
total space as a function of `((s, y), v) ∈ W × G`, with `A' s (x s) = A s`. -/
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
  -- The trivializations `e j` at the points `x j`, with a subordinate partition of unity `β`.
  let e (j : S) := trivializationAt F E (x j)
  obtain ⟨β, hβ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IS isClosed_univ
    (fun j ↦ x ⁻¹' (e j).baseSet) (fun j ↦ (e j).open_baseSet.preimage hx) fun s _ ↦
      mem_iUnion.2 ⟨s, FiberBundle.mem_baseSet_trivializationAt F E (x s)⟩
  let W : Set (S × B) := {p | ∀ j, p.1 ∈ tsupport (β j) → p.2 ∈ (e j).baseSet}
  have hW : IsOpen W := by
    -- The complement of `W` is the union of a locally finite family of closed sets.
    have hcl := ((β.toPartitionOfUnity.locallyFinite_tsupport.preimage_continuous
      (continuous_fst (Y := B))).subset fun j ↦
        inter_subset_left (t := Prod.snd ⁻¹' (e j).baseSetᶜ)).isClosed_iUnion fun j ↦
          ((isClosed_tsupport (β j)).preimage continuous_fst).inter
            ((e j).open_baseSet.isClosed_compl.preimage continuous_snd)
    convert hcl.isOpen_compl using 1
    ext p
    simp [W, imp_iff_not_or]
  let T (j : S) (s : S) (y : B) : G →L[ℝ] E y :=
    (e j).symmL ℝ y ∘L (e j).continuousLinearMapAt ℝ (x s) ∘L A s
  refine ⟨W, hW, fun s j hj ↦ hβ j hj, fun s y ↦ ∑ᶠ j, β j s • T j s y, ?_, fun s ↦ ?_⟩
  · rintro ⟨⟨s, y⟩, v⟩ ⟨hp, -⟩
    -- Near `s` the sum runs over the finite set of the `j` with `s` in the support of `β j`.
    have hsum := ContMDiffAt.sum_sectionAlong (β.fintsupport s)
      (fun j (q : (S × B) × G) ↦ β j q.1.1 • T j q.1.1 q.1.2 q.2)
      (contMDiff_snd.comp contMDiff_fst).contMDiffAt fun j hj ↦
        have hs := (β.mem_fintsupport_iff s j).1 hj
        contMDiffAt_smul_symmL_continuousLinearMapAt (e j) hx hA
          ((β j).contMDiff.of_le (mod_cast le_top)) v (hβ j hs) (hp j hs)
    refine (hsum.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(continuous_fst.comp continuous_fst).continuousAt.eventually
      (β.eventually_finsupport_subset s)] with q hq
    have hfin : ∑ᶠ j, β j q.1.1 • T j q.1.1 q.1.2 =
        ∑ j ∈ β.fintsupport s, β j q.1.1 • T j q.1.1 q.1.2 :=
      finsum_eq_sum_of_support_subset _ fun j hj ↦ hq <| (β.mem_finsupport _).2 fun h ↦
        hj (by simp only [show β j q.1.1 = 0 from h, zero_smul])
    exact congrArg (TotalSpace.mk' F q.1.2)
      ((DFunLike.congr_fun hfin q.2).trans (_root_.sum_apply _ _ _))
  · -- On the graph the summands are `β j s • A s`.
    have hT (j : S) : β j s • T j s (x s) = β j s • A s := by
      by_cases hj : s ∈ tsupport (β j)
      · congr 1
        ext v
        exact (e j).symmL_continuousLinearMapAt (hβ j hj) _
      · rw [image_eq_zero_of_notMem_tsupport hj, zero_smul, zero_smul]
    refine (finsum_congr hT).trans ?_
    rw [← finsum_smul' (β.locallyFinite.point_finite s), β.sum_eq_one (mem_univ s), one_smul]

end TauCeti
