/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Convex.KakutaniFixedPoint
import TauCeti.Analysis.Convex.Topology
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith
import TauCeti.Topology.Order.RegionBetween

/-!
# Examples and counterexamples for Kakutani's fixed-point theorem

Kakutani's fixed-point theorem (`TauCeti.kakutani_fixedPoint`) says: if `K` is a nonempty compact
convex subset of a real normed space `E` and `φ` assigns to each point of `K` a nonempty convex
subset of `K`, with closed graph `{p | p.1 ∈ K ∧ p.2 ∈ φ p.1}` over `K`, then `x ∈ φ x` for some
`x ∈ K`.

We verify the hypotheses on the values and graph for two correspondences and compute all
their fixed points. On the unit interval, `intervalCorr` fixes exactly the points of `[1/2, 1]`
(`setOf_mem_intervalCorr`). On the unit square, `squareCorr` fixes exactly the diagonal segment
from the origin to the centre (`setOf_mem_squareCorr`).

Brouwer's theorem is the single-valued case. A self-map `h` of a compact set `K` in a Hausdorff
space is continuous on `K` exactly when the correspondence `x ↦ {h x}` has a closed graph over `K`
(`isClosed_graph_singleton_iff`), and the fixed points of `x ↦ {h x}` are those of `h`. So for a
continuous self-map of a nonempty compact convex set in a real normed space, Kakutani's theorem
gives a fixed point (`exists_isFixedPt_of_continuousOn`).

In any nontrivial real normed space, none of the following four hypotheses can be dropped.
For the counterexamples fix `v ≠ 0` in `E`.

* *Convex values.* On the segment `K = [0, v]`, the correspondence with `φ x = {v}` for
  `‖x‖ < ‖v‖ / 2`, `φ x = {0, v}` for `‖x‖ = ‖v‖ / 2` and `φ x = {0}` for `‖x‖ > ‖v‖ / 2` has a
  closed graph and no fixed point (`not_forall_exists_mem_self_of_isClosed_graph`).
* *Closed graph.* On `K = [0, v]`, the correspondence with `φ x = {v}` for `‖x‖ ≤ ‖v‖ / 2` and
  `φ x = {0}` for `‖x‖ > ‖v‖ / 2` has convex values and no fixed point
  (`not_forall_exists_mem_self_of_forall_convex`).
* *Convexity of `K`.* The antipodal correspondence `x ↦ {-x}` of the compact set `{v, -v}` has a
  closed graph and no fixed point (`not_forall_exists_mem_self_of_isCompact`).
* *Compactness of `K`.* The translation `x ↦ {x + v}` of the whole space has a closed graph and no
  fixed point (`not_forall_exists_mem_self_of_convex`).

For `E = ℝ` and `v = 1`, the first two are the correspondences on `[0, 1]` that jump from `{1}`
to `{0}` at `1 / 2`, and in the third the unit circle of `ℝ²` would serve as well as `{v, -v}`.
The two remaining hypotheses are needed in every real normed space, for trivial reasons: the
empty correspondence on `K = {0}` has no fixed point
(`not_forall_exists_mem_self_of_forall_subset`), and neither has any correspondence on `K = ∅`
(`not_forall_exists_mem_self_of_forall_nonempty`). For the four others the space must be
nontrivial: in the zero space a nonempty `K` is `{0}` and a nonempty value in `K` is `{0}`, so
the conclusion of Kakutani's theorem holds without any hypothesis on convexity, compactness or the
graph.

## References

* S. Kakutani, *A generalization of Brouwer's fixed point theorem*, Duke Math. J. 8 (1941),
  457–459.
-/

public section

open Set

namespace TauCeti.Examples.KakutaniFixedPoint

/-- The correspondence `x ↦ [1 - x, 1]` on the real line. -/
def intervalCorr (x : ℝ) : Set ℝ := Icc (1 - x) 1

@[simp] theorem intervalCorr_apply (x : ℝ) : intervalCorr x = Icc (1 - x) 1 := (rfl)

theorem nonempty_intervalCorr {x : ℝ} (hx : 0 ≤ x) : (intervalCorr x).Nonempty := by
  rw [intervalCorr_apply, nonempty_Icc]
  exact sub_le_self _ hx

theorem intervalCorr_subset {x : ℝ} (hx : x ≤ 1) : intervalCorr x ⊆ Icc 0 1 := by
  rw [intervalCorr_apply]
  exact Icc_subset_Icc_left (sub_nonneg.mpr hx)

theorem convex_intervalCorr (x : ℝ) : Convex ℝ (intervalCorr x) := by simp [convex_Icc]

/-- The graph of `x ↦ [1 - x, 1]` over the unit interval is closed. -/
theorem isClosed_graph_intervalCorr :
    IsClosed {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ intervalCorr p.1} := by
  simp_rw [intervalCorr_apply,
    ← mem_closedRegionBetween (f := fun x : ℝ ↦ 1 - x) (g := fun _ ↦ 1), ofPred_mem_eq]
  exact isClosed_closedRegionBetween isClosed_Icc (continuousOn_const.sub continuousOn_id)
    continuousOn_const

/-- The fixed points of `x ↦ [1 - x, 1]` on the unit interval form its upper half. -/
theorem setOf_mem_intervalCorr : {x ∈ Icc 0 1 | x ∈ intervalCorr x} = Icc (1 / 2) 1 := by
  ext x
  grind [intervalCorr_apply]

/-- The correspondence `(x, y) ↦ [0, 1 - y] × {x}` on the real plane. -/
def squareCorr (p : ℝ × ℝ) : Set (ℝ × ℝ) := Icc 0 (1 - p.2) ×ˢ {p.1}

@[simp] theorem squareCorr_apply (p : ℝ × ℝ) : squareCorr p = Icc 0 (1 - p.2) ×ˢ {p.1} := (rfl)

theorem nonempty_squareCorr {p : ℝ × ℝ} (hy : p.2 ≤ 1) : (squareCorr p).Nonempty := by
  simp [nonempty_Icc, hy]

theorem squareCorr_subset {p : ℝ × ℝ} (hx : p.1 ∈ Icc 0 1) (hy : 0 ≤ p.2) :
    squareCorr p ⊆ Icc 0 1 ×ˢ Icc 0 1 := by
  rw [squareCorr_apply]
  exact prod_mono (Icc_subset_Icc_right (sub_le_self _ hy)) (singleton_subset_iff.mpr hx)

theorem convex_squareCorr (p : ℝ × ℝ) : Convex ℝ (squareCorr p) := by
  simp [Convex.prod, convex_Icc, convex_singleton]

/-- The graph of `(x, y) ↦ [0, 1 - y] × {x}` over the unit square is closed. -/
theorem isClosed_graph_squareCorr :
    IsClosed {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1 ∈ Icc 0 1 ×ˢ Icc 0 1 ∧ q.2 ∈ squareCorr q.1} := by
  have hband := isClosed_closedRegionBetween (s := (Icc 0 1 ×ˢ Icc 0 1 : Set (ℝ × ℝ)))
    (f := fun _ ↦ 0) (g := fun p ↦ 1 - p.2) (isClosed_Icc.prod isClosed_Icc)
    continuousOn_const (by fun_prop)
  convert (hband.preimage (f := fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.1, q.2.1)) (by fun_prop)).inter
    (isClosed_eq continuous_snd.snd continuous_fst.fst) using 1
  ext q
  simp [and_assoc]

/-- The fixed points in the unit square form the segment from the origin to the centre. -/
theorem setOf_mem_squareCorr :
    {p ∈ (Icc 0 1 ×ˢ Icc 0 1 : Set (ℝ × ℝ)) | p ∈ squareCorr p} =
      {p | p.1 = p.2 ∧ p.1 ∈ Icc 0 (1 / 2)} := by
  ext p
  grind [squareCorr_apply]

section SingleValued

variable {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X} {h : X → X}

/-- A self-map `h` of a compact set `K` in a Hausdorff space is continuous on `K` exactly when the
single-valued correspondence `x ↦ {h x}` has a closed graph over `K`. This is the relative form of
`continuous_iff_isClosed_graph`. -/
theorem isClosed_graph_singleton_iff (hK : IsCompact K) (hm : MapsTo h K K) :
    IsClosed {p : X × X | p.1 ∈ K ∧ p.2 ∈ ({h p.1} : Set X)} ↔ ContinuousOn h K := by
  refine ⟨fun hg ↦ ?_, fun hh ↦ ?_⟩
  · have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    -- The restriction of `h` to a self-map of the compact space `K` has a closed graph.
    have hc : Continuous (hm.restrict h K K) := by
      refine continuous_of_isClosed_graph ?_
      convert hg.preimage (continuous_subtypeVal.prodMap continuous_subtypeVal) using 1
      ext ⟨x, y⟩
      simp [Function.graph, Subtype.ext_iff, eq_comm]
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtypeVal.comp hc
  · convert (hK.isClosed.prod isClosed_univ).isClosed_eq
      (hh.comp continuousOn_fst fun _ hp ↦ hp.1) continuousOn_snd using 1
    ext p
    simp [eq_comm]

end SingleValued

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Brouwer's theorem is the single-valued case of Kakutani's theorem.** For a continuous self-map
`h` of a nonempty compact convex set `K` in a real normed space, the correspondence `x ↦ {h x}`
satisfies the hypotheses of `TauCeti.kakutani_fixedPoint`, and its fixed points are those of `h`.
So `h` has a fixed point in `K`: this recovers Schauder's theorem for compact convex sets
(`TauCeti.schauderFixedPoint_compactConvex`), which in finite dimension is Brouwer's theorem.
Since Schauder's theorem is the fixed-point input of the library's proof of Kakutani's theorem,
this is a consistency check of the two statements rather than an independent proof. -/
theorem exists_isFixedPt_of_continuousOn {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) {h : E → E} (hh : ContinuousOn h K) (hm : MapsTo h K K) :
    ∃ x ∈ K, Function.IsFixedPt h x := by
  obtain ⟨x, hxK, hx⟩ := kakutani_fixedPoint (φ := fun x ↦ {h x}) hK hconv hne
    (fun _ _ ↦ singleton_nonempty _) (fun _ hx ↦ singleton_subset_iff.2 (hm hx))
    (fun _ _ ↦ convex_singleton _) ((isClosed_graph_singleton_iff hK hm).2 hh)
  exact ⟨x, hxK, (mem_singleton_iff.1 hx).symm⟩

/-- **Nonempty values are needed in Kakutani's theorem.** In every real normed space, the empty
correspondence on the compact convex set `K = {0}` has convex values in `K` and a closed graph over
`K`, but no fixed point. -/
theorem not_forall_exists_mem_self_of_forall_subset :
    ¬ ∀ (K : Set E) (φ : E → Set E), IsCompact K → Convex ℝ K → K.Nonempty →
      (∀ x ∈ K, φ x ⊆ K) → (∀ x ∈ K, Convex ℝ (φ x)) →
      IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ φ p.1} → ∃ x ∈ K, x ∈ φ x := by
  intro h
  obtain ⟨x, -, hx⟩ := h {0} (fun _ ↦ ∅) isCompact_singleton (convex_singleton 0)
    (singleton_nonempty 0) (fun _ _ ↦ empty_subset _) (fun _ _ ↦ convex_empty) (by simp)
  exact hx

/-- **A nonempty domain is needed in Kakutani's theorem.** In every real normed space, the empty
correspondence on the empty set satisfies every other hypothesis of Kakutani's theorem vacuously,
but no point of the empty set is a fixed point. -/
theorem not_forall_exists_mem_self_of_forall_nonempty :
    ¬ ∀ (K : Set E) (φ : E → Set E), IsCompact K → Convex ℝ K →
      (∀ x ∈ K, (φ x).Nonempty) → (∀ x ∈ K, φ x ⊆ K) → (∀ x ∈ K, Convex ℝ (φ x)) →
      IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ φ p.1} → ∃ x ∈ K, x ∈ φ x := by
  intro h
  obtain ⟨x, hx, -⟩ := h ∅ (fun _ ↦ ∅) isCompact_empty convex_empty (by simp) (by simp) (by simp)
    (by simp)
  exact hx

section Nontrivial

variable [Nontrivial E]

/-- **Convex values are needed in Kakutani's theorem.** In a nontrivial real normed space, for
`v ≠ 0` the correspondence on the segment `K = [0, v]` with value `{v}` at points of norm below
`‖v‖ / 2`, `{0, v}` at points of norm `‖v‖ / 2` and `{0}` at points of norm above `‖v‖ / 2` has
nonempty values in `K` and a closed graph over `K`, but no fixed point. -/
theorem not_forall_exists_mem_self_of_isClosed_graph :
    ¬ ∀ (K : Set E) (φ : E → Set E), IsCompact K → Convex ℝ K → K.Nonempty →
      (∀ x ∈ K, (φ x).Nonempty) → (∀ x ∈ K, φ x ⊆ K) →
      IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ φ p.1} → ∃ x ∈ K, x ∈ φ x := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hK : IsCompact (segment ℝ 0 v) := isCompact_segment ℝ 0 v
  obtain ⟨x, -, hx⟩ := h (segment ℝ 0 v)
    (fun x ↦ {y | y = v ∧ ‖x‖ ≤ ‖v‖ / 2 ∨ y = 0 ∧ ‖v‖ / 2 ≤ ‖x‖})
    hK (convex_segment 0 v) ⟨0, left_mem_segment ℝ 0 v⟩
    (fun x _ ↦ (le_total ‖x‖ (‖v‖ / 2)).elim (fun hx ↦ ⟨v, .inl ⟨rfl, hx⟩⟩)
      fun hx ↦ ⟨0, .inr ⟨rfl, hx⟩⟩)
    (fun _ _ y hy ↦ by
      rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [right_mem_segment ℝ 0 y, left_mem_segment ℝ 0 v])
    ((hK.isClosed.preimage continuous_fst).inter
      (((isClosed_eq continuous_snd continuous_const).inter
        (isClosed_le continuous_fst.norm continuous_const)).union
        ((isClosed_eq continuous_snd continuous_const).inter
          (isClosed_le continuous_const continuous_fst.norm))))
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · linarith
  · rw [norm_zero] at hx
    linarith

/-- **A closed graph is needed in Kakutani's theorem.** In a nontrivial real normed space, for
`v ≠ 0` the correspondence on the segment `K = [0, v]` with value `{v}` at points of norm at most
`‖v‖ / 2` and `{0}` at the other points has nonempty convex values in `K`, but no fixed point. -/
theorem not_forall_exists_mem_self_of_forall_convex :
    ¬ ∀ (K : Set E) (φ : E → Set E), IsCompact K → Convex ℝ K → K.Nonempty →
      (∀ x ∈ K, (φ x).Nonempty) → (∀ x ∈ K, φ x ⊆ K) → (∀ x ∈ K, Convex ℝ (φ x)) →
      ∃ x ∈ K, x ∈ φ x := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨x, -, hx⟩ := h (segment ℝ 0 v) (fun x ↦ {if ‖x‖ ≤ ‖v‖ / 2 then v else 0})
    (isCompact_segment ℝ 0 v) (convex_segment 0 v)
    ⟨0, left_mem_segment ℝ 0 v⟩ (fun _ _ ↦ singleton_nonempty _)
    (fun x _ ↦ singleton_subset_iff.2 <| by
      split_ifs
      exacts [right_mem_segment ℝ 0 v, left_mem_segment ℝ 0 v])
    (fun _ _ ↦ convex_singleton _)
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [mem_singleton_iff] at hx
  split_ifs at hx with hxv
  · rw [hx] at hxv
    linarith
  · rw [hx, norm_zero] at hxv
    linarith

/-- **Convexity of the domain is needed in Kakutani's theorem.** In a nontrivial real normed
space, for `v ≠ 0` the antipodal correspondence `x ↦ {-x}` maps the compact set `K = {v, -v}` to
itself, has nonempty convex values and a closed graph over `K`, but no fixed point. -/
theorem not_forall_exists_mem_self_of_isCompact :
    ¬ ∀ (K : Set E) (φ : E → Set E), IsCompact K → K.Nonempty →
      (∀ x ∈ K, (φ x).Nonempty) → (∀ x ∈ K, φ x ⊆ K) → (∀ x ∈ K, Convex ℝ (φ x)) →
      IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ φ p.1} → ∃ x ∈ K, x ∈ φ x := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hfin : ({v, -v} : Set E).Finite := toFinite _
  obtain ⟨x, hxK, hx⟩ := h {v, -v} (fun x ↦ {-x}) hfin.isCompact (insert_nonempty _ _)
    (fun _ _ ↦ singleton_nonempty _)
    (fun x hx ↦ by rcases hx with rfl | rfl <;> simp)
    (fun _ _ ↦ convex_singleton _)
    ((hfin.isClosed.preimage continuous_fst).inter (isClosed_eq continuous_snd continuous_fst.neg))
  have hx0 : x = 0 := by
    rw [mem_singleton_iff, eq_neg_iff_add_eq_zero, ← two_smul ℝ x] at hx
    exact (smul_eq_zero.1 hx).resolve_left two_ne_zero
  rcases hxK with rfl | rfl
  · exact hv hx0
  · exact hv (neg_eq_zero.1 hx0)

/-- **Compactness of the domain is needed in Kakutani's theorem.** In a nontrivial real normed
space, for `v ≠ 0` the translation `x ↦ {x + v}` of the whole space has nonempty convex values and
a closed graph, but no fixed point. -/
theorem not_forall_exists_mem_self_of_convex :
    ¬ ∀ (K : Set E) (φ : E → Set E), Convex ℝ K → K.Nonempty →
      (∀ x ∈ K, (φ x).Nonempty) → (∀ x ∈ K, φ x ⊆ K) → (∀ x ∈ K, Convex ℝ (φ x)) →
      IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ φ p.1} → ∃ x ∈ K, x ∈ φ x := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨x, -, hx⟩ := h univ (fun x ↦ {x + v}) convex_univ univ_nonempty
    (fun _ _ ↦ singleton_nonempty _) (fun _ _ ↦ subset_univ _) (fun _ _ ↦ convex_singleton _)
    ((isClosed_univ.preimage continuous_fst).inter
      (isClosed_eq continuous_snd (continuous_fst.add continuous_const)))
  exact hv (left_eq_add.1 (mem_singleton_iff.1 hx))

end Nontrivial

end TauCeti.Examples.KakutaniFixedPoint
