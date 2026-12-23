/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.WeakConvergence
public import TauCeti.Probability.GaltonWatson.KestenTree
import TauCeti.Probability.Independence.InfinitePi

/-!
# Grafting on Bienaymé–Galton–Watson trees and on Kesten's tree

Let `t` be a finite plane tree and `x` a vertex of `t`. The set `𝕋(t, x)`
(`TauCeti.LocallyFiniteTree.graftSet`) consists of the trees that agree with `t` except in the
subtree at `x`. This file computes the probability of `𝕋(t, x)` for the Bienaymé–Galton–Watson (BGW)
tree of an offspring law `ν` of mean `m`, and for Kesten's tree.

For the BGW tree, `𝕋(t, x)` prescribes the numbers of children of the vertices of `t` that do not
extend `x`, and on this event the subtree at `x` is again a BGW tree. Kesten's tree is infinite, so
on `𝕋(t, x)` its spine passes through `x`, and size biasing divides the probability by the factor
`m ^ |x|`, where `|x|` is the depth of `x`.

When `0 < m ≤ 1`, Kesten's tree has a single infinite line of descent, so the grafting criterion for
convergence in distribution applies to it: random trees converge to Kesten's tree exactly when the
probability of every given finite tree tends to `0` and, for every finite tree `t` and every leaf
`x` of `t`, the probability of `𝕋(t, x)` tends to `m ^ (-|x|)` times that for the BGW tree.

## Main statements

* `MeasureTheory.Measure.bgwLaw_setOf_mem_graftSet_and_foldl_child_mem`: on the event `𝕋(t, x)`, the
  subtree of the BGW tree at `x` is an independent BGW tree.
* `MeasureTheory.Measure.bgwLaw_graftSet`: the BGW tree lies in `𝕋(t, x)` with probability
  `∏ ν {k_u(t)}`, the product over the vertices `u` of `t` that do not extend `x`.
* `MeasureTheory.Measure.bgwLaw_singleton_graft`: the grafting formula
  `P(T = t ⊛ₓ s) = P(T ∈ 𝕋(t, x)) P(T = s)`.
* `MeasureTheory.Measure.kestenLaw_graftSet`: Kesten's tree lies in `𝕋(t, x)` with probability
  `m ^ (-|x|)` times that of the BGW tree.
* `TauCeti.tendsto_integral_kestenLaw_iff_graftSet`: the grafting criterion for convergence in
  distribution to Kesten's tree.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Bienaymé-Galton-Watson trees and their local
  limits*, arXiv:1506.05571v3, §3.1.2: (23), Lemma 3.2 and Proposition 3.3, pp. 15–16.
* I. Kortchemski, *random-trees-lean*, github.com/igor-kortchemski/random-trees-lean, commit
  2c870a62a4ce3c51a451342f7d4431b7d3a559c1, `BGW.Spine.weight_graft_eq` in
  `BGW/Spine/GenerationSizeBias.lean`, for the grafting formula at a leaf.
-/

public section

open Filter MeasureTheory TauCeti TauCeti.LocallyFiniteTree
open scoped ENNReal Topology BoundedContinuousFunction

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} {t : PlaneTree Unit} {x : List ℕ}

/-! ### The BGW tree -/

variable (ν) in
/-- The BGW tree agrees with the finite plane tree `t` at every address that does not extend `x`
with probability `∏ ν {k_u(t)}`, the product over the vertices `u` of `t` that do not extend `x`.
For a leaf `x` of `t`, only the factor `ν {0}` of `x` is missing from the probability of `t`. When
`x` is not a vertex of `t`, this is the probability of `t`. -/
theorem bgwLaw_graftSet [IsProbabilityMeasure ν] (t : PlaneTree Unit) (x : List ℕ) :
    bgwLaw ν (t.toLocallyFinite.graftSet x) =
      ∏ u ∈ t.vertices.toFinset with ¬x <+: u, ν {t.degreeAt u} := by
  have hpre : prune ⁻¹' t.toLocallyFinite.graftSet x =
      ((t.vertices.toFinset.filter fun u ↦ ¬x <+: u : Finset (List ℕ)) : Set (List ℕ)).pi
        fun u ↦ {t.degreeAt u} := by
    ext d
    simp [prune_mem_graftSet_iff, Set.mem_pi]
  rw [bgwLaw_def, map_apply measurable_prune (measurableSet_graftSet _ x), hpre,
    infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]

variable (ν) in
/-- The branching property at a vertex, for a measurable set of subtrees. -/
private theorem bgwLaw_setOf_mem_graftSet_and_foldl_child_mem_of_measurableSet
    [IsProbabilityMeasure ν] (hx : x ∈ t.vertices)
    {A : Set LocallyFiniteTree} (hA : MeasurableSet A) :
    bgwLaw ν {T | T ∈ t.toLocallyFinite.graftSet x ∧ x.foldl child T ∈ A} =
      bgwLaw ν (t.toLocallyFinite.graftSet x) * bgwLaw ν A := by
  let V := {u ∈ t.vertices.toFinset | ¬x <+: u}
  -- `B` prescribes the field at the vertices in `V`.
  let B : Set (V → ℕ) := {y | ∀ u, y u = t.degreeAt u}
  have hB : MeasurableSet B := .of_discrete
  have hgraft (d : List ℕ → ℕ) :
      prune d ∈ t.toLocallyFinite.graftSet x ↔ (fun u : V ↦ d u) ∈ B := by
    simp [prune_mem_graftSet_iff, B, V]
  have hsub {d : List ℕ → ℕ} (hd : prune d ∈ t.toLocallyFinite.graftSet x) :
      x.foldl child (prune d) = prune fun v ↦ d (x ++ v) :=
    foldl_child_prune (isVertex_prune.1
      ((isVertex_iff_of_mem_graftSet hd).2 (PlaneTree.isVertex_toLocallyFinite.2 hx)))
  have hpre : prune ⁻¹' {T | T ∈ t.toLocallyFinite.graftSet x ∧ x.foldl child T ∈ A} =
      (fun d ↦ (fun u : V ↦ d u, fun v ↦ d (x ++ v))) ⁻¹' (B ×ˢ (prune ⁻¹' A)) := by
    ext d
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, ← hgraft]
    exact and_congr_right fun hd ↦ by rw [hsub hd]
  have hmeas : MeasurableSet {T | T ∈ t.toLocallyFinite.graftSet x ∧ x.foldl child T ∈ A} :=
    (measurableSet_graftSet _ x).inter (x.measurable_foldl_child hA)
  -- The addresses in `V` do not extend `x`.
  have hdisj : Disjoint (Set.range (Subtype.val : V → List ℕ)) (Set.range (x ++ ·)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact (Finset.mem_filter.1 u.property).2 ⟨v, hv⟩
  calc bgwLaw ν {T | T ∈ t.toLocallyFinite.graftSet x ∧ x.foldl child T ∈ A}
    _ = (infinitePi fun _ : List ℕ ↦ ν).map (fun d ↦ (fun u : V ↦ d u, fun v ↦ d (x ++ v)))
          (B ×ˢ (prune ⁻¹' A)) := by
      rw [bgwLaw_def, map_apply measurable_prune hmeas, hpre,
        map_apply (by fun_prop) (hB.prod (measurable_prune hA))]
    _ = (infinitePi fun _ : List ℕ ↦ ν).map (fun d (u : V) ↦ d u) B *
          (infinitePi fun _ : List ℕ ↦ ν) (prune ⁻¹' A) := by
      rw [Probability.infinitePi_map_pair_comp (fun _ ↦ ν) (List.append_right_injective x) hdisj,
        prod_prod]
    _ = bgwLaw ν (t.toLocallyFinite.graftSet x) * bgwLaw ν A := by
      rw [map_apply (by fun_prop) hB, bgwLaw_def, map_apply measurable_prune hA,
        map_apply measurable_prune (measurableSet_graftSet _ x)]
      congr 2
      exact (Set.ext hgraft).symm

variable (ν) in
/-- **The branching property at a vertex.** Let `x` be a vertex of the finite plane tree `t`. The
event that the BGW tree agrees with `t` off the subtree at `x` and the event that its subtree at `x`
lies in `A` have as joint probability the probability of the first event times the probability that
a BGW tree lies in `A`. The set `A` need not be measurable. -/
theorem bgwLaw_setOf_mem_graftSet_and_foldl_child_mem (hx : x ∈ t.vertices)
    (A : Set LocallyFiniteTree) :
    bgwLaw ν {T | T ∈ t.toLocallyFinite.graftSet x ∧ x.foldl child T ∈ A} =
      bgwLaw ν (t.toLocallyFinite.graftSet x) * bgwLaw ν A := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [bgwLaw_of_not_isProbabilityMeasure hν]
  have hx' := PlaneTree.isVertex_toLocallyFinite.2 hx
  have hemb := measurableEmbedding_graft hx'
  -- both sides are values at `A` of measures that agree on measurable sets
  have h : (bgwLaw ν).comap (t.toLocallyFinite.graft x) =
      bgwLaw ν (t.toLocallyFinite.graftSet x) • bgwLaw ν := by
    ext B hB
    rw [hemb.comap_apply, image_graft_eq hx',
      bgwLaw_setOf_mem_graftSet_and_foldl_child_mem_of_measurableSet ν hx hB, smul_apply,
      smul_eq_mul]
  rw [← image_graft_eq hx', ← hemb.comap_apply, h, smul_apply, smul_eq_mul]

variable (ν) in
/-- **The grafting formula.** The BGW tree is the finite plane tree obtained from `t` by grafting
`s` at the vertex `x` with probability `P(T ∈ 𝕋(t, x)) P(T = s)`. When `x` is a leaf of `t` and `s`
is the one-vertex tree, this reads `P(T = t) = P(T ∈ 𝕋(t, x)) ν {0}`. -/
theorem bgwLaw_singleton_graft (hx : x ∈ t.vertices) (s : PlaneTree Unit) :
    bgwLaw ν {(t.graft x s).toLocallyFinite} =
      bgwLaw ν (t.toLocallyFinite.graftSet x) * bgwLaw ν {s.toLocallyFinite} := by
  rw [← bgwLaw_setOf_mem_graftSet_and_foldl_child_mem ν hx,
    ← image_graft_eq (PlaneTree.isVertex_toLocallyFinite.2 hx), Set.image_singleton,
    PlaneTree.toLocallyFinite_graft]

/-! ### Kesten's tree -/

/-- **The grafting form of size biasing** (Abraham–Delmas, Lemma 3.2). Let `x` be a vertex of the
finite plane tree `t`. Kesten's tree agrees with `t` off the subtree at `x` with probability
`m ^ (-|x|)` times that of the BGW tree, where `|x|` is the depth of `x`. The mean `m` must lie in
`(0, ∞)`: otherwise `kestenLaw ν` is zero, while the right-hand side is `1` for `x = []`. -/
theorem kestenLaw_graftSet (hm : offspringMean ν ≠ 0) (hm' : offspringMean ν ≠ ∞)
    (hx : x ∈ t.vertices) :
    kestenLaw ν (t.toLocallyFinite.graftSet x) =
      bgwLaw ν (t.toLocallyFinite.graftSet x) / offspringMean ν ^ x.length := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [bgwLaw_of_not_isProbabilityMeasure hν, kestenLaw_of_not_isProbabilityMeasure hν]
  have hfin := t.isFinite_toLocallyFinite.finite_setOf_isVertex_not_prefix x
  have hS (u : List ℕ) (hu : u ∈ t.vertices.toFinset.filter fun u ↦ ¬x <+: u) : ¬x <+: u :=
    (Finset.mem_filter.1 hu).2
  have hv : ∀ i < x.length, x.take i ∈ t.vertices.toFinset.filter fun u ↦ ¬x <+: u := fun i hi ↦
    Finset.mem_filter.2 ⟨List.mem_toFinset.2 (PlaneTree.take_mem_vertices hx i),
      fun h ↦ h.length_le.not_gt (by simpa using hi)⟩
  have hmeas : Measurable fun y : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ↦ prune (spinalDegrees y.1 y.2) := by
    fun_prop
  rw [bgwLaw_graftSet ν t x, ← spinalLaw_setOf_forall_eq_and_spineAddress_eq hm hm'
    (PlaneTree.isAddress_degreeAt.2 hx) hv hS, kestenLaw_def,
    map_apply hmeas (measurableSet_graftSet _ x)]
  refine measure_congr ?_
  -- on the event, the spine is a ray of a tree with finitely many vertices off the subtree at `x`
  filter_upwards [ae_isVertex_spineAddress_spinalLaw ν] with y hy
  have hiff : prune (spinalDegrees y.1 y.2) ∈ t.toLocallyFinite.graftSet x ↔
      ∀ u ∈ t.vertices.toFinset.filter fun u ↦ ¬x <+: u,
        spinalDegrees y.1 y.2 u = t.degreeAt u := by
    simp [prune_mem_graftSet_iff]
  refine hiff.trans (and_iff_left_of_imp fun h ↦ ?_).symm
  have hmem := mem_graftSet_iff.1 (hiff.2 h)
  refine (isRay_spineAddress_iff.2 hy).apply_length_eq (hfin.subset fun u hu ↦ ?_)
  exact ⟨(isVertex_iff_of_forall_val_eq (fun v _ ↦ hmem v) hu.2).1 hu.1, hu.2⟩

end MeasureTheory.Measure

namespace TauCeti

open Measure

/-- **The grafting criterion for convergence to Kesten's tree.** Let `ν` be an offspring law of mean
`m ∈ (0, 1]`. Probability laws `μ i` on locally finite plane trees converge in distribution to
Kesten's tree of `ν` exactly when the mass of every finite tree tends to `0` and, for every finite
plane tree `t` and every leaf `x` of `t`, the mass of the set `𝕋(t, x)` of the trees obtained by
grafting a tree on `t` at `x` tends to `m ^ (-|x|)` times its probability for the BGW tree. -/
theorem tendsto_integral_kestenLaw_iff_graftSet {ν : Measure ℕ}
    (hm : offspringMean ν ≠ 0) (hm' : offspringMean ν ≤ 1) {ι : Type*} {l : Filter ι}
    (μ : ι → Measure LocallyFiniteTree)
    [∀ i, IsProbabilityMeasure (μ i)] :
    (∀ g : LocallyFiniteTree →ᵇ ℝ,
        Tendsto (fun i ↦ ∫ T, g T ∂(μ i)) l (𝓝 (∫ T, g T ∂kestenLaw ν))) ↔
      (∀ t : PlaneTree Unit, Tendsto (fun i ↦ μ i {t.toLocallyFinite}) l (𝓝 0)) ∧
      ∀ t : PlaneTree Unit, ∀ x ∈ t.vertices, t.degreeAt x = 0 →
        Tendsto (fun i ↦ μ i (t.toLocallyFinite.graftSet x)) l
          (𝓝 (bgwLaw ν (t.toLocallyFinite.graftSet x) / offspringMean ν ^ x.length)) := by
  have hm'' : offspringMean ν ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hm'
  have hzero (t : PlaneTree Unit) : kestenLaw ν {t.toLocallyFinite} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.2 (by simp))
      (ae_iff.1 (ae_not_isFinite_kestenLaw ν))
  rw [tendsto_integral_iff_graftSet μ (kestenLaw ν) ((ae_existsUnique_isRay_kestenLaw hm').mono
    fun T hT ↦ subsingleton_setOf_isRay_iff.2 (.inr hT))]
  simp only [hzero]
  refine and_congr_right fun _ ↦ forall₃_congr fun t x hx ↦ ?_
  rw [kestenLaw_graftSet hm hm'' hx]

end TauCeti
