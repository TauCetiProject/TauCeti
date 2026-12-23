/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Combinatorics.Tree.Plane.Graft
public import TauCeti.Probability.GaltonWatson.Tree
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# The branching property of the Bienaymé–Galton–Watson tree at a generation and at a vertex

Let `ν` be an offspring law and let `T` be the Bienaymé–Galton–Watson (BGW) tree of law
`MeasureTheory.Measure.bgwLaw ν`. Its truncation at height `n` records the first `n` generations.
This file proves that, given this truncation, the subtrees of `T` rooted at the vertices of depth
`n` are independent BGW trees with the same offspring law. The subtree at the address `u` is
`u.foldl child T`, the descent from the root along the letters of `u`.

The events "generation `h + n` is empty" and "generation `h + n` is not empty" are read off the
subtrees at generation `h`. Their joint probabilities with a truncation at height `h` follow, and
so does the measure of that truncation conditioned on survival up to generation `h + n`. When
survival up to generation `h + n` has positive probability for every `n`, these are conditional
probabilities, and their limits as `n → ∞` give the local limit of the BGW tree conditioned to
survive for a long time. When survival has probability zero, conditioning on it gives the zero
measure, and the formula still holds, with both sides equal to `0`.

The branching property also holds at a single vertex `x` of a finite plane tree `t`. The set
`𝕋(t, x)` (`TauCeti.LocallyFiniteTree.graftSet`) consists of the trees that agree with `t` except in
the subtree at `x`. For the BGW tree, the event `𝕋(t, x)` prescribes the numbers of children of the
vertices of `t` that do not extend `x`, and on this event the subtree at `x` is an independent BGW
tree.

## Main statements

* `MeasureTheory.Measure.map_foldl_child_restrict_setOf_truncate_eq_bgwLaw`: on the event that the
  truncation at height `n` is `t`, the family of subtrees at the vertices of `t` of depth `n` has
  as law the probability of this event times a product of copies of `bgwLaw ν`.
* `MeasureTheory.Measure.map_foldl_child_cond_setOf_truncate_eq_bgwLaw`: the same statement for the
  conditioned law.
* `MeasureTheory.Measure.bgwLaw_setOf_truncate_eq_and_forall_mem`: the resulting product formula
  for events on the individual subtrees.
* `MeasureTheory.Measure.bgwLaw_setOf_truncate_eq_and_generationSize_add_ne_zero` and
  `MeasureTheory.Measure.cond_generationSize_ne_zero_bgwLaw_truncate`: a truncation together with,
  and given, survival up to a later generation.
* `MeasureTheory.Measure.bgwLaw_graftSet`: the BGW tree lies in `𝕋(t, x)` with probability
  `∏ ν {k_u(t)}`, the product over the vertices `u` of `t` that do not extend `x`.
* `MeasureTheory.Measure.bgwLaw_setOf_mem_graftSet_and_foldl_child_mem`: on the event `𝕋(t, x)`, the
  subtree of the BGW tree at `x` is an independent BGW tree.
* `MeasureTheory.Measure.bgwLaw_singleton_graft`: the grafting formula
  `P(T = t ⊛ₓ s) = P(T ∈ 𝕋(t, x)) P(T = s)`.

## References

* J. Neveu, *Arbres et processus de Galton–Watson*, Ann. Inst. H. Poincaré Probab. Statist. 22
  (1986), 199–207, §3, Proposition, p. 202.
* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, §2.2 and §3.1; for grafting, version 3 (*An introduction to
  Bienaymé-Galton-Watson trees and their local limits*), §3.1.2, (23), pp. 15–16.
* H. Kesten, *Subdiffusive behavior of random walk on a random cluster*, Ann. Inst. H. Poincaré
  Probab. Statist. 22 (1986), 425–487, Lemma (1.14), for the truncation given survival.
* I. Kortchemski, *random-trees-lean*, github.com/igor-kortchemski/random-trees-lean, commit
  2c870a62a4ce3c51a451342f7d4431b7d3a559c1, `BGW.Spine.weight_graft_eq` in
  `BGW/Spine/GenerationSizeBias.lean`, for the grafting formula at a leaf.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

open TauCeti TauCeti.LocallyFiniteTree

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- **The branching property at generation `n`, on events.** The probability that the truncation
of the BGW tree at height `n` is `t` and that the family of subtrees at the vertices of `t` of
depth `n` lies in `S` is the product of the probability of the first event and of the probability
of `S` for a family of independent BGW trees. -/
theorem bgwLaw_setOf_truncate_eq_and_mem (n : ℕ) (t : PlaneTree Unit)
    {S : Set ({u ∈ t.vertices.toFinset | u.length = n} → LocallyFiniteTree)}
    (hS : MeasurableSet S) :
    bgwLaw ν {T | T.truncate n = t ∧ (fun u ↦ u.val.foldl child T) ∈ S} =
      bgwLaw ν {T | T.truncate n = t} * Measure.pi (fun _ ↦ bgwLaw ν) S := by
  by_cases ht : t.height ≤ n
  swap
  · have h (T : LocallyFiniteTree) : T.truncate n ≠ t := fun h ↦ ht (h ▸ height_truncate_le n T)
    simp [h]
  let G := {u ∈ t.vertices.toFinset | u.length = n}
  let V := {u ∈ t.vertices.toFinset | u.length < n}
  -- `A` is the truncation event on the field at `V`, and `H` prunes the fields of the subtrees.
  let A : Set (V → ℕ) := {x | ∀ u, x u = t.degreeAt u}
  let H : (G → List ℕ → ℕ) → G → LocallyFiniteTree := fun x u ↦ prune (x u)
  have hH : Measurable H := by fun_prop
  have hA : MeasurableSet A := .of_discrete
  have htrunc (d : List ℕ → ℕ) : (prune d).truncate n = t ↔ (fun u : V ↦ d u) ∈ A := by
    simp [truncate_prune_eq_iff, ht, A, V]
  have hsub {d : List ℕ → ℕ} (hd : (prune d).truncate n = t) :
      (fun u : G ↦ u.val.foldl child (prune d)) = H fun u v ↦ d (u ++ v) := by
    funext u
    have hu := List.mem_toFinset.1 (Finset.mem_filter.1 u.property).1
    rw [← hd, mem_vertices_truncate, isVertex_prune] at hu
    exact foldl_child_prune hu.1
  have hE : MeasurableSet {T : LocallyFiniteTree | T.truncate n = t} :=
    (isClopen_setOf_truncate_eq n t).isClosed.measurableSet
  have hpre : prune ⁻¹' {T | T.truncate n = t ∧ (fun u : G ↦ u.val.foldl child T) ∈ S} =
      (fun d ↦ (fun u : V ↦ d u, fun (u : G) (v : List ℕ) ↦ d (u ++ v))) ⁻¹'
        (A ×ˢ (H ⁻¹' S)) := by
    ext d
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, ← htrunc]
    exact and_congr_right fun hd ↦ by rw [hsub hd]
  have hF : Measurable fun (T : LocallyFiniteTree) (u : G) ↦ u.val.foldl child T := by fun_prop
  have hES : MeasurableSet {T | T.truncate n = t ∧ (fun u : G ↦ u.val.foldl child T) ∈ S} :=
    hE.inter (hF hS)
  -- The addresses in `G` have the same length, and those in `V` are shorter.
  have hG (u : G) : u.val.length = n := (Finset.mem_filter.1 u.property).2
  have hprefix (u u' : G) (h : u.val <+: u'.val) : u = u' :=
    Subtype.ext (h.eq_of_length ((hG u).trans (hG u').symm))
  have hV (u : V) (u' : G) (h : u'.val <+: u.val) : False :=
    ((Finset.mem_filter.1 u.property).2.trans_eq (hG u').symm).not_ge h.length_le
  calc bgwLaw ν {T | T.truncate n = t ∧ (fun u : G ↦ u.val.foldl child T) ∈ S}
    _ = (infinitePi fun _ : List ℕ ↦ ν).map
          (fun d ↦ (fun u : V ↦ d u, fun (u : G) (v : List ℕ) ↦ d (u ++ v))) (A ×ˢ (H ⁻¹' S)) := by
      rw [bgwLaw_def, map_apply measurable_prune hES, hpre,
        map_apply (by fun_prop) (hA.prod (hH hS))]
    _ = (infinitePi fun _ : List ℕ ↦ ν).map (fun d (u : V) ↦ d u) A *
          (infinitePi fun _ : G ↦ infinitePi fun _ : List ℕ ↦ ν) (H ⁻¹' S) := by
      rw [infinitePi_map_pair_append (fun _ ↦ ν) hprefix hV, prod_prod]
    _ = bgwLaw ν {T | T.truncate n = t} * Measure.pi (fun _ : G ↦ bgwLaw ν) S := by
      congr 1
      · rw [map_apply (by fun_prop) hA, bgwLaw_def, map_apply measurable_prune hE]
        exact congrArg _ (Set.ext htrunc).symm
      · rw [← map_apply hH hS, infinitePi_map_pi _ fun _ ↦ measurable_prune, infinitePi_eq_pi]
        simp only [bgwLaw_def]

/-- **The branching property at generation `n`** (Neveu, Proposition). On the event that the
truncation of the BGW tree at height `n` is `t`, the subtrees at the vertices of `t` of depth `n`
are independent BGW trees: the image of the restricted law is the probability of the event times a
product of copies of the BGW law. -/
theorem map_foldl_child_restrict_setOf_truncate_eq_bgwLaw (n : ℕ) (t : PlaneTree Unit) :
    ((bgwLaw ν).restrict {T | T.truncate n = t}).map
        (fun T (u : {u ∈ t.vertices.toFinset | u.length = n}) ↦ u.val.foldl child T) =
      bgwLaw ν {T | T.truncate n = t} • Measure.pi fun _ ↦ bgwLaw ν := by
  have hsub : Measurable fun (T : LocallyFiniteTree)
      (u : {u ∈ t.vertices.toFinset | u.length = n}) ↦ u.val.foldl child T := by fun_prop
  refine (map_restrict_eq_smul_iff hsub).mpr fun S hS ↦ ?_
  rw [← bgwLaw_setOf_truncate_eq_and_mem ν n t hS]
  congr 1
  ext T
  simp [and_comm]

/-- **The branching property at generation `n`, conditional form.** Given that the truncation of
the BGW tree at height `n` is `t`, an event of positive probability, the subtrees at the vertices
of `t` of depth `n` are independent BGW trees. -/
theorem map_foldl_child_cond_setOf_truncate_eq_bgwLaw {n : ℕ} {t : PlaneTree Unit}
    (ht : bgwLaw ν {T | T.truncate n = t} ≠ 0) :
    ((bgwLaw ν)[|{T | T.truncate n = t}]).map
        (fun T (u : {u ∈ t.vertices.toFinset | u.length = n}) ↦ u.val.foldl child T) =
      Measure.pi fun _ ↦ bgwLaw ν := by
  have h : HasLaw (fun T (u : {u ∈ t.vertices.toFinset | u.length = n}) ↦ u.val.foldl child T)
      (bgwLaw ν {T | T.truncate n = t} • Measure.pi fun _ ↦ bgwLaw ν)
      ((bgwLaw ν).restrict {T | T.truncate n = t}) :=
    ⟨by fun_prop, map_foldl_child_restrict_setOf_truncate_eq_bgwLaw ν n t⟩
  exact (h.cond_of_restrict ht (measure_ne_top _ _)).map_eq

/-- The probability that the truncation of the BGW tree at height `n` is `t` and that, for every
vertex `u` of `t` of depth `n`, the subtree at `u` lies in `A u`. Only the sets `A u` at these
vertices need to be measurable. -/
theorem bgwLaw_setOf_truncate_eq_and_forall_mem (n : ℕ) (t : PlaneTree Unit)
    {A : List ℕ → Set LocallyFiniteTree}
    (hA : ∀ u ∈ t.vertices, u.length = n → MeasurableSet (A u)) :
    bgwLaw ν {T | T.truncate n = t ∧
        ∀ u ∈ t.vertices, u.length = n → u.foldl child T ∈ A u} =
      bgwLaw ν {T | T.truncate n = t} *
        ∏ u ∈ t.vertices.toFinset with u.length = n, bgwLaw ν (A u) := by
  have h := bgwLaw_setOf_truncate_eq_and_mem ν n t
    (MeasurableSet.univ_pi fun u : {u ∈ t.vertices.toFinset | u.length = n} ↦ by
      have hu := Finset.mem_filter.1 u.property
      exact hA u (List.mem_toFinset.1 hu.1) hu.2)
  rw [pi_pi, Finset.prod_coe_sort _ fun u ↦ bgwLaw ν (A u)] at h
  rw [← h]
  congr 1
  ext T
  simp

/-! ### Survival up to a later generation -/

/-- The truncation of the BGW tree at height `h` is `t` and generation `h + n` is empty: each of
the `Z_h(t)` independent subtrees at depth `h` must have an empty generation `n`. -/
theorem bgwLaw_setOf_truncate_eq_and_generationSize_add_eq_zero (h n : ℕ) (t : PlaneTree Unit) :
    bgwLaw ν {T | T.truncate h = t ∧ T.generationSize (h + n) = 0} =
      bgwLaw ν {T | T.truncate h = t} *
        bgwLaw ν {T | T.generationSize n = 0} ^ t.generationSize h := by
  have hset : {T : LocallyFiniteTree | T.truncate h = t ∧ T.generationSize (h + n) = 0} =
      {T | T.truncate h = t ∧ ∀ u ∈ t.vertices, u.length = h →
        u.foldl child T ∈ {T | T.generationSize n = 0}} := by
    ext T
    refine and_congr_right ?_
    rintro rfl
    simp only [generationSize_add_eq_zero_iff, mem_vertices_truncate, Set.mem_ofPred_eq]
    exact ⟨fun H u hu ↦ H u hu.1, fun H u hu hl ↦ H u ⟨hu, hl.le⟩ hl⟩
  have hzero : MeasurableSet {T : LocallyFiniteTree | T.generationSize n = 0} :=
    measurable_generationSize n (measurableSet_singleton 0)
  rw [hset, bgwLaw_setOf_truncate_eq_and_forall_mem ν h t fun _ _ _ ↦ hzero, Finset.prod_const,
    t.nodup_vertices.card_eq_countP, PlaneTree.generationSize_eq_countP]

/-- The truncation of the BGW tree at height `h` is `t` and generation `h + n` is not empty: at
least one of the `Z_h(t)` independent subtrees at depth `h` survives up to its generation `n`. -/
theorem bgwLaw_setOf_truncate_eq_and_generationSize_add_ne_zero (h n : ℕ) (t : PlaneTree Unit) :
    bgwLaw ν {T | T.truncate h = t ∧ T.generationSize (h + n) ≠ 0} =
      bgwLaw ν {T | T.truncate h = t} *
        (1 - (1 - bgwLaw ν {T | T.generationSize n ≠ 0}) ^ t.generationSize h) := by
  have hzero (m : ℕ) : MeasurableSet {T : LocallyFiniteTree | T.generationSize m = 0} :=
    measurable_generationSize m (measurableSet_singleton 0)
  have hcompl : 1 - bgwLaw ν {T | T.generationSize n ≠ 0} =
      bgwLaw ν {T | T.generationSize n = 0} := by
    simpa [Set.compl_ofPred] using (prob_compl_eq_one_sub (μ := bgwLaw ν) (hzero n).compl).symm
  -- Survival is the complement of extinction inside the truncation event.
  have hsurv := ENNReal.eq_sub_of_add_eq (measure_ne_top _ _)
    (measure_sdiff_add_inter (μ := bgwLaw ν) {T | T.truncate h = t} (hzero (h + n)))
  calc bgwLaw ν {T | T.truncate h = t ∧ T.generationSize (h + n) ≠ 0}
    _ = bgwLaw ν {T | T.truncate h = t} -
        bgwLaw ν {T | T.truncate h = t ∧ T.generationSize (h + n) = 0} := hsurv
    _ = _ := by
      rw [bgwLaw_setOf_truncate_eq_and_generationSize_add_eq_zero, hcompl,
        ENNReal.mul_sub fun _ _ ↦ measure_ne_top _ _, mul_one]

/-- **The truncation of the BGW tree given survival.** With `q n` the probability that generation
`n` is not empty, the truncation at height `h`, given that generation `h + n` is not empty, is `t`
with probability `P(truncate h T = t) * (1 - (1 - q n) ^ Z_h(t)) / q (h + n)`. This is a conditional
probability when `q (h + n)` is positive. When `q (h + n) = 0`, conditioning gives the zero measure,
and the formula still holds: both sides are `0`. -/
theorem cond_generationSize_ne_zero_bgwLaw_truncate (h n : ℕ) (t : PlaneTree Unit) :
    (bgwLaw ν)[{T | T.truncate h = t} | {T | T.generationSize (h + n) ≠ 0}] =
      bgwLaw ν {T | T.truncate h = t} *
        (1 - (1 - bgwLaw ν {T | T.generationSize n ≠ 0}) ^ t.generationSize h) /
          bgwLaw ν {T | T.generationSize (h + n) ≠ 0} := by
  have hne : MeasurableSet {T : LocallyFiniteTree | T.generationSize (h + n) ≠ 0} :=
    (measurable_generationSize (h + n) (measurableSet_singleton 0)).compl
  rw [cond_apply hne, Set.inter_comm, ENNReal.div_eq_inv_mul,
    ← bgwLaw_setOf_truncate_eq_and_generationSize_add_ne_zero, Set.ofPred_and]

/-! ### Grafting at a vertex -/

/-- The BGW tree agrees with the finite plane tree `t` at every address that does not extend `x`
with probability `∏ ν {k_u(t)}`, the product over the vertices `u` of `t` that do not extend `x`.
For a leaf `x` of `t`, only the factor `ν {0}` of `x` is missing from the probability of `t`. When
`x` is not a vertex of `t`, this is the probability of `t`. -/
theorem bgwLaw_graftSet (t : PlaneTree Unit) (x : List ℕ) :
    bgwLaw ν (t.toLocallyFinite.graftSet x) =
      ∏ u ∈ t.vertices.toFinset with ¬x <+: u, ν {t.degreeAt u} := by
  have hpre : prune ⁻¹' t.toLocallyFinite.graftSet x =
      ((t.vertices.toFinset.filter fun u ↦ ¬x <+: u : Finset (List ℕ)) : Set (List ℕ)).pi
        fun u ↦ {t.degreeAt u} := by
    ext d
    simp [prune_mem_graftSet_iff, Set.mem_pi]
  rw [bgwLaw_def, map_apply measurable_prune (measurableSet_graftSet _ x), hpre,
    infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]

variable {t : PlaneTree Unit} {x : List ℕ}

omit [IsProbabilityMeasure ν] in
/-- The branching property at a vertex `x` of `t`, as an identity of measures: the inverse image of
the BGW law under grafting on `t` at `x` is the BGW law times the probability of `𝕋(t, x)`. -/
private theorem comap_graft_bgwLaw (hx : x ∈ t.vertices) :
    (bgwLaw ν).comap (t.toLocallyFinite.graft x) =
      bgwLaw ν (t.toLocallyFinite.graftSet x) • bgwLaw ν := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [bgwLaw_of_not_isProbabilityMeasure hν]
  have hx' := PlaneTree.isVertex_toLocallyFinite.2 hx
  have hemb := measurableEmbedding_graft hx'
  ext A hA
  let V := {u ∈ t.vertices.toFinset | ¬x <+: u}
  -- `B` prescribes the field at the vertices in `V`.
  let B : Set (V → ℕ) := {y | ∀ u, y u = t.degreeAt u}
  have hB : MeasurableSet B := .of_discrete
  have hgraft (d : List ℕ → ℕ) :
      prune d ∈ t.toLocallyFinite.graftSet x ↔ (fun u : V ↦ d u) ∈ B := by
    simp [prune_mem_graftSet_iff, B, V]
  have hpre : prune ⁻¹' (t.toLocallyFinite.graft x '' A) =
      (fun d ↦ (fun u : V ↦ d u, fun v ↦ d (x ++ v))) ⁻¹' (B ×ˢ (prune ⁻¹' A)) := by
    ext d
    simp only [image_graft_eq hx', Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, ← hgraft]
    exact and_congr_right fun hd ↦ by
      rw [foldl_child_prune (isVertex_prune.1 ((isVertex_iff_of_mem_graftSet hd).2 hx'))]
  -- The addresses in `V` do not extend `x`.
  have hdisj : Disjoint (Set.range (Subtype.val : V → List ℕ)) (Set.range (x ++ ·)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact (Finset.mem_filter.1 u.property).2 ⟨v, hv⟩
  calc (bgwLaw ν).comap (t.toLocallyFinite.graft x) A
    _ = (infinitePi fun _ : List ℕ ↦ ν).map (fun d ↦ (fun u : V ↦ d u, fun v ↦ d (x ++ v)))
          (B ×ˢ (prune ⁻¹' A)) := by
      rw [hemb.comap_apply, bgwLaw_def, map_apply measurable_prune (hemb.measurableSet_image' hA),
        hpre, map_apply (by fun_prop) (hB.prod (measurable_prune hA))]
    _ = (infinitePi fun _ : List ℕ ↦ ν).map (fun d (u : V) ↦ d u) B *
          (infinitePi fun _ : List ℕ ↦ ν) (prune ⁻¹' A) := by
      rw [infinitePi_map_pair_comp (fun _ ↦ ν) (List.append_right_injective x) hdisj, prod_prod]
    _ = bgwLaw ν (t.toLocallyFinite.graftSet x) * bgwLaw ν A := by
      rw [map_apply (by fun_prop) hB, bgwLaw_def, map_apply measurable_prune hA,
        map_apply measurable_prune (measurableSet_graftSet _ x)]
      congr 2
      exact (Set.ext hgraft).symm

omit [IsProbabilityMeasure ν] in
/-- **The branching property at a vertex.** Let `x` be a vertex of the finite plane tree `t`. The
event that the BGW tree agrees with `t` off the subtree at `x` and the event that its subtree at `x`
lies in `A` have as joint probability the probability of the first event times the probability that
a BGW tree lies in `A`. The set `A` need not be measurable. -/
theorem bgwLaw_setOf_mem_graftSet_and_foldl_child_mem (hx : x ∈ t.vertices)
    (A : Set LocallyFiniteTree) :
    bgwLaw ν {T | T ∈ t.toLocallyFinite.graftSet x ∧ x.foldl child T ∈ A} =
      bgwLaw ν (t.toLocallyFinite.graftSet x) * bgwLaw ν A := by
  have hx' := PlaneTree.isVertex_toLocallyFinite.2 hx
  rw [← image_graft_eq hx', ← (measurableEmbedding_graft hx').comap_apply, comap_graft_bgwLaw ν hx,
    smul_apply, smul_eq_mul]

omit [IsProbabilityMeasure ν] in
/-- **The grafting formula.** The BGW tree is the finite plane tree obtained from `t` by grafting
`s` at the vertex `x` with probability `P(T ∈ 𝕋(t, x)) P(T = s)`. When `x` is a leaf of `t` and `s`
is the one-vertex tree, this reads `P(T = t) = P(T ∈ 𝕋(t, x)) ν {0}`. -/
theorem bgwLaw_singleton_graft (hx : x ∈ t.vertices) (s : PlaneTree Unit) :
    bgwLaw ν {(t.graft x s).toLocallyFinite} =
      bgwLaw ν (t.toLocallyFinite.graftSet x) * bgwLaw ν {s.toLocallyFinite} := by
  rw [← bgwLaw_setOf_mem_graftSet_and_foldl_child_mem ν hx,
    ← image_graft_eq (PlaneTree.isVertex_toLocallyFinite.2 hx), Set.image_singleton,
    PlaneTree.toLocallyFinite_graft]

end MeasureTheory.Measure
