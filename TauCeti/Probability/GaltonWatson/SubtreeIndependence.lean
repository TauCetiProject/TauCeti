/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.GaltonWatson.Tree
import TauCeti.Probability.Independence.InfinitePi

/-!
# The branching property of the Bienaymé–Galton–Watson tree at a fixed generation

Let `ν` be an offspring law and let `T` be the Bienaymé–Galton–Watson (BGW) tree of law
`MeasureTheory.Measure.bgwLaw ν`. Its truncation at height `n` records the first `n` generations.
This file proves that, given this truncation, the subtrees of `T` rooted at the vertices of depth
`n` are independent BGW trees with the same offspring law. The subtree at the address `u` is
`u.foldl child T`, the descent from the root along the letters of `u`.

The events "generation `h + n` is empty" and "generation `h + n` is not empty" are read off the
subtrees at generation `h`. Their joint probabilities with a truncation at height `h` follow, and
so does the law of that truncation conditioned on survival up to generation `h + n`. These are the
probabilities whose limits as `n → ∞` give the local limit of the BGW tree conditioned to survive
for a long time.

## Main statements

* `MeasureTheory.Measure.map_restrict_truncate_bgwLaw`: on the event that the truncation at height
  `n` is `t`, the family of subtrees at the vertices of `t` of depth `n` has as law the probability
  of this event times a product of copies of `bgwLaw ν`.
* `MeasureTheory.Measure.map_cond_truncate_bgwLaw`: the same statement for the conditioned law.
* `MeasureTheory.Measure.bgwLaw_setOf_truncate_eq_and_forall_mem`: the resulting product formula
  for events on the individual subtrees.
* `MeasureTheory.Measure.bgwLaw_setOf_truncate_eq_and_generationSize_add_ne_zero` and
  `MeasureTheory.Measure.cond_generationSize_ne_zero_bgwLaw_truncate`: a truncation together with,
  and given, survival up to a later generation.

## References

* J. Neveu, *Arbres et processus de Galton–Watson*, Ann. Inst. H. Poincaré Probab. Statist. 22
  (1986), 199–207, §3, Proposition, p. 202.
* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, §2.2 and §3.1.
* H. Kesten, *Subdiffusive behavior of random walk on a random cluster*, Ann. Inst. H. Poincaré
  Probab. Statist. 22 (1986), 425–487, Lemma (1.14), for the truncation given survival.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

open TauCeti TauCeti.LocallyFiniteTree

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- The offspring field read at a finite set `V` of addresses of length less than `n` is
independent of the fields `v ↦ d (u ++ v)` of the subtrees at the addresses `u ∈ G` of length `n`,
and these are independent copies of the whole field. -/
private theorem map_offspringField_restrict_subtrees {n : ℕ} {V G : Finset (List ℕ)}
    (hV : ∀ u ∈ V, u.length < n) (hG : ∀ u ∈ G, u.length = n) :
    (infinitePi fun _ : List ℕ ↦ ν).map
        (fun d ↦ (fun u : V ↦ d u, fun (u : G) (v : List ℕ) ↦ d (u ++ v))) =
      ((infinitePi fun _ : List ℕ ↦ ν).map fun d (u : V) ↦ d u).prod
        (infinitePi fun _ : G ↦ infinitePi fun _ : List ℕ ↦ ν) := by
  set g : G × List ℕ → List ℕ := fun p ↦ p.1 ++ p.2
  have hg : Function.Injective g := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ h
    obtain ⟨h₁, h₂⟩ := List.append_inj h ((hG u u.property).trans (hG u' u'.property).symm)
    exact Prod.ext (Subtype.ext h₁) h₂
  have hdisj : Disjoint (Set.range ((↑) : V → List ℕ)) (Set.range g) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨⟨u', v⟩, h⟩
    have h₁ := hV u u.property
    have h₂ := hG u' u'.property
    have h₃ := congrArg List.length h
    simp only [g, List.length_append] at h₃
    omega
  have hcomp : (fun d : List ℕ → ℕ ↦ (fun u : V ↦ d u, fun (u : G) (v : List ℕ) ↦ d (u ++ v))) =
      Prod.map id (MeasurableEquiv.curry G (List ℕ) ℕ) ∘
        fun d ↦ (fun u : V ↦ d u, fun p ↦ d (g p)) := by
    funext d
    refine Prod.ext rfl ?_
    funext u v
    simp [g, MeasurableEquiv.coe_curry, Function.curry_apply]
  rw [hcomp, ← map_map (by fun_prop) (by fun_prop),
    infinitePi_map_pair_comp (fun _ : List ℕ ↦ ν) hg hdisj,
    ← map_prod_map _ _ measurable_id (MeasurableEquiv.measurable _), map_id,
    infinitePi_map_curry fun (_ : G) (_ : List ℕ) ↦ ν]

/-- The family of the subtrees at the addresses in a finite set is a measurable function of the
tree. -/
private theorem measurable_subtrees (G : Finset (List ℕ)) :
    Measurable fun (T : LocallyFiniteTree) (u : G) ↦ u.val.foldl child T :=
  measurable_pi_iff.2 fun u ↦ measurable_foldl_child u.val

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
    have hu : u.val ∈ t.vertices := by simpa using (Finset.mem_filter.1 u.property).1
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
  have hpre' : prune ⁻¹' {T | T.truncate n = t} = (fun d (u : V) ↦ d u) ⁻¹' A :=
    Set.ext htrunc
  have hES : MeasurableSet {T | T.truncate n = t ∧ (fun u : G ↦ u.val.foldl child T) ∈ S} :=
    hE.inter (measurable_subtrees G hS)
  rw [bgwLaw_def, map_apply measurable_prune hES, hpre,
    ← map_apply (by fun_prop) (hA.prod (hH hS)),
    map_offspringField_restrict_subtrees ν (n := n) (V := V) (G := G) (by simp [V]) (by simp [G]),
    prod_prod, map_apply (by fun_prop) hA, ← hpre', map_apply measurable_prune hE,
    ← map_apply hH hS, infinitePi_map_pi _ fun _ ↦ measurable_prune, infinitePi_eq_pi (ι := G)]

/-- **The branching property at generation `n`** (Neveu, Proposition). On the event that the
truncation of the BGW tree at height `n` is `t`, the subtrees at the vertices of `t` of depth `n`
are independent BGW trees: the image of the restricted law is the probability of the event times a
product of copies of the BGW law. -/
theorem map_restrict_truncate_bgwLaw (n : ℕ) (t : PlaneTree Unit) :
    ((bgwLaw ν).restrict {T | T.truncate n = t}).map
        (fun T (u : {u ∈ t.vertices.toFinset | u.length = n}) ↦ u.val.foldl child T) =
      bgwLaw ν {T | T.truncate n = t} • Measure.pi fun _ ↦ bgwLaw ν := by
  have hsub := measurable_subtrees {u ∈ t.vertices.toFinset | u.length = n}
  ext S hS
  rw [map_apply hsub hS, restrict_apply (hsub hS), Set.inter_comm, smul_apply, smul_eq_mul,
    ← bgwLaw_setOf_truncate_eq_and_mem ν n t hS, Set.ofPred_and, Set.preimage]

/-- **The branching property at generation `n`, conditional form.** Given that the truncation of
the BGW tree at height `n` is `t`, an event of positive probability, the subtrees at the vertices
of `t` of depth `n` are independent BGW trees. -/
theorem map_cond_truncate_bgwLaw {n : ℕ} {t : PlaneTree Unit}
    (ht : bgwLaw ν {T | T.truncate n = t} ≠ 0) :
    ((bgwLaw ν)[|{T | T.truncate n = t}]).map
        (fun T (u : {u ∈ t.vertices.toFinset | u.length = n}) ↦ u.val.foldl child T) =
      Measure.pi fun _ ↦ bgwLaw ν := by
  rw [ProbabilityTheory.cond, Measure.map_smul _ (measurable_subtrees _).aemeasurable,
    map_restrict_truncate_bgwLaw, smul_smul, ENNReal.inv_mul_cancel ht (measure_ne_top _ _),
    one_smul]

/-- The probability that the truncation of the BGW tree at height `n` is `t` and that, for every
vertex `u` of `t` of depth `n`, the subtree at `u` lies in `A u`. -/
theorem bgwLaw_setOf_truncate_eq_and_forall_mem (n : ℕ) (t : PlaneTree Unit)
    {A : List ℕ → Set LocallyFiniteTree} (hA : ∀ u, MeasurableSet (A u)) :
    bgwLaw ν {T | T.truncate n = t ∧
        ∀ u ∈ t.vertices, u.length = n → u.foldl child T ∈ A u} =
      bgwLaw ν {T | T.truncate n = t} *
        ∏ u ∈ t.vertices.toFinset with u.length = n, bgwLaw ν (A u) := by
  have h := bgwLaw_setOf_truncate_eq_and_mem ν n t
    (MeasurableSet.univ_pi fun u : {u ∈ t.vertices.toFinset | u.length = n} ↦ hA u)
  rw [pi_pi, Finset.prod_coe_sort _ fun u ↦ bgwLaw ν (A u)] at h
  rw [← h]
  congr 1
  ext T
  simp

/-! ### Survival up to a later generation -/

/-- The size of a fixed generation is read off a truncation, so its emptiness is a measurable
event. -/
private theorem measurableSet_setOf_generationSize_eq_zero (n : ℕ) :
    MeasurableSet {T : LocallyFiniteTree | T.generationSize n = 0} := by
  have h : {T : LocallyFiniteTree | T.generationSize n = 0} =
      truncate n ⁻¹' {t | t.generationSize n = 0} := by
    ext T
    simp [generationSize_truncate]
  rw [h]
  exact (isLocallyConstant_truncate n _).measurableSet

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
  rw [hset, bgwLaw_setOf_truncate_eq_and_forall_mem ν h t
    fun _ ↦ measurableSet_setOf_generationSize_eq_zero n, Finset.prod_const,
    t.nodup_vertices.card_eq_countP, PlaneTree.generationSize_eq_countP]

/-- The truncation of the BGW tree at height `h` is `t` and generation `h + n` is not empty: at
least one of the `Z_h(t)` independent subtrees at depth `h` survives up to its generation `n`. -/
theorem bgwLaw_setOf_truncate_eq_and_generationSize_add_ne_zero (h n : ℕ) (t : PlaneTree Unit) :
    bgwLaw ν {T | T.truncate h = t ∧ T.generationSize (h + n) ≠ 0} =
      bgwLaw ν {T | T.truncate h = t} *
        (1 - (1 - bgwLaw ν {T | T.generationSize n ≠ 0}) ^ t.generationSize h) := by
  have hzero (m : ℕ) := measurableSet_setOf_generationSize_eq_zero m
  have hcompl : 1 - bgwLaw ν {T | T.generationSize n ≠ 0} =
      bgwLaw ν {T | T.generationSize n = 0} := by
    have hne : {T : LocallyFiniteTree | T.generationSize n ≠ 0} =
        {T | T.generationSize n = 0}ᶜ := rfl
    rw [hne, ← prob_compl_eq_one_sub (hzero n).compl, compl_compl]
  have hdiff : {T : LocallyFiniteTree | T.truncate h = t ∧ T.generationSize (h + n) ≠ 0} =
      {T | T.truncate h = t} \ {T | T.truncate h = t ∧ T.generationSize (h + n) = 0} := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    tauto
  have hE : MeasurableSet {T : LocallyFiniteTree | T.truncate h = t} :=
    (isClopen_setOf_truncate_eq h t).isClosed.measurableSet
  have hsub : {T : LocallyFiniteTree | T.truncate h = t ∧ T.generationSize (h + n) = 0} ⊆
      {T | T.truncate h = t} := fun _ hT ↦ hT.1
  rw [hcompl, hdiff, measure_sdiff hsub (hE.inter (hzero _)).nullMeasurableSet
    (measure_ne_top _ _), bgwLaw_setOf_truncate_eq_and_generationSize_add_eq_zero,
    ENNReal.mul_sub fun _ _ ↦ measure_ne_top _ _, mul_one]

/-- **The truncation of the BGW tree given survival.** With `q n` the probability that generation
`n` is not empty, the truncation at height `h`, given that generation `h + n` is not empty, is `t`
with probability `P(truncate h T = t) * (1 - (1 - q n) ^ Z_h(t)) / q (h + n)`. -/
theorem cond_generationSize_ne_zero_bgwLaw_truncate (h n : ℕ) (t : PlaneTree Unit) :
    (bgwLaw ν)[{T | T.truncate h = t} | {T | T.generationSize (h + n) ≠ 0}] =
      bgwLaw ν {T | T.truncate h = t} *
        (1 - (1 - bgwLaw ν {T | T.generationSize n ≠ 0}) ^ t.generationSize h) /
          bgwLaw ν {T | T.generationSize (h + n) ≠ 0} := by
  have hne : MeasurableSet {T : LocallyFiniteTree | T.generationSize (h + n) ≠ 0} :=
    (measurableSet_setOf_generationSize_eq_zero (h + n)).compl
  rw [cond_apply hne, Set.inter_comm, ENNReal.div_eq_inv_mul,
    ← bgwLaw_setOf_truncate_eq_and_generationSize_add_ne_zero, Set.ofPred_and]

end MeasureTheory.Measure
