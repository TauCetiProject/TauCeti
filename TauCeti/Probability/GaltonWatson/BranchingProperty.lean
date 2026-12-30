/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.GaltonWatson.Tree
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.MeasureTheory.MeasurableSpace.Projection
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.MeasureTheory.Measure.Restrict.Partition
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.ProductMeasure

/-!
# The branching property of the Bienaymé–Galton–Watson tree

A measure `μ` on locally finite plane trees has the *branching property* with offspring law `ν`
(`MeasureTheory.Measure.IsBGW`) when the root has `ν` children and, given that the root has `k`
children, the subtrees rooted at these children are independent with law `μ`. This is
Abraham–Delmas's definition of a BGW tree.

The law `MeasureTheory.Measure.bgwLaw ν` constructed from an independent offspring field has the
branching property when `ν` is a probability measure, and it is then the only measure that has it
(Neveu's Proposition). Uniqueness is proved through the truncation cylinders
`{T | T.truncate h = t}`: the branching property computes the mass of the cylinder at height `h + 1`
from the masses of the cylinders at height `h`, and the cylinders determine a finite measure
(`MeasureTheory.Measure.ext_of_truncate`).

## Main definitions

* `MeasureTheory.Measure.IsBGW μ ν`: the branching property with offspring law `ν`.

## Main statements

* `MeasureTheory.Measure.isBGW_iff_measure_inter_preimage_pi`: for a probability measure, the
  branching property is a product formula for the events that the root has `k` children and the
  subtrees at these children lie in given measurable sets.
* `MeasureTheory.Measure.IsBGW.measure_truncate_succ`: under the branching property, the
  event that the truncation at height `h + 1` is `node () ts` has mass `ν {ts.length}` times the
  product of the masses of the events that the truncation at height `h` is `ts[i]`.
* `MeasureTheory.Measure.IsBGW.measure_setOf_forall_child_mem`: under the branching property, the
  subtrees at all the children of the root lie in a measurable set `A` with probability
  `∑ₖ ν {k} μ(A)ᵏ`.
* `MeasureTheory.Measure.IsBGW.integral_prod_child`: under the branching property, the product of
  `g`, with `‖g‖ ≤ 1`, over the subtrees at the children of the root has integral
  `∑ₖ ν {k} (∫ g ∂μ)ᵏ`.
* `MeasureTheory.Measure.IsBGW.unique`: two measures with the branching property for the same
  offspring law are equal.
* `MeasureTheory.Measure.map_restrict_rootDegree_bgwLaw`: on the event that the root of the BGW
  tree has `k` children, the subtrees at these children are independent BGW trees.
* `MeasureTheory.Measure.bgwLaw_setOf_le_rootDegree_and_child_mem`: for `j ≥ 1`, the child
  `[j]` of the root of the BGW tree exists with probability `ν [j, ∞)`, and its subtree is then a
  BGW tree.
* `MeasureTheory.Measure.bgwLaw_setOf_isVertex`: the probability that a given address, with letters
  at least `1`, is a vertex of the BGW tree.
* `MeasureTheory.Measure.isBGW_bgwLaw`: the BGW law of a probability offspring law has the
  branching property.
* `MeasureTheory.Measure.isBGW_iff_eq_bgwLaw`: for a probability offspring law `ν`, a measure has
  the branching property with offspring law `ν` exactly when it is the BGW law of `ν`.

## References

* J. Neveu, *Arbres et processus de Galton–Watson*, Ann. Inst. H. Poincaré Probab. Statist. 22
  (1986), 199–207, §3, Proposition and its proof, pp. 202–203.
* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, §2.2, Definition 2.2, p. 6.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean: an
  earlier Lean formalization of these results, in the modules `BGW.LocallyFinite.Branching`
  (`IsBienayme`, `isBienayme_bienaymeLaw`) and `BGW.LocallyFinite.Unique` (`IsBienayme.unique`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

open TauCeti TauCeti.LocallyFiniteTree

/-- A measure `μ` on locally finite plane trees has the *branching property* with offspring law
`ν`: the number of children of the root has law `ν`, and for every `k` with `ν {k} ≠ 0`, under
`μ` conditioned on the root having `k` children, the subtrees at the children `[1], …, [k]` are
independent with law `μ` (Abraham–Delmas, Definition 2.2). -/
def IsBGW (μ : Measure LocallyFiniteTree) (ν : Measure ℕ) : Prop :=
  μ.map rootDegree = ν ∧
    ∀ k : ℕ, ν {k} ≠ 0 →
      (μ[|rootDegree ⁻¹' {k}]).map (fun T (i : Fin k) ↦ T.child ((i : ℕ) + 1)) =
        Measure.pi fun _ : Fin k ↦ μ

variable {μ μ' : Measure LocallyFiniteTree} {ν : Measure ℕ}

/-- Unfolding `MeasureTheory.Measure.IsBGW`. -/
theorem isBGW_iff : μ.IsBGW ν ↔
    μ.map rootDegree = ν ∧
      ∀ k : ℕ, ν {k} ≠ 0 →
        (μ[|rootDegree ⁻¹' {k}]).map (fun T (i : Fin k) ↦ T.child ((i : ℕ) + 1)) =
          Measure.pi fun _ : Fin k ↦ μ :=
  Iff.rfl

namespace IsBGW

/-- Under the branching property with offspring law `ν`, the root has `ν` children. -/
theorem map_rootDegree (hμ : μ.IsBGW ν) : μ.map rootDegree = ν :=
  (isBGW_iff.1 hμ).1

/-- Under the branching property, given that the root has `k` children, the subtrees at the
children `[1], …, [k]` are independent with law `μ`. -/
theorem map_cond_rootDegree (hμ : μ.IsBGW ν) {k : ℕ} (hk : ν {k} ≠ 0) :
    (μ[|rootDegree ⁻¹' {k}]).map (fun T (i : Fin k) ↦ T.child ((i : ℕ) + 1)) =
      Measure.pi fun _ : Fin k ↦ μ :=
  (isBGW_iff.1 hμ).2 k hk

/-- Under the branching property, the event that the root has `k` children has mass `ν {k}`. -/
theorem measure_preimage_rootDegree_singleton (hμ : μ.IsBGW ν) (k : ℕ) :
    μ (rootDegree ⁻¹' {k}) = ν {k} := by
  rw [← map_apply measurable_rootDegree (measurableSet_singleton k), hμ.map_rootDegree]

/-- A measure with the branching property has the total mass of its offspring law. -/
theorem measure_univ_eq (hμ : μ.IsBGW ν) : μ Set.univ = ν Set.univ := by
  rw [← hμ.map_rootDegree, map_apply measurable_rootDegree MeasurableSet.univ, Set.preimage_univ]

/-- A measure with the branching property is finite, whatever the offspring law `ν`. -/
theorem isFiniteMeasure (hμ : μ.IsBGW ν) : IsFiniteMeasure μ := by
  obtain rfl | hμ0 := eq_zero_or_neZero μ
  · infer_instance
  have hpi {k : ℕ} (hk : ν {k} ≠ 0) : IsFiniteMeasure (Measure.pi fun _ : Fin k ↦ μ) :=
    hμ.map_cond_rootDegree hk ▸ inferInstance
  by_cases h : ∃ k, ν {k + 1} ≠ 0
  · -- The product of `k + 1` copies of `μ` is a conditional law, hence finite.
    obtain ⟨k, hk⟩ := h
    have := hpi hk
    exact isFiniteMeasure_of_pi (μ := fun _ : Fin (k + 1) ↦ μ) 0
  · -- Almost surely the root has no child, and conditioning on this event is not degenerate.
    push Not at h
    have hν : ν {0}ᶜ = 0 :=
      (measure_null_iff_singleton (Set.to_countable _)).2 fun k hk ↦
        Nat.succ_pred_eq_of_ne_zero hk ▸ h k.pred
    have huniv : μ Set.univ = ν {0} := by
      rw [hμ.measure_univ_eq, ← measure_add_measure_compl (measurableSet_singleton 0), hν, add_zero]
    refine ⟨huniv ▸ lt_top_iff_ne_top.2 fun htop ↦ ?_⟩
    have hcond := hμ.map_cond_rootDegree (k := 0) (htop ▸ ENNReal.top_ne_zero)
    rw [cond_eq_zero.2 (.inl ((hμ.measure_preimage_rootDegree_singleton 0).trans htop)),
      Measure.map_zero, pi_of_empty] at hcond
    exact IsProbabilityMeasure.ne_zero _ hcond.symm

/-- A measure with the branching property for a probability offspring law is a probability
measure. -/
theorem isProbabilityMeasure [IsProbabilityMeasure ν] (hμ : μ.IsBGW ν) :
    IsProbabilityMeasure μ :=
  ⟨hμ.measure_univ_eq.trans measure_univ⟩

/-- Under the branching property, the event that the root has `k` children and the family of the
subtrees at these children lies in the measurable set `B` has mass `ν {k}` times the mass of `B`
under the product of `k` copies of `μ`. -/
theorem measure_preimage_rootDegree_singleton_inter_preimage (hμ : μ.IsBGW ν) {k : ℕ}
    {B : Set (Fin k → LocallyFiniteTree)} (hB : MeasurableSet B) :
    μ (rootDegree ⁻¹' {k} ∩
        (fun (T : LocallyFiniteTree) (i : Fin k) ↦ T.child ((i : ℕ) + 1)) ⁻¹' B) =
      ν {k} * Measure.pi (fun _ : Fin k ↦ μ) B := by
  have := hμ.isFiniteMeasure
  by_cases hν : ν {k} = 0
  · rw [hν, zero_mul]
    exact measure_mono_null Set.inter_subset_left
      ((hμ.measure_preimage_rootDegree_singleton _).trans hν)
  · rw [← cond_mul_eq_inter (measurable_rootDegree (measurableSet_singleton k)),
      ← map_apply (by fun_prop) hB, hμ.map_cond_rootDegree hν,
      hμ.measure_preimage_rootDegree_singleton, mul_comm]

/-- Under the branching property, the event that the root has `k` children and the subtree at
each child `[i + 1]` lies in the measurable set `S i` has mass `ν {k}` times the product of the
masses `μ (S i)`. -/
theorem measure_preimage_rootDegree_singleton_inter_preimage_pi (hμ : μ.IsBGW ν) {k : ℕ}
    {S : Fin k → Set LocallyFiniteTree} (hS : ∀ i, MeasurableSet (S i)) :
    μ (rootDegree ⁻¹' {k} ∩
        (fun (T : LocallyFiniteTree) (i : Fin k) ↦ T.child ((i : ℕ) + 1)) ⁻¹' Set.univ.pi S) =
      ν {k} * ∏ i, μ (S i) := by
  have := hμ.isFiniteMeasure
  rw [hμ.measure_preimage_rootDegree_singleton_inter_preimage (.univ_pi hS), pi_pi]

/-- **The branching property on rectangles.** A probability measure `μ` has the branching property
with offspring law `ν` exactly when, for every `k` and all measurable sets `S i`, the root has `k`
children and the subtree at each child `[i + 1]` lies in `S i` with probability `ν {k} ∏ μ (S i)`.
-/
theorem _root_.MeasureTheory.Measure.isBGW_iff_measure_inter_preimage_pi [IsProbabilityMeasure μ] :
    μ.IsBGW ν ↔ ∀ (k : ℕ) (S : Fin k → Set LocallyFiniteTree), (∀ i, MeasurableSet (S i)) →
      μ (rootDegree ⁻¹' {k} ∩
          (fun (T : LocallyFiniteTree) (i : Fin k) ↦ T.child ((i : ℕ) + 1)) ⁻¹' Set.univ.pi S) =
        ν {k} * ∏ i, μ (S i) := by
  refine ⟨fun hμ k S hS ↦ hμ.measure_preimage_rootDegree_singleton_inter_preimage_pi hS,
    fun h ↦ ?_⟩
  have hroot (k : ℕ) : μ (rootDegree ⁻¹' {k}) = ν {k} := by
    simpa using h k (fun _ ↦ Set.univ) fun _ ↦ .univ
  refine isBGW_iff.2 ⟨ext_of_singleton fun k ↦ ?_, fun k hk ↦ (pi_eq fun S hS ↦ ?_).symm⟩
  · rw [map_apply measurable_rootDegree (measurableSet_singleton k), hroot]
  · rw [map_apply (by fun_prop) (.univ_pi hS),
      cond_apply (measurable_rootDegree (measurableSet_singleton k)), h k S hS, hroot, ← mul_assoc,
      ENNReal.inv_mul_cancel hk (hroot k ▸ measure_ne_top _ _), one_mul]

/-- **The cylinder recursion.** Under the branching property, the event that the truncation at
height `h + 1` is the root with children `ts` has mass `ν {ts.length}` times the product over `i` of
the masses of the events that the truncation at height `h` is `ts[i]`. -/
theorem measure_truncate_succ (hμ : μ.IsBGW ν) (h : ℕ) (ts : List (PlaneTree Unit)) :
    μ {T : LocallyFiniteTree | T.truncate (h + 1) = .node () ts} =
      ν {ts.length} * ∏ i : Fin ts.length, μ {T : LocallyFiniteTree | T.truncate h = ts[i]} := by
  have hset : {T : LocallyFiniteTree | T.truncate (h + 1) = .node () ts} =
      rootDegree ⁻¹' {ts.length} ∩
        (fun (T : LocallyFiniteTree) (i : Fin ts.length) ↦ T.child ((i : ℕ) + 1)) ⁻¹'
          Set.univ.pi fun i ↦ {T : LocallyFiniteTree | T.truncate h = ts[i]} := by
    ext T
    simp [truncate_succ_eq_node_iff, Fin.forall_iff]
  rw [hset]
  exact hμ.measure_preimage_rootDegree_singleton_inter_preimage_pi fun i ↦
    measurableSet_setOf_truncate_eq h ts[i]

/-- Under the branching property, the subtrees at all the children of the root lie in a measurable
set `A` with probability `∑ₖ ν {k} μ(A)ᵏ`, the generating function of `ν` at `μ A`. -/
theorem measure_setOf_forall_child_mem (hμ : μ.IsBGW ν) {A : Set LocallyFiniteTree}
    (hA : MeasurableSet A) :
    μ {T : LocallyFiniteTree | ∀ j ∈ Finset.Icc 1 T.rootDegree, T.child j ∈ A} =
      ∑' k, ν {k} * μ A ^ k := by
  have := hμ.isFiniteMeasure
  rw [← tsum_measure_inter_preimage_singleton measurable_rootDegree]
  refine tsum_congr fun k ↦ ?_
  have hset : {T : LocallyFiniteTree | ∀ j ∈ Finset.Icc 1 T.rootDegree, T.child j ∈ A} ∩
      rootDegree ⁻¹' {k} = rootDegree ⁻¹' {k} ∩
        (fun (T : LocallyFiniteTree) (i : Fin k) ↦ T.child ((i : ℕ) + 1)) ⁻¹'
          Set.univ.pi fun _ ↦ A := by
    ext T
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_univ_pi, Finset.mem_Icc]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨rfl, fun i ↦ h _ ⟨by omega, by omega⟩⟩
    · rintro ⟨rfl, h⟩
      refine ⟨fun j hj ↦ ?_, rfl⟩
      simpa [Nat.sub_add_cancel hj.1] using h ⟨j - 1, by omega⟩
  rw [hset, hμ.measure_preimage_rootDegree_singleton_inter_preimage_pi fun _ ↦ hA,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The branching property for products over the children of the root.** For a measurable function
`g` of trees with `‖g‖ ≤ 1`, the product of `g` over the subtrees at the children of the root has
integral `∑ₖ ν {k} (∫ g ∂μ)ᵏ`, the generating function of `ν` at `∫ g ∂μ`. -/
theorem integral_prod_child (hμ : μ.IsBGW ν) {𝕜 : Type*} [RCLike 𝕜] {g : LocallyFiniteTree → 𝕜}
    (hg : Measurable g) (hg1 : ∀ T, ‖g T‖ ≤ 1) :
    ∫ T, ∏ j ∈ Finset.Icc 1 T.rootDegree, g (T.child j) ∂μ =
      ∑' k, (ν.real {k} : 𝕜) * (∫ T, g T ∂μ) ^ k := by
  have := hμ.isFiniteMeasure
  have hmeas : Measurable fun T : LocallyFiniteTree ↦
      ∏ j ∈ Finset.Icc 1 T.rootDegree, g (T.child j) :=
    Measurable.eval_index (g := fun (T : LocallyFiniteTree) n ↦
      ∏ j ∈ Finset.Icc 1 n, g (T.child j)) (by fun_prop) measurable_rootDegree
  have hint : Integrable (fun T : LocallyFiniteTree ↦
      ∏ j ∈ Finset.Icc 1 T.rootDegree, g (T.child j)) μ := by
    refine .of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun T ↦ ?_)
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hg1 _
  -- split according to the number of children of the root
  conv_lhs => rw [← μ.sum_restrict_preimage_singleton measurable_rootDegree]
  rw [integral_sum_measure (by rwa [μ.sum_restrict_preimage_singleton measurable_rootDegree])]
  refine tsum_congr fun k ↦ ?_
  have hk : MeasurableSet (rootDegree ⁻¹' {k}) :=
    measurable_rootDegree (measurableSet_singleton k)
  have hroot := hμ.measure_preimage_rootDegree_singleton k
  have hprod : ∫ T in rootDegree ⁻¹' {k}, ∏ j ∈ Finset.Icc 1 T.rootDegree, g (T.child j) ∂μ =
      ∫ T in rootDegree ⁻¹' {k}, ∏ i : Fin k, g (T.child ((i : ℕ) + 1)) ∂μ := by
    refine setIntegral_congr_fun hk fun T (hT : T.rootDegree = k) ↦ ?_
    simp only [hT]
    rw [Finset.prod_Icc_one_eq_prod_range, Finset.prod_range]
  rw [hprod]
  by_cases hν : ν {k} = 0
  · rw [Measure.restrict_eq_zero.2 (hroot.trans hν), integral_zero_measure, measureReal_def, hν]
    simp
  -- on the event that the root has `k` children, the subtrees are independent
  have hrestrict : μ.restrict (rootDegree ⁻¹' {k}) = ν {k} • μ[|rootDegree ⁻¹' {k}] := by
    rw [← measure_smul_cond (measure_ne_top μ _), hroot]
  rw [hrestrict, integral_smul_measure, ← measureReal_def, RCLike.real_smul_eq_coe_mul,
    ← integral_map (φ := fun (T : LocallyFiniteTree) (i : Fin k) ↦ T.child ((i : ℕ) + 1))
      (f := fun x ↦ ∏ i, g (x i)) (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)),
    hμ.map_cond_rootDegree hν, integral_fintype_prod_eq_pow, Fintype.card_fin]

/-- Two measures with the branching property for the same offspring law give the same
mass to every truncation cylinder. -/
private theorem measure_setOf_truncate_eq (hμ : μ.IsBGW ν) (hμ' : μ'.IsBGW ν) (h : ℕ)
    (t : PlaneTree Unit) :
    μ {T : LocallyFiniteTree | T.truncate h = t} =
      μ' {T : LocallyFiniteTree | T.truncate h = t} := by
  induction h generalizing t with
  | zero =>
    by_cases ht : PlaneTree.leaf () = t
    · simp [ht.symm, hμ.measure_univ_eq, hμ'.measure_univ_eq]
    · simp [ht]
  | succ h ih =>
    obtain ⟨⟨⟩, ts⟩ := t
    simp_rw [hμ.measure_truncate_succ, hμ'.measure_truncate_succ, ih]

/-- **Uniqueness of the BGW law** (Neveu, Proposition): two measures with the branching property
for the same offspring law are equal. -/
theorem unique (hμ : μ.IsBGW ν) (hμ' : μ'.IsBGW ν) : μ = μ' :=
  have := hμ.isFiniteMeasure
  ext_of_truncate (hμ.measure_setOf_truncate_eq hμ')

end IsBGW

/-- **The branching property of the BGW law, at the root.** On the event that the root of the BGW
tree has `k` children, the subtrees at the children `[1], …, [k]` are independent BGW trees: the
image of the restricted law is `ν {k}` times the product of `k` copies of the BGW law. -/
theorem map_restrict_rootDegree_bgwLaw (ν : Measure ℕ) [IsProbabilityMeasure ν] (k : ℕ) :
    ((bgwLaw ν).restrict (rootDegree ⁻¹' {k})).map
        (fun T (i : Fin k) ↦ T.child ((i : ℕ) + 1)) =
      ν {k} • Measure.pi fun _ : Fin k ↦ bgwLaw ν := by
  -- `Ψ` splits the offspring field into the root and the fields of the first `k` subtrees, and
  -- `G` prunes the fields of the subtrees.
  let Ψ : (List ℕ → ℕ) → ℕ × (Fin k → List ℕ → ℕ) :=
    fun d ↦ (d [], fun (i : Fin k) (v : List ℕ) ↦ d (((i : ℕ) + 1) :: v))
  let G : (Fin k → List ℕ → ℕ) → Fin k → LocallyFiniteTree := fun H i ↦ prune (H i)
  -- The root and the subtrees read disjoint sets of addresses.
  have hsplit : (infinitePi fun _ : List ℕ ↦ ν).map Ψ =
      ν.prod (infinitePi fun _ : Fin k ↦ infinitePi fun _ : List ℕ ↦ ν) :=
    TauCeti.MeasureTheory.Measure.infinitePi_map_eval_prod_sigma_of_injective (fun _ ↦ ν)
      (f := fun p : (_ : Fin k) × List ℕ ↦ ((p.1 : ℕ) + 1) :: p.2)
      (by rintro ⟨i, u⟩ ⟨j, v⟩ h; simpa [Fin.val_inj] using h) (by simp)
  have hΨ : Measurable Ψ := by fun_prop
  have hG : Measurable G := by fun_prop
  have hB : MeasurableSet (({k} : Set ℕ) ×ˢ (Set.univ : Set (Fin k → List ℕ → ℕ))) :=
    (measurableSet_singleton k).prod .univ
  have hpre : prune ⁻¹' (rootDegree ⁻¹' {k}) = Ψ ⁻¹' ({k} ×ˢ Set.univ) := by
    ext d
    simp [Ψ]
  -- On the event `d [] = k`, the subtree of `prune d` at the child `[i + 1]` is the pruned field
  -- of that subtree.
  have hae : (fun (T : LocallyFiniteTree) (i : Fin k) ↦ T.child ((i : ℕ) + 1)) ∘ prune
      =ᵐ[(infinitePi fun _ : List ℕ ↦ ν).restrict (Ψ ⁻¹' ({k} ×ˢ Set.univ))]
        (G ∘ Prod.snd) ∘ Ψ := by
    filter_upwards [ae_restrict_mem (hΨ hB)] with d hd
    funext i
    have hd : d [] = k := by simpa [Ψ] using hd
    simpa only [Function.comp_apply, G, Ψ] using child_prune ⟨by omega, by omega⟩
  calc ((bgwLaw ν).restrict (rootDegree ⁻¹' {k})).map (fun T (i : Fin k) ↦ T.child ((i : ℕ) + 1))
      -- Read the event and the subtrees on the offspring field.
      _ = ((infinitePi fun _ : List ℕ ↦ ν).restrict (Ψ ⁻¹' ({k} ×ˢ Set.univ))).map
            ((G ∘ Prod.snd) ∘ Ψ) := by
        rw [bgwLaw_def, restrict_map measurable_prune
          (measurable_rootDegree (measurableSet_singleton k)), hpre,
          map_map (by fun_prop) measurable_prune, map_congr hae]
      -- The root and the fields of the subtrees are independent.
      _ = (((ν.prod (infinitePi fun _ : Fin k ↦ infinitePi fun _ : List ℕ ↦ ν)).restrict
            ({k} ×ˢ Set.univ)).map Prod.snd).map G := by
        rw [← map_map (hG.comp measurable_snd) hΨ, ← restrict_map hΨ hB, hsplit,
          map_map hG measurable_snd]
      -- Forget the root.
      _ = ν {k} • (infinitePi fun _ : Fin k ↦ infinitePi fun _ : List ℕ ↦ ν).map G := by
        rw [← restrict_prod_eq_prod_univ, map_snd_prod, restrict_apply_univ,
          Measure.map_smul _ hG.aemeasurable]
      -- Prune the field of each subtree separately.
      _ = ν {k} • Measure.pi fun _ : Fin k ↦ bgwLaw ν := by
        rw [infinitePi_map_pi _ fun _ ↦ measurable_prune, infinitePi_eq_pi, bgwLaw_def]

/-- For `j ≥ 1`, the root of the BGW tree has at least `j` children with probability `ν [j, ∞)`, and
given this event the subtree at the child `[j]` is a BGW tree. The set `A` need not be measurable,
because the space of trees is standard Borel. For `j = 0` the statement can fail: `[0]` is never a
vertex, and `T.child 0` is always the one-vertex tree. If `ν` is not a probability measure, both
sides are zero. -/
theorem bgwLaw_setOf_le_rootDegree_and_child_mem (ν : Measure ℕ) {j : ℕ} (hj : 1 ≤ j)
    (A : Set LocallyFiniteTree) :
    bgwLaw ν {T : LocallyFiniteTree | j ≤ T.rootDegree ∧ T.child j ∈ A} =
      ν (Set.Ici j) * bgwLaw ν A := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [bgwLaw_of_not_isProbabilityMeasure hν]
  -- On the event that the root has `k ≥ j` children, the subtree at `[j]` is a coordinate of a
  -- product measure.
  have hk (k : ℕ) (hjk : j ≤ k) :
      ((bgwLaw ν).restrict (rootDegree ⁻¹' {k})).map (child · j) = ν {k} • bgwLaw ν := by
    have h := congrArg (map (Function.eval (⟨j - 1, by omega⟩ : Fin k)))
      (map_restrict_rootDegree_bgwLaw ν k)
    rw [map_map (measurable_pi_apply _) (by fun_prop),
      Measure.map_smul _ (measurable_pi_apply _).aemeasurable,
      (measurePreserving_eval _ _).map_eq] at h
    simpa [Function.comp_def, Nat.sub_add_cancel hj] using h
  have hsum : ∑' k : Set.Ici j, ν {(k : ℕ)} = ν (Set.Ici j) := by
    simpa only [Set.preimage_id] using tsum_measure_preimage_singleton (μ := ν) (f := id)
      (Set.to_countable (Set.Ici j)) fun _ _ ↦ measurableSet_singleton _
  have h : ((bgwLaw ν).restrict (rootDegree ⁻¹' Set.Ici j)).map (child · j) =
      ν (Set.Ici j) • bgwLaw ν := by
    rw [restrict_preimage_eq_sum _ (Set.to_countable _) fun k _ ↦
      (measurable_rootDegree (measurableSet_singleton k)).nullMeasurableSet, map_sum (by fun_prop)]
    simp only [hk _ (Subtype.property _)]
    ext B hB
    rw [Measure.sum_apply _ hB]
    simp only [_root_.smul_apply, smul_eq_mul]
    rw [ENNReal.tsum_mul_right, hsum]
  have h := congrArg (· A) h
  rw [map_restrict_apply_of_standardBorelSpace _ (by fun_prop)
    (measurable_rootDegree measurableSet_Ici).nullMeasurableSet] at h
  simpa only [Set.inter_def, Set.mem_preimage, Set.mem_Ici, _root_.smul_apply, smul_eq_mul] using h

/-- The address `u`, with letters at least `1`, is a vertex of the BGW tree with probability
`∏ ν [j, ∞)`, the product being over the letters `j` of `u`. An address with a letter `0` is never a
vertex. -/
theorem bgwLaw_setOf_isVertex (ν : Measure ℕ) [IsProbabilityMeasure ν] {u : List ℕ}
    (hu : 0 ∉ u) :
    bgwLaw ν {T : LocallyFiniteTree | T.IsVertex u} = (u.map fun j ↦ ν (Set.Ici j)).prod := by
  induction u with
  | nil => simp
  | cons j u ih =>
    obtain ⟨hj, hu⟩ := not_or.1 (mt List.mem_cons.2 hu)
    have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.2 (Ne.symm hj)
    simp only [isVertex_cons, hj, true_and, List.map_cons, List.prod_cons, ← ih hu]
    simpa only [Set.mem_ofPred_eq] using
      bgwLaw_setOf_le_rootDegree_and_child_mem ν hj {T | T.IsVertex u}

/-- **The BGW law has the branching property** (Neveu, Proposition): the root of the BGW tree
has `ν` children, and given that it has `k` children, the subtrees at these children are
independent BGW trees. -/
theorem isBGW_bgwLaw (ν : Measure ℕ) [IsProbabilityMeasure ν] : (bgwLaw ν).IsBGW ν := by
  refine isBGW_iff.2 ⟨map_rootDegree_bgwLaw ν, fun k hk ↦ ?_⟩
  have hroot : bgwLaw ν (rootDegree ⁻¹' {k}) = ν {k} := by
    rw [← map_apply measurable_rootDegree (measurableSet_singleton k), map_rootDegree_bgwLaw]
  rw [ProbabilityTheory.cond, Measure.map_smul _ (by fun_prop), map_restrict_rootDegree_bgwLaw,
    hroot, smul_smul,
    ENNReal.inv_mul_cancel hk (measure_ne_top ν _), one_smul]

/-- **The branching property characterizes the BGW law** (Neveu, Proposition): a measure on
locally finite plane trees has the branching property with a probability offspring law `ν`
exactly when it is the BGW law of `ν`. -/
theorem isBGW_iff_eq_bgwLaw (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (μ : Measure LocallyFiniteTree) : μ.IsBGW ν ↔ μ = bgwLaw ν :=
  ⟨fun hμ ↦ hμ.unique (isBGW_bgwLaw ν), fun h ↦ h ▸ isBGW_bgwLaw ν⟩

end MeasureTheory.Measure

/-! ### Checks -/

section Checks

open MeasureTheory Measure TauCeti

/-- With the deterministic offspring number `b`, the point mass at the complete `b`-ary tree has
the branching property, and it is the only measure that has it. -/
example (b : ℕ) (μ : Measure LocallyFiniteTree) :
    μ.IsBGW (dirac b) ↔ μ = dirac (prune fun _ ↦ b) := by
  rw [isBGW_iff_eq_bgwLaw, bgwLaw_dirac]

end Checks
