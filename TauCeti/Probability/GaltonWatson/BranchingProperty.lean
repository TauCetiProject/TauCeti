/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.GaltonWatson.Tree
import TauCeti.Probability.ProductMeasure

/-!
# The branching property of the Bienaymé–Galton–Watson tree

A measure `μ` on locally finite plane trees has the *branching property* with offspring law `ν`
(`MeasureTheory.Measure.IsBGW`) when the root has `ν` children and, given that the root has `k`
children, the subtrees rooted at these children are independent with law `μ`. This is
Abraham–Delmas's definition of a BGW tree.

The law `MeasureTheory.Measure.bgwLaw ν` constructed from an independent offspring field has the
branching property, and it is the only measure that has it (Neveu's Proposition). Uniqueness is
proved through the truncation cylinders `{T | T.truncate h = t}`: the branching property computes
the mass of the cylinder at height `h + 1` from the masses of the cylinders at height `h`, and the
cylinders determine a finite measure (`MeasureTheory.Measure.ext_of_truncate`).

## Main definitions

* `MeasureTheory.Measure.IsBGW μ ν`: the branching property with offspring law `ν`.

## Main statements

* `MeasureTheory.Measure.IsBGW.measure_truncate_succ`: under the branching property, the
  truncation at height `h + 1` is `node () ts` with probability `ν {ts.length}` times the product
  of the probabilities that the truncation at height `h` is `ts[i]`.
* `MeasureTheory.Measure.IsBGW.unique`: two measures with the branching property for the same
  finite offspring law are equal.
* `MeasureTheory.Measure.map_restrict_rootDegree_bgwLaw`: on the event that the root of the BGW
  tree has `k` children, the subtrees at these children are independent BGW trees.
* `MeasureTheory.Measure.isBGW_bgwLaw`: the BGW law has the branching property.
* `MeasureTheory.Measure.isBGW_iff_eq_bgwLaw`: a measure has the branching property with
  offspring law `ν` exactly when it is the BGW law of `ν`.

## References

* J. Neveu, *Arbres et processus de Galton–Watson*, Ann. Inst. H. Poincaré Probab. Statist. 22
  (1986), 199–207, §3, Proposition and its proof, pp. 202–203.
* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, §2.2, Definition 2.2, p. 6.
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

/-- Under the branching property, the root has `k` children with probability `ν {k}`. -/
theorem measure_preimage_rootDegree_singleton (hμ : μ.IsBGW ν) (k : ℕ) :
    μ (rootDegree ⁻¹' {k}) = ν {k} := by
  rw [← map_apply measurable_rootDegree (measurableSet_singleton k), hμ.map_rootDegree]

/-- A measure with the branching property has the total mass of its offspring law. -/
theorem measure_univ_eq (hμ : μ.IsBGW ν) : μ Set.univ = ν Set.univ := by
  rw [← hμ.map_rootDegree, map_apply measurable_rootDegree MeasurableSet.univ, Set.preimage_univ]

/-- A measure with the branching property for a finite offspring law is finite. -/
theorem isFiniteMeasure [IsFiniteMeasure ν] (hμ : μ.IsBGW ν) : IsFiniteMeasure μ :=
  ⟨hμ.measure_univ_eq ▸ measure_lt_top ν _⟩

/-- A measure with the branching property for a probability offspring law is a probability
measure. -/
theorem isProbabilityMeasure [IsProbabilityMeasure ν] (hμ : μ.IsBGW ν) :
    IsProbabilityMeasure μ :=
  ⟨hμ.measure_univ_eq.trans measure_univ⟩

/-- **The cylinder recursion.** Under the branching property, the truncation at height `h + 1` is
the root with children `ts` with probability `ν {ts.length}` times the product over `i` of the
probabilities that the truncation at height `h` is `ts[i]`. -/
theorem measure_truncate_succ [IsFiniteMeasure ν] (hμ : μ.IsBGW ν) (h : ℕ)
    (ts : List (PlaneTree Unit)) :
    μ {T : LocallyFiniteTree | T.truncate (h + 1) = .node () ts} =
      ν {ts.length} * ∏ i : Fin ts.length, μ {T : LocallyFiniteTree | T.truncate h = ts[i]} := by
  have := hμ.isFiniteMeasure
  have hA : MeasurableSet (rootDegree ⁻¹' {ts.length}) :=
    measurable_rootDegree (measurableSet_singleton _)
  have hc : Measurable fun (T : LocallyFiniteTree) (i : Fin ts.length) ↦ T.child ((i : ℕ) + 1) :=
    by fun_prop
  have hS : MeasurableSet (Set.univ.pi fun i : Fin ts.length ↦
      {T : LocallyFiniteTree | T.truncate h = ts[i]}) :=
    .univ_pi fun i ↦ measurableSet_setOf_truncate_eq h ts[i]
  have hset : {T : LocallyFiniteTree | T.truncate (h + 1) = .node () ts} =
      rootDegree ⁻¹' {ts.length} ∩
        (fun (T : LocallyFiniteTree) (i : Fin ts.length) ↦ T.child ((i : ℕ) + 1)) ⁻¹'
          Set.univ.pi fun i ↦ {T : LocallyFiniteTree | T.truncate h = ts[i]} := by
    ext T
    simp [truncate_succ_eq_node_iff, Fin.forall_iff]
  rw [hset]
  by_cases hk : ν {ts.length} = 0
  · rw [hk, zero_mul]
    exact measure_mono_null Set.inter_subset_left
      ((hμ.measure_preimage_rootDegree_singleton _).trans hk)
  · rw [← cond_mul_eq_inter hA, ← map_apply hc hS, hμ.map_cond_rootDegree hk, pi_pi,
      hμ.measure_preimage_rootDegree_singleton, mul_comm]

/-- Two measures with the branching property for the same finite offspring law give the same
mass to every truncation cylinder. -/
private theorem measure_setOf_truncate_eq [IsFiniteMeasure ν] (hμ : μ.IsBGW ν) (hμ' : μ'.IsBGW ν)
    (h : ℕ) (t : PlaneTree Unit) :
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
for the same finite offspring law are equal. -/
theorem unique [IsFiniteMeasure ν] (hμ : μ.IsBGW ν) (hμ' : μ'.IsBGW ν) : μ = μ' :=
  have := hμ.isFiniteMeasure
  ext_of_truncate (hμ.measure_setOf_truncate_eq hμ')

end IsBGW

/-- The offspring field splits into the number of children of the root and, for each of the first
`k` children `[i + 1]` of the root, the field `v ↦ d ((i + 1) :: v)` of its subtree. These pieces
read disjoint sets of addresses, so they are independent, with laws `ν` and the law of the whole
field. -/
private theorem map_offspringField_root_children (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (k : ℕ) :
    (infinitePi fun _ : List ℕ ↦ ν).map
        (fun d ↦ (d [], fun (i : Fin k) (v : List ℕ) ↦ d (((i : ℕ) + 1) :: v))) =
      ν.prod (infinitePi fun _ : Fin k ↦ infinitePi fun _ : List ℕ ↦ ν) := by
  set f : Fin k × List ℕ → List ℕ := fun p ↦ ((p.1 : ℕ) + 1) :: p.2
  have hf : Function.Injective f := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    simp only [f, List.cons.injEq, Nat.add_right_cancel_iff, Fin.val_inj] at h
    rw [h.1, h.2]
  have hnil : ([] : List ℕ) ∉ Set.range f := by
    rintro ⟨p, hp⟩
    simp [f] at hp
  have hcomp :
      (fun d : List ℕ → ℕ ↦ (d [], fun (i : Fin k) (v : List ℕ) ↦ d (((i : ℕ) + 1) :: v))) =
        Prod.map id (MeasurableEquiv.curry (Fin k) (List ℕ) ℕ) ∘
          fun d ↦ (d [], fun p ↦ d (f p)) := by
    funext d
    refine Prod.ext rfl ?_
    funext i v
    simp [f, MeasurableEquiv.coe_curry, Function.curry_apply]
  rw [hcomp, ← map_map (by fun_prop) (by fun_prop),
    TauCeti.MeasureTheory.Measure.infinitePi_map_eval_prod_comp_of_injective _ hf hnil,
    ← map_prod_map _ _ measurable_id (MeasurableEquiv.measurable _), map_id,
    infinitePi_map_curry (fun (_ : Fin k) (_ : List ℕ) ↦ ν)]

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
  rw [bgwLaw_def, restrict_map measurable_prune (measurable_rootDegree (measurableSet_singleton k)),
    hpre, map_map (by fun_prop) measurable_prune, map_congr hae,
    ← map_map (hG.comp measurable_snd) hΨ, ← restrict_map hΨ hB,
    map_offspringField_root_children ν k, ← map_map hG measurable_snd, ← prod_restrict,
    restrict_univ, map_snd_prod, restrict_apply_univ, Measure.map_smul _ hG.aemeasurable,
    infinitePi_map_pi _ fun _ ↦ measurable_prune, infinitePi_eq_pi]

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
