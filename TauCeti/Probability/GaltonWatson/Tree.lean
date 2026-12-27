/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Combinatorics.Tree.Plane.LocalTopology
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
import TauCeti.Probability.ProductMeasure

/-!
# The Bienaymé–Galton–Watson tree

Let `ν` be an offspring law on `ℕ`. Give every Ulam–Harris address `u : List ℕ` an independent
number of children `d u` of law `ν`, and keep only the addresses that are actually reached from the
root: this is `TauCeti.prune d`, a random locally finite plane tree. Its law
`MeasureTheory.Measure.bgwLaw ν` is the law of the Bienaymé–Galton–Watson (BGW) tree with offspring
law `ν` (Neveu's construction). The space `TauCeti.LocallyFiniteTree` carries the σ-algebra
induced by the product σ-algebra on `List ℕ → ℕ`.

## Main definitions

* `MeasureTheory.Measure.bgwLaw ν`: the image under `TauCeti.prune` of the product measure
  `Measure.infinitePi fun _ : List ℕ ↦ ν`.

## Main statements

* `MeasureTheory.Measure.bgwLaw_truncate`: the cylinder formula. For a finite plane tree `t` of
  height at most `h`, the truncation of the BGW tree at height `h` is `t` with probability
  `∏ ν {k_u(t)}`, the product over the vertices `u` of `t` of depth less than `h`.
* `MeasureTheory.Measure.bgwLaw_singleton`: a finite plane tree `t` has probability
  `∏_{u ∈ t} ν {k_u(t)}`, the product over its depth-first word of numbers of children.
* `MeasureTheory.Measure.map_rootDegree_bgwLaw`: the root of the BGW tree has `ν` children.
* `MeasureTheory.Measure.bgwLaw_dirac`: with deterministic offspring number `b`, the BGW tree is
  the complete `b`-ary tree.

## References

* J. Neveu, *Arbres et processus de Galton–Watson*, Ann. Inst. H. Poincaré Probab. Statist. 22
  (1986), 199–207, §3, proof of the Proposition, pp. 202–203.
* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), Propositions 1.3
  and 1.4.
* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, §2.2, (10) and (11), p. 6.
-/

public section

open MeasureTheory

namespace MeasureTheory.Measure

open TauCeti TauCeti.LocallyFiniteTree

/-- The law of the Bienaymé–Galton–Watson tree with offspring law `ν`: every address receives an
independent number of children of law `ν`, and `TauCeti.prune` keeps the addresses that are
reached from the root. -/
noncomputable def bgwLaw (ν : Measure ℕ) : Measure LocallyFiniteTree :=
  (infinitePi fun _ : List ℕ ↦ ν).map prune

/-- Unfolding `MeasureTheory.Measure.bgwLaw`. -/
theorem bgwLaw_def (ν : Measure ℕ) : bgwLaw ν = (infinitePi fun _ : List ℕ ↦ ν).map prune :=
  (rfl)

/-- `bgwLaw ν` is zero unless `ν` is a probability measure. -/
theorem bgwLaw_of_not_isProbabilityMeasure {ν : Measure ℕ} (hν : ¬IsProbabilityMeasure ν) :
    bgwLaw ν = 0 := by
  rw [bgwLaw, TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
    (μ := fun _ : List ℕ ↦ ν) fun h ↦ hν (h []), Measure.map_zero]

/-- The law of the BGW tree of a probability offspring law is a probability measure. -/
instance (ν : Measure ℕ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (bgwLaw ν) := by
  rw [bgwLaw]
  infer_instance

/-- For an arbitrary measure `ν`, the law `bgwLaw ν` is zero or a probability measure. -/
instance (ν : Measure ℕ) : IsZeroOrProbabilityMeasure (bgwLaw ν) := by
  by_cases hν : IsProbabilityMeasure ν
  · infer_instance
  · rw [bgwLaw_of_not_isProbabilityMeasure hν]
    infer_instance

/-- **Cylinder formula.** For a finite plane tree `t` of height at most `h`, the truncation of the
BGW tree at height `h` is `t` with probability `∏ ν {k_u(t)}`, the product over the vertices `u` of
`t` of depth less than `h`, listed in depth-first order. The vertices at depth `h` contribute no
factor: the truncation does not see their numbers of children. -/
theorem bgwLaw_truncate (ν : Measure ℕ) [IsProbabilityMeasure ν] {h : ℕ} {t : PlaneTree Unit}
    (ht : t.height ≤ h) :
    bgwLaw ν {T : LocallyFiniteTree | T.truncate h = t} =
      ((t.vertices.filter fun u ↦ u.length < h).map fun u ↦ ν {t.degreeAt u}).prod := by
  have hpre : prune ⁻¹' {T : LocallyFiniteTree | T.truncate h = t} =
      Set.pi (t.vertices.filter fun u ↦ u.length < h).toFinset fun u ↦ {t.degreeAt u} := by
    ext d
    simp [truncate_prune_eq_iff, ht]
  rw [bgwLaw, map_apply measurable_prune (measurableSet_setOf_truncate_eq h t),
    hpre, infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _,
    List.prod_toFinset _ (t.nodup_vertices.filter _)]

/-- A finite plane tree `t` is the BGW tree with probability `∏_{u ∈ t} ν {k_u(t)}`, the product
over the depth-first word `t.degrees` of numbers of children of its vertices (Le Gall, Proposition
1.4; Abraham–Delmas, (11)). -/
theorem bgwLaw_singleton (ν : Measure ℕ) [IsProbabilityMeasure ν] (t : PlaneTree Unit) :
    bgwLaw ν {t.toLocallyFinite} = (t.degrees.map fun k ↦ ν {k}).prod := by
  have hset : ({t.toLocallyFinite} : Set LocallyFiniteTree) =
      {T : LocallyFiniteTree | T.truncate (t.height + 1) = t} := by
    ext T
    simp
  have hfilter : (t.vertices.filter fun u ↦ u.length < t.height + 1) = t.vertices :=
    List.filter_eq_self.2 fun u hu ↦ by simpa [Nat.lt_succ_iff] using PlaneTree.length_le_height hu
  rw [hset, bgwLaw_truncate ν (Nat.le_succ _), hfilter, PlaneTree.degrees_eq_map_degreeAt,
    List.map_map, Function.comp_def]

/-- The root of the BGW tree has a number of children of law `ν`. -/
theorem map_rootDegree_bgwLaw (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (bgwLaw ν).map rootDegree = ν := by
  have h : rootDegree ∘ prune = fun d : List ℕ → ℕ ↦ d [] := funext rootDegree_prune
  rw [bgwLaw, map_map measurable_rootDegree measurable_prune, h]
  exact infinitePi_map_eval _ []

/-- With the deterministic offspring number `b`, the BGW tree is the complete `b`-ary tree. -/
@[simp]
theorem bgwLaw_dirac (b : ℕ) : bgwLaw (dirac b) = dirac (prune fun _ ↦ b) := by
  rw [bgwLaw, infinitePi_dirac (fun _ : List ℕ ↦ b), map_dirac' measurable_prune]

end MeasureTheory.Measure

/-! ### Checks -/

section Checks

open MeasureTheory Measure TauCeti TauCeti.PlaneTree

/-- With offspring law `½ δ₀ + ½ δ₂`, the cherry `node [leaf, leaf]` is the BGW tree with
probability `⅛ = ½ · ½ · ½`: the root has two children and both are leaves. -/
example :
    bgwLaw ((2 : ENNReal)⁻¹ • dirac 0 + (2 : ENNReal)⁻¹ • dirac 2)
        {(node () [node () [], node () []]).toLocallyFinite} = 2⁻¹ * 2⁻¹ * 2⁻¹ := by
  have : IsProbabilityMeasure ((2 : ENNReal)⁻¹ • dirac 0 + (2 : ENNReal)⁻¹ • dirac 2) := by
    constructor
    simp [ENNReal.inv_two_add_inv_two]
  rw [bgwLaw_singleton]
  simp [mul_assoc]

/-- With offspring law `δ₀`, the BGW tree is the one-vertex tree. -/
example : bgwLaw (dirac 0) = dirac (leaf ()).toLocallyFinite := by
  rw [bgwLaw_dirac, ← prune_degreeAt]
  congr 2
  funext u
  rcases u with _ | ⟨_ | j, v⟩ <;> simp [leaf_def]

end Checks
