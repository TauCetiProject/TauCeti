/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.WordMetric.Space
public import TauCeti.Topology.MetricSpace.Coarse.Embedding
import TauCeti.Algebra.Group.Subgroup.Closure

/-!
# Word metrics on products of groups

Generating families `P` of `G` and `Q` of `H` give the generating family `P.prod Q` of `G × H` made
of the generators of the two factors. The word length of an element of the product is the sum of the
word lengths of its coordinates, so the word metric of `P.prod Q` is coarsely the product of the
word metrics.

## Main definitions

* `Group.Generators.prod P Q`: the generating family of `G × H` made of the generators of the two
  factors.

## Main statements

* `Group.Generators.wordLength_prod`: the word length in the product is the sum of the word lengths
  of the coordinates.
* `Group.Generators.isCoarseEquivalence_prod`: the identity is a coarse equivalence from the word
  metric of `P.prod Q` to the product of the word metrics.
-/

public section

open Metric Set

namespace Group.Generators

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι)

/-- The generating family of `G × H` made of the generators of `G` in the first factor and the
generators of `H` in the second. -/
@[to_additive prod /-- The generating family of `G × H` made of the generators of `G` in the first
summand and the generators of `H` in the second. -/]
def prod (Q : Generators H κ) : Generators (G × H) (ι ⊕ κ) where
  val := Sum.elim (fun i ↦ (P.val i, 1)) fun k ↦ (1, Q.val k)
  closure_eq_top := by
    have hS : range (Sum.elim (fun i ↦ (P.val i, 1)) fun k ↦ ((1 : G), Q.val k)) =
        range P.val ×ˢ {1} ∪ {1} ×ˢ range Q.val := by
      ext; simp [Prod.ext_iff, eq_comm]
    rw [hS, Subgroup.closure_prod_one_union_one_prod, P.closure_eq_top, Q.closure_eq_top,
      Subgroup.top_prod_top]

variable (Q : Generators H κ)

@[to_additive (attr := simp) prod_val_inl]
theorem prod_val_inl (i : ι) : (P.prod Q).val (.inl i) = (P.val i, 1) :=
  (rfl)

@[to_additive (attr := simp) prod_val_inr]
theorem prod_val_inr (k : κ) : (P.prod Q).val (.inr k) = (1, Q.val k) :=
  (rfl)

/-- The word length in the product is the sum of the word lengths of the coordinates. -/
@[to_additive (attr := simp) wordLength_prod /-- The word length in the product is the sum of the
word lengths of the coordinates. -/]
theorem wordLength_prod (x : G × H) :
    (P.prod Q).wordLength x = P.wordLength x.1 + Q.wordLength x.2 := by
  apply le_antisymm
  · have h₁ := P.wordLength_map_le_mul (P.prod Q) (MonoidHom.inl G H) (M := 1)
      (fun i ↦ by simpa using (P.prod Q).wordLength_val_le_one (.inl i)) x.1
    have h₂ := Q.wordLength_map_le_mul (P.prod Q) (MonoidHom.inr G H) (M := 1)
      (fun k ↦ by simpa using (P.prod Q).wordLength_val_le_one (.inr k)) x.2
    rw [one_mul, MonoidHom.inl_apply] at h₁
    rw [one_mul, MonoidHom.inr_apply] at h₂
    calc (P.prod Q).wordLength x = (P.prod Q).wordLength ((x.1, 1) * (1, x.2)) := by simp
      _ ≤ _ := ((P.prod Q).wordLength_mul_le _ _).trans (add_le_add h₁ h₂)
  · -- The sum of the word lengths of the coordinates is a seminorm, at most `1` on the generators.
    let N : GroupSeminorm (G × H) := P.groupNorm.toGroupSeminorm.comp (MonoidHom.fst G H) +
      Q.groupNorm.toGroupSeminorm.comp (MonoidHom.snd G H)
    let := N.toSeminormedGroup
    have hN (y : G × H) : ‖y‖ = (P.wordLength y.1 + Q.wordLength y.2 : ℝ) := rfl -- by def. of `N`
    have h := (P.prod Q).norm_map_le_mul_wordLength (MonoidHom.id (G × H)) (M := 1)
      (fun j ↦ by cases j <;> simp [hN, wordLength_val_le_one]) x
    rw [MonoidHom.id_apply, hN, one_mul] at h
    exact_mod_cast h

/-- The word metric of the product family is coarsely the product of the word metrics. -/
@[to_additive isCoarseEquivalence_prod /-- The word metric of the product family is coarsely the
product of the word metrics. -/]
theorem isCoarseEquivalence_prod :
    IsCoarseEquivalence fun x : (P.prod Q).WithWordMetric ↦
      (P.toWithWordMetric ((P.prod Q).toWithWordMetric.symm x).1,
        Q.toWithWordMetric ((P.prod Q).toWithWordMetric.symm x).2) := by
  have hd (x y : (P.prod Q).WithWordMetric) :
      dist (P.toWithWordMetric ((P.prod Q).toWithWordMetric.symm x).1,
          Q.toWithWordMetric ((P.prod Q).toWithWordMetric.symm x).2)
        (P.toWithWordMetric ((P.prod Q).toWithWordMetric.symm y).1,
          Q.toWithWordMetric ((P.prod Q).toWithWordMetric.symm y).2) =
      max (P.wordLength (((P.prod Q).toWithWordMetric.symm x)⁻¹ *
          (P.prod Q).toWithWordMetric.symm y).1 : ℝ)
        (Q.wordLength (((P.prod Q).toWithWordMetric.symm x)⁻¹ *
          (P.prod Q).toWithWordMetric.symm y).2 : ℝ) := by
    simp [Prod.dist_eq, P.dist_toWithWordMetric, Q.dist_toWithWordMetric]
  refine isCoarseEquivalence_iff.2 ⟨⟨bornologous_iff.2 fun R ↦ ⟨R, fun x y hxy ↦ ?_⟩,
    fun S ↦ ⟨2 * S, fun x y hxy ↦ ?_⟩⟩, 0, fun y ↦ ⟨(P.prod Q).toWithWordMetric
      (P.toWithWordMetric.symm y.1, Q.toWithWordMetric.symm y.2), by simp⟩⟩
  · rw [hd]
    rw [(P.prod Q).dist_eq_wordLength, wordLength_prod, Nat.cast_add] at hxy
    exact max_le ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hxy)
      ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hxy)
  · rw [hd, max_le_iff] at hxy
    rw [(P.prod Q).dist_eq_wordLength, wordLength_prod, Nat.cast_add]
    linarith [hxy.1, hxy.2]

end Group.Generators
