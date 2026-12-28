/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.WordMetric.Space
public import TauCeti.Topology.MetricSpace.Coarse.Embedding

/-!
# Word metrics on products of groups

Generating families `P` of `G` and `Q` of `H` give the generating family `P.prod Q` of `G × H` made
of the generators of the two factors. The word length of an element of the product is at least the
word length of each coordinate and at most their sum, so the word metric of `P.prod Q` is coarsely
the product of the word metrics.

## Main definitions

* `Group.Generators.prod P Q`: the generating family of `G × H` made of the generators of the two
  factors.

## Main statements

* `Group.Generators.wordLength_fst_le`, `Group.Generators.wordLength_snd_le`,
  `Group.Generators.wordLength_prod_le_add`: the bounds on word lengths in the product.
* `Group.Generators.isCoarseEmbedding_prod`: the identity is a coarse embedding of the word metric
  of `P.prod Q` into the product of the word metrics.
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
        MonoidHom.inl G H '' range P.val ∪ MonoidHom.inr G H '' range Q.val := by
      ext; simp
    rw [eq_top_iff]
    rintro ⟨g, h⟩ -
    rw [← Prod.fst_mul_snd (g, h), hS]
    refine Subgroup.mul_mem _ ?_ ?_
    · refine Subgroup.closure_mono subset_union_left ?_
      rw [← MonoidHom.map_closure, P.closure_eq_top]
      exact ⟨g, Subgroup.mem_top g, rfl⟩
    · refine Subgroup.closure_mono subset_union_right ?_
      rw [← MonoidHom.map_closure, Q.closure_eq_top]
      exact ⟨h, Subgroup.mem_top h, rfl⟩

variable (Q : Generators H κ)

@[to_additive (attr := simp) prod_val_inl]
theorem prod_val_inl (i : ι) : (P.prod Q).val (.inl i) = (P.val i, 1) :=
  (rfl)

@[to_additive (attr := simp) prod_val_inr]
theorem prod_val_inr (k : κ) : (P.prod Q).val (.inr k) = (1, Q.val k) :=
  (rfl)

/-- The word length of the first coordinate is at most the word length in the product. -/
@[to_additive /-- The word length of the first coordinate is at most the word length in the
product. -/]
theorem wordLength_fst_le (x : G × H) : P.wordLength x.1 ≤ (P.prod Q).wordLength x := by
  simpa using (P.prod Q).wordLength_map_le_mul P (MonoidHom.fst G H) (M := 1)
    (fun i ↦ by cases i <;> simp [P.wordLength_val_le_one]) x

/-- The word length of the second coordinate is at most the word length in the product. -/
@[to_additive /-- The word length of the second coordinate is at most the word length in the
product. -/]
theorem wordLength_snd_le (x : G × H) : Q.wordLength x.2 ≤ (P.prod Q).wordLength x := by
  simpa using (P.prod Q).wordLength_map_le_mul Q (MonoidHom.snd G H) (M := 1)
    (fun i ↦ by cases i <;> simp [Q.wordLength_val_le_one]) x

/-- The word length in the product is at most the sum of the word lengths of the coordinates. -/
@[to_additive wordLength_prod_le_add /-- The word length in the product is at most the sum of the
word lengths of the coordinates. -/]
theorem wordLength_prod_le_add (x : G × H) :
    (P.prod Q).wordLength x ≤ P.wordLength x.1 + Q.wordLength x.2 := by
  have h₁ := P.wordLength_map_le_mul (P.prod Q) (MonoidHom.inl G H) (M := 1)
    (fun i ↦ by simpa using (P.prod Q).wordLength_val_le_one (.inl i)) x.1
  have h₂ := Q.wordLength_map_le_mul (P.prod Q) (MonoidHom.inr G H) (M := 1)
    (fun k ↦ by simpa using (P.prod Q).wordLength_val_le_one (.inr k)) x.2
  rw [one_mul, MonoidHom.inl_apply] at h₁
  rw [one_mul, MonoidHom.inr_apply] at h₂
  calc (P.prod Q).wordLength x = (P.prod Q).wordLength ((x.1, 1) * (1, x.2)) := by simp
    _ ≤ _ := ((P.prod Q).wordLength_mul_le _ _).trans (add_le_add h₁ h₂)

/-- The word metric of the product family is coarsely the product of the word metrics. -/
@[to_additive isCoarseEmbedding_prod /-- The word metric of the product family is coarsely the
product of the word metrics. -/]
theorem isCoarseEmbedding_prod :
    IsCoarseEmbedding fun x : (P.prod Q).WithWordMetric ↦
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
  refine ⟨bornologous_iff.2 fun R ↦ ⟨R, fun x y hxy ↦ ?_⟩, fun S ↦ ⟨2 * S, fun x y hxy ↦ ?_⟩⟩
  · rw [hd]
    rw [(P.prod Q).dist_eq_wordLength] at hxy
    exact max_le ((Nat.cast_le.2 (P.wordLength_fst_le Q _)).trans hxy)
      ((Nat.cast_le.2 (P.wordLength_snd_le Q _)).trans hxy)
  · rw [hd, max_le_iff] at hxy
    rw [(P.prod Q).dist_eq_wordLength]
    calc ((P.prod Q).wordLength _ : ℝ) ≤ P.wordLength _ + Q.wordLength _ := by
          exact_mod_cast P.wordLength_prod_le_add Q _
      _ ≤ 2 * S := by linarith [hxy.1, hxy.2]

end Group.Generators
