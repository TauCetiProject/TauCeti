/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.DemazureProduct
public import TauCeti.GroupTheory.TitsSystem.Coxeter

/-!
# The Demazure product and products of Bruhat cells

Let `(B, N)` be a Tits system in a group `G` with Weyl group `W`. The product of two Bruhat cells
`B u B` and `B v B` is a union of cells, and the Demazure product `u ⋆ v` is the largest element of
`W` whose cell occurs: the cell of `u ⋆ v` is contained in the product, and every cell that meets
the product is that of an element `w ≤ u ⋆ v` for the Bruhat order. If the lengths of `u` and `v`
add up, then `u ⋆ v = u v` and the product is the single cell `B u v B`.

## Main declarations

* `TauCeti.TitsSystem.bruhatCell_demazureMul_subset`: `B (u ⋆ v) B ⊆ (B u B)(B v B)`.
* `TauCeti.TitsSystem.bruhatLE_demazureMul_of_mem_bruhatCell`: if `B w B` meets `(B u B)(B v B)`,
  then `w ≤ u ⋆ v`.

## References

* X. He, *Cordial elements and dimensions of affine Deligne--Lusztig varieties*, Forum Math. Pi 9
  (2021), Paper No. e9, for the Demazure product as the maximum of a product of double cosets of an
  Iwahori subgroup.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter IV, §2.
-/

public section

open scoped Pointwise

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] (T : TitsSystem G)

local prefix:100 "ℓ " => T.simpleGenerators.wordLength
local infixl:70 " ⋆ " => T.coxeterSystem.demazureMul

/-- If the simple reflection `s` lengthens `u`, then `(s u) ⋆ v = s ⋆ (u ⋆ v)`. -/
private theorem simple_mul_demazureMul {s u : T.WeylGroup} (hs : s ∈ T.simple)
    (hu : ℓ (s * u) = ℓ u + 1) (v : T.WeylGroup) : (s * u) ⋆ v = s ⋆ (u ⋆ v) := by
  rw [← T.coxeterSystem.demazureMul_assoc,
    T.coxeterSystem.demazureMul_eq_mul_of_length_mul (u := s) (v := u)
      (by simp only [coxeterSystem_length, hu, T.wordLength_simple hs, add_comm])]

/-- **The cell of the Demazure product occurs in the product of two cells**:
`B (u ⋆ v) B ⊆ (B u B)(B v B)`. -/
theorem bruhatCell_demazureMul_subset (u v : T.WeylGroup) :
    T.bruhatCell (u ⋆ v) ⊆ T.bruhatCell u * T.bruhatCell v := by
  induction u using T.wordLength_induction with
  | one => rw [T.coxeterSystem.one_demazureMul, T.bruhatCell_one, T.subgroupB_mul_bruhatCell]
  | simple_mul s hs u hu ih =>
    rw [T.simple_mul_demazureMul hs hu, ← T.bruhatCell_mul_eq_of_wordLength_le hs (by omega),
      mul_assoc]
    refine subset_trans ?_ (Set.mul_subset_mul_left ih)
    generalize u ⋆ v = w
    have hs' : T.coxeterSystem.simple ⟨s, hs⟩ = s := T.coxeterSystem_simple _
    by_cases h : T.coxeterSystem.IsLeftDescent w ⟨s, hs⟩
    · have hw := T.coxeterSystem.simple_demazureMul_of_isLeftDescent h
      rw [hs'] at hw
      rw [CoxeterSystem.IsLeftDescent, hs', coxeterSystem_length, coxeterSystem_length] at h
      rw [hw, T.bruhatCell_mul_eq_union_of_wordLength_lt hs h]
      exact Set.subset_union_right
    · have hw := T.coxeterSystem.simple_demazureMul_of_not_isLeftDescent h
      rw [hs'] at hw
      rw [hw]
      exact T.subset_bruhatCell_mul_of_mem_simple hs w

/-- **The Demazure product is the largest element in a product of two cells**: if an element of
`(B u B)(B v B)` lies in the cell of `w`, then `w ≤ u ⋆ v` for the Bruhat order. -/
theorem bruhatLE_demazureMul_of_mem_bruhatCell {u v w : T.WeylGroup} {g : G}
    (hg : g ∈ T.bruhatCell u * T.bruhatCell v) (hw : g ∈ T.bruhatCell w) :
    T.coxeterSystem.BruhatLE w (u ⋆ v) := by
  induction u using T.wordLength_induction generalizing g w with
  | one =>
    rw [T.bruhatCell_one, T.subgroupB_mul_bruhatCell] at hg
    rw [T.coxeterSystem.one_demazureMul, T.eq_of_mem_bruhatCell_of_mem hw hg]
  | simple_mul s hs u hu ih =>
    rw [← T.bruhatCell_mul_eq_of_wordLength_le hs (by omega), mul_assoc] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := hg
    obtain ⟨w', hw', -⟩ := T.existsUnique_mem_bruhatCell y
    rw [T.simple_mul_demazureMul hs hu]
    rcases T.bruhatCell_mul_subset_union_of_mem_simple hs _ (Set.mul_mem_mul hx hw') with h | h
    · rw [T.eq_of_mem_bruhatCell_of_mem hw h]
      exact T.coxeterSystem.mul_bruhatLE_demazureMul (T.coxeterSystem.bruhatLE_refl _) (ih hy hw')
    · rw [T.eq_of_mem_bruhatCell_of_mem hw h]
      exact (ih hy hw').trans (T.coxeterSystem.bruhatLE_demazureMul_right _ _)

end TauCeti.TitsSystem
