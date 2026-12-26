/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Subdivision.Basic
public import TauCeti.AlgebraicTopology.SimplexCategory.OrdinalSum.Basic

/-!
# Decomposition of edgewise subdivision by ordinal sums

Subdivision into `r + 1` blocks is the ordinal sum of subdivision into `r` blocks and the
identity. This factors the indexing functor into a diagonal, a product and an ordinal sum
for the cofinality argument of Nikolaus and Scholze, Appendix B, Proposition B.19.
-/

public section

open CategoryTheory AugmentedSimplexCategory

namespace TauCeti.simplexSubdivision

open ParacyclicCategory

private lemma ext_of_periodic {F G : SimplexCategory ⥤ SimplexCategory}
    (hlen : ∀ m, (F.obj m).len + 1 = (G.obj m).len + 1)
    (hmap : ∀ {m n} (f : m ⟶ n) (i : Fin ((F.obj m).len + 1)),
      fromSimplex.map (F.map f) i = fromSimplex.map (G.map f) i) :
    F = G := by
  refine CategoryTheory.Functor.ext (fun m ↦ SimplexCategory.ext (Nat.succ.inj (hlen m)))
    fun m n f ↦ ?_
  ext i : 3
  apply Fin.ext
  apply Nat.cast_injective (R := ℤ)
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    SimplexCategory.eqToHom_toOrderHom, OrderEmbedding.toOrderHom_coe,
    OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply, Fin.val_cast]
  rw [← fromSimplex_map_apply, ← fromSimplex_map_apply, Fin.val_cast, hmap]

/-- One-fold subdivision leaves the simplex category unchanged. -/
@[simp]
lemma one : simplexSubdivision 1 = 𝟭 SimplexCategory := by
  refine ext_of_periodic (fun m ↦ by simp) fun {m n} f i ↦ ?_
  exact fromSimplex_map_simplexSubdivision_map_apply 1 f i

variable (r : ℕ) [NeZero r]

private lemma map_sum {m n : SimplexCategory} (f : m ⟶ n)
    (i : Fin ((tensorObjOf ((simplexSubdivision r).obj m) m).len + 1)) :
    fromSimplex.map (tensorHomOf ((simplexSubdivision r).map f) f) i =
      fromSimplex.map f i := by
  obtain ⟨i, rfl⟩ := (Fin.rightInverse_cast
    (Nat.succ_add ((simplexSubdivision r).obj m).len (m.len + 1))).surjective i
  induction i using Fin.addCases with
  | left i =>
    rw [fromSimplex_map_apply, tensorHomOf_apply_castAdd]
    simp only [Fin.val_cast, Fin.val_castAdd]
    rw [← fromSimplex_map_apply, fromSimplex_map_simplexSubdivision_map_apply]
  | right i =>
    rw [fromSimplex_map_apply, tensorHomOf_apply_natAdd]
    simp only [Fin.val_cast, Fin.val_natAdd, Nat.succ_eq_add_one, simplexSubdivision_obj_len_succ,
      Nat.cast_add,
      Nat.cast_mul, Nat.cast_one, add_comm ((r : ℤ) * _), fromSimplex_map_apply_add_mul]

/-- Split off the last block of edgewise subdivision as an ordinal summand. -/
lemma succ : simplexSubdivision (r + 1) = CategoryTheory.Functor.diag SimplexCategory ⋙
    (simplexSubdivision r).prod (𝟭 _) ⋙ SimplexCategory.ordinalSum := by
  symm
  refine ext_of_periodic (fun m ↦ ?_) fun {m n} f i ↦ ?_
  · -- The length of the ordinal sum is the sum of the lengths plus one.
    change ((simplexSubdivision r).obj m).len + m.len + 1 + 1 =
      ((simplexSubdivision (r + 1)).obj m).len + 1
    rw [simplexSubdivision_obj_len_succ, Nat.succ_mul, ← simplexSubdivision_obj_len_succ]
    omega
  · rw [fromSimplex_map_simplexSubdivision_map_apply (r + 1)]
    simp only [Functor.comp_map, Functor.prod_map, Functor.diag_map, Functor.id_map,
      SimplexCategory.ordinalSum_map]
    exact map_sum r f i

end TauCeti.simplexSubdivision
