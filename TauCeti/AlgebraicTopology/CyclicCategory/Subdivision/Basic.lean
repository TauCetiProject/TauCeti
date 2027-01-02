/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.AlgebraicTopology.CyclicCategory.Cover.Basic
public import TauCeti.AlgebraicTopology.CyclicCategory.Factorization

/-!
# Edgewise subdivision on the simplex category

The `r`-fold edgewise subdivision functor sends a nonempty finite ordinal to the ordinal sum
of `r` copies of it. The inclusions of these copies are natural in the ordinal, so a simplicial
operator acts in the original direction on each block.

To compare with subdivision on the cyclic categories, we construct the simplicial functor
by restriction from the paracyclic category. This works because increasing the periods does
not change the first integer where a paracyclic map takes a nonnegative value.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Appendix B, Proposition B.19.
-/

public section

open CategoryTheory Simplicial

namespace TauCeti

variable (r : ℕ) [NeZero r]

namespace ParacyclicCategory

/-- Subdivision preserves the rotation index of each paracyclic morphism. -/
@[simp]
lemma rotationIndex_subdivision_map {m n : ℕ} (f : mk m ⟶ mk n) :
    rotationIndex ((subdivision r).map f) = rotationIndex f :=
  (rotationIndex_eq_iff _ _).2 ((rotationIndex_eq_iff f _).1 rfl)

private lemma fromSimplex_map_simplexPart_subdivision {m n : SimplexCategory} (f : m ⟶ n) :
    fromSimplex.map (simplexPart ((subdivision r).map (fromSimplex.map f))) =
      (subdivision r).map (fromSimplex.map f) := by
  have hi : rotationIndex (fromSimplex.map f) = 0 := by
    have h := rotationIndex_τZPow_comp 0 (m := m.len) (n := n.len) f
    rw [τZPow_zero, Category.id_comp, ofSimplex_eq] at h
    exact h
  have h := τZPow_comp_ofSimplex_simplexPart ((subdivision r).map (fromSimplex.map f))
  -- The subdivided object reduces to the ordinal with the enlarged period.
  erw [rotationIndex_subdivision_map, hi, τZPow_zero, Category.id_comp, ofSimplex_eq] at h
  exact h

end ParacyclicCategory

open ParacyclicCategory

/-- The `r`-fold edgewise subdivision functor on the simplex category. -/
@[expose]
def simplexSubdivision : SimplexCategory ⥤ SimplexCategory where
  obj m := ⦋r * (m.len + 1) - 1⦌
  map f := simplexPart ((subdivision r).map (fromSimplex.map f))
  map_id m := by
    apply fromSimplex.map_injective
    -- The object ⦋r * (m.len + 1) - 1⦌ is the subdivided ordinal by definition.
    erw [fromSimplex_map_simplexPart_subdivision, fromSimplex.map_id,
      (subdivision r).map_id, fromSimplex.map_id]
    rfl
  map_comp f g := by
    apply fromSimplex.map_injective
    -- As in map_id, the simplex and paracyclic object formulas agree by unfolding.
    erw [fromSimplex_map_simplexPart_subdivision, Functor.map_comp, Functor.map_comp,
      Functor.map_comp, fromSimplex_map_simplexPart_subdivision,
      fromSimplex_map_simplexPart_subdivision]
    rfl

/-- The `r`-fold subdivision of the ordinal with `m.len + 1` elements has
`r * (m.len + 1)` elements. -/
@[simp]
lemma simplexSubdivision_obj (m : SimplexCategory) :
    (simplexSubdivision r).obj m = ⦋r * (m.len + 1) - 1⦌ := rfl

/-- The subdivided ordinal has `r` blocks of the original size. -/
@[simp↓]
lemma simplexSubdivision_obj_len_succ (m : SimplexCategory) :
    ((simplexSubdivision r).obj m).len + 1 = r * (m.len + 1) :=
  subdivision_obj_len_succ r (mk m.len)

/-- Restriction of paracyclic subdivision to a simplicial operator. -/
lemma ParacyclicCategory.fromSimplex_map_simplexSubdivision_map {m n : SimplexCategory}
    (f : m ⟶ n) :
    fromSimplex.map ((simplexSubdivision r).map f) =
      (subdivision r).map (fromSimplex.map f) :=
  fromSimplex_map_simplexPart_subdivision r f

/-- Subdivision leaves the periodic extension unchanged at every integer. -/
lemma ParacyclicCategory.fromSimplex_map_simplexSubdivision_map_apply
    {m n : SimplexCategory} (f : m ⟶ n) (x : ℤ) :
    fromSimplex.map ((simplexSubdivision r).map f) x = fromSimplex.map f x := by
  -- The domain and range of the induced paracyclic map have the enlarged periods.
  erw [fromSimplex_map_simplexSubdivision_map, subdivision_map_apply]

instance : (simplexSubdivision r).Faithful where
  map_injective {_ _} _ _ h := by
    apply ParacyclicCategory.fromSimplex.map_injective
    apply (ParacyclicCategory.subdivision r).map_injective
    rw [← ParacyclicCategory.fromSimplex_map_simplexSubdivision_map,
      ← ParacyclicCategory.fromSimplex_map_simplexSubdivision_map, h]

/-- The square of subdivision and the inclusion `Δ ⥤ Λ_∞` commutes. -/
lemma ParacyclicCategory.fromSimplex_comp_subdivision :
    fromSimplex ⋙ subdivision r = simplexSubdivision r ⋙ fromSimplex :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦
    heq_of_eq (fromSimplex_map_simplexSubdivision_map r f).symm

/-- Subdivision from `Λ_r` to `Λ` restricts to edgewise subdivision on `Δ`. -/
lemma CyclicCover.fromSimplex_comp_subdivision :
    CyclicCover.fromSimplex r ⋙ CyclicCover.subdivision r =
      simplexSubdivision r ⋙ CyclicCategory.fromSimplex :=
  congrArg (fun F ↦ F ⋙ toCyclic) (ParacyclicCategory.fromSimplex_comp_subdivision r)

/-- Cyclic subdivision of a simplicial ordinal is its edgewise subdivision. -/
@[simp]
lemma CyclicCover.subdivision_obj_fromSimplex_obj (a : SimplexCategory) :
    (CyclicCover.subdivision r).obj ((CyclicCover.fromSimplex r).obj a) =
      CyclicCategory.fromSimplex.obj ((simplexSubdivision r).obj a) := rfl

/-- Cyclic subdivision of a simplicial operator is its edgewise subdivision. -/
@[simp]
lemma CyclicCover.subdivision_map_fromSimplex_map {a b : SimplexCategory} (f : a ⟶ b) :
    (CyclicCover.subdivision r).map ((CyclicCover.fromSimplex r).map f) =
      CyclicCategory.fromSimplex.map ((simplexSubdivision r).map f) :=
  congrArg toCyclic.map (ParacyclicCategory.fromSimplex_map_simplexSubdivision_map r f).symm

namespace simplexSubdivision

/-- The ordinal map of subdivision preserves the block and acts by `f` within it. -/
@[simp↓]
lemma map_block {m n : SimplexCategory} (f : m ⟶ n) (j : Fin r) (i : Fin (m.len + 1)) :
    ((simplexSubdivision r).map f).toOrderHom
        (Fin.cast (simplexSubdivision_obj_len_succ r m).symm (finProdFinEquiv (j, i))) =
      Fin.cast (simplexSubdivision_obj_len_succ r n).symm
        (finProdFinEquiv (j, f.toOrderHom i)) := by
  apply Fin.ext
  apply Nat.cast_injective (R := ℤ)
  rw [← fromSimplex_map_apply, fromSimplex_map_simplexSubdivision_map_apply]
  simp only [Fin.val_cast, finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    mul_comm _ (j.val : ℤ), fromSimplex_map_apply_add_mul]

/-- The inclusion of block `j` is natural in the ordinal. -/
@[expose]
def blockInclusion (j : Fin r) : 𝟭 SimplexCategory ⟶ simplexSubdivision r where
  app m := SimplexCategory.Hom.mk
    { toFun i := Fin.cast (simplexSubdivision_obj_len_succ r m).symm (finProdFinEquiv (j, i))
      monotone' _ _ h := Nat.add_le_add_right h _ }
  naturality m n f := by
    ext i : 3
    exact (map_block r f j i).symm

@[simp↓]
lemma blockInclusion_app_toOrderHom (j : Fin r) (m : SimplexCategory) (i : Fin (m.len + 1)) :
    ((blockInclusion r j).app m).toOrderHom i =
      Fin.cast (simplexSubdivision_obj_len_succ r m).symm (finProdFinEquiv (j, i)) := rfl

/-- The blocks cover the subdivided ordinal, so a map out of it is determined by its
restrictions to the blocks. -/
lemma hom_ext {m n : SimplexCategory} {f g : (simplexSubdivision r).obj m ⟶ n}
    (h : ∀ j : Fin r, (blockInclusion r j).app m ≫ f = (blockInclusion r j).app m ≫ g) :
    f = g := by
  ext i : 3
  obtain ⟨⟨j, i⟩, rfl⟩ := (finProdFinEquiv.trans
    (finCongr (simplexSubdivision_obj_len_succ r m).symm)).surjective i
  exact congrArg (fun k ↦ k.toOrderHom i) (h j)

end simplexSubdivision

end TauCeti
