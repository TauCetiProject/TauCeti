/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Cover.Deck
public import TauCeti.AlgebraicTopology.CyclicCategory.Subdivision.Basic
import Mathlib.Tactic.Ring

/-!
# Blocks of cyclic subdivision

Deck transformations permute the block inclusions of edgewise subdivision. This is
the indexing calculation in Nikolaus–Scholze, *On topological cyclic homology*,
Appendix B, Proposition B.19.
-/

public section

open CategoryTheory

namespace TauCeti.CyclicCover

variable (r : ℕ) [NeZero r]

open ParacyclicCategory

lemma fromSimplex_comp_subdivision_map {a b : SimplexCategory} (f : a ⟶ b) :
    (fromSimplex r ⋙ subdivision r).map f =
      CyclicCategory.fromSimplex.map ((simplexSubdivision r).map f) :=
  congrArg toCyclic.map (fromSimplex_map_simplexSubdivision_map r f).symm

/-- Include one summand of a subdivided ordinal in the cyclic category. -/
@[expose]
def blockInclusion (j : Fin r) :
    CyclicCategory.fromSimplex ⟶ fromSimplex r ⋙ subdivision r where
  app a := CyclicCategory.fromSimplex.map ((simplexSubdivision.blockInclusion r j).app a)
  naturality a b f := by
    -- Subdivision and the simplex inclusion have definitionally equal object formulas.
    erw [fromSimplex_comp_subdivision_map, ← CyclicCategory.fromSimplex.map_comp,
      ← CyclicCategory.fromSimplex.map_comp]
    exact congrArg CyclicCategory.fromSimplex.map
      ((simplexSubdivision.blockInclusion r j).naturality f)

@[simp]
lemma blockInclusion_app (j : Fin r) (a : SimplexCategory) :
    (blockInclusion r j).app a =
      CyclicCategory.fromSimplex.map ((simplexSubdivision.blockInclusion r j).app a) := rfl

/-- Deck translation by `k` periods carries block `j` to block `j + k`. -/
lemma blockInclusion_comp_deckZMod (a : SimplexCategory) (j k : Fin r) :
    (blockInclusion r j).app a ≫ (subdivision r).map
      ((deckZMod r (k.val : ZMod r)).app ((fromSimplex r).obj a)) =
    (blockInclusion r (j + k)).app a := by
  -- Choose the lift of k for which the translated block lies in the first period.
  have hk : (↑(((j + k).val : ℤ) - j.val) : ZMod r) = k.val := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Fin.val_add, ZMod.natCast_mod,
      Nat.cast_add, add_sub_cancel_left]
  rw [← hk, deckZMod_app_intCast, subdivision_map_toCover_map]
  -- On the cover, read each block via the representative of its periodic extension.
  change toCyclic.map (ParacyclicCategory.fromSimplex.map
    ((simplexSubdivision.blockInclusion r j).app a)) ≫ toCyclic.map _ =
    toCyclic.map (ParacyclicCategory.fromSimplex.map
      ((simplexSubdivision.blockInclusion r (j + k)).app a))
  -- The subdivided ordinal and the length formula for the target agree definitionally.
  erw [← Functor.map_comp]
  apply congrArg toCyclic.map
  apply hom_ext_of_le
  intro i hi
  let t : Fin (a.len + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  have he (b : Fin r) :
      (ParacyclicCategory.fromSimplex.map ((simplexSubdivision.blockInclusion r b).app a)) i =
        (i : ℤ) + ((a.len : ℤ) + 1) * b.val := by
    have h := fromSimplex_map_apply ((simplexSubdivision.blockInclusion r b).app a) t
    refine h.trans ?_
    rw [simplexSubdivision.blockInclusion_app_toOrderHom, Fin.val_cast,
      finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  -- Unfold the two period formulas before composing the underlying maps on ℤ.
  erw [ParacyclicCategory.comp_apply, subdivision_map_apply, τZPow_apply, he, he]
  rw [fromSimplex_obj_as_len]
  ring

end TauCeti.CyclicCover
