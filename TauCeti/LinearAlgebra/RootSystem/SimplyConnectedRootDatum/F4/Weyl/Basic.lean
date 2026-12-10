/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.GeckLattice.Weyl.RootSubgroup

/-!
# Weyl words on the pinned F₄ root table

The empty-word and cons equations for `TauCeti.DynkinType.geckWeylRootIndex`, specialized
to `Fin 4`, evaluate Weyl transport using the explicit forty-eight-root F₄ reflection table.
They use the generic Weyl-word equations and the pinned F₄ simple-root and reflection indices.

`TauCeti.DynkinType.geckSimpleReflectionTorusPoint_F4` writes the action of a simple reflection
on a torus point in the four fundamental-weight coordinates.
-/

public section

namespace TauCeti.DynkinType

/-- The empty Weyl word selects the starting simple root in the pinned F₄ table. -/
@[simp] theorem geckWeylRootIndex_F4_nil (i : Fin 4) :
    F4.geckWeylRootIndex valid_F4 [] i = Fin.castAdd 44 i := by
  exact (F4.geckWeylRootIndex_nil valid_F4 i).trans (simpleIndex_F4 valid_F4 i)

/-- Prepending a node to an F₄ Weyl word applies its tabulated simple reflection. -/
@[simp] theorem geckWeylRootIndex_F4_cons (j : Fin 4) (l : List (Fin 4)) (i : Fin 4) :
    F4.geckWeylRootIndex valid_F4 (j :: l) i =
      f4ReflectionIndex (Fin.castAdd 44 j) (F4.geckWeylRootIndex valid_F4 l i) := by
  calc
    _ = (F4.simplyConnectedRootDatum valid_F4).reflectionPerm (F4.simpleIndex valid_F4 j)
        (F4.geckWeylRootIndex valid_F4 l i) := F4.geckWeylRootIndex_cons valid_F4 j l i
    _ = _ := by
      rw [simplyConnectedRootDatum_F4, simpleIndex_F4 valid_F4 j]
      exact f4SimplyConnectedRootDatum_reflectionPerm _ _

/-- The simple reflection at node `i` changes only the `i`-th fundamental-weight coordinate of a
torus point: it inverts it and multiplies by the neighbouring coordinates, the neighbour `s₂` of
the node `1` across the double bond counted twice. -/
theorem geckSimpleReflectionTorusPoint_F4 {A : Type*} [CommRing A] (i : Fin 4)
    (s : Fin 4 → Aˣ) :
    F4.geckSimpleReflectionTorusPoint valid_F4 i A s =
      Function.update s i ((s i)⁻¹ * ![s 1, s 0 * s 2 ^ 2, s 1 * s 3, s 2] i) := by
  rw [F4.geckSimpleReflectionTorusPoint_def valid_F4 i A, F4.root_simpleIndex valid_F4 i]
  -- Normalize `F4.rank` to `4` inside the instance arguments of the reflection as well.
  dsimp (config := { instances := true }) only [rank] at i s ⊢
  funext j
  by_cases hj : j = i
  · subst hj
    rw [weylReflectTorusPoint_apply_same, Function.update_self, torusCharacter_def,
      Fin.prod_univ_four]
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cartanMatrix_F4,
        CartanMatrix.F₄, Int.reduceNeg, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val, zpow_ofNat, zpow_neg,
        pow_one, pow_zero, mul_one, one_mul, mul_inv_rev, inv_inv, Nat.succ_eq_add_one,
        Nat.reduceAdd] <;>
      apply Additive.ofMul.injective <;> simp only [ofMul_mul, ofMul_inv, ofMul_pow] <;> abel
  · rw [weylReflectTorusPoint_apply_of_ne _ hj, Function.update_of_ne hj]

end TauCeti.DynkinType
