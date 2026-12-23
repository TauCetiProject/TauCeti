/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Torus
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.GeckLattice.Weyl.RootSubgroup

/-!
# Weyl words on the pinned F₄ root table

The empty-word and cons equations for `TauCeti.DynkinType.geckWeylRootIndex`, specialized
to `Fin 4`, evaluate Weyl transport using the explicit forty-eight-root F₄ reflection table.
They use the generic Weyl-word equations and the pinned F₄ simple-root and reflection indices.

`TauCeti.DynkinType.geckSimpleReflectionTorusPoint_F4` writes the action of a simple reflection
on a torus point in the four fundamental-weight coordinates, and
`TauCeti.DynkinType.torusCharacter_root_geckWeylRootIndex_singleton_F4` evaluates the root
attached to a one-letter Weyl word on a torus point through this reflection.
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
  refine (DFunLike.congr_fun (F4.geckSimpleReflectionTorusPoint_def valid_F4 i A) s).trans ?_
  refine funext fun j : Fin 4 ↦ ?_
  obtain rfl | hj := eq_or_ne j i
  · -- The changed coordinate is divided by the value of the simple root.
    refine (weylReflectTorusPoint_apply_same _ j s).trans ?_
    refine (congrArg (fun χ : Aˣ ↦ s j * χ⁻¹) (torusCharacter_root_simpleIndex_F4 j s)).trans ?_
    rw [Function.update_self]
    -- An identity in the commutative group of units, proved additively.
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_div, ofMul_pow]
    abel
  · exact (weylReflectTorusPoint_apply_of_ne _ hj s).trans (Function.update_of_ne hj _ _).symm

/-- **The roots `sⱼ αᵢ` of `F₄` as characters of the torus.** The root attached to the one-letter
Weyl word `[j]` and the node `i` takes at a torus point `s` the value of the simple root at `i`
at the reflection of `s` at the node `j`, written in fundamental-weight coordinates. -/
theorem torusCharacter_root_geckWeylRootIndex_singleton_F4 {A : Type*} [CommRing A] (j i : Fin 4)
    (s : Fin 4 → Aˣ) :
    torusCharacter s
        ((F4.simplyConnectedRootDatum valid_F4).root (F4.geckWeylRootIndex valid_F4 [j] i)) =
      torusCharacter (Function.update s j ((s j)⁻¹ * ![s 1, s 0 * s 2 ^ 2, s 1 * s 3, s 2] j))
        ((F4.simplyConnectedRootDatum valid_F4).root (F4.simpleIndex valid_F4 i)) :=
  (F4.torusCharacter_root_geckWeylRootIndex_singleton valid_F4 j i A s).trans
    (congrArg (torusCharacter · _) (geckSimpleReflectionTorusPoint_F4 j s))

end TauCeti.DynkinType
