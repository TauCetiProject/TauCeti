/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Basic
public import TauCeti.CategoryTheory.Exact.QConstruction.Extension.Basic
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy

/-!
# Quillen's category of extensions is contractible

The classifying space of Quillen's category of extensions `ExtQ(E)` is contractible, for every exact
category `E`. The comparison of the Q-construction with the group completion of the groupoid of
isomorphisms uses this to show that the localization of `ExtQ(E)` at the action of that groupoid is
contractible. This localization, and not `ExtQ(E)` itself, is the total space of the fibration over
`Q(E)`.

For a conflation `A ↣ B ↠ C` there are morphisms of `ExtQ(E)`

```text
(A ↣ B ↠ C) ⟶ (0 ↣ B = B) ⟵ (0 ↣ 0 = 0),
```

the first given by the identity of `B` and the second by the inflation `0 ↣ B`. Both are natural, so
they join the identity functor to a constant functor.

## Main definitions

* `TauCeti.ExactStructure.ExtQ.zeroKernel`: the functor `(A ↣ B ↠ C) ↦ (0 ↣ B = B)`.

## Main results

* `TauCeti.ExactStructure.ExtQ.contractibleSpace_classifyingSpace`: the classifying space of
  `ExtQ(E)` is contractible.

## References

* Daniel Grayson, *Higher algebraic K-theory: II (after Daniel Quillen)*, in *Algebraic K-theory
  (Evanston 1976)*, Lecture Notes in Mathematics **551** (1976), 217--240.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter IV,
  Exercise 7.3, where contractibility is deduced from a subdivision instead.
-/

public section

open CategoryTheory Limits ZeroObject

universe v u

namespace TauCeti.ExactStructure.ExtQ

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

variable (E : ExactStructure C)

/-- The functor from `ExtQ(E)` to itself which sends a conflation `A ↣ B ↠ C` to `0 ↣ B = B`.
Its body is exposed because the statements on its values on morphisms typecheck only by its values
on objects. -/
@[expose]
noncomputable def zeroKernel : E.ExtQ ⥤ E.ExtQ where
  obj S := ⟨_, E.conflation_zero_id S.X₂⟩
  map h := ⟨𝟙 0, h.middleMap, E.isInflation_id 0, h.isInflation_middleMap, by simp⟩
  map_id S := hom_ext rfl
  map_comp h k := hom_ext rfl

@[simp]
theorem zeroKernel_obj (S : E.ExtQ) : (zeroKernel E).obj S = ⟨_, E.conflation_zero_id S.X₂⟩ :=
  rfl

@[simp]
theorem zeroKernel_map_kernelMap {S T : E.ExtQ} (h : S ⟶ T) :
    ((zeroKernel E).map h).kernelMap = 𝟙 0 :=
  rfl

@[simp]
theorem zeroKernel_map_middleMap {S T : E.ExtQ} (h : S ⟶ T) :
    ((zeroKernel E).map h).middleMap = h.middleMap :=
  rfl

/-- The natural morphism from `A ↣ B ↠ C` to `0 ↣ B = B` given by the identity of `B`. -/
private noncomputable def toZeroKernel : 𝟭 E.ExtQ ⟶ zeroKernel E where
  app S := ⟨0, 𝟙 S.X₂, E.isInflation_zero _, E.isInflation_id _,
    (isZero_zero C).eq_of_src _ _⟩
  -- The maps of middle terms of both composites are composites with an identity by definition.
  naturality _ _ h := hom_ext ((Category.comp_id h.middleMap).trans
    (Category.id_comp h.middleMap).symm)

/-- The natural morphism from `0 ↣ 0 = 0` to `0 ↣ B = B` given by the inflation `0 ↣ B`. -/
private noncomputable def constToZeroKernel :
    (Functor.const E.ExtQ).obj ⟨_, E.conflation_zero_id 0⟩ ⟶ zeroKernel E where
  app S := ⟨𝟙 0, 0, E.isInflation_id _, E.isInflation_zero _, by simp⟩
  naturality _ _ _ := hom_ext ((isZero_zero C).eq_of_src _ _)

/-- **Quillen's category of extensions is contractible**: the classifying space of `ExtQ(E)` is
contractible for every exact category `E`. -/
instance contractibleSpace_classifyingSpace :
    ContractibleSpace (TauCeti.CategoryTheory.classifyingSpace E.ExtQ) :=
  TauCeti.CategoryTheory.contractibleSpace_classifyingSpace_of_zigzag
    ((Zigzag.of_hom (toZeroKernel E)).trans (Zigzag.of_inv (constToZeroKernel E)))

end TauCeti.ExactStructure.ExtQ
