/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.ActionCategory.Functor

/-!
# The K-theory space `K(S) = B(S⁻¹S)`

Let `S` be a monoidal category, in practice a symmetric monoidal groupoid. Its K-theory space is the
classifying space `K(S) = B(S⁻¹S)` of Quillen's category `S⁻¹S`
(`TauCeti.MonoidalActionCategory.Loc S S`), based at the vertex of the unit object
`(𝟙_ S, 𝟙_ S)`, and its K-groups are the homotopy groups `Kₙ(S) = πₙ(K(S))` at this base point;
for `n = 0` this is the set of path components of `K(S)`.

When `S` is braided, the coordinate swap `(a, b) ↦ (b, a)` of `S⁻¹S`
(`TauCeti.MonoidalActionCategory.locSwap`) inverts path components for the tensor product, in the
sense that the vertex of `x ⊗ swap x` is joined to the base point, by the edge of the morphism
`TauCeti.MonoidalActionCategory.toTensorLocSwap x`. These edges are chosen object by object, so
this says nothing about the swap as a map of spaces.

The construction is meant for symmetric monoidal groupoids: Quillen's group completion theorem
says that `K(S)` is a group completion of the classifying space of `S` when `S` is a symmetric
monoidal groupoid whose translations are faithful. The classifying space of a category with more
morphisms can lose the information: the category of finitely generated projective modules over a
ring, with all linear maps, has the zero module as an initial object, so its classifying space is
contractible. The input to the construction is the groupoid of its isomorphisms instead.

## Main definitions

* `TauCeti.MonoidalActionCategory.kTheorySpace`: the K-theory space `K(S) = B(S⁻¹S)`.
* `TauCeti.MonoidalActionCategory.unitVertex`: its base point, the vertex of `(𝟙_ S, 𝟙_ S)`.
* `TauCeti.MonoidalActionCategory.KGroup`: the K-groups `Kₙ(S) = πₙ(K(S))`.

## Main results

* `TauCeti.MonoidalActionCategory.joined_unitVertex_vertex_tensorObj_locSwap`: the vertex of
  `x ⊗ swap x` lies in the path component of the base point.

## References

* D. Grayson, *Higher algebraic K-theory II (after Daniel Quillen)*, in *Algebraic K-theory
  (Evanston 1976)*, Lecture Notes in Math. 551, Springer, 1976, pp. 217–240.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Grad. Stud. Math. 145, AMS,
  2013, Chapter IV, Definition 4.3 and Lemma 4.3.1, p. IV.38.
-/

public section

universe v u

open CategoryTheory MonoidalCategory TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace
open scoped Topology

namespace TauCeti.MonoidalActionCategory

variable (S : Type u) [Category.{v} S] [MonoidalCategory S]

/-- **The K-theory space** `K(S) = B(S⁻¹S)` of a monoidal category `S`: the classifying space of
Quillen's category `S⁻¹S`. It is meant for symmetric monoidal groupoids `S`. -/
noncomputable abbrev kTheorySpace : TopCat.{max u v} :=
  classifyingSpace (Loc S S)

/-- The base point of `K(S)`: the vertex of the object `(𝟙_ S, 𝟙_ S)` of `S⁻¹S`, which is the unit
of its tensor product when `S` is braided. -/
noncomputable abbrev unitVertex : kTheorySpace S :=
  vertex (⟨𝟙_ (S × S)⟩ : Loc S S)

/-- **The K-groups** `Kₙ(S) = πₙ(K(S))` of a monoidal category `S`, based at the vertex of
`(𝟙_ S, 𝟙_ S)`. For `n = 0` this is the set of path components of `K(S)`, by Mathlib's
`HomotopyGroup.pi0EquivZerothHomotopy`. -/
abbrev KGroup (n : ℕ) : Type (max u v) :=
  π_ n (kTheorySpace S) (unitVertex S)

variable {S}

/-- For every object `x` of `S⁻¹S`, the vertex of `x ⊗ swap x` lies in the path component of the
base point of `K(S)`: it is joined to it by the edge of `toTensorLocSwap x`. -/
lemma joined_unitVertex_vertex_tensorObj_locSwap [BraidedCategory S] (x : Loc S S) :
    Joined (unitVertex S) (vertex (x ⊗ (locSwap S).obj x)) :=
  ⟨edge (toTensorLocSwap x)⟩

end TauCeti.MonoidalActionCategory
