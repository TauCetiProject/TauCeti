/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Bi-invariant functions on tuples and conjugation-invariant functions

For a subgroup `H` of a group `G`, a function on `H × (ι → G)` that is invariant under
`(h, t) ↦ (a * h * b, a * t * b)` for `a b : H` is determined by its values on
`{1} × (ι → G)`. These values form a function on `ι → G` that is invariant under simultaneous
conjugation by `H`. This file records that the two sets of functions are in bijection.

## Main results

* `Subgroup.biInvariantFunctions`: the functions on `H × (ι → G)` invariant under diagonal
  left and right multiplication by `H`.
* `Subgroup.conjInvariantFunctions`: the functions on `ι → G` invariant under simultaneous
  conjugation by `H`.
* `Subgroup.biInvariantEquivConjInvariant`: restriction to `{1} × (ι → G)` is a bijection from
  the first set onto the second.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.4.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] (H : Subgroup G) (ι X : Type*)

/-- The functions `f : H × (ι → G) → X` with `f (a * h * b, a * t * b) = f (h, t)`
for all `a b h : H` and `t : ι → G`, where `a` and `b` act on each coordinate of `t`. -/
def biInvariantFunctions : Set (H × (ι → G) → X) :=
  {f | ∀ (a b h : H) (t : ι → G),
    f (a * h * b, fun i => (a : G) * t i * (b : G)) = f (h, t)}

/-- The functions `F : (ι → G) → X` with `F (c * t * c⁻¹) = F t` for all `c : H` and
`t : ι → G`, where `c` conjugates each coordinate of `t`. -/
def conjInvariantFunctions : Set ((ι → G) → X) :=
  {F | ∀ (c : H) (t : ι → G), F (fun i => (c : G) * t i * (c : G)⁻¹) = F t}

variable {H ι X}

theorem mem_biInvariantFunctions_iff {f : H × (ι → G) → X} :
    f ∈ H.biInvariantFunctions ι X ↔ ∀ (a b h : H) (t : ι → G),
      f (a * h * b, fun i => (a : G) * t i * (b : G)) = f (h, t) :=
  (Iff.rfl)

theorem mem_conjInvariantFunctions_iff {F : (ι → G) → X} :
    F ∈ H.conjInvariantFunctions ι X ↔ ∀ (c : H) (t : ι → G),
      F (fun i => (c : G) * t i * (c : G)⁻¹) = F t :=
  (Iff.rfl)

variable (H ι X)

/-- A bi-invariant function on `H × (ι → G)` is the same as a function on `ι → G`
that is invariant under simultaneous conjugation by `H`. The forward map restricts to
`{1} × (ι → G)`. The backward map sends `F` to `(h, t) ↦ F (h⁻¹ * t)`. -/
def biInvariantEquivConjInvariant :
    H.biInvariantFunctions ι X ≃ H.conjInvariantFunctions ι X where
  toFun f := ⟨fun t => f.val (1, t), mem_conjInvariantFunctions_iff.2 fun c t => by
    have h := mem_biInvariantFunctions_iff.1 f.property c c⁻¹ 1 t
    simpa using h⟩
  invFun F := ⟨fun p => F.val (fun i => (p.1 : G)⁻¹ * p.2 i),
    mem_biInvariantFunctions_iff.2 fun a b h t => by
      have key := mem_conjInvariantFunctions_iff.1 F.property b⁻¹ (fun i => (h : G)⁻¹ * t i)
      refine Eq.trans (congrArg F.val ?_) key
      funext i
      simp [mul_assoc]⟩
  left_inv f := by
    refine Subtype.ext (funext fun p => ?_)
    obtain ⟨h, t⟩ := p
    have h' := mem_biInvariantFunctions_iff.1 f.property h⁻¹ 1 h t
    simpa using h'
  right_inv F := by
    refine Subtype.ext (funext fun t => ?_)
    simp

@[simp] theorem biInvariantEquivConjInvariant_apply_coe
    (f : H.biInvariantFunctions ι X) (t : ι → G) :
    (H.biInvariantEquivConjInvariant ι X f).val t = f.val (1, t) :=
  (rfl)

@[simp] theorem biInvariantEquivConjInvariant_symm_apply_coe
    (F : H.conjInvariantFunctions ι X) (h : H) (t : ι → G) :
    ((H.biInvariantEquivConjInvariant ι X).symm F).val (h, t) =
      F.val (fun i => (h : G)⁻¹ * t i) :=
  (rfl)

end Subgroup
