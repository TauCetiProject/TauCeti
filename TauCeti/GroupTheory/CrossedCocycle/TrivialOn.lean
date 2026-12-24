/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Functor

/-!
# Crossed cocycles trivial on a subgroup

Let a group `Γ` act on the values of a functor `P` to groups. For a subgroup `N` of `Γ`, the crossed
cocycles `c` with `c n = 1` for all `n ∈ N` form a subfunctor of the functor of crossed cocycles
with values in `P`. If `N` is normal and acts trivially, these are the crossed cocycles inflated
from `Γ ⧸ N` (`TauCeti.CrossedCocycle.inflateEquiv`).

The elements at which a crossed cocycle is trivial form a subgroup, its kernel, for any action. So
the subfunctor for a join of subgroups is the intersection of the subfunctors
(`TauCeti.crossedCocycleFunctor.trivialOn_sup`).

## Main definitions

* `TauCeti.CrossedCocycle.ker`: the kernel of a crossed cocycle, that is, the subgroup of the
  elements at which it is trivial.
* `TauCeti.crossedCocycleFunctor.trivialOn`: the subfunctor of crossed cocycles trivial on `N`.

## Main results

* `TauCeti.CrossedCocycle.normal_inf_ker`: in a normal subgroup that acts trivially, the
  elements at which a crossed cocycle is trivial form a normal subgroup of the whole group.
* `TauCeti.crossedCocycleFunctor.trivialOn_sup`: being trivial on `N ⊔ M` means being trivial on `N`
  and on `M`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.1.3.
-/

public section

open CategoryTheory

universe v u u₁ w

namespace TauCeti

namespace CrossedCocycle

variable {Γ H : Type*} [Group Γ] [Group H] {α : Γ →* MulAut H}

/-- The **kernel** of a crossed cocycle: the subgroup of the elements at which it is trivial. It
need not be normal. -/
def ker (c : CrossedCocycle α) : Subgroup Γ where
  carrier := {γ | c γ = 1}
  one_mem' := c.apply_one
  mul_mem' {a b} (ha : c a = 1) (hb : c b = 1) := by simp [c.apply_mul, ha, hb]
  inv_mem' {a} (ha : c a = 1) := by simp [c.apply_inv, ha]

/-- Membership in `TauCeti.CrossedCocycle.ker`. -/
@[simp]
theorem mem_ker {c : CrossedCocycle α} {γ : Γ} : γ ∈ c.ker ↔ c γ = 1 :=
  Iff.rfl

/-- In a normal subgroup `P` that acts trivially, the elements at which a crossed cocycle is trivial
form a normal subgroup of the whole group. -/
theorem normal_inf_ker {P : Subgroup Γ} [P.Normal] (hP : P ≤ α.ker)
    (c : CrossedCocycle α) : (P ⊓ c.ker).Normal where
  conj_mem n hn γ := by
    refine ⟨‹P.Normal›.conj_mem n hn.1 γ, mem_ker.2 ?_⟩
    rw [mul_assoc, c.apply_mul, c.apply_mul, mem_ker.1 hn.2, one_mul,
      MonoidHom.mem_ker.1 (hP hn.1), MulAut.one_apply, ← c.apply_mul, mul_inv_cancel, c.apply_one]

end CrossedCocycle

namespace crossedCocycleFunctor

variable {C : Type u} [Category.{v} C] {Γ : Type w} [Group Γ] {P : C ⥤ _root_.GrpCat.{u₁}}
  {φ : ∀ X, Γ →* MulAut (P.obj X)}
  {hφ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (γ : Γ) (n : P.obj X), P.map f (φ X γ n) = φ Y γ (P.map f n)}

variable (P φ hφ) in
/-- The subfunctor of the crossed cocycles that are trivial on the subgroup `N`. -/
def trivialOn (N : Subgroup Γ) : Subfunctor (crossedCocycleFunctor P φ hφ) where
  obj X := {c | N ≤ CrossedCocycle.ker (α := φ X) c}
  -- `CrossedCocycle.ker` is stated for crossed cocycles, which are the elements of the functor.
  map {X Y} f (c : CrossedCocycle (φ X)) hc n hn :=
    show c.map (P.map f).hom (hφ f) n = 1 by
      rw [CrossedCocycle.map_apply, CrossedCocycle.mem_ker.1 (hc hn), map_one]

/-- A crossed cocycle lies in `trivialOn N` when `N` lies in its kernel. -/
theorem mem_trivialOn_iff_le {N : Subgroup Γ} {X : C} {c : CrossedCocycle (φ X)} :
    c ∈ (trivialOn P φ hφ N).obj X ↔ N ≤ c.ker :=
  Iff.rfl

/-- A crossed cocycle lies in `trivialOn N` when its values on `N` are trivial. -/
@[simp]
theorem mem_trivialOn_iff {N : Subgroup Γ} {X : C} {c : CrossedCocycle (φ X)} :
    c ∈ (trivialOn P φ hφ N).obj X ↔ ∀ n ∈ N, c n = 1 :=
  Iff.rfl

/-- Being trivial on a larger subgroup is a stronger condition. -/
theorem trivialOn_antitone : Antitone (trivialOn P φ hφ) :=
  fun _ _ h _ _ hc ↦ mem_trivialOn_iff_le.2 (h.trans (mem_trivialOn_iff_le.1 hc))

/-- Every crossed cocycle is trivial on the trivial subgroup. -/
@[simp]
theorem trivialOn_bot : trivialOn P φ hφ ⊥ = ⊤ := by
  ext X c
  exact iff_of_true (mem_trivialOn_iff_le.2 bot_le) trivial

/-- The crossed cocycles trivial on `N ⊔ M` are those trivial on `N` and on `M`. -/
theorem trivialOn_sup (N M : Subgroup Γ) :
    trivialOn P φ hφ (N ⊔ M) = trivialOn P φ hφ N ⊓ trivialOn P φ hφ M := by
  ext X c
  rw [Subfunctor.min_obj, Set.mem_inter_iff]
  exact mem_trivialOn_iff_le.trans <| sup_le_iff.trans <|
    and_congr mem_trivialOn_iff_le.symm mem_trivialOn_iff_le.symm

end crossedCocycleFunctor

end TauCeti
