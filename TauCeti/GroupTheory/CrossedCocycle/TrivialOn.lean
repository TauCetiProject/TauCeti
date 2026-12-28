/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Continuous
public import TauCeti.GroupTheory.CrossedCocycle.Functor
public import TauCeti.GroupTheory.CrossedCocycle.Inflation

/-!
# Crossed cocycles trivial on a subgroup

Let a group `Γ` act on the values of a functor `P` to groups. For a subgroup `N` of `Γ`, the crossed
cocycles `c` with `c n = 1` for all `n ∈ N` form a subfunctor of the functor of crossed cocycles
with values in `P`. If `N` is normal and acts trivially, these are the crossed cocycles inflated
from `Γ ⧸ N` (`TauCeti.CrossedCocycle.inflateEquiv`), and inflation is an isomorphism of functors
(`TauCeti.crossedCocycleFunctor.inflateIso`).

The elements at which a crossed cocycle is trivial form a subgroup, its kernel
(`TauCeti.CrossedCocycle.ker`), for any action. So the subfunctor for a join of subgroups is the
intersection of the subfunctors (`TauCeti.crossedCocycleFunctor.trivialOn_sup`).

If `Γ` has a topology, the locally constant crossed cocycles also form a subfunctor.

## Main definitions

* `TauCeti.crossedCocycleFunctor.trivialOn`: the subfunctor of crossed cocycles trivial on `N`.
* `TauCeti.crossedCocycleFunctor.inflateIso`: the isomorphism from the functor of crossed cocycles
  of `Γ ⧸ N` to `trivialOn`, for a normal subgroup `N` that acts trivially.
* `TauCeti.crossedCocycleFunctor.locallyConstant`: the subfunctor of locally constant crossed
  cocycles.

## Main results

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

namespace crossedCocycleFunctor

variable {C : Type u} [Category.{v} C] {Γ : Type w} [Group Γ] {P : C ⥤ _root_.GrpCat.{u₁}}
  {φ : ∀ X, Γ →* MulAut (P.obj X)}
  {hφ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (γ : Γ) (n : P.obj X), P.map f (φ X γ n) = φ Y γ (P.map f n)}

variable (P φ hφ) in
/-- The subfunctor of the crossed cocycles that are trivial on the subgroup `N`. -/
def trivialOn (N : Subgroup Γ) : Subfunctor (crossedCocycleFunctor P φ hφ) where
  obj X := {c | N ≤ CrossedCocycle.ker (α := φ X) c}
  map {X Y} f (c : CrossedCocycle (φ X)) hc n hn := by
    rw [crossedCocycleFunctor_map_eq_map]
    exact CrossedCocycle.ker_le_ker_map _ _ c (hc hn)

/-- A crossed cocycle lies in `trivialOn N` when `N` lies in its kernel. -/
theorem mem_trivialOn_iff_le {N : Subgroup Γ} {X : C} {c : CrossedCocycle (φ X)} :
    c ∈ (trivialOn P φ hφ N).obj X ↔ N ≤ c.ker :=
  Iff.rfl

/-- A crossed cocycle lies in `trivialOn N` when its values on `N` are trivial. -/
@[simp]
theorem mem_trivialOn_iff {N : Subgroup Γ} {X : C} {c : CrossedCocycle (φ X)} :
    c ∈ (trivialOn P φ hφ N).obj X ↔ ∀ n ∈ N, c n = 1 :=
  mem_trivialOn_iff_le.trans (forall₂_congr fun _ _ ↦ CrossedCocycle.mem_ker)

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

section Inflate

variable {N : Subgroup Γ} [N.Normal] (φ' : ∀ X, Γ ⧸ N →* MulAut (P.obj X))
  (hφ' : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (γ : Γ ⧸ N) (n : P.obj X), P.map f (φ' X γ n) = φ' Y γ (P.map f n))
  (h : ∀ X (γ : Γ), φ' X γ = φ X γ)

variable (hφ) in
/-- **Inflation of crossed cocycles, as an isomorphism of functors.** If the action of `Γ` factors
through `Γ ⧸ N`, then the crossed cocycles of `Γ ⧸ N` are the crossed cocycles of `Γ` that are
trivial on `N`. -/
def inflateIso : crossedCocycleFunctor P φ' hφ' ≅ (trivialOn P φ hφ N).toFunctor :=
  NatIso.ofComponents (fun X ↦ ((CrossedCocycle.inflateEquiv (h X)).trans
      (Equiv.subtypeEquivRight fun _ ↦ mem_trivialOn_iff.symm)).toIso) fun {X Y} f ↦
    ConcreteCategory.hom_ext _ _ fun (c : CrossedCocycle (φ' X)) ↦
      Subtype.ext <| by
        -- Both functors act by change of coefficients along `P f`.
        have key : (c.map (P.map f).hom (hφ' f)).inflate (h Y) =
            (c.inflate (h X)).map (P.map f).hom (hφ f) := CrossedCocycle.ext fun γ ↦ by simp
        exact (CrossedCocycle.coe_inflateEquiv_apply (h Y) _).trans <| key.trans <|
          congrArg (CrossedCocycle.map (P.map f).hom (hφ f))
            (CrossedCocycle.coe_inflateEquiv_apply (h X) c).symm

/-- The isomorphism `inflateIso` sends a crossed cocycle to its inflation. -/
theorem coe_inflateIso_hom_app {X : C} (c : CrossedCocycle (φ' X)) :
    ((inflateIso hφ φ' hφ' h).hom.app X c).val = c.inflate (h X) :=
  CrossedCocycle.coe_inflateEquiv_apply (h X) c

/-- The inverse of `inflateIso` sends `c` to the crossed cocycle of `Γ ⧸ N` whose inflation
is `c`. -/
theorem inflate_inflateIso_inv_app {X : C} (c : (trivialOn P φ hφ N).toFunctor.obj X) :
    CrossedCocycle.inflate (α' := φ' X) ((inflateIso hφ φ' hφ' h).inv.app X c) (h X) = c.val :=
  (coe_inflateIso_hom_app φ' hφ' h _).symm.trans <| congrArg Subtype.val <|
    ConcreteCategory.congr_hom ((inflateIso hφ φ' hφ' h).inv_hom_id_app X) c

end Inflate

section LocallyConstant

variable [TopologicalSpace Γ]

variable (P φ hφ) in
/-- The subfunctor of the locally constant crossed cocycles of a group with a topology. -/
def locallyConstant : Subfunctor (crossedCocycleFunctor P φ hφ) where
  obj X := {c : CrossedCocycle (φ X) | IsLocallyConstant c}
  map {X Y} f (c : CrossedCocycle (φ X)) hc := by
    have h : IsLocallyConstant (c.map (P.map f).hom (hφ f)) := by
      rw [show ⇑(c.map (P.map f).hom (hφ f)) = P.map f ∘ c from
        funext fun γ ↦ CrossedCocycle.map_apply _ _ c γ]
      exact IsLocallyConstant.comp hc _
    exact h

/-- Membership in `locallyConstant`. -/
@[simp]
theorem mem_locallyConstant_iff {X : C} {c : CrossedCocycle (φ X)} :
    c ∈ (locallyConstant P φ hφ).obj X ↔ IsLocallyConstant c :=
  Iff.rfl

end LocallyConstant

end crossedCocycleFunctor

end TauCeti
