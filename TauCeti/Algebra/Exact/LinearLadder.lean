/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Exact.Basic

/-!
# Exactness in commutative ladders of linear maps

An exact row induces an exact row on vertical images when the last vertical map
has trivial kernel. In the other direction, right exactness pulls back along
a surjection, a bijection and an injection.
-/

public section

namespace Function.Exact

variable {R M N P : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}

/-- In a commutative ladder with exact top row, the bottom maps restricted to the
vertical images are exact if the last vertical map has trivial kernel. -/
theorem restrict_of_ladder (h : Exact f g) {U V W : Type*}
    [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    {i : M →ₗ[R] U} {j : N →ₗ[R] V} {k : P →ₗ[R] W} {a : U →ₗ[R] V} {b : V →ₗ[R] W}
    {L : Submodule R U} {S : Submodule R V} {T : Submodule R W}
    (ha : ∀ x ∈ L, a x ∈ S) (hb : ∀ y ∈ S, b y ∈ T)
    (h₁ : a ∘ₗ i = j ∘ₗ f) (h₂ : b ∘ₗ j = k ∘ₗ g)
    (hi : LinearMap.range i = L) (hj : LinearMap.range j = S) (hk : LinearMap.ker k = ⊥) :
    Exact (a.restrict ha) (b.restrict hb) := by
  rw [LinearMap.exact_restrict_iff, ← hi, ← hj, ← Submodule.map_comap_eq,
    ← LinearMap.ker_comp, ← LinearMap.range_comp]
  rw [h₁, h₂, LinearMap.ker_comp_of_ker_eq_bot _ hk, h.linearMap_ker_eq, LinearMap.range_comp]

/-- Right exactness pulls back along a ladder whose vertical maps are respectively
surjective, bijective and injective. -/
theorem exact_and_surjective_of_ladder (h : Exact f g) (hg : Surjective g) {U V W : Type*}
    [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    {i : U →ₗ[R] M} {j : V →ₗ[R] N} {k : W →ₗ[R] P} {a : U →ₗ[R] V} {b : V →ₗ[R] W}
    (hi : Surjective i) (hj : Bijective j) (hk : Injective k)
    (h₁ : f ∘ₗ i = j ∘ₗ a) (h₂ : g ∘ₗ j = k ∘ₗ b) :
    Exact a b ∧ Surjective b := by
  -- The linear version in Mathlib requires a ring.
  refine ⟨?_, .of_comp_left (f := k) ?_ hk⟩
  · exact (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective
      a.toAddMonoidHom b.toAddMonoidHom f.toAddMonoidHom g.toAddMonoidHom
      i.toAddMonoidHom j.toAddMonoidHom k.toAddMonoidHom
      (AddMonoidHom.ext fun x ↦ LinearMap.congr_fun h₁ x)
      (AddMonoidHom.ext fun y ↦ LinearMap.congr_fun h₂ y) hi hj hk).2 h
  rw [← LinearMap.coe_comp, ← h₂]
  exact hg.comp hj.surjective

end Function.Exact
