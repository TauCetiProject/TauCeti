/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.GroupTheory.Commutator.Basic

import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Group

/-!
# Twisting a homomorphism by central commutators

Let `f f' : G →* H` be two group homomorphisms that differ by central factors lying in the
commutator subgroup: `f' g = f g * z(g)` with `z(g) ∈ Z(H) ∩ [H, H]` for every `g`. Then `f` is
surjective exactly when `f'` is (`MonoidHom.surjective_iff_of_inv_mul_mem_center_inf_commutator`).
Indeed `z` is then a homomorphism to the abelian group `Z(H)`, so it kills `[G, G]`: the two maps
agree on `[G, G]`, whose image under a surjective `f` is all of `[H, H]`, and this contains the
correction factors.

The case in view is a Galois representation twisted by a quadratic character: `f'(g) = ±f(g)`,
where `-1` is central in an automorphism group and is a commutator there. For an additive group
`A ≃ B × B`, such as the free module of rank two over `ℤ/nℤ`, negation is central in `AddAut A`
(`AddAut.ofAdd_neg_mem_center`) and is the commutator of the coordinate swap with the negation of
the second coordinate (`AddAut.ofAdd_neg_mem_commutator`). So twisting the action of a group on
`A` by a sign character does not change whether its image is all of `AddAut A`: this is the
group-theoretic reason why surjectivity of the mod `n` Galois representation of an elliptic curve
depends only on its `j`-invariant, away from `j = 0, 1728`.

## Main results

* `MonoidHom.surjective_iff_of_inv_mul_mem_center_inf_commutator`: two homomorphisms differing by
  central commutator factors are surjective together.
* `AddAut.ofAdd_neg_mem_center`: negation is central among additive automorphisms.
* `AddAut.ofAdd_neg_mem_commutator`: on `A ≃ B × B`, negation lies in the commutator subgroup of
  the additive automorphism group.

## References

* E. Lemos, *Some cases of Serre's uniformity problem*, Math. Z. 292 (2019), §2, proof of
  Theorem 1.1, where twisting by a quadratic character is shown to preserve surjectivity.
-/

public section

open Subgroup

open scoped commutatorElement

namespace MonoidHom

variable {G H : Type*} [Group G] [Group H] {f f' : G →* H}

/-- One direction of `MonoidHom.surjective_iff_of_inv_mul_mem_center_inf_commutator`. -/
private theorem surjective_of_inv_mul_mem_center_inf_commutator
    (h : ∀ g, (f g)⁻¹ * f' g ∈ center H ⊓ commutator H) (hf : Function.Surjective f) :
    Function.Surjective f' := by
  -- the correction `g ↦ (f g)⁻¹ * f' g` is a homomorphism to the centre
  let ζ : G →* center H :=
    { toFun g := ⟨(f g)⁻¹ * f' g, (mem_inf.1 (h g)).1⟩
      map_one' := by ext; simp
      map_mul' a b := by
        ext
        have hz := mem_center_iff.1 (mem_inf.1 (h a)).1 (f b)⁻¹
        simp only [map_mul, mul_inv_rev, Subgroup.coe_mul]
        calc (f b)⁻¹ * (f a)⁻¹ * (f' a * f' b)
            = (f b)⁻¹ * ((f a)⁻¹ * f' a) * f' b := by group
          _ = (f a)⁻¹ * f' a * ((f b)⁻¹ * f' b) := by rw [hz]; group }
  -- so `f` and `f'` agree on commutators, whose images under `f` exhaust `[H, H]`
  have hagree (c : G) (hc : c ∈ commutator G) : f' c = f c := by
    have : (f c)⁻¹ * f' c = 1 := congrArg Subtype.val (Group.Abelianization.commutator_le_ker ζ hc)
    rwa [inv_mul_eq_one, eq_comm] at this
  have hrange : commutator H ≤ f'.range := by
    rw [← map_commutator_of_surjective hf]
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨c, hagree c hc⟩
  intro y
  obtain ⟨g, rfl⟩ := hf y
  obtain ⟨c, hc⟩ := hrange (mem_inf.1 (h g)).2
  exact ⟨g * c⁻¹, by rw [map_mul, map_inv, hc]; group⟩

/-- **Homomorphisms differing by central commutators are surjective together.** If, for every
`g`, the correction `(f g)⁻¹ * f' g` is central and lies in the commutator subgroup of `H`, then
`f` is surjective exactly when `f'` is. -/
theorem surjective_iff_of_inv_mul_mem_center_inf_commutator
    (h : ∀ g, (f g)⁻¹ * f' g ∈ center H ⊓ commutator H) :
    Function.Surjective f ↔ Function.Surjective f' :=
  ⟨surjective_of_inv_mul_mem_center_inf_commutator h,
    surjective_of_inv_mul_mem_center_inf_commutator fun g ↦ by
      rw [show (f' g)⁻¹ * f g = ((f g)⁻¹ * f' g)⁻¹ by rw [mul_inv_rev, inv_inv]]
      exact inv_mem (h g)⟩

end MonoidHom

namespace AddAut

variable (A : Type*) [AddCommGroup A]

/-- **Negation is a central additive automorphism**: it commutes with every additive
automorphism. -/
theorem ofAdd_neg_mem_center :
    Multiplicative.ofAdd (AddEquiv.neg A) ∈ center (Multiplicative (AddAut A)) :=
  mem_center_iff.2 fun e ↦ by
    apply Multiplicative.toAdd.injective
    ext x
    simp

variable {A} {B : Type*} [AddCommGroup B]

/-- **Negation is a commutator of additive automorphisms of `B × B`**, and so of any additive
group isomorphic to it: it is the commutator of the coordinate swap with the negation of the second
coordinate. -/
theorem ofAdd_neg_mem_commutator (e : A ≃+ B × B) :
    Multiplicative.ofAdd (AddEquiv.neg A) ∈ commutator (Multiplicative (AddAut A)) := by
  let s : Multiplicative (AddAut A) :=
    .ofAdd (e.trans ((AddEquiv.prodComm (M := B) (N := B)).trans e.symm))
  let t : Multiplicative (AddAut A) :=
    .ofAdd (e.trans (((AddEquiv.refl B).prodCongr (AddEquiv.neg B)).trans e.symm))
  have hst : Multiplicative.ofAdd (AddEquiv.neg A) = ⁅s, t⁆ := by
    apply Multiplicative.toAdd.injective
    ext x
    apply e.injective
    simp [commutatorElement_def, s, t, AddEquiv.prodCongr, Prod.ext_iff]
  rw [hst, _root_.commutator_def]
  exact commutator_mem_commutator (mem_top s) (mem_top t)

end AddAut
