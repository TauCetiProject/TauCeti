/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans

/-!
# Functors joined by natural transformations and the homology of nerves

A natural transformation between two functors is a simplicial homotopy between the maps they induce
on nerves (`CategoryTheory.NatTrans.nerveHomotopy`), so these maps agree on homology. This extends
to functors joined by a zigzag of natural transformations. In particular the nerve of a category
whose identity functor is joined to a constant functor has the homology of a point. Quillen's
conically contractible posets, those with an element `x₀` and a monotone map `f` such that
`x ≤ f x ≥ x₀` for all `x`, are the special case of a zigzag `𝟭 ⟶ f ⟵ const x₀`.

## Main results

* `CategoryTheory.Zigzag.homologyMap_nerveMap_eq`: functors joined by a zigzag of natural
  transformations induce the same map on the homology of nerves.
* `CategoryTheory.Zigzag.isIso_homologyMap_terminal_nerve`: if the identity functor of `C` is
  joined to a constant functor, then the map from the nerve of `C` to a point is an isomorphism on
  homology.
* `CategoryTheory.Limits.IsTerminal.isIso_homologyMap_terminal_nerve`: the case of a category with
  a terminal object.
* `CategoryTheory.nerve.isIso_homologyMap_terminal_of_forall_le`: the case of a conically
  contractible preorder.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §1, Proposition 2.
* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math.
  28 (1978), 1.5.
-/

public section

noncomputable section

open CategoryTheory Limits

universe v u v' u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
  {A : Type u'} [Category.{v'} A] [HasCoproducts.{max u v} A] [Preadditive A]
  [CategoryWithHomology A]

/-- Functors joined by a zigzag of natural transformations induce the same map on the homology of
nerves. -/
lemma Zigzag.homologyMap_nerveMap_eq {F G : C ⥤ D} (h : Zigzag F G) (R : A) (n : ℕ) :
    SSet.homologyMap (nerveMap F) R n = SSet.homologyMap (nerveMap G) R n := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨⟨η⟩⟩ | ⟨⟨η⟩⟩ := h
    · exact ih.trans (η.nerveHomotopy.congr_homologyMap R n)
    · exact ih.trans (η.nerveHomotopy.congr_homologyMap R n).symm

/-- If the identity functor of `C` is joined by a zigzag of natural transformations to a constant
functor, then the nerve of `C` has the homology of a point. -/
theorem Zigzag.isIso_homologyMap_terminal_nerve {c : C}
    (h : Zigzag (𝟭 C) ((Functor.const C).obj c)) (R : A) (n : ℕ) :
    IsIso (SSet.homologyMap (terminal.from (nerve C)) R n) := by
  let i : ⊤_ SSet.{max u v} ⟶ nerve C := SSet.const (nerve.objEquiv.symm (nerveEquiv.symm c))
  have hi : terminal.from (nerve C) ≫ i = nerveMap ((Functor.const C).obj c) :=
    (SSet.comp_const _ _).trans (TauCeti.nerveMap_const C C c).symm
  refine ⟨SSet.homologyMap i R n, ?_, ?_⟩
  · rw [← SSet.homologyMap_comp, hi, ← h.homologyMap_nerveMap_eq, TauCeti.nerveMap_id,
      SSet.homologyMap_id]
  · rw [← SSet.homologyMap_comp, terminal.hom_ext (i ≫ _) (𝟙 _), SSet.homologyMap_id]

/-- The nerve of a category with a terminal object has the homology of a point. -/
theorem Limits.IsTerminal.isIso_homologyMap_terminal_nerve {t : C} (ht : IsTerminal t) (R : A)
    (n : ℕ) : IsIso (SSet.homologyMap (terminal.from (nerve C)) R n) :=
  Zigzag.isIso_homologyMap_terminal_nerve (c := t)
    (Zigzag.of_hom ((Functor.isTerminalConst C ht).from (𝟭 C))) R n

omit [HasCoproducts.{max u v} A] in
/-- The nerve of a conically contractible preorder has the homology of a point: here `g` is a
monotone map with `x ≤ g x` for all `x`, and `c` is an element with `c ≤ g x` for all `x`. -/
theorem nerve.isIso_homologyMap_terminal_of_forall_le {P : Type u} [Preorder P]
    [HasCoproducts.{u} A] (g : P →o P) (c : P) (hg : ∀ x, x ≤ g x) (hc : ∀ x, c ≤ g x) (R : A)
    (n : ℕ) : IsIso (SSet.homologyMap (terminal.from (nerve P)) R n) :=
  have h₁ : 𝟭 P ⟶ g.monotone.functor := { app x := homOfLE (hg x) }
  have h₂ : (Functor.const P).obj c ⟶ g.monotone.functor := { app x := homOfLE (hc x) }
  ((Zigzag.of_hom h₁).trans (Zigzag.of_inv h₂)).isIso_homologyMap_terminal_nerve R n

end CategoryTheory
