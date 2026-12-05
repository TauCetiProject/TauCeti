/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

/-!
# Weakly contractible nerves

A natural transformation `η : F ⟶ G` induces a simplicial homotopy from `nerveMap F` to
`nerveMap G` (`CategoryTheory.NatTrans.nerveHomotopy`). Homotopy of maps into a Kan complex is
an equivalence relation, so functors joined by a zigzag of natural transformations, in either
direction, induce homotopic maps into every Kan complex after composing with a map out of the
nerve of their target (`CategoryTheory.Functor.nonempty_homotopy_nerveMap_comp_of_zigzag`).

Hence a category whose identity functor is joined by a zigzag to a constant functor has a weakly
contractible nerve (`TauCeti.CategoryTheory.isWeaklyContractible_nerve_of_zigzag`): every map from
the nerve to a Kan complex is homotopic to a constant map. In particular this holds for a
category with a terminal or an initial object
(`CategoryTheory.Limits.IsTerminal.isWeaklyContractible_nerve`,
`CategoryTheory.Limits.IsInitial.isWeaklyContractible_nerve`). This is the simplicial form of
Quillen's observation that such categories have contractible classifying spaces
(`TauCeti.CategoryTheory.contractibleSpace_classifyingSpace_of_zigzag`).

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §1, Prop. 2 and
  its Corollaries 1 and 2.
-/

public section

open CategoryTheory SSet Simplicial

universe v u

namespace CategoryTheory.Functor

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- Functors joined by a zigzag of natural transformations induce homotopic maps from the nerve
of the source to a Kan complex `Z`, after composition with any map `g` from the nerve of the
target to `Z`. -/
theorem nonempty_homotopy_nerveMap_comp_of_zigzag {F G : C ⥤ D} (h : Zigzag F G)
    {Z : SSet.{max u v}} [KanComplex Z] (g : nerve D ⟶ Z) :
    Nonempty (Homotopy (nerveMap F ≫ g) (nerveMap G ≫ g)) := by
  induction h with
  | refl => exact ⟨.ofEq rfl⟩
  | tail _ hzag ih =>
    obtain ⟨H⟩ := ih
    obtain ⟨⟨η⟩⟩ | ⟨⟨η⟩⟩ := hzag
    · exact H.nonempty_trans (η.nerveHomotopy.postcomp g)
    · obtain ⟨H'⟩ := (η.nerveHomotopy.postcomp g).nonempty_symm
      exact H.nonempty_trans H'

end CategoryTheory.Functor

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A category whose identity functor is joined by a zigzag of natural transformations to the
constant functor at some object has a weakly contractible nerve. -/
theorem isWeaklyContractible_nerve_of_zigzag {c : C}
    (h : Zigzag (𝟭 C) ((Functor.const C).obj c)) : IsWeaklyContractible (nerve C) := by
  let x : (nerve C) _⦋0⦌ := nerve.objEquiv.symm (nerveEquiv.symm c)
  let p := stdSimplex.isTerminalObj₀.from (nerve C)
  rw [isWeaklyContractible_iff_isWeakHomotopyEquivalence p,
    isWeakHomotopyEquivalence_iff_homotopy]
  refine fun Z _ ↦ ⟨fun g ↦ ⟨const (g.app _ x), ?_⟩, fun f f' ⟨H⟩ ↦ ?_⟩
  · -- The zigzag gives a homotopy from `g` to the constant map at the image of `x`.
    obtain ⟨H⟩ := Functor.nonempty_homotopy_nerveMap_comp_of_zigzag h g
    -- The nerve of the identity functor is the identity map, by definition.
    have h₁ : nerveMap (𝟭 C) ≫ g = g := Category.id_comp g
    rw [h₁, TauCeti.nerveMap_const, const_comp] at H
    obtain ⟨H⟩ := H.nonempty_symm
    rw [comp_const]
    exact ⟨H⟩
  · -- Restricting a homotopy between maps through `Δ[0]` along `x` recovers the two maps.
    have hx : (const x : Δ[0] ⟶ nerve C) ≫ p = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    have H' := H.precomp (const x : Δ[0] ⟶ nerve C)
    rw [← Category.assoc, ← Category.assoc, hx, Category.id_comp, Category.id_comp] at H'
    exact ⟨H'⟩

end TauCeti.CategoryTheory

namespace CategoryTheory.Limits

open TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A category with a terminal object has a weakly contractible nerve: the arrows to the terminal
object form a natural transformation from the identity functor to a constant functor. -/
theorem IsTerminal.isWeaklyContractible_nerve {t : C} (ht : IsTerminal t) :
    IsWeaklyContractible (nerve C) :=
  isWeaklyContractible_nerve_of_zigzag (c := t)
    (Zigzag.of_hom { app := ht.from, naturality _ _ _ := ht.hom_ext _ _ })

/-- A category with an initial object has a weakly contractible nerve: the arrows from the initial
object form a natural transformation from a constant functor to the identity functor. -/
theorem IsInitial.isWeaklyContractible_nerve {i : C} (hi : IsInitial i) :
    IsWeaklyContractible (nerve C) :=
  isWeaklyContractible_nerve_of_zigzag (c := i)
    (Zigzag.of_inv { app := hi.to, naturality _ _ _ := hi.hom_ext _ _ })

end CategoryTheory.Limits
