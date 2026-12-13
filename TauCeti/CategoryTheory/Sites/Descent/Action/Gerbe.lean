/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Basic
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

/-!
# The quotient of a terminal object is a relative gerbe

For an action on a terminal object, the map from the action quotient to the terminal
pseudofunctor is a relative gerbe. This applies in particular to the quotient of the trivial
action on the base of the big fppf site of a scheme.

## References

* [Stacks Project, Definition 8.11.4](https://stacks.math.columbia.edu/tag/06NY)
* [Stacks Project, Definition 78.20.1](https://stacks.math.columbia.edu/tag/044Q)
-/

public section

open CategoryTheory Limits Opposite Bicategory
open CategoryTheory.Pseudofunctor.StrongTrans
open TauCeti.Stack

namespace CategoryTheory.ModObj.actionQuotient

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  (G X : C) [MonObj G] [ModObj G X] (J : GrothendieckTopology C) [(actionCategory G X).IsPrestack J]

/-- The quotient of an action on a terminal object is a relative gerbe over the terminal
pseudofunctor. -/
theorem isRelativeGerbe_terminal_lift (hX : IsTerminal X) :
    (terminal.lift (actionQuotient G X J)).IsRelativeGerbe J where
  exists_covering_lift {U} z := by
    refine ⟨⊤, J.top_mem U, fun V f _ ↦ ⟨point J (G := G) (hX.from V), ?_⟩⟩
    exact ⟨eqToIso (Subsingleton.elim _ _)⟩
  exists_covering_liftIso {U} x x' b := by
    let p := π J (G := G) (X := X)
    obtain ⟨R, hR, h⟩ := IsLocallyEssSurj.exists_covering_lift (η := p) (J := J) x
    obtain ⟨S, hS, h'⟩ := IsLocallyEssSurj.exists_covering_lift (η := p) (J := J) x'
    refine ⟨R ⊓ S, J.intersection_covering hR hS, fun V f hf ↦ ?_⟩
    obtain ⟨y, ⟨e⟩⟩ := h f hf.1
    obtain ⟨y', ⟨e'⟩⟩ := h' f hf.2
    -- The local lifts along the quotient map agree because there is only one map to X.
    let eV := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj X) (op V)
    have hy : y = y' := eV.injective (hX.hom_ext _ _)
    refine ⟨e.symm ≪≫ eqToIso (congrArg (p.app (.mk (op V))).toFunctor.obj hy) ≪≫ e', ?_⟩
    exact Subsingleton.elim _ _

end CategoryTheory.ModObj.actionQuotient
