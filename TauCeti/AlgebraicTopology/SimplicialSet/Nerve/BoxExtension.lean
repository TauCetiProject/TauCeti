/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.ParameterBoundary
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.BoxFamily

/-!
# Extension from simultaneous boxes

The box covering criterion and the contractibility of the permitted parameters
give extension of diagrams from the simultaneous boxes to the full product.
The extension may preserve prescribed restrictions in two auxiliary variables.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.35 and the lifting problem (5.13).
-/

open CategoryTheory MonoidalCategory SSet

universe u

namespace CategoryTheory.nerve

attribute [local instance high] Preorder.smallCategory

variable (P : Type u) [LinearOrder P] [OrderTop P] [OrderBot P] [Finite P]
    {B R Q : SSet.{u}} [Q.Quasicategory]

/-- Extend a family from the simultaneous boxes, taking edges in the two
parameter directions at a fixed upper set to equivalences. -/
public theorem exists_extension_simultaneousBoxes
    {f : (simultaneousBoxes P : SSet) ⟶ Q} (hf : Subcomplex.SharpOn f) :
    ∃ t : nerve (P × P) ⊗ nerve (Set.Iic (UpperSet.Ici (⊤ : P × P))) ⟶ Q,
      IsSharp t ∧ (simultaneousBoxes P).ι ≫ t = f :=
  ParameterFamily.exists_extension
    (strongInnerAnodyneExtensions_le_innerAnodyneExtensions _
      (strongInnerAnodyneExtensions_upperSetBoxNerve P))
    mem_upperSetBoxNerve_vertex (finite_boxFamily_fibers P)
    (fun _ h => anodyneExtensions_boxFamily h) hf

/-- Extend with prescribed boundary values both in the auxiliary diagram shape
and in an additional parameter. -/
public theorem exists_extension_simultaneousBoxes_withBoundaries
    (A : B.Subcomplex) (T : R.Subcomplex)
    {f : ((simultaneousBoxes P).withBoundaries A T : SSet) ⟶ Q}
    (hf : Subcomplex.SharpOn f) :
    ∃ t : (R ⊗ nerve (P × P)) ⊗ (B ⊗ nerve (Set.Iic (UpperSet.Ici (⊤ : P × P)))) ⟶ Q,
      IsSharp t ∧ ((simultaneousBoxes P).withBoundaries A T).ι ≫ t = f :=
  ParameterFamily.exists_extension_withBoundaries
    (strongInnerAnodyneExtensions_le_innerAnodyneExtensions _
      (strongInnerAnodyneExtensions_upperSetBoxNerve P))
    mem_upperSetBoxNerve_vertex (finite_boxFamily_fibers P)
    (fun _ h => anodyneExtensions_boxFamily h) A T hf

end CategoryTheory.nerve
