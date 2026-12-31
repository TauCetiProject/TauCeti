/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Excision
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.Algebra.Homology.HomologicalComplex.Colimits

/-!
# Additivity of relative homology

Let a family of maps of pairs of simplicial sets `f i : P i ⟶ Q` jointly biject the relative
simplices, as when `Q` is obtained from its subspace by attaching the `P i` along theirs. The
relative chain complex of `Q` is then the coproduct of those of the `P i`
(`SSetPair.isColimitChainComplexCofan`), and so is the relative homology when coproducts are exact.

## Main declarations

* `SSetPair.isColimitHomologyCofan`: the relative homology of `Q` is the coproduct of the relative
  homologies of the `P i`.
* `SSetPair.isZero_homology_of_relativeSimplex_equiv`: the relative homology of `Q` vanishes in a
  degree in which that of every `P i` does.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1, Proposition 2.22 and Corollary 2.25.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial

universe w v u

namespace SSetPair

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] [AB4OfSize.{w} A]
  {ι : Type w} {P : ι → SSetPair.{w}} {Q : SSetPair.{w}} (f : ∀ i, P i ⟶ Q) (R : A)
  (e : ∀ n, (Σ i, (P i).RelativeSimplex n) ≃ Q.RelativeSimplex n)
  (he : ∀ n p, (e n p).val = (f p.1).right.app (op ⦋n⦌) p.2.val)

include he

/-- **Additivity of relative homology.** In an abelian category with exact coproducts, if a family
of maps of pairs `f i : P i ⟶ Q` bijects the simplices outside the subspaces of the `P i` with the
simplices of `Q` outside its subspace, then the relative homology of `Q` is the coproduct of the
relative homologies of the `P i`. -/
def isColimitHomologyCofan (n : ℕ) :
    IsColimit (Cofan.mk (Q.homology R n) fun i ↦ SSetPair.homologyMap (f i) R n) :=
  isColimitMapCoconeCofanMkEquiv (HomologicalComplex.homologyFunctor A _ n) _ _ <|
    isColimitOfPreserves _ (isColimitChainComplexCofan f R e he)

/-- If a family of maps of pairs `f i : P i ⟶ Q` bijects the simplices outside the subspaces of the
`P i` with the simplices of `Q` outside its subspace, then the relative homology of `Q` vanishes in
every degree in which that of all the `P i` does. -/
theorem isZero_homology_of_relativeSimplex_equiv {n : ℕ} (h : ∀ i, IsZero ((P i).homology R n)) :
    IsZero (Q.homology R n) :=
  (IsZero.iff_id_eq_zero _).2 <|
    Cofan.IsColimit.hom_ext (isColimitHomologyCofan f R e he n) _ _ fun i ↦ (h i).eq_of_src _ _

end SSetPair
