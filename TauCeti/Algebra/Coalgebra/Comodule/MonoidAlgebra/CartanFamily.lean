/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.GroupLikeLine
public import TauCeti.CategoryTheory.Monoidal.CartanFamily
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.AlgebraicGroup.Reductive.CartanFamily
import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiniteSemisimple
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Simple
import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Simple

/-!
# The characters of a diagonalizable group are a Cartan family

Let `K` be a field and `G` a monoid. The simple comodules over the monoid algebra `K[G]` are the
lines on which the coaction is `v ↦ v ⊗ g`, for `g : G`, every comodule is a direct sum of such
lines, and the tensor product of the lines of `g` and `h` is the line of `g * h`. So the lines are a
Cartan family (`TauCeti.IsCartanFamily`) indexed by `Additive G`. When `G` is a commutative group,
these are the characters of the diagonalizable group `D(G) = Spec K[G]`.

The general criteria for Cartan families then say that `D(G)` is of finite type if `G` is finitely
generated and geometrically connected if every nontrivial element of `G` has infinite order. For
`G = ℤⁿ` this is the split torus with character lattice `ℤⁿ`. The hypothesis on the order cannot be
dropped: if `G` is cyclic of order two and `K` has characteristic other than two, `D(G)` is not
connected.

## Main results

* `TauCeti.isCartanFamily_line_single`: the lines of the elements of `G` are a Cartan family.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.c.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u v

attribute [local instance] Module.Flat.of_isSemisimpleRing

variable (K : Type u) [Field K]

/-- **The characters of a diagonalizable group are a Cartan family.** Over the monoid algebra `K[G]`
the lines with coaction `v ↦ v ⊗ g` are the simple comodules, every finite-dimensional comodule is a
finite direct sum of them, and the tensor product of the lines of `g` and `h` is the line of
`g * h`. -/
theorem isCartanFamily_line_single (G : Type v) [Monoid G] :
    IsCartanFamily fun g : Additive G ↦
      (⟨MonoidAlgebra.single g.toMul 1, MonoidAlgebra.isGroupLikeElem_single_one _⟩ :
        GroupLike K (MonoidAlgebra K G)).line := by
  have := (Coalgebra.isLinearlyReductive_monoidAlgebra K G).isFiniteSemisimpleCategory
  refine .of_isFiniteSemisimpleCategory (fun g ↦ inferInstance) (fun {g h} e ↦ ?_) (fun X _ ↦ ?_)
    fun g h ↦ ?_
  · have h' := GroupLike.exists_hom_line_bijective_iff.1
      ⟨e.hom.hom, ConcreteCategory.bijective_of_isIso e.hom⟩
    exact Additive.toMul.injective
      (MonoidAlgebra.of_injective (R := K) (congrArg GroupLike.val h'))
  · -- The coaction of a simple comodule is `v ↦ v ⊗ g`, so any nonzero vector spans a line.
    obtain ⟨g, hg⟩ := Comodule.exists_forall_coact_eq_tmul_single K G X
    have := Comodule.nontrivial_of_isSimpleOrder K (MonoidAlgebra K G) X
    obtain ⟨v, hv⟩ := exists_ne (0 : X)
    let l : GroupLike K (MonoidAlgebra K G) :=
      ⟨MonoidAlgebra.single g 1, MonoidAlgebra.isGroupLikeElem_single_one g⟩
    exact ⟨Additive.ofMul g, ⟨(FGComoduleCat.isoOfLinearEquiv
      (LinearEquiv.ofBijective (l.lineHom v (hg v)).toLinearMap (l.lineHom_bijective hv (hg v)))
      (l.lineHom v (hg v)).map_coact).symm⟩⟩
  · refine (subquotientHull _).prop_of_iso (GroupLike.lineTensorIso _ _ ≪≫ GroupLike.lineCongr ?_)
      subquotientHull_self
    exact GroupLike.val_injective (by simp)

/-- The split torus with a finitely generated free character group is of finite type and
geometrically connected. -/
example (G : Type u) [CommGroup G] [IsMulFG G] [IsMulTorsionFree G] :
    Algebra.FiniteType K (MonoidAlgebra K G) ∧
      geometricallyConnectedCommHopfAlgProperty K (CommHopfAlgCat.of K (MonoidAlgebra K G)) :=
  ⟨(isCartanFamily_line_single K G).finiteType,
    (isCartanFamily_line_single K G).geometricallyConnected
      fun _ ↦ IsAddTorsionFree.nsmul_left_injective⟩

end TauCeti
