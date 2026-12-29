/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.TensorFiltration.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.TensorFiltration.Generator

/-!
# Testing a tensor filtration on one faithful representation

A faithful representation and its dual together have matrix coefficients generating the coordinate
ring. Since the filtration on the dual is forced, the filtration on the faithful representation
determines the tensor filtration over any field, including when the filtration has no splitting.

## References

* B. Lawrence and W. Sawin, *The Shafarevich conjecture for hypersurfaces in abelian varieties*,
  arXiv:2004.09046v5, §5.8.2, for characteristic zero.
* P. Deligne and J. S. Milne, *Tannakian Categories*, 2022 version, proof of Proposition 2.20(b).
-/

public section

namespace TauCeti.TensorFiltration

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

attribute [local instance] Comodule.dual Comodule.Prod

/-- Two tensor filtrations agreeing on one faithful representation agree everywhere. -/
theorem ext_of_isFaithful {F G : TensorFiltration k H} {M : FGComoduleCat.{u, u, u} k H}
    (hM : Comodule.IsFaithful (k := k) (H := H) (V := M))
    (h : ∀ a, F.step M a = G.step M a) : F = G := by
  refine ext_of_matrixCoefficientSubalgebra_eq_top
    (M := FGComoduleCat.of (R := k) (C := H) (M × FGComoduleCat.dual k H M)) ?_ ?_
  · -- The bundled dual uses the same dual coaction as the coefficient criterion.
    exact (Comodule.isFaithful_iff_matrixCoefficientSubalgebra_prod_dual_eq_top
      (H := H) (Module.finBasis k M)).mp hM
  · intro a
    simp only [step_prod, step_dual, h]

end TauCeti.TensorFiltration
