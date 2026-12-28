/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.TensorFiltration.Basic
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Bounds
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Exact
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.TensorProduct

/-!
# The tensor filtration defined by a cocharacter

Let `H` be a bialgebra over a field `k`, for instance the coordinate ring of an affine group `G`. A
cocharacter `μ` of `G`, with coordinate map `H →ₐc[k] LaurentPolynomial k`, grades every
representation by weights. The filtrations by the sums of the weight spaces of weight at least `a`
form a tensor filtration `TauCeti.TensorFiltration.ofCocharacter μ`.

Tensor filtrations of this form are called *split* (`TauCeti.TensorFiltration.IsSplit`). If `k` has
characteristic `0`, every tensor filtration for an affine group over `k` is split. This fails over
every non-perfect field `k`: Saavedra Rivano constructs a group scheme `G` over `k` and a filtered
fibre functor from the finite representations of `G` to filtered `k`-vector spaces that becomes
splittable only over a non-separable extension of `k`. Its underlying fibre functor `ω` need not be
the forgetful functor of `G`. By Tannakian duality it is the forgetful functor of the affine group
scheme of tensor automorphisms of `ω`, which therefore has a tensor filtration that is not split.

## Main definitions

* `TauCeti.TensorFiltration.ofCocharacter`: the tensor filtration defined by a cocharacter.
* `TauCeti.TensorFiltration.IsSplit`: a tensor filtration is defined by some cocharacter.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*, arXiv:1111.1981v4, §4.1
  for the filtration defined by a grading, Theorem 4.15 and the discussion of its hypothesis for the
  splitting in characteristic `0`, and p. 24 for the example of Saavedra Rivano.
* N. Saavedra Rivano, *Catégories tannakiennes*, Lecture Notes in Mathematics 265, Springer, 1972,
  IV.2.2.3.1, for the example, as cited by Ziegler.
-/

public section

namespace TauCeti.TensorFiltration

universe u v

variable {k : Type u} {H : Type v} [Field k] [Semiring H] [Bialgebra k H]

/-- The tensor filtration defined by a cocharacter: the step `a` of a finite comodule is the sum of
its weight spaces of weight at least `a`. -/
noncomputable def ofCocharacter (μ : H →ₐc[k] LaurentPolynomial k) : TensorFiltration k H where
  step M := μ.weightFiltration M
  step_antitone M := μ.weightFiltration_antitone M
  iSup_step M := μ.iSup_weightFiltration_eq_top M
  iInf_step M := μ.iInf_weightFiltration_eq_bot M
  isStrict g := μ.isStrict_weightFiltration g.hom
  -- The monoidal product of `M` and `N` is `M ⊗[k] N` with the coaction `Comodule.tensor`.
  step_tensorObj M N := μ.weightFiltration_tensor_eq_iSup M N

/-- The steps of the tensor filtration defined by a cocharacter are those of its weight
filtrations. -/
@[simp]
theorem step_ofCocharacter (μ : H →ₐc[k] LaurentPolynomial k) (M : FGComoduleCat.{u, v, u} k H)
    (a : ℤ) : (ofCocharacter μ).step M a = μ.weightFiltration M a :=
  (rfl)

/-- A tensor filtration is split if it is defined by a cocharacter. -/
def IsSplit (F : TensorFiltration k H) : Prop := ∃ μ, ofCocharacter μ = F

/-- A tensor filtration is split exactly when it is defined by some cocharacter. -/
theorem isSplit_iff {F : TensorFiltration k H} : F.IsSplit ↔ ∃ μ, ofCocharacter μ = F := Iff.rfl

/-- The tensor filtration defined by a cocharacter is split. -/
@[simp]
theorem isSplit_ofCocharacter (μ : H →ₐc[k] LaurentPolynomial k) : (ofCocharacter μ).IsSplit :=
  ⟨μ, rfl⟩

end TauCeti.TensorFiltration
