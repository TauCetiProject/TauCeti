/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Cointegral
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Injective
public import TauCeti.Algebra.HopfAlgebra.Cointegral.TensorProduct
import TauCeti.Algebra.Bialgebra.Tensor.Product

/-!
# Products of linearly reductive groups

Let `H` and `K` be Hopf algebras over a field `k`, for example the coordinate rings of two affine
groups. This file proves that `H ⊗ K`, the coordinate ring of the product group, is linearly
reductive exactly when both factors are. `H` and `K` need not be commutative.

If both factors are linearly reductive, then they have normalized left cointegrals `φ` and `ψ`, and
`a ⊗ b ↦ φ a * ψ b` is a normalized left cointegral on `H ⊗ K`. Conversely, `H` and `K` are
subcoalgebras of `H ⊗ K`.

## Main results

* `TauCeti.Coalgebra.isLinearlyReductive_tensorProduct_iff`: the product theorem.

## References

* [J. S. Milne, *Algebraic Groups*, §12.l](https://www.jmilne.org/math/CourseNotes/iAG200.pdf)
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.3.5](https://arxiv.org/abs/2102.13459)
-/

public section

open scoped TensorProduct

namespace TauCeti.Coalgebra

universe u v w

variable {k : Type u} [Field k] {H : Type v} [Semiring H] [HopfAlgebra k H]
  {K : Type w} [Semiring K] [HopfAlgebra k K]

/-- **Products of linearly reductive groups.** The tensor product of two Hopf algebras over a
field, the coordinate ring of the product of two groups, is linearly reductive exactly when both
factors are. -/
@[simp]
theorem isLinearlyReductive_tensorProduct_iff :
    IsLinearlyReductive.{u, max v w, u} k (H ⊗[k] K) ↔
      IsLinearlyReductive.{u, v, u} k H ∧ IsLinearlyReductive.{u, w, u} k K := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hH, hK⟩ ↦ ?_⟩
  · exact h.of_injective (Bialgebra.TensorProduct.includeLeft (H₂ := K)).toCoalgHom
      Bialgebra.TensorProduct.includeLeft_injective
  · exact h.of_injective (Bialgebra.TensorProduct.includeRight (H₁ := H)).toCoalgHom
      Bialgebra.TensorProduct.includeRight_injective
  · obtain ⟨φ, hφ, h1⟩ := isLinearlyReductive_iff_exists_isLeftCointegral_apply_one_eq_one.mp hH
    obtain ⟨ψ, hψ, h2⟩ := isLinearlyReductive_iff_exists_isLeftCointegral_apply_one_eq_one.mp hK
    refine isLinearlyReductive_iff_exists_isLeftCointegral_apply_one_eq_one.mpr
      ⟨_, hφ.tensorProduct hψ, ?_⟩
    rw [Algebra.TensorProduct.one_def, TensorProduct.dualDistrib_apply, h1, h2, mul_one]

end TauCeti.Coalgebra
