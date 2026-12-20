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
import TauCeti.Algebra.Bialgebra.TensorProduct

/-!
# Products of linearly reductive groups

Let `H` and `K` be commutative Hopf algebras over a field `k`, the coordinate rings of two affine
groups. This file proves that the product group is linearly reductive exactly when both factors are.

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

variable {k : Type u} [Field k] {H : Type v} [CommSemiring H] [HopfAlgebra k H]
  {K : Type w} [CommSemiring K] [HopfAlgebra k K]

/-- **Products of linearly reductive groups.** The product of two affine groups over a field is
linearly reductive exactly when both factors are. -/
@[simp]
theorem isLinearlyReductive_tensorProduct_iff :
    IsLinearlyReductive.{u, max v w, u} k (H ⊗[k] K) ↔
      IsLinearlyReductive.{u, v, u} k H ∧ IsLinearlyReductive.{u, w, u} k K := by
  have : Module.Flat k H := let := Algebra.semiringToRing k (A := H); inferInstance
  have : Module.Flat k K := let := Algebra.semiringToRing k (A := K); inferInstance
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hH, hK⟩ ↦ ?_⟩
  · refine h.of_injective (Bialgebra.TensorProduct.includeLeft (H₂ := K)).toCoalgHom ?_
    rw [BialgHom.coe_toCoalgHom, ← BialgHom.coe_toAlgHom,
      Bialgebra.TensorProduct.includeLeft_toAlgHom]
    exact Algebra.TensorProduct.includeLeft_injective
      (Function.LeftInverse.injective (Bialgebra.counit_algebraMap (R := k) (A := K)))
  · refine h.of_injective (Bialgebra.TensorProduct.includeRight (H₁ := H)).toCoalgHom ?_
    rw [BialgHom.coe_toCoalgHom, ← BialgHom.coe_toAlgHom,
      Bialgebra.TensorProduct.includeRight_toAlgHom]
    exact Algebra.TensorProduct.includeRight_injective
      (Function.LeftInverse.injective (Bialgebra.counit_algebraMap (R := k) (A := H)))
  · obtain ⟨φ, hφ, h1⟩ := isLinearlyReductive_iff_exists_isLeftCointegral_apply_one_eq_one.mp hH
    obtain ⟨ψ, hψ, h2⟩ := isLinearlyReductive_iff_exists_isLeftCointegral_apply_one_eq_one.mp hK
    refine isLinearlyReductive_iff_exists_isLeftCointegral_apply_one_eq_one.mpr
      ⟨_, hφ.tensorProduct hψ, ?_⟩
    rw [Algebra.TensorProduct.one_def, TensorProduct.dualDistrib_apply, h1, h2, mul_one]

end TauCeti.Coalgebra
