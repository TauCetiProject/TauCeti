/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic

/-!
# Triple convolution pairing

Contraction against a right-associated iterated coproduct evaluates a triple convolution.
This is the pairing used to transpose the weak unit and counit laws.
-/

public section

open Coalgebra TensorProduct WithConv
open LinearMap (tensorComponent)

namespace TauCeti.ConvolutionDual

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [CoalgebraStruct R A]

/-- Pairing an iterated coproduct with three functionals evaluates their convolution. -/
theorem pair_comul (f g h : ConvolutionDual R A) (x : A) :
    (f.ofConv ∘ₗ tensorComponent g.ofConv ∘ₗ (tensorComponent h.ofConv).lTensor A)
      (comul.lTensor A (comul (R := R) x)) = (f * (g * h)).ofConv x := by
  simp only [LinearMap.comp_apply, LinearMap.tensorComponent_lTensor_comul,
    LinearMap.convMul_eq_comp_tensorComponent f]

end TauCeti.ConvolutionDual
