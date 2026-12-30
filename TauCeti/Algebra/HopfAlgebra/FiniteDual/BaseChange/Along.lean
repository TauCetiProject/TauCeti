/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Tensor.Along
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.BaseChange.Basic

/-!
# Finite duals and base change along a ring homomorphism

For a ring homomorphism `f : A →+* B` and a finite projective bialgebra `H` over `A`, the finite
dual of the base change `B ⊗[A, f] H` is the base change of the finite dual of `H`. This is
`TauCeti.ConvolutionDual.baseChangeBialgEquiv` with `f` in place of an instance `Algebra A B`, so
that `f` may be an endomorphism of `A`, such as a Frobenius.

## Main definitions

* `RingHom.tensorAlongConvolutionDualBialgEquiv`: the isomorphism
  `B ⊗[A, f] H* ≃ₐc[B] (B ⊗[A, f] H)*`.

## Main results

* `TauCeti.ConvolutionDual.tensorAlong_ext`: the functionals `1 ⊗ φ` separate the points of
  `B ⊗[A, f] H`.
* `BialgHom.tensorAlongConvolutionDualBialgEquiv_naturality`: naturality in `H`.
* `RingHom.tensorAlongConvolutionDualBialgEquiv_apply_tmul`: compatibility with evaluation into the
  double dual.
-/

public section

noncomputable section

open WithConv
open scoped TensorProduct

namespace TauCeti.ConvolutionDual

open TensorAlong

variable {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)
  (H : Type*) [Semiring H] [Bialgebra A H] [Module.Finite A H] [Module.Projective A H]

/-- **Finite duals commute with base change along `f`**: the isomorphism
`B ⊗[A, f] H* ≃ₐc[B] (B ⊗[A, f] H)*` pairing `b ⊗ φ` with `c ⊗ h` to `b * c * f (φ h)`. -/
def _root_.RingHom.tensorAlongConvolutionDualBialgEquiv :
    TensorAlong f (ConvolutionDual A H) ≃ₐc[B] ConvolutionDual B (TensorAlong f H) :=
  letI := f.toAlgebra
  baseChangeBialgEquiv A B H

variable {H}

@[simp, grind =]
theorem _root_.RingHom.tensorAlongConvolutionDualBialgEquiv_tmul_apply_tmul (b c : B)
    (φ : ConvolutionDual A H) (h : H) :
    (f.tensorAlongConvolutionDualBialgEquiv H (tmul b φ)).ofConv (tmul c h) =
      b * c * f (φ.ofConv h) := by
  simp only [tmul_def]
  exact letI := f.toAlgebra; baseChangeBialgEquiv_tmul_apply_tmul b c φ h

/-- Evaluating at `c ⊗ h` is the base change of evaluating at `h`. -/
theorem _root_.RingHom.tensorAlongConvolutionDualBialgEquiv_apply_tmul
    (y : TensorAlong f (ConvolutionDual A H)) (c : B) (h : H) :
    (f.tensorAlongConvolutionDualBialgEquiv H y).ofConv (tmul c h) =
      (f.tensorAlongConvolutionDualBialgEquiv (ConvolutionDual A H)
        (tmul c (evalBialgEquiv A H h))).ofConv y := by
  let := f.toAlgebra
  have key := congr(($(baseChangeBialgEquiv_comp_evalBialgEquiv A B H) (c ⊗ₜ[A] h)).ofConv y)
  simp only [BialgHom.comp_apply, BialgEquiv.coe_toBialgHom, map_apply_apply,
    evalBialgEquiv_apply_apply, Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply] at key
  simp only [tmul_def]
  exact key.symm

variable {f}

/-- The base changes of the functionals on `H` separate the points of `B ⊗[A, f] H`. -/
theorem tensorAlong_ext {x y : TensorAlong f H}
    (h : ∀ φ : ConvolutionDual A H,
      (f.tensorAlongConvolutionDualBialgEquiv H (tmul 1 φ)).ofConv x =
        (f.tensorAlongConvolutionDualBialgEquiv H (tmul 1 φ)).ofConv y) : x = y := by
  let := f.toAlgebra
  refine Module.Dual.eq_of_baseChange_eq fun φ ↦ ?_
  have key : (f.tensorAlongConvolutionDualBialgEquiv H (tmul 1 (toConv φ))).ofConv =
      Module.Dual.baseChange B φ :=
    TensorAlong.ext fun m ↦ by
      rw [RingHom.tensorAlongConvolutionDualBialgEquiv_tmul_apply_tmul, tmul_def,
        Module.Dual.baseChange_apply_tmul]
      simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  rw [← key]
  exact h (toConv φ)

/-- The identification of the dual of a base change is natural: transposing the base change of
`g : H →ₐc[A] K` is base changing the transpose of `g`. -/
theorem _root_.BialgHom.tensorAlongConvolutionDualBialgEquiv_naturality {K : Type*} [Semiring K]
    [Bialgebra A K] [Module.Finite A K] [Module.Projective A K] (g : H →ₐc[A] K)
    (y : TensorAlong f (ConvolutionDual A K)) (x : TensorAlong f H) :
    (f.tensorAlongConvolutionDualBialgEquiv K y).ofConv (f.tensorAlongMapBialgHom g x) =
      (f.tensorAlongConvolutionDualBialgEquiv H
        (f.tensorAlongMapBialgHom (map A g) y)).ofConv x := by
  let := f.toAlgebra
  have key := congr(($(baseChangeBialgEquiv_naturality (K := B) g) y).ofConv x)
  simp only [BialgHom.comp_apply, BialgEquiv.coe_toBialgHom, map_apply_apply] at key
  rw [RingHom.tensorAlongMapBialgHom_def, RingHom.tensorAlongMapBialgHom_def]
  exact key

end TauCeti.ConvolutionDual
