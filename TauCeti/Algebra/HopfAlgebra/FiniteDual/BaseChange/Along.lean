/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.TensorAlong
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.BaseChange.Basic

/-!
# Finite duals and base change along a ring homomorphism

For a ring homomorphism `f : A →+* B` and a finite projective commutative and cocommutative
bialgebra `H` over `A`, the finite dual of the base change `B ⊗[A, f] H` is the base change of the
finite dual of `H`. This is `TauCeti.ConvolutionDual.baseChangeBialgEquiv` with `f` in place of an
instance `Algebra A B`, so that `f` may be an endomorphism of `A`, such as a Frobenius.

## Main definitions

* `TauCeti.ConvolutionDual.tensorAlongBialgEquiv`: the isomorphism
  `B ⊗[A, f] H* ≃ₐc[B] (B ⊗[A, f] H)*`.

## Main results

* `TauCeti.ConvolutionDual.tensorAlong_ext`: the functionals `1 ⊗ φ` separate the points of
  `B ⊗[A, f] H`.
* `TauCeti.ConvolutionDual.tensorAlongBialgEquiv_apply_mapBialgHom`: naturality in `H`.
* `TauCeti.ConvolutionDual.tensorAlongBialgEquiv_apply_tmul`: compatibility with evaluation into the
  double dual.
-/

public section

noncomputable section

open Coalgebra WithConv

namespace TauCeti.ConvolutionDual

open TensorAlong

variable {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)
  (H : Type*) [CommSemiring H] [Bialgebra A H] [IsCocomm A H]
  [Module.Finite A H] [Module.Projective A H]

/-- **Finite duals commute with base change along `f`**: the isomorphism
`B ⊗[A, f] H* ≃ₐc[B] (B ⊗[A, f] H)*` pairing `b ⊗ φ` with `c ⊗ h` to `b * c * f (φ h)`. -/
def tensorAlongBialgEquiv :
    TensorAlong f (ConvolutionDual A H) ≃ₐc[B] ConvolutionDual B (TensorAlong f H) :=
  letI := f.toAlgebra
  baseChangeBialgEquiv A B H

variable {H}

@[simp]
theorem tensorAlongBialgEquiv_tmul_apply_tmul (b c : B) (φ : ConvolutionDual A H) (h : H) :
    (tensorAlongBialgEquiv f H (tmul b φ)).ofConv (tmul c h) = b * c * f (φ.ofConv h) := by
  simp only [tmul_def]
  exact letI := f.toAlgebra; baseChangeBialgEquiv_tmul_apply_tmul b c φ h

variable {f}

/-- The base changes of the functionals on `H` separate the points of `B ⊗[A, f] H`. -/
theorem tensorAlong_ext {x y : TensorAlong f H}
    (h : ∀ φ : ConvolutionDual A H, (tensorAlongBialgEquiv f H (tmul 1 φ)).ofConv x =
      (tensorAlongBialgEquiv f H (tmul 1 φ)).ofConv y) : x = y := by
  apply (evalBialgEquiv B (TensorAlong f H)).injective
  have key : (evalBialgEquiv B _ x).ofConv ∘ₗ
        (tensorAlongBialgEquiv f H).toLinearEquiv.toLinearMap =
      (evalBialgEquiv B _ y).ofConv ∘ₗ (tensorAlongBialgEquiv f H).toLinearEquiv.toLinearMap :=
    TensorAlong.ext fun φ ↦ by simpa using h φ
  ext ψ
  obtain ⟨z, rfl⟩ := EquivLike.surjective (tensorAlongBialgEquiv f H) ψ
  exact LinearMap.congr_fun key z

/-- The identification of the dual of a base change is natural: transposing the base change of
`g : H →ₐc[A] K` is base changing the transpose of `g`. -/
theorem tensorAlongBialgEquiv_apply_mapBialgHom {K : Type*} [CommSemiring K] [Bialgebra A K]
    [IsCocomm A K] [Module.Finite A K] [Module.Projective A K] (g : H →ₐc[A] K)
    (y : TensorAlong f (ConvolutionDual A K)) (x : TensorAlong f H) :
    (tensorAlongBialgEquiv f K y).ofConv (mapBialgHom f g x) =
      (tensorAlongBialgEquiv f H (mapBialgHom f (map A g) y)).ofConv x := by
  induction y using TensorAlong.inductionOn with
  | add y z hy hz => simp only [map_add, ofConv_add, LinearMap.add_apply, hy, hz]
  | tmul b φ =>
    induction x using TensorAlong.inductionOn with
    | tmul c h => simp
    | add x y hx hy => simp only [map_add, hx, hy]

/-- Evaluating at `c ⊗ h` is the base change of evaluating at `h`. -/
theorem tensorAlongBialgEquiv_apply_tmul (y : TensorAlong f (ConvolutionDual A H)) (c : B) (h : H) :
    (tensorAlongBialgEquiv f H y).ofConv (tmul c h) =
      (tensorAlongBialgEquiv f (ConvolutionDual A H) (tmul c (evalBialgEquiv A H h))).ofConv y := by
  induction y using TensorAlong.inductionOn with
  | tmul b φ => simp [mul_comm b]
  | add y z hy hz => simp only [map_add, ofConv_add, LinearMap.add_apply, hy, hz]

end TauCeti.ConvolutionDual
