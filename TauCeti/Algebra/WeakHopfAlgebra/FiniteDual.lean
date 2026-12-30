/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Convolution
public import TauCeti.Algebra.WeakBialgebra.FiniteDual
public import TauCeti.Algebra.WeakHopfAlgebra.Basic

/-!
# Finite duals of weak Hopf algebras

Precomposition with the antipode makes the convolution dual of a finite projective weak
Hopf algebra a weak Hopf algebra. As in `TauCeti.ConvolutionDual.instHopfAlgebraStruct`,
the transpose uses the antipode itself. No inverse is required. The three convolution
identities transfer because both counital maps are preserved by transposition.

## References

* G. Böhm, F. Nill and K. Szlachányi, *Weak Hopf algebras I: Integral theory and
  C*-structure*, J. Algebra 221 (1999), §2.
-/

public section

open Coalgebra TensorProduct WithConv

namespace TauCeti.ConvolutionDual

open WeakBialgebra WeakHopfAlgebra

variable {R A : Type*} [CommSemiring R] [Semiring A]
  [WeakHopfAlgebra R A]

private theorem transposeAntipode_apply (φ : ConvolutionDual R A) (x : A) :
    let S : ConvolutionDual R A →ₗ[R] ConvolutionDual R A :=
      (WithConv.linearEquiv R _).symm.toLinearMap ∘ₗ
        (antipode R (A := A)).dualMap ∘ₗ (WithConv.linearEquiv R _).toLinearMap
    (S φ).ofConv x = φ.ofConv (antipode R x) := by
  simp

variable [Module.Finite R A] [Module.Projective R A]

/-- The weak Hopf structure on the finite projective dual, with the transpose antipode. -/
noncomputable instance instWeakHopfAlgebra : WeakHopfAlgebra R (ConvolutionDual R A) :=
  let S : ConvolutionDual R A →ₗ[R] ConvolutionDual R A :=
    (WithConv.linearEquiv R _).symm.toLinearMap ∘ₗ
      (antipode R (A := A)).dualMap ∘ₗ (WithConv.linearEquiv R _).toLinearMap
  have hS : ∀ φ x, (S φ).ofConv x = φ.ofConv (antipode R x) := by
    exact transposeAntipode_apply
  have hs : LinearMap.mul' R _ ∘ₗ S.rTensor _ ∘ₗ comul = sourceCounit R := by
    ext φ x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_def,
      ofConv_mul'_map_comul_apply (g := LinearMap.id) hS (fun _ _ ↦ rfl), ← LinearMap.rTensor_def,
      mul_antipode_rTensor_comul_apply, sourceCounit_apply_apply]
  { antipode := S
    mul_antipode_rTensor_comul := hs
    mul_antipode_lTensor_comul := by
      ext φ x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_def,
        ofConv_mul'_map_comul_apply (f := LinearMap.id) (fun _ _ ↦ rfl) hS, ← LinearMap.lTensor_def,
        mul_antipode_lTensor_comul_apply, targetCounit_apply_apply]
    antipode_mul_mul_antipode := by
      ext φ x
      rw [hs, LinearMap.comp_apply, LinearMap.comp_apply,
        ofConv_mul'_map_comul_apply sourceCounit_apply_apply hS,
        mul_map_sourceCounit_antipode_comul_apply, hS] }

/-- The weak antipode on the dual evaluates by precomposition with the original antipode. -/
@[simp, grind =]
theorem weakAntipode_apply (φ : ConvolutionDual R A) (x : A) :
    (antipode R φ).ofConv x = φ.ofConv (antipode R x) := transposeAntipode_apply φ x

end TauCeti.ConvolutionDual
