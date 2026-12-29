/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu, The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Vertex.Comparison.P1CompatibleReconstruction

/-!
# P(1)-compatible reconstruction consumer

This file checks the public reconstruction equivalences, derivative law, completed-point
correspondence, and linearity through an ordinary downstream import.
-/

open scoped DirectSum VertexOperator
open TauCeti.VertexOperator.LogCoefficientBridge TauCeti.VertexOperator.P1

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P} [DecidableEq ℂ]
  [∀ c, FiniteDimensional ℂ (Weight D c)]
  [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
  (D' : A.WeakModule (RestrictedDual D)) (hop : HasOppositeTransposeModes D D')
  (hD : WeightCosetsLowerTruncated D)

example (H : D'.Hom (compatibleCarrierWeakModule B C)) (u v : V) (f : RestrictedDual D) :
    let e := compatibleHomNativeFieldEquiv hB hC D' hop hD
    (e.symm (e H)) (((D'.field (u + v))[[(-5 : ℤ)]]) f) =
      H (((D'.field (u + v))[[(-5 : ℤ)]]) f) := by
  dsimp only
  rw [Equiv.symm_apply_apply]

example (Y : {Y : Fields M N P // FieldLaws B C D Y})
    (x x' : M) (y y' : N) :
    let e := compatibleHomNativeFieldEquiv hB hC D' hop hD
    (e (e.symm Y)).val (x + x') (y + y') Complex.I 7 = Y.val (x + x') (y + y') Complex.I 7 := by
  dsimp only
  rw [Equiv.apply_symm_apply]

example (H : D'.Hom (compatibleCarrierWeakModule B C)) (x : M) (y : N) :
    let Y := (compatibleHomNativeFieldEquiv hB hC D' hop hD H).val
    Y (B.L (-1) x) y Complex.I 7 =
      (-Complex.I) • Y x y (Complex.I - 1) 7 + (8 : ℂ) • Y x y (Complex.I - 1) 8 := by
  let Y := compatibleHomNativeFieldEquiv hB hC D' hop hD H
  have hd := ((fieldLaws_iff_coefficientLaws B C D Y.val).mp Y.property).derivative x y Complex.I 7
  simpa only [coefficientEquiv_apply, Nat.cast_ofNat, show (7 : ℂ) + 1 = 8 by norm_num] using hd

example (Y : {Y : Fields M N P // FieldLaws B C D Y}) (x : M) (y : N) :
    let e := nativeFieldCompletedPointEquiv hB hC hD
      (show Complex.exp Complex.I = Complex.exp Complex.I from rfl)
    (e.symm (e Y)).val x y (-Complex.I) 11 = Y.val x y (-Complex.I) 11 := by
  dsimp only
  rw [Equiv.symm_apply_apply]

example (I : {I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D //
    CompletedPointJacobi (B := B) (C := C) (Complex.exp Complex.I) I})
    (x : M) (y : N) (c : ℂ) :
    let e := nativeFieldCompletedPointEquiv hB hC hD
      (show Complex.exp Complex.I = Complex.exp Complex.I from rfl)
    (e (e.symm I)).val x y c = I.val x y c := by
  dsimp only
  rw [Equiv.apply_symm_apply]

example (F G : Blocks B C D) (s : ℂ) (x : M) (y : N) :
    nativeReconstructedField hB hC (F + s • G) x y Complex.I 9 =
      nativeReconstructedField hB hC F x y Complex.I 9 +
        s • nativeReconstructedField hB hC G x y Complex.I 9 := by
  have h := (nativeReconstructedFieldLinear hB hC).map_add F (s • G)
  rw [map_smul] at h
  have hv := congrArg (fun Y : Fields M N P ↦ Y x y Complex.I 9) h
  simpa only [nativeReconstructedFieldLinear_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Pi.add_apply, Pi.smul_apply, add_apply, smul_apply] using hv

end TauCeti.VertexOperator.WeightCompletion
