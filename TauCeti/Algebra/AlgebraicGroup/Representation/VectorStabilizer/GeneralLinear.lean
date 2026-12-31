/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MatrixHom
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# The stabilizer of a vector in a representation of `GLₙ`, on matrices

Let `φ : O(GLₘ) → O(GLₙ)` be a morphism of coordinate Hopf algebras over a field `k`, that is a
representation of `GLₙ` on `kᵐ`, and let `w` be a vector of `kᵐ`. Its scheme-theoretic stabilizer is
given by the Hopf ideal `Comodule.stabilizerHopfIdeal`. This file reads the points of the stabilizer
with values in a commutative `k`-algebra `A` as matrices: they are the matrices in `GLₙ(A)` that fix
the image of `w` in `Aᵐ`.

## Main declarations

* `TauCeti.GeneralLinear.stabilizerHopfIdeal_corestrictStandardComodule_le_ker_iff`: the matrices
  that fix a vector of `kᵐ` are the points of its scheme-theoretic stabilizer.
* `TauCeti.GeneralLinear.ClosedImmersion.mem_range_onPoints_iff_mulVec_eq`: the same for a closed
  immersion into `GLₙ` with that stabilizer as its image.
-/

public section

open Matrix WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u v

variable {k : Type u} [Field k] {m n : ℕ}

/-- **The stabilizer of a vector on invertible matrices.** Let `φ : O(GLₘ) → O(GLₙ)` be a
representation of `GLₙ` on `kᵐ`. A matrix `g` in `GLₙ(A)`, for a commutative `k`-algebra `A`, is a
point of the scheme-theoretic stabilizer of `w` in `kᵐ` exactly when it fixes the image of `w` in
`Aᵐ`. -/
theorem stabilizerHopfIdeal_corestrictStandardComodule_le_ker_iff
    (φ : coordinateHopfAlgebra k m →ₐc[k] coordinateHopfAlgebra k n) (w : Fin m → k)
    {A : Type v} [CommRing A] [Algebra k A] (g : GL (Fin n) A) :
    letI := corestrictStandardComodule k m φ
    (Comodule.stabilizerHopfIdeal k (coordinateHopfAlgebra k n) w).toIdeal ≤
        RingHom.ker ((generalLinearToPoint (R := k) n g).ofConv : coordinateHopfAlgebra k n →+* A) ↔
      (matrixHom φ A g : Matrix (Fin m) (Fin m) A) *ᵥ (algebraMap k A ∘ w) =
        algebraMap k A ∘ w := by
  let _ := corestrictStandardComodule k m φ
  have h := LinearMap.congr_fun (piScalarRight_comp_endOfPoint_corestrictStandardComodule k m φ
    (generalLinearToPoint (R := k) n g).ofConv) (1 ⊗ₜ[k] w)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.piScalarRight_one_tmul, GeneralLinearGroup.toLin_apply, mulVecLin_apply] at h
  rw [Comodule.stabilizerHopfIdeal_le_ker_iff,
    ← (TensorProduct.piScalarRight k A A (Fin m)).injective.eq_iff, h,
    TensorProduct.piScalarRight_one_tmul, matrixHom_apply, pointsMulEquiv_apply,
    BialgHom.mapDomain_apply, pointsMulEquiv_symm_apply]

/-- **Points of the stabilizer of a vector.** Let `φ : O(GLₘ) → O(GLₙ)` be a representation of `GLₙ`
on `kᵐ`, and let `e` be a closed immersion of `Spec H` into `GLₙ` whose image is the
scheme-theoretic stabilizer of `w` in `kᵐ`. For every commutative `k`-algebra `A`, the matrices of
the `A`-valued points of `Spec H` are the matrices in `GLₙ(A)` that fix the image of `w` in `Aᵐ`. -/
theorem ClosedImmersion.mem_range_onPoints_iff_mulVec_eq {H : Type*} [Semiring H] [Bialgebra k H]
    (e : ClosedImmersion k H) (φ : coordinateHopfAlgebra k m →ₐc[k] coordinateHopfAlgebra k e.dim)
    (w : Fin m → k)
    (he : letI := corestrictStandardComodule k m φ
      RingHom.ker (e.coord : coordinateHopfAlgebra k e.dim →+* H) =
        (Comodule.stabilizerHopfIdeal k (coordinateHopfAlgebra k e.dim) w).toIdeal)
    {A : Type v} [CommRing A] [Algebra k A] (g : GL (Fin e.dim) A) :
    g ∈ Set.range (e.onPoints A) ↔
      (matrixHom φ A g : Matrix (Fin m) (Fin m) A) *ᵥ (algebraMap k A ∘ w) =
        algebraMap k A ∘ w := by
  rw [e.mem_range_onPoints_iff, ← stabilizerHopfIdeal_corestrictStandardComodule_le_ker_iff, ← he]
  simp only [IsMemLE.le_iff_mem_imp_mem, RingHom.mem_ker, RingHom.coe_coe]

end TauCeti.GeneralLinear
