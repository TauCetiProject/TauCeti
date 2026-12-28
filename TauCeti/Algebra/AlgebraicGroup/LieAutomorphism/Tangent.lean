/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantMultiplication.Tangent
public import TauCeti.Algebra.AlgebraicGroup.LieAutomorphism.Basic
public import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Algebra.Lie.NonUnitalNonAssocAlgebra

/-!
# The Lie algebra of the automorphism group scheme of a Lie algebra

Let `b` be a finite basis of a Lie algebra `L` over a commutative ring `k`, identifying `GL(L)`
with `GLₙ`. The automorphism group scheme of `L` is the closed subgroup scheme of `GLₙ` cut out by
the Hopf ideal `ConstantMultiplication.definingHopfIdeal k n (bracketMatrix b)` of matrices
preserving the bracket. Its Lie algebra, read in `𝔤𝔩ₙ(k)`, consists of the matrices of the
derivations of `L`
(`TauCeti.LieAutomorphism.mem_lieSubalgebra_definingHopfIdeal_bracketMatrix_iff`).

When the Killing form of `L` is nondegenerate, every derivation is inner, so every tangent vector
of the automorphism group scheme is the matrix of some `ad x`
(`TauCeti.LieAutomorphism.exists_toMatrixAlgEquiv_ad_eq_tangentMatrix`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §10.a and §24.
-/

public section

open LieAlgebra

-- The matrix Lie algebra `𝔤𝔩ₙ(k)` receives the tangent Lie algebra of `GLₙ`.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.LieAutomorphism

universe u v

variable {k : Type u} {L : Type v} [LieRing L] {n : ℕ}

section CommRing

variable [CommRing k] [LieAlgebra k L] (b : Module.Basis (Fin n) k L)

/-- **The Lie algebra of the automorphism group scheme.** A tangent vector of `GLₙ` lies in the Lie
algebra of the closed subgroup scheme preserving the bracket of `L` exactly when its matrix is the
matrix, in the basis `b`, of a derivation of `L`. -/
theorem mem_lieSubalgebra_definingHopfIdeal_bracketMatrix_iff
    (d : Derivation k (GeneralLinear.coordinateHopfAlgebra k n)
      (Bialgebra.CounitAlgebra k (GeneralLinear.coordinateHopfAlgebra k n) k)) :
    d ∈ (ConstantMultiplication.definingHopfIdeal k n (bracketMatrix b)).lieSubalgebra (B := k) ↔
      ∀ x y : L, Matrix.toLin b b (GeneralLinear.tangentMatrix n d) ⁅x, y⁆ =
        ⁅Matrix.toLin b b (GeneralLinear.tangentMatrix n d) x, y⁆ +
          ⁅x, Matrix.toLin b b (GeneralLinear.tangentMatrix n d) y⁆ := by
  rw [ConstantMultiplication.mem_lieSubalgebra_definingHopfIdeal_iff]
  conv_lhs => rw [← LinearMap.toMatrix_toLin b b (GeneralLinear.tangentMatrix n d)]
  -- In the commutator ring of `L`, left multiplication by `b i` is `ad (b i)`, whose matrix is
  -- `bracketMatrix b i`, and the Leibniz rule for the multiplication is that for the bracket.
  let bC : Module.Basis (Fin n) k (CommutatorRing L) := b
  exact ConstantMultiplication.toMatrix_leibniz_iff (bracketMatrix b) bC
    (fun i ↦ by
      rw [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id]
      ext j l
      rw [LinearMap.toMatrix_apply, bracketMatrix_apply]
      rfl) _

/-- **Inner derivations are tangent to the automorphism group scheme.** The matrix, in the basis
`b`, of every `ad x` lies in the Lie algebra of the closed subgroup scheme of `GLₙ` preserving the
bracket of `L`. -/
theorem toMatrixAlgEquiv_ad_mem_map_lieSubalgebra_definingHopfIdeal (x : L) :
    LinearMap.toMatrixAlgEquiv b (ad k L x) ∈
      ((ConstantMultiplication.definingHopfIdeal k n (bracketMatrix b)).lieSubalgebra
        (B := k)).map (GeneralLinear.tangentLieEquivMatrix (R := k) (B := k) n).toLieHom := by
  refine (LieSubalgebra.mem_map _ _ _).mpr ⟨(GeneralLinear.tangentLieEquivMatrix n).symm
    (LinearMap.toMatrixAlgEquiv b (ad k L x)), ?_, LieEquiv.apply_symm_apply _ _⟩
  rw [mem_lieSubalgebra_definingHopfIdeal_bracketMatrix_iff,
    GeneralLinear.tangentMatrix_tangentLieEquivMatrix_symm, LinearMap.toMatrixAlgEquiv_eq_toMatrix,
    Matrix.toLin_toMatrix]
  intro y z
  rw [ad_apply, ad_apply, ad_apply, leibniz_lie, add_comm]

end CommRing

section Killing

variable [Field k] [LieAlgebra k L] [IsKilling k L] (b : Module.Basis (Fin n) k L)

/-- **Tangent vectors of the automorphism group scheme of a Killing Lie algebra are inner.** When
the Killing form of `L` is nondegenerate, the matrix of every tangent vector of the closed subgroup
scheme of `GLₙ` preserving the bracket is the matrix of `ad x` for some `x ∈ L`. -/
theorem exists_toMatrixAlgEquiv_ad_eq_tangentMatrix
    {d : Derivation k (GeneralLinear.coordinateHopfAlgebra k n)
      (Bialgebra.CounitAlgebra k (GeneralLinear.coordinateHopfAlgebra k n) k)}
    (hd : d ∈
      (ConstantMultiplication.definingHopfIdeal k n (bracketMatrix b)).lieSubalgebra (B := k)) :
    ∃ x : L, LinearMap.toMatrixAlgEquiv b (ad k L x) = GeneralLinear.tangentMatrix n d := by
  have : Module.Finite k L := Module.Finite.of_basis b
  set f := Matrix.toLin b b (GeneralLinear.tangentMatrix n d)
  have hf := (mem_lieSubalgebra_definingHopfIdeal_bracketMatrix_iff b d).mp hd
  let D : LieDerivation k L L :=
    { f with
      leibniz' := fun x y ↦ by
        change f ⁅x, y⁆ = ⁅x, f y⁆ - ⁅y, f x⁆
        rw [hf, ← lie_skew (f x) y, sub_eq_add_neg, add_comm] }
  obtain ⟨x, hx⟩ := LieDerivation.IsKilling.exists_eq_ad D
  refine ⟨x, ?_⟩
  rw [LinearMap.toMatrixAlgEquiv_eq_toMatrix, ← LinearMap.toMatrix_toLin b b
    (GeneralLinear.tangentMatrix n d)]
  have h := congrArg (fun D : LieDerivation k L L ↦ (D : L →ₗ[k] L)) hx
  rw [LieDerivation.coe_ad_apply_eq_ad_apply] at h
  exact congrArg (LinearMap.toMatrix b b) h

end Killing

end TauCeti.LieAutomorphism
