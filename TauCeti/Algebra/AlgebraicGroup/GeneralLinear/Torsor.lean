/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Cofree
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.ContractedProduct
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Torsors under the general linear group over a local ring are trivial

Let `R` be a commutative ring and `B` a local `R`-algebra. Every `GLₙ`-torsor over `B`, for the
faithfully flat topology, has a section. This is Hilbert's Theorem 90 for the group scheme `GLₙ`,
in the form `H¹(Spec B, GLₙ) = 1`. Over a field it says that every `GLₙ`-torsor is trivial.

On coordinate rings, a torsor is a comodule algebra `A` over the coordinate Hopf algebra
`O(GLₙ)` with `TauCeti.ComoduleAlgebra.IsTorsor R O(GLₙ) B A`, and a section is a `B`-algebra map
`A → B`. The argument is the standard one. The contracted product of the torsor `X = Spec A` with
the standard representation `Rⁿ` is the vector bundle `(A ⊗[R] Rⁿ)^{co O(GLₙ)}` on `Spec B`
(`TauCeti.ComoduleAlgebra.contractedProduct`). It is finite projective, so free over the local ring
`B`, and becomes `Aⁿ` after the base change to `A`. So it has a basis of `n` vectors, whose
coordinates in `Aⁿ` form an invertible matrix `V` over `A`. Their invariance says that the matrix
`V⁻¹` is a point of `GLₙ(A)` that defines an equivariant map `X → GLₙ`, and a torsor with an
equivariant map to the group has a section
(`TauCeti.ComoduleAlgebra.IsTorsor.nonempty_algHom_of_coact_eq`).

## Main results

* `TauCeti.GeneralLinear.nonempty_algHom_of_isTorsor`: a `GLₙ`-torsor over a local ring has a
  section.

## References

* J. S. Milne, *Étale Cohomology*, Princeton Mathematical Series 33, 1980, Chapter III,
  Proposition 4.9 and Lemma 4.10.
* M. Demazure and P. Gabriel, *Groupes algébriques* I, North-Holland, 1970, Chapitre III, §4.
-/

public section

open WithConv
open scoped Matrix MatrixGroups TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable {R : Type u} [CommRing R] {n : ℕ} {A : Type*} [CommRing A] [Algebra R A]
  [ComoduleAlgebra R (coordinateHopfAlgebra R n) A]

attribute [local instance] standardComodule

/-! ### Invariant vectors of `A ⊗[R] Rⁿ` -/

/-- If `x ∈ A ⊗[R] Rⁿ` is invariant for the diagonal coaction, then its coordinate vector
`v ∈ Aⁿ` satisfies `X *ᵥ coact v = v ⊗ 1`, for the generic matrix `X`. -/
private theorem pointToGeneralLinear_includeRight_mulVec_coact {x : A ⊗[R] (Fin n → R)}
    (hx : Comodule.tensorCoact (R := R) (C := coordinateHopfAlgebra R n) x = x ⊗ₜ 1) :
    (pointToGeneralLinear n (toConv (Algebra.TensorProduct.includeRight :
        coordinateHopfAlgebra R n →ₐ[R] A ⊗[R] coordinateHopfAlgebra R n)) :
        Matrix (Fin n) (Fin n) (A ⊗[R] coordinateHopfAlgebra R n)) *ᵥ
      (Comodule.coact (R := R) (C := coordinateHopfAlgebra R n) ∘
        TensorProduct.piScalarRight R R A (Fin n) x) =
    (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] coordinateHopfAlgebra R n) ∘
      TensorProduct.piScalarRight R R A (Fin n) x := by
  have hx' : TensorProduct.rightComm R A (Fin n → R) (coordinateHopfAlgebra R n) (x ⊗ₜ 1) =
      LinearMap.rTensor (Fin n → R) (Algebra.TensorProduct.includeLeft :
        A →ₐ[R] A ⊗[R] coordinateHopfAlgebra R n).toLinearMap x := by
    clear hx
    induction x with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul a v => simp
  rw [← TensorProduct.piScalarRight_rTensor (S' := A ⊗[R] coordinateHopfAlgebra R n) R,
    ← piScalarRight_endOfPoint, ofConv_toConv, ← Comodule.rightComm_tensorCoact, hx, hx',
    TensorProduct.piScalarRight_rTensor R, AlgHom.coe_toLinearMap]

/-! ### Torsors over a local ring -/

variable {B : Type*} [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]

open TauCeti.ComoduleAlgebra in
/-- A `GLₙ`-torsor `A` over a local ring has a matrix `V ∈ GLₙ(A)` with `X * coact V = V ⊗ 1` in
`GLₙ(A ⊗[R] O(GLₙ))`, for the generic matrix `X`: the coordinates of a basis of the contracted
product with the standard representation. -/
private theorem exists_pointsMulEquiv_includeRight_mul_map_coact_eq [IsLocalRing B]
    (hA : IsTorsor R (coordinateHopfAlgebra R n) B A) :
    ∃ V : GL (Fin n) A,
      pointsMulEquiv n (toConv (Algebra.TensorProduct.includeRight :
          coordinateHopfAlgebra R n →ₐ[R] A ⊗[R] coordinateHopfAlgebra R n)) *
        Matrix.GeneralLinearGroup.map
          (coactAlgHom R (coordinateHopfAlgebra R n) A : A →+* _) V =
      Matrix.GeneralLinearGroup.map ((Algebra.TensorProduct.includeLeft :
        A →ₐ[R] A ⊗[R] coordinateHopfAlgebra R n) : A →+* _) V := by
  have := hA.faithfullyFlat
  have : Nontrivial A := (FaithfulSMul.algebraMap_injective B A).nontrivial
  have : Module.Finite B (contractedProduct B (Fin n → R) hA.algebraMap_mem) :=
    finite_contractedProduct hA.bijective_galoisMap
  have : Module.Projective B (contractedProduct B (Fin n → R) hA.algebraMap_mem) :=
    projective_contractedProduct hA.bijective_galoisMap
  have : Module.Free B (contractedProduct B (Fin n → R) hA.algebraMap_mem) :=
    -- The freeness criterion is stated for additive groups.
    let _ : AddCommGroup (contractedProduct B (Fin n → R) hA.algebraMap_mem) :=
      Module.addCommMonoidToAddCommGroup B
    Module.free_of_flat_of_isLocalRing
  -- A basis of the contracted product gives a basis of `Aⁿ`, indexed by `Fin n` after reindexing.
  let b := Module.Free.chooseBasis B (contractedProduct B (Fin n → R) hA.algebraMap_mem)
  let b' := (b.baseChange A).map ((baseChangeContractedProductEquiv (Fin n → R)
    hA.bijective_galoisMap).trans (TensorProduct.piScalarRight R A A (Fin n)))
  let σ := b'.indexEquiv (Pi.basisFun A (Fin n))
  have hb (t) : b' t = TensorProduct.piScalarRight R R A (Fin n) (b t) := by
    simp only [b', Module.Basis.map_apply, Module.Basis.baseChange_apply, LinearEquiv.trans_apply,
      baseChangeContractedProductEquiv_tmul, one_smul]
    simpa only [LinearMap.rTensor_id, LinearMap.id_apply, LinearMap.id_coe, Function.id_comp] using
      TensorProduct.piScalarRight_rTensor (S' := A) R (LinearMap.id : A →ₗ[R] A)
        (b t : A ⊗[R] (Fin n → R))
  have := (Pi.basisFun A (Fin n)).invertibleToMatrix (b'.reindex σ)
  refine ⟨unitOfInvertible ((Pi.basisFun A (Fin n)).toMatrix (b'.reindex σ)), ?_⟩
  ext i j
  have h := congrFun (pointToGeneralLinear_includeRight_mulVec_coact
    ((mem_contractedProduct _).1 (b (σ.symm j)).property)) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, hb] using h

/-- **Hilbert's Theorem 90 for `GLₙ` over a local ring.** Every torsor under `GLₙ` over a local
ring `B`, for the faithfully flat topology, has a section. On coordinate rings: a comodule algebra
`A` over `O(GLₙ)` which is a torsor over `B` has a `B`-algebra map `A → B`. In particular every
`GLₙ`-torsor over a field is trivial. -/
theorem nonempty_algHom_of_isTorsor [IsLocalRing B]
    (hA : ComoduleAlgebra.IsTorsor R (coordinateHopfAlgebra R n) B A) :
    Nonempty (A →ₐ[B] B) := by
  obtain ⟨V, hX⟩ := exists_pointsMulEquiv_includeRight_mul_map_coact_eq hA
  -- The point `φ` of `GLₙ(A)` given by `V⁻¹` satisfies `coact ∘ φ = (φ ⊗ id) ∘ comul`.
  let φ := (pointsMulEquiv (R := R) n).symm V⁻¹
  have hφ : AlgHom.mapValue (ComoduleAlgebra.coactAlgHom R (coordinateHopfAlgebra R n) A) φ =
      toConv φ.ofConv.translatedAlgHom := by
    rw [AlgHom.toConv_translatedAlgHom, ← AlgHom.mapValue_apply]
    apply (pointsMulEquiv n).injective
    simp only [φ, map_mul, map_inv, pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply, ← hX]
    group
  refine hA.nonempty_algHom_of_coact_eq φ.ofConv fun h ↦ ?_
  simpa only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    ComoduleAlgebra.coactAlgHom_apply, AlgHom.translatedAlgHom_apply] using congr($hφ h)

end TauCeti.GeneralLinear
