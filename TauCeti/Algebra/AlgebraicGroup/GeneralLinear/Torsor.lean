/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Cofree
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.ContractedProduct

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
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable {R : Type u} [CommRing R] {n : ℕ} {A : Type*} [CommRing A] [Algebra R A]
  [ComoduleAlgebra R (coordinateHopfAlgebra R n) A]

attribute [local instance] standardComodule

/-! ### Coordinates of the diagonal coaction on `A ⊗[R] Rⁿ` -/

/-- The `i`-th coordinate of the diagonal coaction of `a ⊗ eₖ` is `coact a * (1 ⊗ Xᵢₖ)`, for the
generic matrix `X`. -/
private theorem rTensor_tensorCoact_tmul_single (a : A) (i k : Fin n) :
    ((LinearMap.proj i ∘ₗ (TensorProduct.piScalarRight R R A (Fin n)).toLinearMap).rTensor
        (coordinateHopfAlgebra R n))
      (Comodule.tensorCoact (R := R) (C := coordinateHopfAlgebra R n)
        (a ⊗ₜ[R] (Pi.single k 1 : Fin n → R))) =
    Comodule.coact (R := R) (C := coordinateHopfAlgebra R n) a *
      (1 ⊗ₜ genericMatrix R n i k) := by
  rw [Comodule.tensorCoact_tmul, standardComodule_coact, standardCoact_apply_basisFun]
  induction Comodule.coact (R := R) (C := coordinateHopfAlgebra R n) a with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, add_mul]
  | tmul a' h' =>
    simp [TensorProduct.tmul_sum, Comodule.tensorCombine_tmul_tmul, Pi.single_apply,
      genericMatrix_apply, TensorProduct.ite_tmul]

/-- The `i`-th coordinate of the diagonal coaction of `x ∈ A ⊗[R] Rⁿ`, whose coordinates in `Aⁿ`
are `aₖ`, is `∑ₖ coact aₖ * (1 ⊗ Xᵢₖ)`, for the generic matrix `X`. -/
private theorem rTensor_tensorCoact (x : A ⊗[R] (Fin n → R)) (i : Fin n) :
    ((LinearMap.proj i ∘ₗ (TensorProduct.piScalarRight R R A (Fin n)).toLinearMap).rTensor
        (coordinateHopfAlgebra R n))
      (Comodule.tensorCoact (R := R) (C := coordinateHopfAlgebra R n) x) =
    ∑ k, Comodule.coact (R := R) (C := coordinateHopfAlgebra R n)
        (TensorProduct.piScalarRight R R A (Fin n) x k) * (1 ⊗ₜ genericMatrix R n i k) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  | tmul a v =>
    conv_lhs => rw [← Finset.univ_sum_single v]
    simp only [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (Pi.single k (v k) : Fin n → R) = v k • Pi.single k 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hk, TensorProduct.tmul_smul, map_smul, map_smul, rTensor_tensorCoact_tmul_single]
    simp [TensorProduct.piScalarRightHom_tmul]

/-! ### Torsors over a local ring -/

variable {B : Type*} [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]

open TauCeti.ComoduleAlgebra in
/-- A `GLₙ`-torsor `A` over a local ring has an invertible matrix `V` over `A` with
`coact V = X⁻¹ V`, for the generic matrix `X`: the coordinates of a basis of the contracted product
with the standard representation. -/
private theorem exists_isUnit_forall_sum_coact_mul_eq [IsLocalRing B]
    (hA : IsTorsor R (coordinateHopfAlgebra R n) B A) :
    ∃ V : Matrix (Fin n) (Fin n) A, IsUnit V ∧ ∀ i j,
      ∑ k, Comodule.coact (R := R) (C := coordinateHopfAlgebra R n) (V k j) *
        (1 ⊗ₜ genericMatrix R n i k) = V i j ⊗ₜ 1 := by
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
    induction (b t : A ⊗[R] (Fin n → R)) with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a v => simp [TensorProduct.piScalarRightHom_tmul]
  refine ⟨(Pi.basisFun A (Fin n)).toMatrix (b'.reindex σ), ?_, fun i j ↦ ?_⟩
  · have := (Pi.basisFun A (Fin n)).invertibleToMatrix (b'.reindex σ)
    exact isUnit_of_invertible _
  · have h := rTensor_tensorCoact (b (σ.symm j) : A ⊗[R] (Fin n → R)) i
    rw [(mem_contractedProduct _).1 (b (σ.symm j)).property] at h
    simpa [Module.Basis.toMatrix_apply, hb] using h.symm

/-- **Hilbert's Theorem 90 for `GLₙ` over a local ring.** Every torsor under `GLₙ` over a local
ring `B`, for the faithfully flat topology, has a section. On coordinate rings: a comodule algebra
`A` over `O(GLₙ)` which is a torsor over `B` has a `B`-algebra map `A → B`. In particular every
`GLₙ`-torsor over a field is trivial. -/
theorem nonempty_algHom_of_isTorsor [IsLocalRing B]
    (hA : ComoduleAlgebra.IsTorsor R (coordinateHopfAlgebra R n) B A) :
    Nonempty (A →ₐ[B] B) := by
  obtain ⟨V, hV, hinv⟩ := exists_isUnit_forall_sum_coact_mul_eq hA
  let c : A →ₐ[R] A ⊗[R] coordinateHopfAlgebra R n :=
    ComoduleAlgebra.coactAlgHom R (coordinateHopfAlgebra R n) A
  -- The matrix identity `X * c(V) = V ⊗ 1` in `GLₙ(A ⊗[R] O(GLₙ))`.
  have hX : pointsMulEquiv n (toConv (Algebra.TensorProduct.includeRight :
      coordinateHopfAlgebra R n →ₐ[R] A ⊗[R] coordinateHopfAlgebra R n)) *
      Matrix.GeneralLinearGroup.map (c : A →+* _) hV.unit =
      Matrix.GeneralLinearGroup.map ((Algebra.TensorProduct.includeLeft :
        A →ₐ[R] A ⊗[R] coordinateHopfAlgebra R n) : A →+* _) hV.unit := by
    ext i j
    simp [c, Matrix.mul_apply, ← hinv i j, mul_comm]
  -- So the point `φ` of `GLₙ(A)` given by `V⁻¹` satisfies `coact ∘ φ = (φ ⊗ id) ∘ comul`.
  let φ := (pointsMulEquiv (R := R) n).symm hV.unit⁻¹
  have hφ : AlgHom.mapValue c φ = AlgHom.mapValue (Algebra.TensorProduct.includeLeft :
      A →ₐ[R] A ⊗[R] coordinateHopfAlgebra R n) φ * toConv Algebra.TensorProduct.includeRight := by
    apply (pointsMulEquiv n).injective
    simp only [φ, map_mul, map_inv, pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply, ← hX]
    group
  refine hA.nonempty_algHom_of_coact_eq φ.ofConv fun h ↦ ?_
  have h' := congr($hφ h)
  simp only [AlgHom.mapValue_apply, AlgHom.convMul_apply, AlgHom.comp_apply, c,
    ComoduleAlgebra.coactAlgHom_apply] at h'
  -- The product of `φ ⊗ 1` and `1 ⊗ id` is the map `φ ⊗ id`.
  have hmul : Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] coordinateHopfAlgebra R n).comp
        φ.ofConv) Algebra.TensorProduct.includeRight (fun _ _ ↦ .all _ _) =
      Algebra.TensorProduct.map φ.ofConv (AlgHom.id R _) :=
    Algebra.TensorProduct.ext' fun _ _ ↦ by simp
  rw [h']
  exact DFunLike.congr_fun hmul _

end TauCeti.GeneralLinear
