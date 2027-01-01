/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Values

/-!
# Weights of tangent vectors with values in a submodule

Let `G` be the affine group over a commutative ring `k` with coordinate Hopf algebra `H`, whose
cotangent space at the counit is finite projective, and let `𝔤` be its Lie algebra. Let `D(M) → G`
be a homomorphism from a diagonalizable group. A point `p` of `D(M)` with values in a commutative
`k`-algebra `B` acts on `Lie(G)(B) = B ⊗ 𝔤` by multiplication by `p(α)` on the weight space `𝔤_α`.
So it conjugates the tangent vectors with values in a `k`-submodule `V` of `B` to the sum of the
submodules `p(α) V ⊗ 𝔤_α` over the characters `α`.

## Main results

* `TauCeti.Bialgebra.iSup_tangentTensor_adjointWeightSpace`: the tangent vectors with values in `V`
  are the sum of the submodules `V ⊗ 𝔤_α`.
* `TauCeti.Bialgebra.adDerivation_mapDomain_eq_smul_of_mem_tangentTensor`: a point `p` of `D(M)`
  acts on `V ⊗ 𝔤_α` as multiplication by `p(α)`, and
  `TauCeti.Bialgebra.adDerivation_mapValue_mapDomain_eq_smul_of_mem_tangentTensor`: the same for the
  image of a point under a map of coefficients.
* `Derivation.adDerivation_mapDomain_eq_smul_of_mem_adjointWeightSpace`: a rational point `t` of
  `D(M)` acts on the derivations of weight `α` with values in the base ring as multiplication by
  `α(t)`.
* `TauCeti.Bialgebra.adTangentValuedIn_mapDomain_eq_iSup`: the weight decomposition of the
  conjugate of the tangent vectors with values in `V` by a point of `D(M)`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §10 and Chapter 12.
-/

public section

open TensorProduct

namespace TauCeti.Bialgebra

open Derivation

variable {k H B M : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H]
  [Module.Finite k (CotangentSpace k H)] [Module.Projective k (CotangentSpace k H)]
  [CommRing B] [Algebra k B] [CommGroup M]

/-- **Weight decomposition of the tangent vectors with values in `V`.** They are the sum of the
submodules `V ⊗ 𝔤_α` over the characters `α`. -/
theorem iSup_tangentTensor_adjointWeightSpace (π : H →ₐc[k] MonoidAlgebra k M)
    (V : Submodule k B) :
    ⨆ α, tangentTensor V (adjointWeightSpace π α) = tangentValuedIn k H V := by
  classical
  rw [← tangentTensor_iSup, (isInternal_adjointWeightSpace π).submodule_iSup_eq_top,
    tangentTensor_top]

/-- **A point `p` of `D(M)` with values in `B` acts on `V ⊗ 𝔤_α` as multiplication by `p(α)`.** -/
theorem adDerivation_mapDomain_eq_smul_of_mem_tangentTensor (π : H →ₐc[k] MonoidAlgebra k M)
    (p : WithConv (MonoidAlgebra k M →ₐ[k] B)) {α : M} {V : Submodule k B}
    {d : Derivation k H (CounitAlgebra k H B)}
    (hd : d ∈ tangentTensor V (adjointWeightSpace π α)) :
    adDerivation B ((CounitAlgebra.pointsMulEquiv k H B).symm (BialgHom.mapDomain π p)) d =
      p.ofConv (MonoidAlgebra.single α 1) • d := by
  have h : tangentTensor V (adjointWeightSpace π α) ≤ LinearMap.eqLocus
      ((adRepresentation B ((CounitAlgebra.pointsMulEquiv k H B).symm
        (BialgHom.mapDomain π p))).restrictScalars k)
      ((LinearMap.lsmul B _ (p.ofConv (MonoidAlgebra.single α 1))).restrictScalars k) :=
    tangentTensor_le_iff.2 fun b _ ξ hξ ↦ by
      rw [LinearMap.mem_eqLocus, LinearMap.restrictScalars_apply, adRepresentation_apply,
        adDerivation_tmul_of_mem_adjointWeightSpace π p b hξ, LinearMap.restrictScalars_apply,
        LinearMap.lsmul_apply, ← _root_.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
  simpa using h hd

/-- **A rational point `t` of `D(M)` acts on the derivations of weight `α` by `α(t)`**, for the
adjoint action on derivations with values in the base ring. -/
theorem _root_.Derivation.adDerivation_mapDomain_eq_smul_of_mem_adjointWeightSpace
    (π : H →ₐc[k] MonoidAlgebra k M) (t : WithConv (MonoidAlgebra k M →ₐ[k] k)) {α : M}
    {d : Derivation k H (CounitAlgebra k H k)}
    (hd : cotangentLinearEquiv.symm d ∈ adjointWeightSpace π α) :
    adDerivation k ((CounitAlgebra.pointsMulEquiv k H k).symm (BialgHom.mapDomain π t)) d =
      t.ofConv (MonoidAlgebra.single α (1 : k)) • d := by
  refine adDerivation_mapDomain_eq_smul_of_mem_tangentTensor π t (V := ⊤) ?_
  simpa only [tangentScalarExtensionEquiv_one_tmul_self, LinearEquiv.apply_symm_apply] using
    tangentScalarExtensionEquiv_tmul_mem_tangentTensor (b := (1 : k)) (Submodule.mem_top) hd

/-- **The image under `f : R →ₐ[k] B` of a point `p` of `D(M)` over `R` acts on `V ⊗ 𝔤_α` as
multiplication by `f (p(α))`.** For the inclusion of `R` in `R⸨t⸩` this is the action of a constant
loop. -/
theorem adDerivation_mapValue_mapDomain_eq_smul_of_mem_tangentTensor {R : Type*} [CommRing R]
    [Algebra k R] (π : H →ₐc[k] MonoidAlgebra k M) (f : R →ₐ[k] B)
    (p : WithConv (MonoidAlgebra k M →ₐ[k] R)) {α : M} {V : Submodule k B}
    {d : Derivation k H (CounitAlgebra k H B)}
    (hd : d ∈ tangentTensor V (adjointWeightSpace π α)) :
    adDerivation B ((CounitAlgebra.pointsMulEquiv k H B).symm
        (AlgHom.mapValue f (BialgHom.mapDomain π p))) d =
      f (p.ofConv (MonoidAlgebra.single α 1)) • d := by
  rw [← BialgHom.mapDomain_mapValue_apply,
    adDerivation_mapDomain_eq_smul_of_mem_tangentTensor π _ hd, AlgHom.mapValue_apply,
    WithConv.ofConv_toConv, AlgHom.comp_apply]

/-- **Weight decomposition of the conjugate by a point of `D(M)`.** For a homomorphism `D(M) → G`
presented by `π` and a point `p` of `D(M)` with values in `B`, the submodule `Ad(p) Lie(G)(V)` is
the sum of the submodules `p(α) V ⊗ 𝔤_α` over the characters `α`. -/
theorem adTangentValuedIn_mapDomain_eq_iSup
    (π : H →ₐc[k] MonoidAlgebra k M) (p : WithConv (MonoidAlgebra k M →ₐ[k] B))
    (V : Submodule k B) :
    adTangentValuedIn (BialgHom.mapDomain π p) V = ⨆ α, tangentTensor
      (V.map (LinearMap.mulRight k (p.ofConv (MonoidAlgebra.single α 1))))
      (adjointWeightSpace π α) := by
  rw [adTangentValuedIn_def, ← iSup_tangentTensor_adjointWeightSpace π, Submodule.map_iSup]
  have h {α : M} (b : B) {ξ : Module.Dual k (CotangentSpace k H)}
      (hξ : ξ ∈ adjointWeightSpace π α) :
      (adRepresentation B ((CounitAlgebra.pointsMulEquiv k H B).symm
          (BialgHom.mapDomain π p))).restrictScalars k (tangentScalarExtensionEquiv (b ⊗ₜ[k] ξ)) =
        tangentScalarExtensionEquiv ((b * p.ofConv (MonoidAlgebra.single α 1)) ⊗ₜ[k] ξ) := by
    rw [LinearMap.restrictScalars_apply, adRepresentation_apply]
    exact adDerivation_tmul_of_mem_adjointWeightSpace π p b hξ
  refine iSup_congr fun α ↦ le_antisymm (Submodule.map_le_iff_le_comap.2 <|
    tangentTensor_le_iff.2 fun b hb ξ hξ ↦ ?_) (tangentTensor_le_iff.2 ?_)
  · rw [Submodule.mem_comap, h b hξ]
    exact tangentScalarExtensionEquiv_tmul_mem_tangentTensor (Submodule.mem_map_of_mem hb) hξ
  · rintro _ ⟨b, hb, rfl⟩ ξ hξ
    exact ⟨_, tangentScalarExtensionEquiv_tmul_mem_tangentTensor hb hξ, h b hξ⟩

end TauCeti.Bialgebra
