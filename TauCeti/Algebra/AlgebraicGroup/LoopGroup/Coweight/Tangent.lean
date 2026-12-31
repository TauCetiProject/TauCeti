/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Values
public import TauCeti.RingTheory.LaurentSeries.PrincipalPart

/-!
# The adjoint action of `t^λ` on tangent vectors with values in principal parts

Let `G` be the affine group over a commutative ring `k` with coordinate Hopf algebra `H`, whose
cotangent space at the counit is finite projective, and let `𝔤` be its Lie algebra. Let `D(M) → G`
be a homomorphism from a diagonalizable group, presented by `π : H →ₐc[k] MonoidAlgebra k M`, and
let `λ` be a cocharacter of `D(M)`, given by `ψ : M →* Multiplicative ℤ`. Conjugation by the loop
`t^λ` multiplies the tangent vectors of weight `α` by `t^⟨α, λ⟩`. So it takes the tangent vectors
with values in `t⁻¹R[t⁻¹]` to the sum over the characters `α` of the submodules
`t^(⟨α, λ⟩ - 1) R[t⁻¹] ⊗ 𝔤_α`, and likewise for values in `t^(a - 1) R[t⁻¹]` with any `a : ℤ`. The
sum is direct by `TauCeti.Bialgebra.iSupIndep_tangentTensor`.

## Main results

* `Derivation.adDerivation_loopPoint_tmul_of_mem_adjointWeightSpace`: `Ad(t^λ)` multiplies the
  tangent vectors of weight `α` by `t^⟨α, λ⟩`.
* `TauCeti.Bialgebra.adTangentValuedIn_loopPoint_principalPartSubmodule_eq_iSup`: the weight
  decomposition.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, §4.1.7, for `G` split over an algebraically closed
  field.
-/

public section

open scoped LaurentSeries TensorProduct

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.Bialgebra

open Derivation _root_.TauCeti.LaurentSeries

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [_root_.HopfAlgebra k H]
  [Module.Finite k (CotangentSpace k H)] [Module.Projective k (CotangentSpace k H)]
  {M : Type*} [CommGroup M] (π : H →ₐc[k] MonoidAlgebra k M) (ψ : M →* Multiplicative ℤ)

/-- **`Ad(t^λ)` multiplies the tangent vectors of weight `α` by `t^⟨α, λ⟩`**: for `ξ ∈ 𝔤_α` and a
Laurent series `f` over `R`, `Ad(t^λ) (f ⊗ ξ) = t^⟨α, λ⟩ f ⊗ ξ`. -/
theorem _root_.Derivation.adDerivation_loopPoint_tmul_of_mem_adjointWeightSpace {R : Type*}
    [CommRing R] [Algebra k R] (f : R⸨X⸩) {α : M}
    {ξ : Module.Dual k (CotangentSpace k H)} (hξ : ξ ∈ adjointWeightSpace π α) :
    adDerivation R⸨X⸩ ((CounitAlgebra.pointsMulEquiv k H R⸨X⸩).symm
        (Cocharacter.loopPoint R (π.cocharacter ψ))) (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) =
      tangentScalarExtensionEquiv
        ((f * HahnSeries.single (DiagonalizableGroup.pairing α ψ) 1) ⊗ₜ[k] ξ) := by
  rw [← BialgHom.mapDomain_loopPoint_cocharacter_id,
    adDerivation_tmul_of_mem_adjointWeightSpace π _ _ hξ,
    DiagonalizableGroup.loopPoint_apply_single]

/-- **Weights of `Ad(t^λ) Lie(G)(t^(a - 1) R[t⁻¹])`.** The conjugate by `t^λ` of the tangent vectors
with values in `t^(a - 1) R[t⁻¹]` is the sum of the submodules `t^(a + ⟨α, λ⟩ - 1) R[t⁻¹] ⊗ 𝔤_α`
over the characters `α`. The case `a = 0` is the weight decomposition of
`Ad(t^λ) Lie(G)(t⁻¹R[t⁻¹])`. -/
theorem adTangentValuedIn_loopPoint_principalPartSubmodule_eq_iSup (R : Type*)
    [CommRing R] [Algebra k R] (a : ℤ) :
    adTangentValuedIn (Cocharacter.loopPoint R (π.cocharacter ψ))
        (principalPartSubmodule k R a) =
      ⨆ α, tangentTensor (principalPartSubmodule k R (a + DiagonalizableGroup.pairing α ψ))
        (adjointWeightSpace π α) := by
  rw [← BialgHom.mapDomain_loopPoint_cocharacter_id, adTangentValuedIn_mapDomain_eq_iSup]
  refine iSup_congr fun α ↦ congrArg (tangentTensor · _) ?_
  rw [DiagonalizableGroup.loopPoint_apply_single,
    map_mulRight_single_one_principalPartSubmodule]

end TauCeti.Bialgebra
