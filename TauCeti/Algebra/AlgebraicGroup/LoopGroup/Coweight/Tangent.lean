/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.LieAlgebra
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Coroot.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Values
public import TauCeti.RingTheory.LaurentSeries.PrincipalPart
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative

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

If `T` is a split maximal torus of `G` and `y` is a coweight, then the loop `t^y` has values in `T`
and acts trivially on the coroot vectors `H_i`. So `f H_i` lies in `Ad(t^y) Lie(G)(V)` for every
`k`-submodule `V` of `R⸨t⸩` and every `f ∈ V`.

For the group `D(M)` itself, a tangent vector `d` with values in `R⸨t⸩` defines the loop
`(1 + ε d) t^λ` over the dual numbers `R[ε]`. Its value at a character `x` is
`t^⟨x, λ⟩ (1 + ε d(x))`, where `d(x)` is the differential of `x` at `d`.

## Main results

* `Derivation.adDerivation_loopPoint_tmul_of_mem_adjointWeightSpace`: `Ad(t^λ)` multiplies the
  tangent vectors of weight `α` by `t^⟨α, λ⟩`.
* `TauCeti.Bialgebra.adTangentValuedIn_loopPoint_principalPartSubmodule_eq_iSup`: the weight
  decomposition.
* `TauCeti.SplitMaximalTorus.smul_mapValue_corootVector_mem_adTangentValuedIn`: the multiples of the
  coroot vectors in `Ad(t^y) Lie(G)(V)`.
* `TauCeti.HopfAlgebra.derivationMulEquivLoopTangentKer_mul_loopPoint_apply_single_mem_lattice_iff`:
  the orders of the values of the loop `(1 + ε d) t^λ` of `D(M)` at characters.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, §4.1.7, for `G` split over an algebraically closed
  field.
-/

public section

open scoped DualNumber LaurentSeries TensorProduct

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

universe u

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

namespace TauCeti.SplitMaximalTorus

open Cocharacter

/-- **The loop `t^y` acts trivially on the coroot vectors.** If the Laurent series `f` over `R` lies
in the `k`-submodule `V` of `R⸨t⸩`, then `f H_i` lies in `Ad(t^y) Lie(G)(V)`. -/
theorem smul_mapValue_corootVector_mem_adTangentValuedIn {k : Type u} [CommRing k]
    {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ} (T : SplitMaximalTorus k H r)
    {ι Y : Type*} [AddCommGroup Y] (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y) (y : Y) (i : ι)
    {R : Type*} [CommRing R] [Algebra k R] {V : Submodule k R⸨X⸩} {f : R⸨X⸩} (hf : f ∈ V) :
    f • Derivation.mapValue (Algebra.ofId k R⸨X⸩) (T.corootVector P i) ∈
      Bialgebra.adTangentValuedIn (loopPoint R (T.cocharacter P y)) V := by
  rw [corootVector_eq_derivationComp_coordinateMap, Derivation.mapValue_derivationComp,
    ← derivationCompLieHom_apply, ← map_smul, derivationCompLieHom_apply, cocharacter_def,
    ← BialgHom.mapDomain_loopPoint_cocharacter_id]
  refine Bialgebra.derivationComp_mem_adTangentValuedIn_mapDomain_of_isCocomm _ _
    (Bialgebra.mem_tangentValuedIn_iff.mpr fun h ↦ ?_)
  rw [algEquivSelf_derivation_smul_apply, Derivation.mapValue_apply,
    Bialgebra.CounitAlgebra.algEquivSelf_map, Algebra.ofId_apply, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hf

end TauCeti.SplitMaximalTorus

namespace TauCeti.HopfAlgebra

open _root_.TrivSqZeroExt Cocharacter DiagonalizableGroup _root_.TauCeti.LaurentSeries

variable {k : Type*} [CommRing k] {M : Type*} [CommGroup M] {ψ : M →* Multiplicative ℤ}

/-- **The values of the loop `(1 + ε d) t^λ`** of a diagonalizable group `D(M)`, for a tangent
vector `d` of `D(M)` with values in `R⸨t⸩`. The value at a character `x` lies in `tᵃ R[ε]⟦t⟧`
exactly when `t^⟨x, λ⟩` lies in `tᵃ R⟦t⟧` and the differential `d(x)` of `x` lies in
`t^(a - ⟨x, λ⟩) R⟦t⟧`. If `R ≠ 0`, the first condition is `a ≤ ⟨x, λ⟩`. -/
theorem derivationMulEquivLoopTangentKer_mul_loopPoint_apply_single_mem_lattice_iff {R : Type*}
    [CommRing R] [Algebra k R]
    {d : Derivation k (MonoidAlgebra k M) (Bialgebra.CounitAlgebra k (MonoidAlgebra k M) R⸨X⸩)}
    {a : ℤ} {x : M} :
    ((derivationMulEquivLoopTangentKer k (MonoidAlgebra k M) R (.ofAdd d)).val *
      loopPoint R[ε] ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ)).ofConv
        (MonoidAlgebra.single x 1) ∈ lattice k R[ε] a ↔
      HahnSeries.single (pairing x ψ) (1 : R) ∈ lattice k R a ∧
        Bialgebra.CounitAlgebra.algEquivSelf k (MonoidAlgebra k M) R⸨X⸩
          (d (MonoidAlgebra.single x 1)) ∈ lattice k R (a - pairing x ψ) := by
  have h1 (n : ℤ) : (algebraMap k R⸨X⸩ (Coalgebra.counit (MonoidAlgebra.single x (1 : k)))).coeff
      (n - pairing x ψ) = (HahnSeries.single (pairing x ψ) (1 : R)).coeff n := by
    rw [MonoidAlgebra.counit_single, CommSemiring.counit_apply, map_one,
      ← HahnSeries.single_zero_one]
    simp [HahnSeries.coeff_single, sub_eq_zero]
  have hv : ((derivationMulEquivLoopTangentKer k (MonoidAlgebra k M) R (.ofAdd d)).val *
      loopPoint R[ε] ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ)).ofConv
        (MonoidAlgebra.single x 1) = HahnSeries.single (pairing x ψ) 1 *
          (derivationMulEquivLoopTangentKer k (MonoidAlgebra k M) R (.ofAdd d)).val.ofConv
            (MonoidAlgebra.single x 1) := by
    simp [AlgHom.convMul_apply, loopPoint_apply_single, mul_comm]
  simp only [hv, mem_lattice_iff, HahnSeries.coeff_single_mul, one_mul, TrivSqZeroExt.ext_iff,
    coeff_derivationMulEquivLoopTangentKer_apply_ofConv, toAdd_ofAdd, fst_add, snd_add, fst_inl,
    fst_inr, snd_inl, snd_inr, add_zero, zero_add, fst_zero, snd_zero, h1, forall₂_and]
  refine and_congr_right fun _ ↦ ⟨fun h n hn ↦ ?_, fun h n hn ↦ h _ (by omega)⟩
  simpa using h (n + pairing x ψ) (by omega)

end TauCeti.HopfAlgebra
