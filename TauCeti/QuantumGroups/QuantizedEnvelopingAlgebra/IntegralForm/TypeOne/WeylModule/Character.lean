/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import
  TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.WeylModule.FiniteType
public import TauCeti.QuantumGroups.RootOfUnity.QuantumDimension.Trace
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.WeylCharacter
import TauCeti.RingTheory.Jacobson.Int

/-!
# The character of the Weyl module `Δ(λ)`

Let `Δ(λ) = k ⊗_A V_A(λ)` be the Weyl module over the specialized integral form `U_k` of a quantized
enveloping algebra of finite type, for `A = ℤ[v, v⁻¹]`, a field `k` over `A` and a dominant weight
`λ`. Suppose that the kernel of `A → k` is not a maximal ideal. This holds in characteristic zero at
every `q ∈ kˣ`, roots of unity included, and in characteristic `p` if `q` is not a root of unity.
Then the character of `Δ(λ)` is the Weyl character `χ(λ)`, and the trace of `K_(2ρ)` on `Δ(λ)` is
the quantum Weyl dimension `d_λ(q)`.

By `finrank_weylModuleGrading_piece` the weight multiplicities of `Δ(λ)` are those of the module
`V(λ)` over `ℚ(v)`, and these are the coefficients of `χ(λ)`.

The remaining fields are those of characteristic `p` with `q` a root of unity. The result there
needs the freeness of the weight pieces of `V_A(λ)` over `A`, which is not proved here.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.formalCharacter_weylModuleGrading` and
  `TauCeti.QuantizedEnvelopingAlgebra.formalCharacter_weylModuleGrading_of_charZero`:
  `ch Δ(λ) = χ(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.trace_specializedK_twoRho_weylModule`: the trace of `K_(2ρ)`
  on `Δ(λ)` is `d_λ(q)`.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1–59: §1.20 and Proposition 1.22.
-/

public section

open LaurentPolynomial Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [AddCommGroup Y]
  [DecidableEq X] {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] {lam : X}

/-- **The character of `Δ(λ)` is the Weyl character `χ(λ)`**, for a datum of finite type and `λ`
dominant, if the kernel of `ℤ[v, v⁻¹] → k` is not a maximal ideal. -/
theorem formalCharacter_weylModuleGrading (hD : D.IsFiniteType) (hlam : D.IsDominant lam)
    (hk : ¬ (RingHom.ker (algebraMap ℤ[T;T⁻¹] k)).IsMaximal) :
    haveI := finite_weylModule k hD lam
    (weylModuleGrading D k lam).formalCharacter =
      hD.toRootPairing.weylCharacter hD.base lam := by
  have := finite_weylModule k hD lam
  refine AddMonoidAlgebra.ext (Finsupp.ext fun mu => ?_)
  rw [InternalGrading.formalCharacter_coeff, finrank_weylModuleGrading_piece hk,
    finrank_weightSpace_irreducibleIntegrable_eq_coeff_weylCharacter hD
      (isGenericQuantumParameter_laurentParameter (FractionRing ℤ[T;T⁻¹])) hlam]

/-- **In characteristic zero the character of `Δ(λ)` is the Weyl character `χ(λ)`**, for a datum of
finite type and `λ` dominant, at every `q ∈ kˣ`, roots of unity included. -/
theorem formalCharacter_weylModuleGrading_of_charZero [CharZero k] (hD : D.IsFiniteType)
    (hlam : D.IsDominant lam) :
    haveI := finite_weylModule k hD lam
    (weylModuleGrading D k lam).formalCharacter =
      hD.toRootPairing.weylCharacter hD.base lam :=
  formalCharacter_weylModuleGrading hD hlam (RingHom.not_isMaximal_ker_algebraMap_of_charZero _ k)

omit [DecidableEq X] in
/-- **The trace of `K_(2ρ)` on `Δ(λ)` is the quantum Weyl dimension `d_λ(q)`**, for a datum of
finite type and `λ` dominant, if the kernel of `ℤ[v, v⁻¹] → k` is not a maximal ideal. -/
theorem trace_specializedK_twoRho_weylModule (hD : D.IsFiniteType) (hlam : D.IsDominant lam)
    (hk : ¬ (RingHom.ker (algebraMap ℤ[T;T⁻¹] k)).IsMaximal) {d : hD.toRealisation.idx → ℕ}
    (hd : hD.toRootPairing.IsSymmetrizer d) (hs : ∀ i, d (hD.baseIdx i) = D.symmetrizer i) :
    LinearMap.trace k (weylModule D k lam)
        (Algebra.lsmul k k (weylModule D k lam) (specializedK D k hD.twoRho)) =
      algebraMap ℤ[T;T⁻¹] k (hD.toRootPairing.qWeylDimension hD.base d lam) := by
  classical
  have := finite_weylModule k hD lam
  exact satisfiesWeightLaws_weylModule.trace_specializedK_twoRho_eq_qWeylDimension hD hd hs
    (formalCharacter_weylModuleGrading hD hlam hk)

end TauCeti.QuantizedEnvelopingAlgebra
