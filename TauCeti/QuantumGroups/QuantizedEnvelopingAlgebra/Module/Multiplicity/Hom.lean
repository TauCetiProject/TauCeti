/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Simple
import TauCeti.RingTheory.Semisimple.DirectSum

/-!
# Multiplicities as dimensions of spaces of homomorphisms

Let `q` be generic, let `M ≃ ⨁ₖ V(λₖ)` be a direct sum of modules `V(λₖ)` over the quantized
enveloping algebra `U` of a Cartan datum of any symmetrizable type, and let `ν` be a dominant
weight. Then the dimension of `Hom_U(V(ν), M)` is the number of `k` with `λₖ = ν`. The sets of
simple roots and of summands can be infinite.

This is the count of `TauCeti/RingTheory/Semisimple/DirectSum.lean` for the simple module `V(ν)`,
whose endomorphisms are scalars: `V(λₖ)` is simple if `λₖ` is dominant and zero if not, and
`V(ν) ≃ V(λₖ)` only for `λₖ = ν`.

## Main results

All names are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`.

* `rank_linearMap_irreducibleIntegrable_eq_mk_fiber`,
  `finrank_linearMap_irreducibleIntegrable_eq_natCard_fiber`: `dim Hom_U(V(ν), M) = #{k | λₖ = ν}`,
  as cardinals and as natural numbers.
* `finiteDimensional_linearMap_irreducibleIntegrable`: `Hom_U(V(ν), M)` is finite-dimensional if the
  weight space `M_ν` is, for every module `M`, weight `ν` and parameter `q`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485, §1.3.
-/

public section

open Module DirectSum
open scoped Cardinal

namespace TauCeti.QuantizedEnvelopingAlgebra

universe w

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {κ : Type w} {wt : κ → X}

/-- **The multiplicity of `V(ν)` is the dimension of `Hom_U(V(ν), M)`**, for generic `q` and `ν`
dominant: if `M ≃ ⨁ₖ V(λₖ)`, then `dim Hom_U(V(ν), M)` is the cardinality of the set of `k` with
`λₖ = ν`, which can be infinite. The other `λₖ` need not be dominant. -/
theorem rank_linearMap_irreducibleIntegrable_eq_mk_fiber (hq : IsGenericQuantumParameter q)
    (g : M ≃ₗ[QuantizedEnvelopingAlgebra D q] ⨁ k, IrreducibleIntegrable D q (wt k)) {nu : X}
    (hnu : D.IsDominant nu) :
    Cardinal.lift.{w} (Module.rank K
        (IrreducibleIntegrable D q nu →ₗ[QuantizedEnvelopingAlgebra D q] M)) =
      Cardinal.lift #{k // wt k = nu} := by
  have := isSimpleModule_irreducibleIntegrable hq hnu
  rw [rank_linearMap_eq_mk_of_linearEquiv_directSum
    (IrreducibleIntegrable.surjective_algebraMap_end hq nu) (fun k => ?_) g,
    Cardinal.mk_congr (Equiv.subtypeEquivRight fun k =>
      (IrreducibleIntegrable.nonempty_linearEquiv_iff hq hnu).trans eq_comm)]
  by_cases hk : D.IsDominant (wt k)
  · exact .inl (isSimpleModule_irreducibleIntegrable hq hk)
  · exact .inr (subsingleton_irreducibleIntegrable_of_not_isDominant hq hk)

/-- For generic `q` and `ν` dominant, if `M ≃ ⨁ₖ V(λₖ)`, then the `finrank` of `Hom_U(V(ν), M)` is
the `Nat.card` of the set of `k` with `λₖ = ν`. If this set is infinite, both are zero by
convention. -/
theorem finrank_linearMap_irreducibleIntegrable_eq_natCard_fiber (hq : IsGenericQuantumParameter q)
    (g : M ≃ₗ[QuantizedEnvelopingAlgebra D q] ⨁ k, IrreducibleIntegrable D q (wt k)) {nu : X}
    (hnu : D.IsDominant nu) :
    finrank K (IrreducibleIntegrable D q nu →ₗ[QuantizedEnvelopingAlgebra D q] M) =
      Nat.card {k // wt k = nu} := by
  simpa [finrank] using congrArg Cardinal.toNat
    (rank_linearMap_irreducibleIntegrable_eq_mk_fiber hq g hnu)

variable (D q M) in
/-- If the weight space `M_ν` is finite-dimensional, then so is `Hom_U(V(ν), M)`: a homomorphism is
determined by the image of the highest vector. The parameter `q` and the weight `ν` are arbitrary.
-/
theorem finiteDimensional_linearMap_irreducibleIntegrable (nu : X)
    [FiniteDimensional K (weightSpace D q M nu)] :
    FiniteDimensional K
      (IrreducibleIntegrable D q nu →ₗ[QuantizedEnvelopingAlgebra D q] M) :=
  .of_injective ((LinearMap.applyₗ' K (highestVector D q nu)).codRestrict (weightSpace D q M nu)
    fun g => map_mem_weightSpace g highestVector_mem_weightSpace) fun _ _ h =>
      IrreducibleIntegrable.hom_ext (congrArg Subtype.val h)

end TauCeti.QuantizedEnvelopingAlgebra
