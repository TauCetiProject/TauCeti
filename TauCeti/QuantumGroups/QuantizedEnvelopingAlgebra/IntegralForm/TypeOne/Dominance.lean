/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.HighestWeight
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.DividedPower
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Shift

/-!
# Dominance of highest weights under eventual vanishing of divided powers

Let `U_k` be the specialized integral form of a quantized enveloping algebra, over a field `k` and
at an arbitrary `q ∈ kˣ`, so that roots of unity are included. If a highest-weight vector `m` of a
type-1 module is killed by `Fᵢ^(r)` for every `i` and all large `r`, then its weight `λ` is
dominant. The condition holds if the module has only finitely many weights, for instance if it is
finite-dimensional.

Suppose that `⟨λ, hᵢ⟩ = -(n + 1)` for some `n ≥ 0`. Since every `Eᵢ^(r)` with `r > 0` kills `m`, the
commutation formula gives `Eᵢ^(r) Fᵢ^(r) m = ± [n + r choose r] m`, with the Gaussian binomial taken
at `qᵢ`. At a root of unity some of these binomials may vanish, but for fixed `n` they are nonzero
for arbitrarily large `r` (`exists_algebraMap_laurentQuantumBinomial_ne_zero`), a contradiction.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsHighestWeightVector.isDominant_of_dividedF_smul_eq_zero`:
  the weight of a highest-weight vector killed by all large divided powers of the `Fᵢ` is dominant.
* `TauCeti.QuantizedEnvelopingAlgebra.IsHighestWeightVector.isDominant`: the weight of a
  highest-weight vector is dominant, if the type-1 module has only finitely many weights.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104 (1991),
  1--59: Proposition 6.3, for the highest weights of the simple modules.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] {w : X → Submodule k M} {lam : X} {m : M}

/-- **The weight of a highest-weight vector `m` is dominant** if `Fᵢ^(r) m = 0` for every `i` and
all large `r`, over every field and at every `q ∈ kˣ`. The `M_μ = w μ` may be any subspaces that
satisfy the weight laws, and nothing is assumed about the action on other vectors. -/
theorem IsHighestWeightVector.isDominant_of_dividedF_smul_eq_zero
    (hm : IsHighestWeightVector D w lam m) (h : SatisfiesWeightLaws D M w)
    (hF : ∀ i, ∃ B, ∀ r, B ≤ r → specializedDividedF D k i r • m = 0) : D.IsDominant lam := by
  refine D.isDominant_iff.mpr fun i => le_of_not_gt fun hi => ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, D.pairing lam (D.coroot i) = -((n : ℤ) + 1) :=
    ⟨(-D.coweight lam i - 1).toNat, by rw [← D.coweight_def]; omega⟩
  obtain ⟨B, hB⟩ := hF i
  let u : kˣ := laurentParameterUnit k ^ D.symmetrizer i
  -- `[N choose n] ≠ 0` at `qᵢ` for some `N = n + r` with `r ≥ B`.
  obtain ⟨N, hN, hne⟩ := @exists_algebraMap_laurentQuantumBinomial_ne_zero k _
    (laurentEval (R := ℤ) u).toRingHom.toAlgebra _ n (n + B)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_right_le hN)
  rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ← laurentQuantumBinomial_symm (Nat.le_add_right n r),
    Nat.add_sub_cancel_left] at hne
  have key := h.dividedE_smul_dividedF_smul hm.mem i r r
  rw [hB r (by omega), smul_zero, min_self, sum_range_succ, sum_eq_zero fun t ht => by
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt (mem_range.mp ht)
      rw [show r - t = s + 1 by omega, hm.dividedE_succ_smul, smul_zero, smul_zero],
    add_sub_cancel_right, hn, signedLaurentQuantumBinomial_neg_succ, zero_add] at key
  have h0 := (smul_eq_zero.mp key.symm).resolve_right (by simpa using hm.ne_zero)
  rw [map_mul, map_pow, map_neg, map_one] at h0
  exact hne ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

/-- **The weight of a highest-weight vector is dominant**, in a type-1 module with only finitely
many weights, over every field and at every `q ∈ kˣ`. The module need not be simple, and the vector
need not generate it. -/
theorem IsHighestWeightVector.isDominant (hm : IsHighestWeightVector D w lam m)
    (h : SatisfiesWeightLaws D M w) (hfin : {μ | w μ ≠ ⊥}.Finite) : D.IsDominant lam :=
  hm.isDominant_of_dividedF_smul_eq_zero h fun i =>
    h.exists_forall_dividedF_smul_eq_zero hfin i (Submodule.mem_iSup_of_mem lam hm.mem)

end QuantizedEnvelopingAlgebra

end TauCeti
