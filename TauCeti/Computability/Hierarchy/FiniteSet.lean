/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Colex
public import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Primrec.FiniteSet

/-!
# Arithmetical pointclass closure over coded finite sets

Every existential arithmetical pointclass `Σ⁰ₙ(Z)` is closed under universal quantification over
the finite set `Finset.equivBitIndices (c x)` decoded from an oracle-computable binary code
`c : α → ℕ`. Because every element `y ∈ Finset.equivBitIndices k` satisfies `y < k`, this reduces
to bounded universal quantification (`IsSigma.forall_lt`) guarded by `Primrec.mem_equivBitIndices`.

This lemma lives outside `TauCeti.Computability.Hierarchy.Closure` so that core hierarchy files
do not inherit the public import of `Mathlib.Combinatorics.Colex`.

## Main results

* `TauCeti.ArithmeticalHierarchy.IsSigma.forall_mem_equivBitIndices`: closure of `IsSigma Z n`
  under universal quantification over `Finset.equivBitIndices (c x)`.
-/

public section

namespace TauCeti.ArithmeticalHierarchy

variable {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α]

/-- Existential pointclasses are closed under universal quantification over the finite set
decoded from an oracle-computable binary code. -/
theorem IsSigma.forall_mem_equivBitIndices {r : α × ℕ → Prop} (hr : IsSigma Z n r)
    {c : α → ℕ} (hc : ComputableIn {Z.oracle} c) :
    IsSigma Z n (fun x => ∀ y ∈ Finset.equivBitIndices (c x), r (x, y)) := by
  have hmem : IsSigma Z 0 fun p : α × ℕ => p.2 ∈ Finset.equivBitIndices (c p.1) :=
    ((isSigma_zero_empty_iff_computablePred.2
      Primrec.mem_equivBitIndices.computablePred).of_empty).preimage
        ((hc.comp ComputableIn.fst).pair ComputableIn.snd)
  have hmem_pi : IsPi Z n fun p : α × ℕ => p.2 ∈ Finset.equivBitIndices (c p.1) :=
    (isPi_zero_iff.2 hmem).of_le (Nat.zero_le n)
  refine ((IsSigma.imp hmem_pi hr).forall_lt hc).of_eq fun x =>
    ⟨fun h y hy => h y (y.lt_two_pow_self.trans_le
      (Nat.ge_two_pow_of_testBit (by simpa using hy))) hy,
     fun h y _ hy => h y hy⟩

end TauCeti.ArithmeticalHierarchy
