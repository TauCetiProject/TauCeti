/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Length.SMulTop
import TauCeti.RingTheory.Length.Endomorphism
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# A quotient-length defect bound from a rank relation

This file records the length bound behind the Bloch–Kato crystalline cocycle defect estimate of
`SelmerBoundsForAnticyclotomicTwists` §4.4(b): the cokernel length of a module cut out by an ideal
power is controlled by a rank relation over a free base ring extension.

In the intended application `R → O` is the extension `ℤ_ℓ → O` of the coefficient ring, `Z` is the
rank-`finrank O Z` free module of crystalline cocycles, `M` is the free module whose rank measures
the ambient cohomology, `n` (`negJumps`) counts the negative Hodge–Tate jumps and `m` the number of
places, so that the rank identity `finrank R Z = finrank R M + m * n` of §4.4(a) holds. The
submodule `Q` is the image of the cup-product defect pairing; the hypothesis
`Ideal.span {a ^ k} • ⊤ ≤ Q` expresses that `Q` contains `a ^ k`-torsion, where `k` is the cup
exponent and `a` the uniformizer. The conclusion bounds `length (Z ⧸ Q)` linearly in the cup
exponent `k` and the rank `finrank O M`.

The statement itself is purely module-theoretic: it combines the general rank division of a free
extension with `TauCeti.length_quotient_le_finrank_mul_length_quotient_ideal` and
`TauCeti.length_quotient_span_pow_le`.

## Provenance

Adapted from `New.Selmer.normLength_dualDefect_le_of_hasCupExponent` in
`grh/src/New/Congruences/LocalLoss/CrystallineCocycles.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from the extension `ℤ_ℓ → O` and the
crystalline cocycle module to an arbitrary free extension `R → O` of commutative rings, a free
`O`-module `M` and a finite free `O`-module `Z`, and re-proved against current Mathlib/Tau Ceti
APIs.
-/

public section

open Module Submodule

namespace TauCeti

/-- **Defect length bound.** In an extension `R → O` of commutative rings with `R` of strong rank
condition, `O` free over `R` and `0 < finrank R O` (from which the strong rank condition on `O` is
derived), let `M` be a free `O`-module and `Z` a finite
free `O`-module. Suppose `finrank R Z = finrank R M + m * n` with `n ≤ finrank R M`. Then for any
`a : O`, `k : ℕ` and submodule `Q ≤ Z` with `Ideal.span {a ^ k} • ⊤ ≤ Q`,
`length O (Z ⧸ Q) ≤ (m + 1) * finrank O M * k * length O (O ⧸ (a))`. -/
theorem length_quotient_le_of_finrank_eq_add_of_span_pow_smul_top_le
    {R O M Z : Type*} [CommRing R] [CommRing O] [Algebra R O]
    [StrongRankCondition R] [Module.Free R O]
    [AddCommGroup M] [Module R M] [Module O M] [IsScalarTower R O M] [Module.Free O M]
    [AddCommGroup Z] [Module R Z] [Module O Z] [IsScalarTower R O Z]
    [Module.Free O Z] [Module.Finite O Z]
    (hO_pos : 0 < Module.finrank R O)
    {m n : ℕ} (hn : n ≤ Module.finrank R M)
    (hZ : Module.finrank R Z = Module.finrank R M + m * n)
    {a : O} {k : ℕ} {Q : Submodule O Z}
    (hQ : Ideal.span {a ^ k} • (⊤ : Submodule O Z) ≤ Q) :
    Module.length O (Z ⧸ Q) ≤
      ((m + 1) * Module.finrank O M * k : ℕ) * Module.length O (O ⧸ Ideal.span {a}) := by
  have : Nontrivial O := Module.nontrivial_of_finrank_pos hO_pos
  have hrankR : Module.finrank R Z ≤ (m + 1) * Module.finrank R M := by
    rw [hZ, add_mul, one_mul, add_comm (m * Module.finrank R M)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left m hn) _
  have hrankO : Module.finrank O Z ≤ (m + 1) * Module.finrank O M := by
    refine Nat.le_of_mul_le_mul_left ?_ hO_pos
    calc Module.finrank R O * Module.finrank O Z
        = Module.finrank R Z := Module.finrank_mul_finrank R O Z
      _ ≤ (m + 1) * Module.finrank R M := hrankR
      _ = (m + 1) * (Module.finrank R O * Module.finrank O M) := by
          rw [Module.finrank_mul_finrank R O M]
      _ = Module.finrank R O * ((m + 1) * Module.finrank O M) := by ring
  calc Module.length O (Z ⧸ Q)
      ≤ Module.finrank O Z * Module.length O (O ⧸ Ideal.span {a ^ k}) :=
        length_quotient_le_finrank_mul_length_quotient_ideal (Ideal.span {a ^ k}) hQ
    _ ≤ ((m + 1) * Module.finrank O M : ℕ) * (k * Module.length O (O ⧸ Ideal.span {a})) :=
        mul_le_mul' (Nat.cast_le.2 hrankO) (length_quotient_span_pow_le a k)
    _ = ((m + 1) * Module.finrank O M * k : ℕ) * Module.length O (O ⧸ Ideal.span {a}) := by
        push_cast; ring

end TauCeti
