/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Length
import TauCeti.LinearAlgebra.Dimension.Free
import TauCeti.RingTheory.Length.Endomorphism
import TauCeti.RingTheory.Length.SMulTop

/-!
# A bound on colength from a rank bound

Let `Z` be a finite free module over a commutative ring `O`, and `Q` a submodule containing
`a ^ k • Z`. This file bounds the length of `Z ⧸ Q` linearly in `k` when the rank of `Z` is bounded
in terms of the rank of another free module `M` over a base ring `R` of `O`
(`TauCeti.length_quotient_le_of_finrank_le_mul_of_span_pow_smul_top_le`). It is used to pass from a
cup exponent to a bound on the dual defect of Bloch–Kato crystalline cocycles.

In that application `R = ℤ_ℓ`, `O` is the coefficient ring, `M` is a crystalline lattice over an
open subgroup `Γ` of the Galois group of `ℚ_ℓ`, and `Z` is its module of crystalline cocycles. The
submodule `Q` consists of the cocycles that are orthogonal under the cup product to a given class
of lattices, and `a = ℓ`. The hypothesis `Ideal.span {a ^ k} • ⊤ ≤ Q` says that
`a ^ k • Z ⊆ Q`, i.e. `a ^ k` annihilates `Z ⧸ Q`; here `k` is the cup exponent. If `m` is the index
of `Γ` and `n` is the number of negative Hodge–Tate jumps of the underlying `ℤ_ℓ`-lattice, then
`finrank R Z = finrank R M + m * n` with `n ≤ finrank R M`, so the rank bound holds with
`c = m + 1`.

## Provenance

Adapted from `New.Selmer.normLength_dualDefect_le_of_hasCupExponent` in
`grh/src/New/Congruences/LocalLoss/CrystallineCocycles.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from the extension `ℤ_ℓ → O` and the
crystalline cocycle module to an arbitrary free extension `R → O` of commutative rings, a free
`O`-module `M` and a finite free `O`-module `Z`, and from the rank formula for crystalline cocycles
to an arbitrary rank bound.
-/

public section

namespace TauCeti

/-- **Colength bound from a rank bound.** Let `O` be free over `R` with `0 < finrank R O`, let `M`
be a free `O`-module and `Z` a finite free `O`-module, and suppose
`finrank R Z ≤ c * finrank R M`. Then for any submodule `Q` of `Z` containing `a ^ k • Z`,
`length O (Z ⧸ Q) ≤ c * finrank O M * k * length O (O ⧸ (a))`. -/
theorem length_quotient_le_of_finrank_le_mul_of_span_pow_smul_top_le
    {R O M Z : Type*} [CommRing R] [CommRing O] [Module R O] [Module.Free R O]
    [AddCommGroup M] [Module R M] [Module O M] [IsScalarTower R O M] [Module.Free O M]
    [AddCommGroup Z] [Module R Z] [Module O Z] [IsScalarTower R O Z]
    [Module.Free O Z] [Module.Finite O Z]
    (hO : 0 < Module.finrank R O)
    {c : ℕ} (hZ : Module.finrank R Z ≤ c * Module.finrank R M)
    {a : O} {k : ℕ} {Q : Submodule O Z}
    (hQ : Ideal.span {a ^ k} • (⊤ : Submodule O Z) ≤ Q) :
    Module.length O (Z ⧸ Q) ≤
      (c * Module.finrank O M * k : ℕ) * Module.length O (O ⧸ Ideal.span {a}) := by
  have hrank : Module.finrank O Z ≤ c * Module.finrank O M := by
    refine Nat.le_of_mul_le_mul_left ?_ hO
    rwa [mul_left_comm, Module.finrank_mul_finrank_of_commRing R O Z,
      Module.finrank_mul_finrank_of_commRing R O M]
  calc Module.length O (Z ⧸ Q)
      ≤ Module.finrank O Z * Module.length O (O ⧸ Ideal.span {a ^ k}) :=
        (Ideal.span {a ^ k}).length_quotient_le_finrank_mul_length_quotient hQ
    _ ≤ (c * Module.finrank O M : ℕ) * (k * Module.length O (O ⧸ Ideal.span {a})) :=
        mul_le_mul' (Nat.cast_le.2 hrank) (length_quotient_span_pow_le a k)
    _ = (c * Module.finrank O M * k : ℕ) * Module.length O (O ⧸ Ideal.span {a}) := by
        push_cast; ring

end TauCeti
