/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Idempotents with the same image have the same rank

Square matrices `p` and `q` over a commutative semiring with the strong rank condition with
`p q = q` and `q p = p` have the same rank (`TauCeti.rank_eq_of_mul_eq_of_mul_eq`). For
idempotents these equations say that `p` and `q` have the same image.

## References

* This follows the rank comparison in `New.exists_mem_iwasawaSet_semiconjBy` in
  `src/Lib/Adelic/TraceFormula/CoprimeFactors.lean` of the community Riemann hypothesis repository
  (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
  descended from grh-lean, https://github.com/lsernau/grh-lean).
-/

public section

namespace TauCeti

open Matrix

/-- Two square matrices `p` and `q` with `p q = q` and `q p = p` (for idempotents, the same image)
have the same rank. -/
theorem rank_eq_of_mul_eq_of_mul_eq {n R : Type*} [Fintype n] [CommSemiring R]
    [StrongRankCondition R] {p q : Matrix n n R} (hpq : p * q = q) (hqp : q * p = p) :
    p.rank = q.rank :=
  le_antisymm (by simpa only [hqp] using rank_mul_le_left q p)
    (by simpa only [hpq] using rank_mul_le_left p q)

end TauCeti
