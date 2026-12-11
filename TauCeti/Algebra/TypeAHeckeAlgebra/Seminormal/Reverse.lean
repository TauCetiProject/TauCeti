/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
public import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Reverse

/-!
# Reversal fixes seminormal path idempotents

The path idempotents belong to the additive Jucys–Murphy algebra, on which word reversal
is the identity. Thus inversion of permutation indices turns their left regular action
into their right regular action, without changing the tableau label. The central shape
idempotents, as sums of path idempotents, are fixed as well.

## References

* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*,
  J. Reine Angew. Math. 619 (2008), 141–173, Section 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}
  (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)

/-- Reversal fixes each path idempotent, also at the group-algebra parameter. -/
@[simp]
theorem reverse_seminormalPathIdempotent
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    reverse q (seminormalPathIdempotent hn t) = seminormalPathIdempotent hn t := by
  apply reverse_eq_self_of_mem_adjoin_additiveJucysMurphy
  rw [← seminormalDiagonal_range hn, seminormalPathIdempotent_def]
  exact AlgHom.mem_range_self _ _

/-- Reversal fixes each central shape idempotent. -/
@[simp]
theorem reverse_seminormalCentralIdempotent (μ : n.Partition) :
    reverse q (seminormalCentralIdempotent hn μ) = seminormalCentralIdempotent hn μ := by
  rw [← sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent, map_sum]
  simp only [reverse_seminormalPathIdempotent]

end TauCeti.TypeAHeckeAlgebra
