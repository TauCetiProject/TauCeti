/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
public import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Reverse

/-!
# Reversal fixes seminormal path and central idempotents

The path idempotents belong to the additive Jucys–Murphy algebra, on which word reversal
is the identity. Thus inversion of permutation indices turns their left regular action
into their right regular action, without changing the tableau label.

## References

* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*,
  J. Reine Angew. Math. 619 (2008), 141–173, Section 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau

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

/-- Reversal fixes each central Young idempotent, the sum of the path idempotents of its shape. -/
@[simp]
theorem reverse_seminormalCentralIdempotent (μ : n.Partition) :
    reverse q (seminormalCentralIdempotent hn μ) = seminormalCentralIdempotent hn μ := by
  rw [← sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent, map_sum]
  simp only [reverse_seminormalPathIdempotent]

/-- If the labels `i` and `i + 1` lie in one column of the tableau `t`, then `T_i` acts on the
path idempotent of `t` from the right by `-q⁻¹`. -/
theorem seminormalPathIdempotent_mul_T_of_mem_levelParabolicSet_colIndex
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) {i : Fin (n - 1)}
    (hi : Fin.cast (by rw [YoungDiagram.card_ofPartition]) i ∈
      levelParabolicSet (colIndex t.2.toTableau)) :
    seminormalPathIdempotent hn t * T q i = (-(↑q⁻¹ : K)) • seminormalPathIdempotent hn t := by
  have h := congrArg (reverse q)
    (T_mul_seminormalPathIdempotent_of_mem_levelParabolicSet_colIndex hn t hi)
  rwa [reverse_mul, reverse_T, map_smul, reverse_seminormalPathIdempotent] at h

/-- If the labels `i` and `i + 1` lie in one row of the tableau `t`, then `T_i` acts on the path
idempotent of `t` from the right by `q`. -/
theorem seminormalPathIdempotent_mul_T_of_mem_levelParabolicSet_rowIndex
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) {i : Fin (n - 1)}
    (hi : Fin.cast (by rw [YoungDiagram.card_ofPartition]) i ∈
      levelParabolicSet (rowIndex t.2.toTableau)) :
    seminormalPathIdempotent hn t * T q i = (q : K) • seminormalPathIdempotent hn t := by
  have h := congrArg (reverse q)
    (T_mul_seminormalPathIdempotent_of_mem_levelParabolicSet_rowIndex hn t hi)
  rwa [reverse_mul, reverse_T, map_smul, reverse_seminormalPathIdempotent] at h

end TauCeti.TypeAHeckeAlgebra
