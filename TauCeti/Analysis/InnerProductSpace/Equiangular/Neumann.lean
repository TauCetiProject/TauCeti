/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Equiangular
import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.Integrality

/-!
# Neumann's theorem on equiangular lines

Let `x` be an equiangular family of `n` unit vectors with angle `α` in a real inner product space
of dimension `d` (`TauCeti.IsEquiangular ℝ x α`). If `n > 2d`, then `1/α` is an odd integer
(`TauCeti.IsEquiangular.exists_odd_mul_eq_one`).

The eigenvalue `-1/α` of the Seidel matrix `S` of the sign graph has multiplicity `n - r`, where
`r ≤ d` is the dimension of the span of the family
(`TauCeti.IsEquiangular.finrank_eigenspace_seidelMatrix`). Since `n - r ≥ n - d > n / 2`, this
eigenvalue is an odd integer
(`SimpleGraph.exists_odd_intCast_eq_of_card_lt_two_mul_finrank_eigenspace_seidelMatrix`).

## Main results

* `TauCeti.IsEquiangular.exists_odd_mul_eq_one`: **Neumann's theorem**, an equiangular family of
  `n` unit vectors with angle `α` in a real inner product space of dimension `d < n / 2` has
  `1/α` an odd integer.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, authors' version,
  https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf, Theorem 10.6.4a, p. 158.
* P. W. H. Lemmens, J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973), 494–512,
  Theorem 3.4 (due to P. M. Neumann).
-/

public section

open Module

namespace TauCeti

variable {E ι : Type*} [NormedAddCommGroup E]

/-- **Neumann's theorem.** If an equiangular family of `n` unit vectors with angle `α` in a real
inner product space of dimension `d` has `n > 2d`, then `1/α` is an odd integer: `m α = 1` for
an odd natural number `m`.

The eigenvalue `-1/α` of the Seidel matrix of the sign graph has multiplicity at least
`n - d > n / 2`, so it is an odd integer. -/
theorem IsEquiangular.exists_odd_mul_eq_one [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] {x : ι → E} {α : ℝ} (hx : IsEquiangular ℝ x α)
    (hn : 2 * finrank ℝ E < Fintype.card ι) :
    ∃ m : ℕ, Odd m ∧ (m : ℝ) * α = 1 := by
  classical
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  -- The space is nonzero, since it contains the unit vector `x i`.
  have hd : 0 < finrank ℝ E := by
    have : Nontrivial E := ⟨⟨x i, 0, fun h ↦ by simpa [h] using hx.norm_eq_one i⟩⟩
    exact Module.finrank_pos
  have hr : finrank ℝ (Submodule.span ℝ (Set.range x)) ≤ finrank ℝ E := Submodule.finrank_le _
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  have hα0 : α ≠ 0 := hx.ne_zero_of_finrank_span_lt_card (by omega)
  have hα : 0 < α := lt_of_le_of_ne (hx.nonneg hab) hα0.symm
  have hfin := hx.finrank_eigenspace_seidelMatrix hα0
  obtain ⟨k, hodd, hk⟩ :=
    (signGraph x).exists_odd_intCast_eq_of_card_lt_two_mul_finrank_eigenspace_seidelMatrix
      (θ := -α⁻¹) (by omega) (by rw [hfin]; omega)
  refine ⟨k.natAbs, Int.natAbs_odd.2 hodd, ?_⟩
  have hneg : (k : ℝ) < 0 := hk ▸ neg_lt_zero.2 (inv_pos.2 hα)
  have hk0 : k < 0 := by exact_mod_cast hneg
  rw [Nat.cast_natAbs, abs_of_neg hk0, Int.cast_neg, ← hk, neg_neg, inv_mul_cancel₀ hα.ne']

end TauCeti
