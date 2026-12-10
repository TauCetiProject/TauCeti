/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Equiangular
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.RingTheory.Localization.Rat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.IntegralEigenvalue

/-!
# Neumann's theorem on equiangular lines

If `n` equiangular unit vectors with angle `α` lie in a real inner product space of finite
dimension `d` and `n > 2d`, then `1/α` is an odd integer
(`TauCeti.IsEquiangular.exists_odd_mul_eq_one`). For instance the `28` equiangular lines of
`ℝ⁷` have `α = 1/3`. The bound `n > 2d` is sharp: the six diagonals of the icosahedron in `ℝ³` have
`1/α = √5`.

The proof is spectral. Let `S` be the Seidel matrix of the sign graph of the family. The
eigenvalue `θ = -1/α` of `S` has multiplicity `n - r` for vectors spanning a subspace of
dimension `r ≤ d` (`TauCeti.IsEquiangular.finrank_eigenspace_seidelMatrix`), which is more than
`n / 2`. Since `S` is a rational matrix, this forces `θ` to be rational
(`Matrix.mem_range_algebraMap_of_card_lt_two_mul_finrank_eigenspace`). As `n - d ≥ 2`, the
eigenspace of `θ` contains a nonzero vector whose coordinates sum to `0`, which is then an
eigenvector of the adjacency matrix `A` of the sign graph with eigenvalue `(-1 - θ) / 2`
(`SimpleGraph.adjMatrix_mulVec_eq_smul_of_seidelMatrix_mulVec_eq_smul`). So `(1/α - 1)/2` is a
rational eigenvalue of the integer matrix `A`, hence an integer
(`Matrix.mem_range_algebraMap_of_hasEigenvalue_map`), and `1/α` is odd.

## Main results

* `TauCeti.IsEquiangular.exists_odd_mul_eq_one`: Neumann's theorem, `m α = 1` for an odd natural
  number `m` when `n > 2d`.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, Theorem 10.6.4a.
* P. W. H. Lemmens, J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973), 494–512, where the
  theorem is attributed to P. M. Neumann.
-/

public section

open Matrix Module SimpleGraph

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ι → E}
  {α : ℝ}

/-- **Neumann's theorem.** If `n` equiangular unit vectors with angle `α` lie in a real inner
product space of finite dimension `d` and `n > 2d`, then `1/α` is an odd integer: `m α = 1` for
an odd natural number `m`. -/
theorem IsEquiangular.exists_odd_mul_eq_one [FiniteDimensional ℝ E] (hx : IsEquiangular ℝ x α)
    (hn : 2 * finrank ℝ E < Fintype.card ι) : ∃ m : ℕ, Odd m ∧ m * α = 1 := by
  classical
  set G := signGraph x
  -- A unit vector exists, so `d ≥ 1`, and there are two distinct indices; the angle is positive.
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hd : 0 < finrank ℝ E := by
    have : Nontrivial E := ⟨⟨x i, 0, by simp [← norm_ne_zero_iff, hx.norm_eq_one i]⟩⟩
    exact finrank_pos
  obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
  have hα0 : α ≠ 0 := hx.ne_zero (by omega)
  have hα : 0 < α := (hx.nonneg hji).lt_of_ne' hα0
  -- The eigenspace of `-1/α` has dimension `n - r ≥ n - d`, more than `n / 2` and at least `2`.
  have hW : Fintype.card ι - finrank ℝ E ≤
      finrank ℝ (End.eigenspace ((G.seidelMatrix ℝ).mulVecLin) (-α⁻¹)) := by
    rw [hx.finrank_eigenspace_seidelMatrix hα0]
    have := Submodule.finrank_le (Submodule.span ℝ (Set.range x))
    omega
  -- So `-1/α` is rational.
  obtain ⟨q, hq⟩ : -α⁻¹ ∈ (algebraMap ℚ ℝ).range := by
    refine (G.seidelMatrix ℚ).mem_range_algebraMap_of_card_lt_two_mul_finrank_eigenspace ?_
    rw [seidelMatrix_map]
    omega
  set W := End.eigenspace ((G.seidelMatrix ℝ).mulVecLin) (-α⁻¹)
  -- A nonzero vector of the eigenspace whose coordinates sum to `0`.
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ LinearMap.ker ((∑ k, LinearMap.proj k) ∘ₗ W.subtype), v ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot <| LinearMap.ker_ne_bot_of_finrank_lt <| by
      rw [finrank_self]
      omega
  have hsum : ∑ k, (v : ι → ℝ) k = 0 := by simpa using hv
  have hSv : G.seidelMatrix ℝ *ᵥ (v : ι → ℝ) = -α⁻¹ • (v : ι → ℝ) :=
    End.mem_eigenspace_iff.1 v.property
  -- On it the adjacency matrix acts by `(1/α - 1)/2`, which is therefore an integer.
  have hAv := adjMatrix_mulVec_eq_smul_of_seidelMatrix_mulVec_eq_smul ℝ hSv hsum
  obtain ⟨w, hw⟩ : (-1 - -α⁻¹) / 2 ∈ (algebraMap ℤ ℝ).range := by
    refine mem_range_algebraMap_of_hasEigenvalue_map (M := G.adjMatrix ℤ) (F := ℚ) ?_
      ⟨(-q - 1) / 2, by rw [eq_ratCast] at hq ⊢; push_cast; rw [hq]; ring⟩
    rw [adjMatrix_map]
    exact End.hasEigenvalue_of_hasEigenvector
      ⟨End.mem_eigenspace_iff.2 hAv, by simpa using hv0⟩
  -- Hence `1/α = 2w + 1` with `w ≥ 0`.
  have hw' : α⁻¹ = 2 * w + 1 := by
    rw [eq_intCast] at hw
    linarith
  have hw0 : 0 ≤ w := by
    have : (0 : ℝ) < 2 * w + 1 := hw' ▸ inv_pos.2 hα
    have : (0 : ℤ) < 2 * w + 1 := by exact_mod_cast this
    omega
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hw0
  refine ⟨2 * m + 1, odd_two_mul_add_one m, ?_⟩
  have hm : ((2 * m + 1 : ℕ) : ℝ) = α⁻¹ := by
    rw [hw']
    push_cast
    ring
  rw [hm, inv_mul_cancel₀ hα0]

end TauCeti
