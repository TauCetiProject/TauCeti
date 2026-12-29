/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Equiangular.Basic
public import TauCeti.Analysis.InnerProductSpace.Gram.SumNormInnerSq
import TauCeti.Analysis.InnerProductSpace.Equiangular.SeidelSpectrum
import TauCeti.Analysis.InnerProductSpace.Frame.Tight

/-!
# The relative bound for unit vectors with small inner products, and equality in it

If `n` unit vectors of a real or complex inner product space of finite dimension `d` have
`‖⟪x i, x j⟫‖ ≤ α` for `i ≠ j` and `d α² < 1`, then `n ≤ d (1 - α²) / (1 - d α²)`.
The proof rearranges the Welch bound `n ≤ d (1 + (n - 1) α²)`
(`TauCeti.card_le_finrank_mul_one_add_mul_sq`). Equality holds, for example, for the six
diagonals of the icosahedron in `ℝ³` with `α = 1/√5`. A real equiangular family of `n` unit
vectors that spans the space, with `d < n` and a Seidel matrix with exactly two distinct
eigenvalues, attains equality:
`TauCeti.IsEquiangular.card_mul_eq_of_ncard_eigenvalues_seidelMatrix_eq_two`.

Conversely, let `x` be a real equiangular family with angle `α ≠ 0` attaining the bound,
`n (1 - d α²) = d (1 - α²)`, and let `S` be the Seidel matrix of its sign graph. The family is a
tight frame (`TauCeti.frameOperator_eq_smul_id_of_card_mul_eq`), so when `n > 0` its Gram matrix
`I + α S` is `n / d` times a projection of rank `d`, the family spans the space, and its Seidel
spectrum follows immediately from the general essentially-idempotent results in
`TauCeti.Analysis.InnerProductSpace.Equiangular.SeidelSpectrum`. Hence `(S - ρ I) (S - (-α⁻¹) I) = 0`
for `ρ = (n - d) / (α d)`, the eigenspace of `-1/α` has dimension `n - d` (so `-1/α` is an
eigenvalue when `d < n`), and, when `d α² < 1`, the eigenspace of `ρ` has dimension `d` (so `ρ`
is an eigenvalue when `d > 0`). If moreover `d + 1 < n` and `n ≠ 2 d`, then `ρ` and `-1/α`
are odd integers (`TauCeti.IsEquiangular.exists_odd_intCast_eq_div_of_gram_mul_gram`,
`TauCeti.IsEquiangular.exists_odd_intCast_eq_neg_inv_of_gram_mul_gram`). Both hypotheses
are needed: the icosahedron has `n = 2 d` and `ρ = √5`, and three lines at `60°` in the plane have
`n = d + 1` and the even eigenvalue `-1/α = -2`.

## Main statements

* `TauCeti.card_le_relativeBound`: the relative bound.
* `TauCeti.IsEquiangular.seidelMatrix_sub_smul_one_mul_eq_zero_of_card_mul_eq`:
  at equality, `(S - ρ I) (S + α⁻¹ I) = 0`.
* `TauCeti.IsEquiangular.finrank_eigenspace_seidelMatrix_div_of_card_mul_eq` and
  `TauCeti.IsEquiangular.finrank_eigenspace_seidelMatrix_neg_inv_of_card_mul_eq`: at equality,
  the eigenspace of `ρ` has dimension `d` (when `d α² < 1`) and the eigenspace of `-1/α` has
  dimension `n - d`.
* `TauCeti.IsEquiangular.exists_odd_intCast_eq_of_card_mul_eq`: at equality with `d + 1 < n` and
  `n ≠ 2 d`, both eigenvalues are odd integers.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Springer, 2012, Proposition 10.6.3 for the
  bound, and the remark on p. 157 with Proposition 10.6.4, p. 158, for the case of equality.
* P. W. H. Lemmens, J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973), 494–512.
-/

public section

open Module

open scoped InnerProductSpace

namespace TauCeti

variable {E ι : Type*} [NormedAddCommGroup E]

/-- **The relative bound**: `n` unit vectors with `‖⟪x i, x j⟫‖ ≤ α` for `i ≠ j` in a space of
finite dimension `d` with `d α² < 1` satisfy `n ≤ d (1 - α²) / (1 - d α²)`. -/
theorem card_le_relativeBound {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [Fintype ι] {x : ι → E} (hx : ∀ i, ‖x i‖ = 1) {α : ℝ}
    (hxα : ∀ i j, i ≠ j → ‖⟪x i, x j⟫_𝕜‖ ≤ α) (hd : (finrank 𝕜 E : ℝ) * α ^ 2 < 1) :
    (Fintype.card ι : ℝ) ≤ finrank 𝕜 E * (1 - α ^ 2) / (1 - finrank 𝕜 E * α ^ 2) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    refine div_nonneg ?_ (by linarith)
    rcases Nat.eq_zero_or_pos (finrank 𝕜 E) with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ finrank 𝕜 E := by exact_mod_cast h0
      nlinarith [sq_nonneg α]
  have h := card_le_finrank_mul_one_add_mul_sq hx hxα
  rw [le_div_iff₀ (by linarith)]
  linear_combination h

section Equality

open Matrix SimpleGraph

variable [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι] {x : ι → E} {α : ℝ}
  [DecidableRel (signGraph x).Adj]

/-- **Equality in the relative bound: the Seidel matrix.** Let `x` be an equiangular family of `n`
unit vectors of a real inner product space of dimension `d` with nonzero angle `α`, attaining the
relative bound: `n (1 - d α²) = d (1 - α²)`. Then the Seidel matrix `S` of its sign graph satisfies
`(S - ρ I) (S + α⁻¹ I) = 0` for `ρ = (n - d) / (α d)`. It is written as
`(S - ρ I) (S - (-α⁻¹) I) = 0`, the form of `SimpleGraph.exists_isRegularTwoGraph_oddTripleSet_iff`,
by which the two-graph of the sign graph is regular. -/
theorem IsEquiangular.seidelMatrix_sub_smul_one_mul_eq_zero_of_card_mul_eq
    (hx : IsEquiangular ℝ x α) (hα : α ≠ 0)
    (hn : (Fintype.card ι : ℝ) * (1 - finrank ℝ E * α ^ 2) = finrank ℝ E * (1 - α ^ 2)) :
    ((signGraph x).seidelMatrix ℝ -
        ((Fintype.card ι - finrank ℝ E) / (α * finrank ℝ E)) • 1) *
      ((signGraph x).seidelMatrix ℝ - (-α⁻¹) • 1) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Subsingleton.elim _ _
  have hd : (finrank ℝ E : ℝ) ≠ 0 := by
    rintro hd
    simp [hd] at hn
  have hT := frameOperator_eq_smul_id_of_card_mul_eq (𝕜 := ℝ) hx.norm_eq_one
    (fun _ _ hij ↦ (hx.norm_inner_eq hij).le) hn
  have hspan : finrank ℝ (Submodule.span ℝ (Set.range x)) = finrank ℝ E := by
    rw [span_range_eq_top_of_frameOperator_eq_smul_id
      (div_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hd) hT, finrank_top]
  simpa only [hspan] using
    hx.seidelMatrix_sub_smul_one_mul_eq_zero_of_gram_mul_gram hα
      (gram_mul_gram_of_frameOperator_eq_smul_id hT)

/-- **Equality in the relative bound: the multiplicity of `-1/α`.** Let `x` be an equiangular
family of `n` unit vectors of a real inner product space of dimension `d` with nonzero angle `α`,
attaining the relative bound: `n (1 - d α²) = d (1 - α²)`. Then the eigenspace of `-1/α` in the
Seidel matrix of its sign graph has dimension `n - d` (so `-1/α` is an eigenvalue when `d < n`). -/
theorem IsEquiangular.finrank_eigenspace_seidelMatrix_neg_inv_of_card_mul_eq
    (hx : IsEquiangular ℝ x α) (hα : α ≠ 0)
    (hn : (Fintype.card ι : ℝ) * (1 - finrank ℝ E * α ^ 2) = finrank ℝ E * (1 - α ^ 2)) :
    finrank ℝ (End.eigenspace ((signGraph x).seidelMatrix ℝ).mulVecLin (-α⁻¹)) =
      Fintype.card ι - finrank ℝ E := by
  rw [hx.finrank_eigenspace_seidelMatrix hα]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  -- A nonempty family forces `d ≠ 0`; it is a tight frame with frame bound `n / d ≠ 0`, so it
  -- spans the space.
  have hd : (finrank ℝ E : ℝ) ≠ 0 := by
    rintro hd
    simp [hd] at hn
  have hspan := span_range_eq_top_of_frameOperator_eq_smul_id
    (div_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hd)
    (frameOperator_eq_smul_id_of_card_mul_eq (𝕜 := ℝ) hx.norm_eq_one
      (fun _ _ hij ↦ (hx.norm_inner_eq hij).le) hn)
  rw [hspan, finrank_top]

/-- **Equality in the relative bound: the multiplicity of `ρ`.** Let `x` be an equiangular family
of `n` unit vectors of a real inner product space of dimension `d` with nonzero angle `α` and
`d α² < 1`, attaining the relative bound: `n (1 - d α²) = d (1 - α²)`. Then the eigenspace of
`ρ = (n - d) / (α d)` in the Seidel matrix of its sign graph has dimension `d` (so `ρ` is an
eigenvalue when `d > 0`). -/
theorem IsEquiangular.finrank_eigenspace_seidelMatrix_div_of_card_mul_eq
    (hx : IsEquiangular ℝ x α) (hα : α ≠ 0) (hd : (finrank ℝ E : ℝ) * α ^ 2 < 1)
    (hn : (Fintype.card ι : ℝ) * (1 - finrank ℝ E * α ^ 2) = finrank ℝ E * (1 - α ^ 2)) :
    finrank ℝ (End.eigenspace ((signGraph x).seidelMatrix ℝ).mulVecLin
      ((Fintype.card ι - finrank ℝ E) / (α * finrank ℝ E))) = finrank ℝ E := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- Without vectors, `d (1 - α²) = 0` and `d α² < 1` force `d = 0`.
    have hd0 : finrank ℝ E = 0 := by
      by_contra h
      have h1 : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul] at hn
      nlinarith
    rw [hd0]
    exact finrank_zero_of_subsingleton
  have hd0 : (finrank ℝ E : ℝ) ≠ 0 := by
    rintro hd0
    simp [hd0] at hn
  have hT := frameOperator_eq_smul_id_of_card_mul_eq (𝕜 := ℝ) hx.norm_eq_one
    (fun _ _ hij ↦ (hx.norm_inner_eq hij).le) hn
  have hspan : finrank ℝ (Submodule.span ℝ (Set.range x)) = finrank ℝ E := by
    rw [span_range_eq_top_of_frameOperator_eq_smul_id
      (div_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hd0) hT, finrank_top]
  have hres := hx.finrank_eigenspace_seidelMatrix_div_of_gram_mul_gram hα
    (gram_mul_gram_of_frameOperator_eq_smul_id hT)
  rwa [hspan] at hres

/-- If `n (1 - d α²) = d (1 - α²)` with `d α² < 1` and `d + 1 < n`, then `d ≥ 2`: for `d = 0` the
equality forces `n = 0`, and for `d = 1` it forces `n = 1`. -/
private theorem two_le_of_card_mul_eq {n d : ℕ} {α : ℝ} (hd : (d : ℝ) * α ^ 2 < 1)
    (hn : (n : ℝ) * (1 - d * α ^ 2) = d * (1 - α ^ 2)) (hdn : d + 1 < n) : 2 ≤ d := by
  by_contra h
  interval_cases d
  · simp at hn
    omega
  · have hn1 : ((n : ℝ) - 1) * (1 - α ^ 2) = 0 := by
      push_cast at hn
      linear_combination hn
    rcases mul_eq_zero.1 hn1 with h1 | h1
    · have : n = 1 := by exact_mod_cast sub_eq_zero.1 h1
      omega
    · push_cast at hd
      linarith

omit [DecidableEq ι] [DecidableRel (signGraph x).Adj] in
/-- **Equality in the relative bound: integrality.** Let `x` be an equiangular family of `n` unit
vectors of a real inner product space of dimension `d` with `d α² < 1`, attaining the relative
bound: `n (1 - d α²) = d (1 - α²)`. If `d + 1 < n` and `n ≠ 2 d`, then the two eigenvalues
`ρ = (n - d) / (α d)` and `-1/α` of the Seidel matrix of its sign graph are odd integers. -/
theorem IsEquiangular.exists_odd_intCast_eq_of_card_mul_eq (hx : IsEquiangular ℝ x α)
    (hd : (finrank ℝ E : ℝ) * α ^ 2 < 1)
    (hn : (Fintype.card ι : ℝ) * (1 - finrank ℝ E * α ^ 2) = finrank ℝ E * (1 - α ^ 2))
    (hdn : finrank ℝ E + 1 < Fintype.card ι) (h2d : Fintype.card ι ≠ 2 * finrank ℝ E) :
    (∃ k : ℤ, Odd k ∧ (Fintype.card ι - finrank ℝ E) / (α * finrank ℝ E) = k) ∧
      ∃ k : ℤ, Odd k ∧ -α⁻¹ = k := by
  have hd2 := two_le_of_card_mul_eq hd hn hdn
  have hα : α ≠ 0 := by
    rintro rfl
    have : Fintype.card ι = finrank ℝ E := by exact_mod_cast (by simpa using hn)
    omega
  have hd0 : (finrank ℝ E : ℝ) ≠ 0 := by
    exact_mod_cast (show finrank ℝ E ≠ 0 by omega)
  have hT := frameOperator_eq_smul_id_of_card_mul_eq (𝕜 := ℝ) hx.norm_eq_one
    (fun _ _ hij ↦ (hx.norm_inner_eq hij).le) hn
  have hG := gram_mul_gram_of_frameOperator_eq_smul_id hT
  have hspan : finrank ℝ (Submodule.span ℝ (Set.range x)) = finrank ℝ E := by
    rw [span_range_eq_top_of_frameOperator_eq_smul_id
      (div_ne_zero (Nat.cast_ne_zero.2 (show Fintype.card ι ≠ 0 by omega)) hd0) hT, finrank_top]
  exact ⟨by simpa only [hspan] using
      hx.exists_odd_intCast_eq_div_of_gram_mul_gram hα hG (by omega) (by omega),
    hx.exists_odd_intCast_eq_neg_inv_of_gram_mul_gram hG (by omega) (by omega)⟩

end Equality

end TauCeti
