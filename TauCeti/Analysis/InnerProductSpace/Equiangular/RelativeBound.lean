/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Equiangular.Basic
public import TauCeti.Analysis.InnerProductSpace.Gram.SumNormInnerSq
import TauCeti.Analysis.InnerProductSpace.Frame.Tight
import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.Integrality
import TauCeti.LinearAlgebra.Eigenspace.Quadratic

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
tight frame (`TauCeti.frameOperator_eq_smul_id_of_card_mul_eq`), so its Gram matrix `I + α S` is
`n / d` times a projection of rank `d`. Hence `(S - ρ I) (S + α⁻¹ I) = 0` for
`ρ = (n - d) / (α d)`, the eigenvalue `-1/α` has multiplicity `n - d`, and, when `d α² < 1`, the
eigenvalue `ρ` has multiplicity `d`. If moreover `d + 1 < n` and `n ≠ 2 d`, then `ρ` and `-1/α`
are odd integers: one of the two eigenspaces has dimension more than `n / 2`, so its eigenvalue is
rational, the relation `d ρ = (n - d) α⁻¹` makes the other one rational, and a rational Seidel
eigenvalue of multiplicity at least `2` is an odd integer
(`SimpleGraph.exists_odd_intCast_eq_of_one_lt_finrank_eigenspace_seidelMatrix`). Both hypotheses
are needed: the icosahedron has `n = 2 d` and `ρ = √5`, and three lines at `60°` in the plane have
`n = d + 1` and the even eigenvalue `-1/α = -2`.

## Main statements

* `TauCeti.card_le_relativeBound`: the relative bound.
* `TauCeti.IsEquiangular.seidelMatrix_sub_smul_one_mul_eq_zero_of_card_mul_eq`:
  at equality, `(S - ρ I) (S + α⁻¹ I) = 0`.
* `TauCeti.IsEquiangular.finrank_eigenspace_seidelMatrix_div_of_card_mul_eq` and
  `TauCeti.IsEquiangular.finrank_eigenspace_seidelMatrix_neg_inv_of_card_mul_eq`: at equality,
  `ρ` has multiplicity `d` and `-1/α` has multiplicity `n - d`.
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
  set S := (signGraph x).seidelMatrix ℝ
  set G := gram ℝ x
  rcases eq_or_ne (finrank ℝ E : ℝ) 0 with hd | hd
  · -- For `d = 0` there are no vectors, and the matrices are empty.
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by simpa [hd] using hn)
    exact Subsingleton.elim _ _
  -- The family is a tight frame, so its Gram matrix satisfies `G * G = (n / d) • G`.
  have hG : G * G = ((Fintype.card ι : ℝ) / finrank ℝ E) • G :=
    gram_mul_gram_of_frameOperator_eq_smul_id <|
      frameOperator_eq_smul_id_of_card_mul_eq hx.norm_eq_one
        (fun _ _ hij ↦ (hx.norm_inner_eq hij).le) hn
  -- Both factors are affine in `G = 1 + α • S`.
  have hS : S = α⁻¹ • (G - 1) := by
    rw [show G = 1 + α • S from hx.gram_eq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hα,
      one_smul]
  have key : (S - ((Fintype.card ι - finrank ℝ E) / (α * finrank ℝ E)) • 1) * (S - (-α⁻¹) • 1) =
      (α⁻¹ * α⁻¹) • (G * G - ((Fintype.card ι : ℝ) / finrank ℝ E) • G) := by
    rw [hS]
    simp only [smul_sub, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    match_scalars <;> field_simp <;> ring
  rw [key, hG, sub_self, smul_zero]

/-- **Equality in the relative bound: the multiplicity of `-1/α`.** Let `x` be an equiangular
family of `n` unit vectors of a real inner product space of dimension `d` with nonzero angle `α`,
attaining the relative bound: `n (1 - d α²) = d (1 - α²)`. Then `-1/α` is an eigenvalue of
multiplicity `n - d` of the Seidel matrix of its sign graph. -/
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
`d α² < 1`, attaining the relative bound: `n (1 - d α²) = d (1 - α²)`. Then
`ρ = (n - d) / (α d)` is an eigenvalue of multiplicity `d` of the Seidel matrix of its sign
graph. -/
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
  have hn0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hd0 : (finrank ℝ E : ℝ) ≠ 0 := by
    rintro hd0
    simp [hd0] at hn
  -- The module is the direct sum of the eigenspaces of `ρ` and `-1/α`, which are distinct since
  -- `ρ + α⁻¹ = n / (α d)`, and the second has dimension `n - d`.
  have hquad : (((signGraph x).seidelMatrix ℝ).mulVecLin -
      ((Fintype.card ι - finrank ℝ E) / (α * finrank ℝ E)) • 1) *
        (((signGraph x).seidelMatrix ℝ).mulVecLin - (-α⁻¹) • 1) = 0 := by
    have h := congr(mulVecLin
      $(hx.seidelMatrix_sub_smul_one_mul_eq_zero_of_card_mul_eq hα hn))
    simp only [mulVecLin_mul, ← Module.End.mul_eq_comp, map_sub, map_smul, mulVecLin_one,
      map_zero] at h
    simpa only [Module.End.one_eq_id] using h
  have hρ : IsUnit ((Fintype.card ι - finrank ℝ E) / (α * finrank ℝ E) - -α⁻¹ : ℝ) := by
    have h : (Fintype.card ι - finrank ℝ E) / (α * finrank ℝ E) + α⁻¹ =
        Fintype.card ι / (α * finrank ℝ E) := by
      field_simp
      ring
    rw [isUnit_iff_ne_zero, sub_neg_eq_add, h]
    exact div_ne_zero hn0.ne' (mul_ne_zero hα hd0)
  have hsum := Submodule.finrank_add_eq_of_isCompl
    (Module.End.isCompl_eigenspace_of_sub_smul_one_mul_eq_zero hquad hρ)
  rw [Module.finrank_fintype_fun_eq_card,
    hx.finrank_eigenspace_seidelMatrix_neg_inv_of_card_mul_eq hα hn] at hsum
  -- `n - d = d α² (n - 1) ≥ 0`.
  have hle : finrank ℝ E ≤ Fintype.card ι := by
    have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have : (finrank ℝ E : ℝ) ≤ Fintype.card ι := by
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (finrank ℝ E)) (sq_nonneg α))
        (sub_nonneg.2 h1)]
    exact_mod_cast this
  omega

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
  classical
  have hd2 := two_le_of_card_mul_eq hd hn hdn
  have hα : α ≠ 0 := by
    rintro rfl
    have : Fintype.card ι = finrank ℝ E := by exact_mod_cast (by simpa using hn)
    omega
  have hd0 : (finrank ℝ E : ℝ) ≠ 0 := by
    exact_mod_cast (show finrank ℝ E ≠ 0 by omega)
  have hnd : (Fintype.card ι - finrank ℝ E : ℝ) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (show Fintype.card ι ≠ finrank ℝ E by omega)
  have hρ := hx.finrank_eigenspace_seidelMatrix_div_of_card_mul_eq hα hd hn
  have hθ := hx.finrank_eigenspace_seidelMatrix_neg_inv_of_card_mul_eq hα hn
  -- Since `n ≠ 2 d`, one of the two eigenspaces has dimension more than `n / 2`, so its eigenvalue
  -- is an odd integer. The other is rational, as `d ρ = (n - d) α⁻¹`, and has an eigenspace of
  -- dimension at least `2`, so it is an odd integer as well.
  rcases lt_or_gt_of_ne h2d with h | h
  · obtain ⟨k, hk, hkρ⟩ :=
      (signGraph x).exists_odd_intCast_eq_of_card_lt_two_mul_finrank_eigenspace_seidelMatrix
        (by omega) (by rw [hρ]; omega)
    refine ⟨⟨k, hk, hkρ⟩,
      (signGraph x).exists_odd_intCast_eq_of_one_lt_finrank_eigenspace_seidelMatrix
        ⟨-(k * finrank ℝ E / (Fintype.card ι - finrank ℝ E) : ℚ), ?_⟩ (by rw [hθ]; omega)⟩
    rw [eq_ratCast]
    push_cast
    rw [← hkρ]
    field_simp
  · obtain ⟨k, hk, hkθ⟩ :=
      (signGraph x).exists_odd_intCast_eq_of_card_lt_two_mul_finrank_eigenspace_seidelMatrix
        (by omega) (by rw [hθ]; omega)
    refine ⟨(signGraph x).exists_odd_intCast_eq_of_one_lt_finrank_eigenspace_seidelMatrix
        ⟨-(k * (Fintype.card ι - finrank ℝ E) / finrank ℝ E : ℚ), ?_⟩ (by rw [hρ]; omega),
      ⟨k, hk, hkθ⟩⟩
    rw [eq_ratCast]
    push_cast
    rw [← hkθ]
    field_simp

end Equality

end TauCeti
