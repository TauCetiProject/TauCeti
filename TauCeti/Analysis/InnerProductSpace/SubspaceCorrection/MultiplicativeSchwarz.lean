/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SubspaceCorrection.AbstractSchwarz
public import TauCeti.Analysis.InnerProductSpace.SubspaceCorrection.Sweep
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# The multiplicative Schwarz method

Let `V` be a real Hilbert space, whose inner product plays the role of the energy form `a`, and
let `Rt i : Vi i →L[ℝ] V` be extension maps from local Hilbert spaces, with the Schwarz operators
`Pᵢ = TauCeti.schwarzOp Rt i`. The multiplicative Schwarz method applies the corrections
`P 0, …, P N` one after the other; its error operator is
`E = TauCeti.sweep (schwarzOp Rt) = (1 - P N) * ⋯ * (1 - P 0)`, with the coarse space of index
`0` applied first. This file proves the convergence bound of Toselli and Widlund for `E` under
the three assumptions of the abstract Schwarz theory, using the consequences of local stability
and of the strengthened Cauchy–Schwarz inequalities proved in
`TauCeti/Analysis/InnerProductSpace/SubspaceCorrection/AbstractSchwarz.lean`.

## Main results

* `TauCeti.IsLocallyStable.mul_sum_inner_partialSweep_le`: under local stability with constant
  `ω`, a sweep decreases the energy by at least `(2 - ω) ∑ i, ⟪Pᵢ xᵢ, xᵢ⟫`, where `xᵢ` is the
  error before step `i`.
* `TauCeti.inner_sum_schwarzOp_le_mul_sum_inner_partialSweep`: under the strengthened
  Cauchy–Schwarz inequalities and local stability, the additive form `⟪(∑ i, Pᵢ) u, u⟫` is at
  most `2 ω₁² ‖ε‖² + 1` times the corrections `∑ i, ⟪Pᵢ xᵢ, xᵢ⟫` of the sweep started at `u`, with
  `ω₁ = max 1 ω`.
* `TauCeti.norm_sweep_schwarzOp_apply_sq_le`: under Assumptions 2.2–2.4 with `ω ≤ 2`,
  `‖E u‖² ≤ (1 - (2 - ω) / ((2 ω₁² ‖ε‖² + 1) C₀²)) ‖u‖²` for every `u`.
* `TauCeti.norm_sweep_schwarz_sq_le`: **the multiplicative Schwarz bound** (Toselli–Widlund,
  Theorem 2.9): on a nontrivial space with `ω < 2`,
  `‖E‖² ≤ 1 - (2 - ω) / ((2 ω₁² ‖ε‖² + 1) C₀²) < 1`.
* `TauCeti.norm_sweep_starProjection_apply_sq_le`: for orthogonal projections onto a coarse and
  finitely many local subspaces, each local one non-orthogonal to at most `m` of them, a stable
  splitting with constant `K` gives `‖E u‖² ≤ (1 - 1 / ((2 m² + 1) K)) ‖u‖²`. The matrix `ε` is the
  one of `TauCeti.exists_isStrengthenedCauchySchwarz_subtypeL`.

The norm `‖ε‖` is the Euclidean operator norm of the scope `Matrix.Norms.L2Operator`. On the
zero space `E = 0` and the right-hand side of the operator bound can be negative, so the
operator bound assumes `V` nontrivial; the pointwise bound holds on every space, and with
`C₀ = 0` (possible only on the zero space) its factor is `1` because division by zero is zero.

## References

* A. Toselli, O. Widlund, *Domain Decomposition Methods — Algorithms and Theory*, Springer Series
  in Computational Mathematics 34, Springer, 2005: Assumptions 2.2–2.4 (p. 40), Theorem 2.9
  (p. 44, proof to p. 46) and Lemma 2.10 (p. 47).
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator
open ContinuousLinearMap (adjoint)
open Finset

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

section Sweep

variable {n : ℕ} {Vi : Fin n → Type*} [∀ i, NormedAddCommGroup (Vi i)]
  [∀ i, InnerProductSpace ℝ (Vi i)] [∀ i, CompleteSpace (Vi i)] {Rt : ∀ i, Vi i →L[ℝ] V}
  {ω : ℝ}

/-- **The energy decrease of a sweep** (Toselli–Widlund, proof of Theorem 2.9): under local
stability with constant `ω`, the error `E u` of the multiplicative Schwarz method satisfies
`(2 - ω) ∑ i, ⟪Pᵢ xᵢ, xᵢ⟫ ≤ ‖u‖² - ‖E u‖²`, where `xᵢ` is the error before step `i`. -/
theorem IsLocallyStable.mul_sum_inner_partialSweep_le (h : IsLocallyStable Rt ω) (u : V) :
    (2 - ω) * ∑ i, ⟪schwarzOp Rt i (partialSweep (schwarzOp Rt) i u),
        partialSweep (schwarzOp Rt) i u⟫_ℝ ≤
      ‖u‖ ^ 2 - ‖sweep (schwarzOp Rt) u‖ ^ 2 := by
  have ht := Fin.sum_univ_eq_sum_range (fun j : ℕ => ‖partialSweep (schwarzOp Rt) j u‖ ^ 2 -
    ‖partialSweep (schwarzOp Rt) (j + 1) u‖ ^ 2) n
  rw [sum_range_sub', partialSweep_zero, one_apply_eq_self] at ht
  rw [sweep_def, ← ht, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [partialSweep_succ, mul_apply_eq_comp, sub_apply,
    one_apply_eq_self]
  exact h.mul_inner_schwarzOp_apply_le i _

end Sweep

section Coarse

variable {N : ℕ} {Vi : Fin (N + 1) → Type*} [∀ i, NormedAddCommGroup (Vi i)]
  [∀ i, InnerProductSpace ℝ (Vi i)] [∀ i, CompleteSpace (Vi i)] {Rt : ∀ i, Vi i →L[ℝ] V}
  {ε : Matrix (Fin N) (Fin N) ℝ} {ω : ℝ}

/-- One local term of the comparison of the additive form with the sweep: for `i = k + 1`,
`‖(Rt i)† u‖² ≤ ω₁ ∑ m, ε k m ‖(Rt i)† u‖ ‖(Rt (m + 1))† x_{m+1}‖ + ⟪Pᵢ u, P₀ u⟫`. -/
private theorem norm_adjoint_sq_le_sum_add_inner (hε : IsStrengthenedCauchySchwarz Rt ε)
    (hω : IsLocallyStable Rt ω) (k : Fin N) (u : V) :
    ‖adjoint (Rt k.succ) u‖ ^ 2 ≤
      max 1 ω * ∑ m, ε k m * ‖adjoint (Rt k.succ) u‖ *
        ‖adjoint (Rt m.succ) (partialSweep (schwarzOp Rt) m.succ u)‖ +
      ⟪schwarzOp Rt k.succ u, schwarzOp Rt 0 u⟫_ℝ := by
  set P := schwarzOp Rt
  set x : ℕ → V := fun j => partialSweep P j u with hx
  set a := ‖adjoint (Rt k.succ) u‖
  set g : Fin N → ℝ := fun m => max 1 ω * (ε k m * a * ‖adjoint (Rt m.succ) (x m.succ)‖)
  obtain ⟨h01, hcs⟩ := isStrengthenedCauchySchwarz_iff.1 hε
  have hω0 := (isLocallyStable_iff.1 hω).1
  have hg0 (m : Fin N) : 0 ≤ g m := by have := (h01 k m).1; positivity
  have hx0 : x (0 : Fin (N + 1)) = u := by
    simp only [hx, Fin.val_zero, partialSweep_zero, one_apply_eq_self]
  -- Expand `u = x_{k+1} + ∑ j < k + 1, Pⱼ xⱼ` and split off the coarse term `j = 0`.
  have hsplit : ∑ j ∈ Iio k.succ, ⟪P k.succ u, P j (x j)⟫_ℝ =
      ⟪P k.succ u, P 0 u⟫_ℝ + ∑ m ∈ Iio k, ⟪P k.succ u, P m.succ (x m.succ)⟫_ℝ := by
    rw [Fin.sum_Iio_succ, hx0]
  have hexp : a ^ 2 = ⟪P k.succ u, x k.succ⟫_ℝ +
      (⟪P k.succ u, P 0 u⟫_ℝ + ∑ m ∈ Iio k, ⟪P k.succ u, P m.succ (x m.succ)⟫_ℝ) := by
    rw [← hsplit, ← inner_sum, ← one_sub_partialSweep_apply, ← inner_add_right,
      add_sub_cancel, inner_schwarzOp_apply_self]
  -- The diagonal term and the terms `m < k` are bounded by `g`.
  have hdiag : ⟪P k.succ u, x k.succ⟫_ℝ ≤ g k := by
    rw [inner_schwarzOp_apply]
    refine (hε.inner_adjoint_le k u _).trans (le_mul_of_one_le_left ?_ (le_max_left 1 ω))
    have := (h01 k k).1
    positivity
  have hoff (m : Fin N) : ⟪P k.succ u, P m.succ (x m.succ)⟫_ℝ ≤ g m := by
    have h1 := (le_abs_self _).trans (hcs k m (adjoint (Rt k.succ) u)
      (adjoint (Rt m.succ) (x m.succ)))
    simp only [← schwarzOp_apply] at h1
    have h2 := hω.norm_schwarzOp_apply_le k.succ u
    have h3 := hω.norm_schwarzOp_apply_le m.succ (x m.succ)
    have hεkm := (h01 k m).1
    have hs : √ω * √ω = ω := Real.mul_self_sqrt hω0.le
    calc _ ≤ ε k m * ‖P k.succ u‖ * ‖P m.succ (x m.succ)‖ := h1
      _ ≤ ε k m * (√ω * a) * (√ω * ‖adjoint (Rt m.succ) (x m.succ)‖) := by gcongr
      _ = ω * (ε k m * a * ‖adjoint (Rt m.succ) (x m.succ)‖) := by
          linear_combination (ε k m * a * ‖adjoint (Rt m.succ) (x m.succ)‖) * hs
      _ ≤ g m := mul_le_mul_of_nonneg_right (le_max_right 1 ω) (by positivity)
  have hsum : ⟪P k.succ u, x k.succ⟫_ℝ + ∑ m ∈ Iio k, ⟪P k.succ u, P m.succ (x m.succ)⟫_ℝ ≤
      ∑ m, g m := by
    calc _ ≤ g k + ∑ m ∈ Iio k, g m := add_le_add hdiag (sum_le_sum fun m _ => hoff m)
      _ = ∑ m ∈ insert k (Iio k), g m := (sum_insert (by simp)).symm
      _ ≤ ∑ m, g m := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun m _ _ => hg0 m
  rw [mul_sum]
  simp only [g] at hsum
  linarith

/-- **The comparison of the additive form with the sweep** (Toselli–Widlund, proof of
Theorem 2.9). Under the strengthened Cauchy–Schwarz inequalities and local stability with
constant `ω`, `⟪(∑ i, Pᵢ) u, u⟫ ≤ (2 ω₁² ‖ε‖² + 1) ∑ i, ⟪Pᵢ xᵢ, xᵢ⟫` with `ω₁ = max 1 ω`, where
`xᵢ` is the error before step `i` of the sweep started at `u`. -/
theorem inner_sum_schwarzOp_le_mul_sum_inner_partialSweep
    (hε : IsStrengthenedCauchySchwarz Rt ε) (hω : IsLocallyStable Rt ω) (u : V) :
    ⟪(∑ i, schwarzOp Rt i) u, u⟫_ℝ ≤ (2 * max 1 ω ^ 2 * ‖ε‖ ^ 2 + 1) *
      ∑ i, ⟪schwarzOp Rt i (partialSweep (schwarzOp Rt) i u),
        partialSweep (schwarzOp Rt) i u⟫_ℝ := by
  set α := ‖(WithLp.toLp 2 fun k : Fin N => ‖adjoint (Rt k.succ) u‖ : EuclideanSpace ℝ (Fin N))‖
  set β := ‖(WithLp.toLp 2 fun m : Fin N =>
    ‖adjoint (Rt m.succ) (partialSweep (schwarzOp Rt) m.succ u)‖ : EuclideanSpace ℝ (Fin N))‖
  have hα : ∑ k : Fin N, ‖adjoint (Rt k.succ) u‖ ^ 2 = α ^ 2 := by
    simp [α, EuclideanSpace.norm_sq_eq]
  have hβ : ∑ m : Fin N, ‖adjoint (Rt m.succ) (partialSweep (schwarzOp Rt) m.succ u)‖ ^ 2 =
      β ^ 2 := by
    simp [β, EuclideanSpace.norm_sq_eq]
  -- The local terms of `⟪(∑ i, Pᵢ) u, u⟫`.
  have hloc := sum_le_sum fun k (_ : k ∈ univ) => norm_adjoint_sq_le_sum_add_inner hε hω k u
  rw [sum_add_distrib, ← mul_sum, hα] at hloc
  -- The bilinear form of `ε`.
  have hbil : ∑ k, ∑ m, ε k m * ‖adjoint (Rt k.succ) u‖ *
      ‖adjoint (Rt m.succ) (partialSweep (schwarzOp Rt) m.succ u)‖ ≤ α * ‖ε‖ * β := by
    refine le_trans (le_of_eq ?_) ((Real.le_norm_self _).trans
      (ε.norm_star_dotProduct_mulVec_le_l2_opNorm _ _))
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun m _ => by ring
  -- The coarse terms.
  have hω0 := (isLocallyStable_iff.1 hω).1
  have hcoarse : ∑ k : Fin N, ⟪schwarzOp Rt k.succ u, schwarzOp Rt 0 u⟫_ℝ ≤
      ‖ε‖ * ω * α * ‖adjoint (Rt 0) u‖ := by
    have hS := hε.norm_sum_schwarzOp_succ_apply_sq_le hω u
    have h0 := hω.norm_schwarzOp_apply_sq_le 0 u
    rw [hα] at hS
    rw [inner_schwarzOp_apply_self] at h0
    rw [← sum_inner]
    refine (real_inner_le_norm _ _).trans ((pow_le_pow_iff_left₀ (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg ε) hω0.le) (norm_nonneg _))
        (norm_nonneg _)) two_ne_zero).1 ?_)
    calc _ = ‖∑ k : Fin N, schwarzOp Rt k.succ u‖ ^ 2 * ‖schwarzOp Rt 0 u‖ ^ 2 := mul_pow _ _ 2
      _ ≤ ‖ε‖ ^ 2 * (ω * α ^ 2) * (ω * ‖adjoint (Rt 0) u‖ ^ 2) :=
          mul_le_mul hS h0 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  -- Hence `α² ≤ ω₁ ‖ε‖ α (β + b₀)`, so `α² ≤ (ω₁ ‖ε‖ (β + b₀))²`.
  set w := max 1 ω
  set e := ‖ε‖
  set b0 := ‖adjoint (Rt 0) u‖
  have hαC : α ^ 2 ≤ α * (w * e * (β + b0)) := by
    have h1 : ω * (e * α * b0) ≤ w * (e * α * b0) :=
      mul_le_mul_of_nonneg_right (le_max_right 1 ω) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hbil (zero_le_one.trans (le_max_left 1 ω))
    nlinarith
  have hαsq : α ^ 2 ≤ (w * e * (β + b0)) ^ 2 := by nlinarith [sq_nonneg (α - w * e * (β + b0))]
  -- Assemble the coarse and the local terms; the sweep starts at `x₀ = u`.
  rw [inner_sum_schwarzOp_apply_self, Fin.sum_univ_succ]
  simp only [inner_schwarzOp_apply_self]
  rw [Fin.sum_univ_succ, Fin.val_zero, partialSweep_zero, one_apply_eq_self, hα, hβ]
  nlinarith [mul_nonneg (sq_nonneg (w * e)) (sq_nonneg (β - b0))]

/-- **The pointwise multiplicative Schwarz bound.** Under a stable decomposition with constant
`C₀`, the strengthened Cauchy–Schwarz inequalities and local stability with constant `ω ≤ 2`, the
error operator `E = (1 - P N) * ⋯ * (1 - P 0)` satisfies
`‖E u‖² ≤ (1 - (2 - ω) / ((2 ω₁² ‖ε‖² + 1) C₀²)) ‖u‖²` with `ω₁ = max 1 ω`. For `C₀ = 0` the
factor is `1`, since division by zero is zero in Lean. -/
theorem norm_sweep_schwarzOp_apply_sq_le {C₀ : ℝ} (h₀ : IsStableDecomposition Rt C₀)
    (hε : IsStrengthenedCauchySchwarz Rt ε) (hω : IsLocallyStable Rt ω) (hω2 : ω ≤ 2) (u : V) :
    ‖sweep (schwarzOp Rt) u‖ ^ 2 ≤
      (1 - (2 - ω) / ((2 * max 1 ω ^ 2 * ‖ε‖ ^ 2 + 1) * C₀ ^ 2)) * ‖u‖ ^ 2 := by
  have hdec := hω.mul_sum_inner_partialSweep_le u
  have hcmp := inner_sum_schwarzOp_le_mul_sum_inner_partialSweep hε hω u
  have hK : 0 < 2 * max 1 ω ^ 2 * ‖ε‖ ^ 2 + 1 := by positivity
  have hu := (inv_mul_le_iff₀ hK).2 ((h₀.inv_mul_norm_sq_le u).trans hcmp)
  have h := (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hω2)).trans hdec
  rw [div_eq_mul_inv, mul_inv]
  linarith

/-- **The multiplicative Schwarz bound** (Toselli–Widlund, Theorem 2.9). On a nontrivial space,
under a stable decomposition with constant `C₀`, the strengthened Cauchy–Schwarz inequalities and
local stability with constant `ω < 2`, the error operator `E = (1 - P N) * ⋯ * (1 - P 0)` of the
multiplicative Schwarz method satisfies `‖E‖² ≤ 1 - (2 - ω) / ((2 ω₁² ‖ε‖² + 1) C₀²)` with
`ω₁ = max 1 ω`, and this bound is less than `1`. -/
theorem norm_sweep_schwarz_sq_le [Nontrivial V] {C₀ : ℝ} (h₀ : IsStableDecomposition Rt C₀)
    (hε : IsStrengthenedCauchySchwarz Rt ε) (hω : IsLocallyStable Rt ω) (hω2 : ω < 2) :
    ‖sweep (schwarzOp Rt)‖ ^ 2 ≤ 1 - (2 - ω) / ((2 * max 1 ω ^ 2 * ‖ε‖ ^ 2 + 1) * C₀ ^ 2) ∧
      1 - (2 - ω) / ((2 * max 1 ω ^ 2 * ‖ε‖ ^ 2 + 1) * C₀ ^ 2) < 1 := by
  have hpt := norm_sweep_schwarzOp_apply_sq_le h₀ hε hω hω2.le
  set c := 1 - (2 - ω) / ((2 * max 1 ω ^ 2 * ‖ε‖ ^ 2 + 1) * C₀ ^ 2)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  have hc0 : 0 ≤ c := by nlinarith [hpt v, sq_nonneg ‖sweep (schwarzOp Rt) v‖]
  have hC : C₀ ≠ 0 := by
    rintro rfl
    have h := h₀.norm_sq_le v
    rw [zero_pow two_ne_zero, zero_mul] at h
    linarith
  refine ⟨?_, ?_⟩
  · calc ‖sweep (schwarzOp Rt)‖ ^ 2 ≤ √c ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
          ((sweep (schwarzOp Rt)).opNorm_le_sqrt_of_forall_sq_norm_le hpt) 2
      _ = c := Real.sq_sqrt hc0
  · have : 0 < 2 - ω := by linarith
    have : 0 < (2 - ω) / ((2 * max 1 ω ^ 2 * ‖ε‖ ^ 2 + 1) * C₀ ^ 2) := by positivity
    linarith

end Coarse

section Projection

variable {N m : ℕ} {W : Fin (N + 1) → Submodule ℝ V}

omit [CompleteSpace V] in
/-- If each of the subspaces `W 1, …, W N` is non-orthogonal to at most `m` of them, itself
included, then their inclusions satisfy the strengthened Cauchy–Schwarz inequalities with a matrix
of Euclidean operator norm at most `m`: its entries are `0` for orthogonal pairs and `1` otherwise.
-/
theorem exists_isStrengthenedCauchySchwarz_subtypeL
    (hm : ∀ i : Fin N, {j : Fin N | ¬ W i.succ ⟂ W j.succ}.ncard ≤ m) :
    ∃ ε : Matrix (Fin N) (Fin N) ℝ,
      IsStrengthenedCauchySchwarz (fun i ↦ (W i).subtypeL) ε ∧ ‖ε‖ ≤ m := by
  classical
  refine ⟨.of fun i j ↦ if W i.succ ⟂ W j.succ then 0 else 1,
    isStrengthenedCauchySchwarz_iff.2 ⟨fun i j ↦ ?_, fun i j x y ↦ ?_⟩,
    Matrix.IsHermitian.l2_opNorm_le_of_card_row_support_le ?_ (fun i j ↦ ?_) fun i ↦ ?_⟩
  · rw [Matrix.of_apply]
    split_ifs <;> simp
  · rw [Matrix.of_apply, Submodule.subtypeL_apply, Submodule.subtypeL_apply]
    split_ifs with h
    · simp [h.inner_eq x.property y.property]
    · rw [one_mul]
      exact abs_real_inner_le_norm _ _
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Submodule.isOrtho_comm (U := W j.succ),
      apply_ite star, star_zero, star_one]
  · rw [Matrix.of_apply]
    split_ifs <;> simp
  · simpa [← Set.ncard_coe_finset] using hm i

/-- **Successive orthogonal projections onto a coarse and `N` local subspaces.** Let each of the
subspaces `W 1, …, W N` be non-orthogonal to at most `m` of them, itself included, and let every `u`
be a sum of `w i ∈ W i` with `∑ i, ‖w i‖² ≤ K ‖u‖²`. Then the sweep `E` of the projections onto
`W 0, …, W N` satisfies `‖E u‖² ≤ (1 - 1 / ((2 m² + 1) K)) ‖u‖²`. The coarse space `W 0` need not be
orthogonal to any local space. For `K = 0` the factor is `1`, since division by zero is zero in
Lean. -/
theorem norm_sweep_starProjection_apply_sq_le [∀ i, CompleteSpace (W i)] {K : ℝ}
    (hm : ∀ i : Fin N, {j : Fin N | ¬ W i.succ ⟂ W j.succ}.ncard ≤ m)
    (hK : ∀ u, ∃ w : Fin (N + 1) → V, (∀ i, w i ∈ W i) ∧ ∑ i, w i = u ∧
      ∑ i, ‖w i‖ ^ 2 ≤ K * ‖u‖ ^ 2) (u : V) :
    ‖sweep (fun i ↦ (W i).starProjection) u‖ ^ 2 ≤
      (1 - 1 / ((2 * m ^ 2 + 1) * K)) * ‖u‖ ^ 2 := by
  rcases lt_or_ge K 0 with hK0 | hK0
  · -- A negative constant is possible only for `u = 0`.
    obtain ⟨w, -, -, hw⟩ := hK u
    have hu : ‖u‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖u‖, sum_nonneg fun i (_ : i ∈ univ) ↦ sq_nonneg ‖w i‖]
    have hu0 : u = 0 := by simpa using hu
    simp [hu0]
  obtain ⟨ε, hε, hεm⟩ := exists_isStrengthenedCauchySchwarz_subtypeL hm
  have h₀ : IsStableDecomposition (fun i ↦ (W i).subtypeL) √K :=
    isStableDecomposition_iff.2 fun v ↦ by
      obtain ⟨w, hw, hsum, hle⟩ := hK v
      exact ⟨fun i ↦ ⟨w i, hw i⟩, hsum.symm, by rw [Real.sq_sqrt hK0]; exact hle⟩
  have hω : IsLocallyStable (fun i ↦ (W i).subtypeL) 1 :=
    isLocallyStable_iff.2 ⟨one_pos, fun i x _ ↦ by simp⟩
  have h := norm_sweep_schwarzOp_apply_sq_le h₀ hε hω one_le_two u
  rw [funext (schwarzOp_subtypeL W), Real.sq_sqrt hK0, max_self, one_pow, mul_one,
    show (2 : ℝ) - 1 = 1 by norm_num] at h
  refine h.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ 1) (sq_nonneg _))
  rcases hK0.eq_or_lt with rfl | hK0
  · simp
  · gcongr

end Projection

end TauCeti
