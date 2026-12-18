/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Sparsity
public import TauCeti.Analysis.Matrix.Coherence
import Mathlib.Algebra.QuadraticDiscriminant
import TauCeti.Analysis.InnerProductSpace.Euclidean.DecreasingBlocks
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.EuclideanLin.Transpose
import TauCeti.InformationTheory.Hamming
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# The restricted isometry property

A matrix `A` acting on `EuclideanSpace ℝ ι` has the restricted isometry property of order `s`
with constant `δ` when `(1 - δ)‖x‖² ≤ ‖A x‖² ≤ (1 + δ)‖x‖²` for every `s`-sparse `x`, that is,
every `x` with `hammingNorm (WithLp.ofLp x) ≤ s` (Foucart–Rauhut, Def 6.1).

The restricted isometry constant `δₛ` of `A` is the largest deviation `‖A_Sᵀ A_S - 1‖` of the
Gram matrix of at most `s` columns from the identity, in the Euclidean operator norm
(Foucart–Rauhut, (6.2)); for `δ ≥ 0`, the property with constant `δ` holds exactly when `δₛ ≤ δ`.

For unit columns the restricted isometry constants are controlled by the coherence `μ` and the
`ℓ¹`-coherence function `μ₁` of `TauCeti.Analysis.Matrix.Coherence`: `δ₁ = 0`, `δ₂ = μ` and
`δₛ ≤ μ₁(s - 1)`, by Gershgorin's bound on the Gram matrix of `s` columns, whose diagonal is `1`
(Foucart–Rauhut, Thm 5.3 and Prop 6.2). This is how coherence yields the restricted isometry
property, and through it sparse recovery, for deterministic matrices.

## Main definitions

* `Matrix.HasRIP A s δ`: `(1 - δ)‖x‖² ≤ ‖A x‖² ≤ (1 + δ)‖x‖²` for every `s`-sparse `x`.
* `Matrix.restrictedGramDeviation A S`: the deviation `‖A_Sᵀ A_S - 1‖₊` of the Gram matrix of the
  columns in `S` from the identity.
* `Matrix.restrictedIsometryConstant A s`: the restricted isometry constant `δₛ`, the largest
  `Matrix.restrictedGramDeviation A S` over the sets `S` of at most `s` columns.

## Main results

* `Matrix.HasRIP.sqrt_one_sub_mul_norm_le`, `Matrix.HasRIP.norm_le_sqrt_one_add_mul`: the
  bounds in norm form, `√(1 - δ) ‖x‖ ≤ ‖A x‖ ≤ √(1 + δ) ‖x‖` for `s`-sparse `x`.
* `Matrix.HasRIP.mono`: the restricted isometry property passes to smaller orders and larger
  constants.
* `Matrix.toEuclideanLin_injOn_of_forall_mul_norm_sq_le`: a positive lower bound
  `c ‖x‖² ≤ ‖A x‖²` on `2s`-sparse vectors makes `A` injective on `s`-sparse vectors.
* `Matrix.HasRIP.injOn`: with a constant `δ < 1` at order `2s`, the matrix is injective on
  `s`-sparse vectors (Foucart–Rauhut, Thm 2.13).
* `Matrix.HasRIP.nonneg_of_ne_zero`, `Matrix.HasRIP.nonneg`: a restricted isometry constant is
  nonnegative when some nonzero vector is sparse of its order, in particular on a nonempty index
  type at positive order.
* `Matrix.HasRIP.abs_inner_le`: restricted orthogonality, `|⟪A x, A y⟫| ≤ δ ‖x‖ ‖y‖` for
  orthogonal `x` and `y`, `x` `s`-sparse and `y` `t`-sparse, under the restricted isometry
  property of order `s + t` (Foucart–Rauhut, Prop 6.3, for disjoint supports).
* `Matrix.HasRIP.one_sub_mul_norm_le`: under the restricted isometry property of order `s + t`,
  if `u + ∑ₖ wₖ` is in the kernel, with `u` `s`-sparse, the `wₖ` `t`-sparse and `u` orthogonal
  to every `wₖ`, then `(1 - δ) ‖u‖ ≤ δ ∑ₖ ‖wₖ‖`.
* `Matrix.HasRIP.abs_inner_le_sqrt`: sharpened restricted orthogonality,
  `|⟪A x, A y⟫| ≤ √(δ² - r²) ‖x‖ ‖y‖` when moreover `‖A x‖² = (1 + r) ‖x‖²`.
* `Matrix.HasRIP.mul_norm_le_of_sum_norm_le`: in the same setting, with `δ ≥ 0` and
  `∑ₖ ‖wₖ‖ ≤ c + ‖u‖ / 4`, `(4 √(1 - δ²) - δ) ‖u‖ ≤ 4 δ c + 4 √(1 + δ) ‖A (u + ∑ₖ wₖ)‖`
  (Foucart–Rauhut, proof of Thm 6.13).
* `Matrix.HasRIP.mul_norm_le_mul_norm_toEuclideanLin`: the block estimate on a cone. Under the
  restricted isometry property of order `s + t` with constant `δ`, every `v` with
  `‖v_{Sᶜ}‖₁ ≤ L ‖v_S‖₁` and `|S| ≤ s` satisfies
  `(√(1 - δ) √t - L √s √(1 + δ)) ‖v‖ ≤ (√t + L √s) ‖A v‖` (Foucart–Rauhut, proof of Thm 6.9).
* `Matrix.abs_norm_toEuclideanLin_sq_sub_norm_sq_le`: for `x` vanishing off `T`,
  `|‖A x‖² - ‖x‖²| ≤ ‖A_Tᵀ A_T - 1‖ ‖x‖²`, where `A_T` is the column submatrix on `T` and the
  matrix norm is the Euclidean operator norm.
* `Matrix.hasRIP_of_forall_norm_transpose_mul_sub_one_le`: if `‖A_Tᵀ A_T - 1‖ ≤ δ` for every set
  `T` of at most `s` columns, then `A` has the restricted isometry property of order `s` with
  constant `δ` (Foucart–Rauhut, §6.1).
* `Matrix.hasRIP_inv_sqrt_smul_of_forall_norm_transpose_mul_sub_smul_one_le`: the rescaled form,
  for `c > 0`: if `‖A_Tᵀ A_T - c • 1‖ ≤ δ c` for every such `T`, then `c^{-1/2} A` has the
  restricted isometry property of order `s` with constant `δ`.
* `Matrix.HasRIP.restrictedGramDeviation_le`: under the restricted isometry property of order `s`
  with constant `δ ≥ 0`, `‖A_Sᵀ A_S - 1‖ ≤ δ` for every set `S` of at most `s` columns.
* `Matrix.hasRIP_restrictedIsometryConstant`: `A` has the restricted isometry property of order
  `s` with constant `δₛ`.
* `Matrix.hasRIP_iff_restrictedIsometryConstant_le`: for `δ ≥ 0`, the restricted isometry
  property of order `s` with constant `δ` is `δₛ ≤ δ` (Foucart–Rauhut, (6.2)).
* `Matrix.abs_inner_le_restrictedIsometryConstant`: `|⟪A u, A v⟫| ≤ δₛ₊ₜ ‖u‖ ‖v‖` for an
  `s`-sparse `u` and a `t`-sparse `v` with disjoint supports
  (Foucart–Rauhut, Prop 6.3).
* `Matrix.coherence_le_restrictedIsometryConstant`: `μ ≤ δₛ` for `s ≥ 2`, for any columns.
* `Matrix.restrictedGramDeviation_le_coherenceFunction`,
  `Matrix.restrictedIsometryConstant_le_coherenceFunction`: for unit columns,
  `‖A_Sᵀ A_S - 1‖ ≤ μ₁(s - 1)` when `|S| ≤ s`, hence `δₛ ≤ μ₁(s - 1)`
  (Foucart–Rauhut, Thm 5.3 and Prop 6.2).
* `Matrix.hasRIP_coherenceFunction`: for unit columns, `A` has the restricted isometry property
  of order `s` with constant `μ₁(s - 1)` (Foucart–Rauhut, Thm 5.3).
* `Matrix.restrictedIsometryConstant_one_eq_zero`,
  `Matrix.restrictedIsometryConstant_two_eq_coherence`: for unit columns, `δ₁ = 0` and `δ₂ = μ`
  (Foucart–Rauhut, Prop 6.2).

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Thm 2.13 (p. 49), Thm 5.3 (p. 112), Def 6.1 and (6.2) (p. 133), Prop 6.2 (p. 134),
  Prop 6.3 (p. 135), proof of Thm 6.9 (p. 142) and proof of Thm 6.13 (p. 144).

The definition of `Matrix.HasRIP` is adapted from the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Nonparametric/Basic.lean`. The proof of
`Matrix.HasRIP.abs_inner_le` is adapted from
`abs_inner_apply_le_of_hasRestrictedIsometry` in `CKSD/Nonparametric/SparseRecovery/Basic.lean`,
and `Matrix.HasRIP.one_sub_mul_norm_le` isolates a step of the proof of
`hasNullspaceProperty_of_hasRestrictedIsometry` in
`CKSD/Nonparametric/SparseRecovery/Nullspace.lean`. `Matrix.HasRIP.mul_norm_le_of_sum_norm_le`
is adapted from `norm_le_ripNullspaceRho_mul_add_of_hasRestrictedIsometry` in
`CKSD/Nonparametric/SparseRecovery/Robust.lean`; `Matrix.HasRIP.abs_inner_le_sqrt` follows
`abs_inner_apply_le_sqrt_of_hasRestrictedIsometry` in
`CKSD/Nonparametric/SparseRecovery/Nullspace.lean`, with the final step through the discriminant
of a quadratic. The restricted isometry constant definitions, their bounds by coherence and the
other proofs are new.
-/

public section

noncomputable section

open scoped RealInnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- The matrix `A` has the restricted isometry property of order `s` with constant `δ`:
`(1 - δ)‖x‖² ≤ ‖A x‖² ≤ (1 + δ)‖x‖²` for every `s`-sparse `x`. The constant is a parameter, not
the least admissible constant. -/
def HasRIP (A : Matrix m ι ℝ) (s : ℕ) (δ : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ ι, hammingNorm (WithLp.ofLp x) ≤ s →
    (1 - δ) * ‖x‖ ^ 2 ≤ ‖toEuclideanLin A x‖ ^ 2 ∧ ‖toEuclideanLin A x‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2

/-- The restricted isometry property is the two-sided bound on every `s`-sparse vector. -/
theorem hasRIP_def (A : Matrix m ι ℝ) (s : ℕ) (δ : ℝ) :
    A.HasRIP s δ ↔ ∀ x : EuclideanSpace ℝ ι, hammingNorm (WithLp.ofLp x) ≤ s →
      (1 - δ) * ‖x‖ ^ 2 ≤ ‖toEuclideanLin A x‖ ^ 2 ∧
        ‖toEuclideanLin A x‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2 :=
  Iff.rfl

/-- A matrix with a lower bound `c ‖x‖² ≤ ‖A x‖²`, `c > 0`, on every `2s`-sparse vector is
injective on `s`-sparse vectors. -/
theorem toEuclideanLin_injOn_of_forall_mul_norm_sq_le (A : Matrix m ι ℝ) {s : ℕ} {c : ℝ}
    (hc : 0 < c)
    (hA : ∀ x : EuclideanSpace ℝ ι, hammingNorm (WithLp.ofLp x) ≤ 2 * s →
      c * ‖x‖ ^ 2 ≤ ‖toEuclideanLin A x‖ ^ 2) :
    Set.InjOn (toEuclideanLin A) {x | hammingNorm (WithLp.ofLp x) ≤ s} := by
  intro x hx y hy hxy
  have hsparse : hammingNorm (WithLp.ofLp (x - y)) ≤ 2 * s := by
    rw [WithLp.ofLp_sub, two_mul]
    exact (TauCeti.hammingNorm_sub_le _ _).trans (add_le_add hx hy)
  have h := hA _ hsparse
  rw [map_sub, hxy, sub_self, norm_zero] at h
  have hsq : ‖x - y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x - y‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq))

namespace HasRIP

variable {A : Matrix m ι ℝ} {s : ℕ} {δ : ℝ}

/-- The lower restricted isometry bound `(1 - δ)‖x‖² ≤ ‖A x‖²` on an `s`-sparse vector. -/
theorem le_norm_sq (hA : A.HasRIP s δ) {x : EuclideanSpace ℝ ι}
    (hx : hammingNorm (WithLp.ofLp x) ≤ s) : (1 - δ) * ‖x‖ ^ 2 ≤ ‖toEuclideanLin A x‖ ^ 2 :=
  (hA x hx).1

/-- The upper restricted isometry bound `‖A x‖² ≤ (1 + δ)‖x‖²` on an `s`-sparse vector. -/
theorem norm_sq_le (hA : A.HasRIP s δ) {x : EuclideanSpace ℝ ι}
    (hx : hammingNorm (WithLp.ofLp x) ≤ s) : ‖toEuclideanLin A x‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2 :=
  (hA x hx).2

/-- The lower restricted isometry bound in norm form, `√(1 - δ) ‖x‖ ≤ ‖A x‖`, on an `s`-sparse
vector. -/
theorem sqrt_one_sub_mul_norm_le (hA : A.HasRIP s δ) {x : EuclideanSpace ℝ ι}
    (hx : hammingNorm (WithLp.ofLp x) ≤ s) : √(1 - δ) * ‖x‖ ≤ ‖toEuclideanLin A x‖ := by
  have h := Real.sqrt_le_sqrt (hA.le_norm_sq hx)
  rwa [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at h

/-- The upper restricted isometry bound in norm form, `‖A x‖ ≤ √(1 + δ) ‖x‖`, on an `s`-sparse
vector. -/
theorem norm_le_sqrt_one_add_mul (hA : A.HasRIP s δ) {x : EuclideanSpace ℝ ι}
    (hx : hammingNorm (WithLp.ofLp x) ≤ s) : ‖toEuclideanLin A x‖ ≤ √(1 + δ) * ‖x‖ := by
  have h := Real.sqrt_le_sqrt (hA.norm_sq_le hx)
  rwa [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at h

/-- The restricted isometry property passes to smaller orders and larger constants. -/
theorem mono (hA : A.HasRIP s δ) {s' : ℕ} {δ' : ℝ} (hs : s' ≤ s) (hδ : δ ≤ δ') :
    A.HasRIP s' δ' := by
  intro x hx
  have h := hA x (hx.trans hs)
  constructor <;> nlinarith [h.1, h.2, sq_nonneg ‖x‖]

/-- A matrix with the restricted isometry property of order `2s` and constant `δ < 1` is
injective on `s`-sparse vectors. -/
theorem injOn (hA : A.HasRIP (2 * s) δ) (hδ : δ < 1) :
    Set.InjOn (toEuclideanLin A) {x | hammingNorm (WithLp.ofLp x) ≤ s} :=
  A.toEuclideanLin_injOn_of_forall_mul_norm_sq_le (sub_pos.2 hδ) fun _ hx ↦ hA.le_norm_sq hx

/-- A restricted isometry constant of order `s` is nonnegative as soon as some nonzero vector is
`s`-sparse. -/
theorem nonneg_of_ne_zero (hA : A.HasRIP s δ) {x : EuclideanSpace ℝ ι}
    (hx : hammingNorm (WithLp.ofLp x) ≤ s) (hx0 : x ≠ 0) : 0 ≤ δ := by
  have h := hA x hx
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  nlinarith [h.1, h.2]

/-- On a nonempty index type, a restricted isometry constant of positive order is
nonnegative. -/
theorem nonneg [Nonempty ι] (hA : A.HasRIP s δ) (hs : 1 ≤ s) : 0 ≤ δ := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine hA.nonneg_of_ne_zero (x := EuclideanSpace.single j (1 : ℝ)) ?_ (by simp)
  rw [PiLp.ofLp_single]
  exact (TauCeti.hammingNorm_single_le_one j (1 : ℝ)).trans hs

/-- **Restricted orthogonality.** If `A` has the restricted isometry property of order `s + t`
with constant `δ`, then `|⟪A x, A y⟫| ≤ δ ‖x‖ ‖y‖` for orthogonal `x` and `y`, `x` `s`-sparse
and `y` `t`-sparse; for instance `x` and `y` with disjoint supports. -/
theorem abs_inner_le {t : ℕ} (hA : A.HasRIP (s + t) δ) {x y : EuclideanSpace ℝ ι}
    (hx : hammingNorm (WithLp.ofLp x) ≤ s) (hy : hammingNorm (WithLp.ofLp y) ≤ t)
    (hxy : ⟪x, y⟫ = 0) :
    |⟪toEuclideanLin A x, toEuclideanLin A y⟫| ≤ δ * ‖x‖ * ‖y‖ := by
  have hsp (a b : ℝ) : hammingNorm (WithLp.ofLp (a • x + b • y)) ≤ s + t := by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul]
    exact (TauCeti.hammingNorm_add_le _ _).trans (add_le_add
      (hammingNorm_smul_le_hammingNorm.trans hx) (hammingNorm_smul_le_hammingNorm.trans hy))
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  -- Polarization (Foucart–Rauhut, Prop 6.3): for the unit vectors `u = x / ‖x‖` and
  -- `v = y / ‖y‖`, `4 ⟪A u, A v⟫ = ‖A (u + v)‖² - ‖A (u - v)‖²` and `‖u ± v‖² = 2`, so the
  -- restricted isometry bounds on `u ± v` give `|⟪A u, A v⟫| ≤ δ`.
  set u := ‖x‖⁻¹ • x with hu_def
  set v := ‖y‖⁻¹ • y with hv_def
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hx0
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hy0
  have huv : ⟪u, v⟫ = 0 := by
    simp only [hu_def, hv_def, real_inner_smul_left, real_inner_smul_right, hxy, mul_zero]
  have hadd : ‖u + v‖ ^ 2 = 2 := by rw [norm_add_sq_real, hu, hv, huv]; norm_num
  have hsub : ‖u - v‖ ^ 2 = 2 := by rw [norm_sub_sq_real, hu, hv, huv]; norm_num
  have hpol : ‖toEuclideanLin A (u + v)‖ ^ 2 - ‖toEuclideanLin A (u - v)‖ ^ 2 =
      4 * ⟪toEuclideanLin A u, toEuclideanLin A v⟫ := by
    rw [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]; ring
  have hsp_add : hammingNorm (WithLp.ofLp (u + v)) ≤ s + t := by
    rw [hu_def, hv_def]; exact hsp _ _
  have hsp_sub : hammingNorm (WithLp.ofLp (u - v)) ≤ s + t := by
    rw [hu_def, hv_def, sub_eq_add_neg, ← neg_smul]; exact hsp _ _
  have h1 := hA.norm_sq_le hsp_add
  have h2 := hA.le_norm_sq hsp_sub
  have h3 := hA.le_norm_sq hsp_add
  have h4 := hA.norm_sq_le hsp_sub
  rw [hadd] at h1 h3
  rw [hsub] at h2 h4
  have hunit : |⟪toEuclideanLin A u, toEuclideanLin A v⟫| ≤ δ :=
    abs_le.2 ⟨by linarith, by linarith⟩
  -- Undo the normalization: `⟪A x, A y⟫ = ‖x‖ ‖y‖ ⟪A u, A v⟫`.
  have hxy' : ⟪toEuclideanLin A x, toEuclideanLin A y⟫ =
      ‖x‖ * ‖y‖ * ⟪toEuclideanLin A u, toEuclideanLin A v⟫ := by
    simp only [hu_def, hv_def, map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp
  rw [hxy', abs_mul, abs_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y)), mul_assoc δ,
    mul_comm δ]
  exact mul_le_mul_of_nonneg_left hunit (by positivity)

/-- **The restricted isometry step of the block argument.** Let `A` have the restricted isometry
property of order `s + t` with constant `δ`, and let `u + ∑_{k ∈ K} w k` lie in the kernel of
`A`, where `u` is `s`-sparse, every `w k` is `t`-sparse and `u` is orthogonal to every `w k`
(for instance, has support disjoint from every `w k`). Then `(1 - δ) ‖u‖ ≤ δ ∑_{k ∈ K} ‖w k‖`. -/
theorem one_sub_mul_norm_le {κ : Type*} {t : ℕ} (hA : A.HasRIP (s + t) δ)
    {u : EuclideanSpace ℝ ι} {w : κ → EuclideanSpace ℝ ι} {K : Finset κ}
    (hu : hammingNorm (WithLp.ofLp u) ≤ s) (hw : ∀ k ∈ K, hammingNorm (WithLp.ofLp (w k)) ≤ t)
    (huw : ∀ k ∈ K, ⟪u, w k⟫ = 0)
    (h0 : toEuclideanLin A (u + ∑ k ∈ K, w k) = 0) :
    (1 - δ) * ‖u‖ ≤ δ * ∑ k ∈ K, ‖w k‖ := by
  -- `δ ‖w k‖ ≥ 0`: a nonzero `w k`, which is `(s + t)`-sparse, forces `δ ≥ 0`.
  have hX : 0 ≤ δ * ∑ k ∈ K, ‖w k‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_nonneg fun k hk ↦ ?_
    rcases eq_or_ne (w k) 0 with h0 | h0
    · rw [h0, norm_zero, mul_zero]
    · exact mul_nonneg (hA.nonneg_of_ne_zero ((hw k hk).trans (by omega)) h0) (norm_nonneg _)
  -- `0 = ⟪A u, A (u + ∑ w k)⟫ ≥ ‖A u‖² - δ ‖u‖ ∑ ‖w k‖`.
  have hinner : 0 = ‖toEuclideanLin A u‖ ^ 2 +
      ∑ k ∈ K, ⟪toEuclideanLin A u, toEuclideanLin A (w k)⟫ :=
    calc (0 : ℝ) = ⟪toEuclideanLin A u, toEuclideanLin A (u + ∑ k ∈ K, w k)⟫ := by simp [h0]
      _ = _ := by
        simp only [map_add, map_sum, inner_add_right, inner_sum, real_inner_self_eq_norm_sq]
  have hb : ∑ k ∈ K, -(δ * ‖u‖ * ‖w k‖) ≤
      ∑ k ∈ K, ⟪toEuclideanLin A u, toEuclideanLin A (w k)⟫ :=
    Finset.sum_le_sum fun k hk ↦ (abs_le.1 (hA.abs_inner_le hu (hw k hk) (huw k hk))).1
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hb
  have hlow := hA.le_norm_sq (hu.trans (by omega))
  rcases (norm_nonneg u).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact hX
  · nlinarith

/-- **Sharpened restricted orthogonality** (Foucart–Rauhut, proof of Thm 6.13). If `A` has the
restricted isometry property of order `s + t` with constant `δ`, `x` is `s`-sparse, `y` is
`t`-sparse, `x` and `y` are orthogonal and `‖A x‖² = (1 + r) ‖x‖²`, then
`|⟪A x, A y⟫| ≤ √(δ² - r²) ‖x‖ ‖y‖`. -/
theorem abs_inner_le_sqrt {t : ℕ} (hA : A.HasRIP (s + t) δ) {x y : EuclideanSpace ℝ ι}
    (hx : hammingNorm (WithLp.ofLp x) ≤ s) (hy : hammingNorm (WithLp.ofLp y) ≤ t)
    (hxy : ⟪x, y⟫ = 0) {r : ℝ} (hr : ‖toEuclideanLin A x‖ ^ 2 = (1 + r) * ‖x‖ ^ 2) :
    |⟪toEuclideanLin A x, toEuclideanLin A y⟫| ≤ √(δ ^ 2 - r ^ 2) * ‖x‖ * ‖y‖ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  rcases le_or_gt δ 0 with hδ | hδ
  · refine (hA.abs_inner_le hx hy hxy).trans ?_
    have := mul_nonneg (norm_nonneg x) (norm_nonneg y)
    nlinarith [Real.sqrt_nonneg (δ ^ 2 - r ^ 2)]
  set X := ‖x‖
  set Y := ‖y‖
  set c := ⟪toEuclideanLin A x, toEuclideanLin A y⟫
  have hX : 0 < X := norm_pos_iff.2 hx0
  have hY : 0 < Y := norm_pos_iff.2 hy0
  have hsp (a b : ℝ) : hammingNorm (WithLp.ofLp (a • x + b • y)) ≤ s + t := by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul]
    exact (TauCeti.hammingNorm_add_le _ _).trans (add_le_add
      (hammingNorm_smul_le_hammingNorm.trans hx) (hammingNorm_smul_le_hammingNorm.trans hy))
  have hn (a b : ℝ) : ‖a • x + b • y‖ ^ 2 = a ^ 2 * X ^ 2 + b ^ 2 * Y ^ 2 := by
    simp only [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hxy, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hAn (a b : ℝ) : ‖toEuclideanLin A (a • x + b • y)‖ ^ 2 =
      a ^ 2 * ((1 + r) * X ^ 2) + 2 * a * b * c + b ^ 2 * ‖toEuclideanLin A y‖ ^ 2 := by
    simp only [map_add, map_smul, norm_add_sq_real, real_inner_smul_left,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hr]
    ring
  -- The upper bound at `((δ + r) λ Y) x + X y` and the lower bound at `((δ - r) λ Y) x - X y`
  -- combine to a quadratic in `λ` that is nonnegative everywhere.
  have hquad (lam : ℝ) : 0 ≤ X ^ 2 * Y ^ 2 * (δ ^ 2 - r ^ 2) * (lam * lam) +
      -2 * X * Y * c * lam + X ^ 2 * Y ^ 2 := by
    have h1 := hA.norm_sq_le (hsp ((δ + r) * lam * Y) X)
    have h2 := hA.le_norm_sq (hsp ((δ - r) * lam * Y) (-X))
    rw [hn, hAn] at h1 h2
    have h3 : 0 ≤ 2 * δ * (X ^ 2 * Y ^ 2 * (δ ^ 2 - r ^ 2) * (lam * lam) +
        -2 * X * Y * c * lam + X ^ 2 * Y ^ 2) := by linarith
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h3
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  have hc : c ^ 2 ≤ (δ ^ 2 - r ^ 2) * (X * Y) ^ 2 := by
    have hXY : 0 < (X * Y) ^ 2 := pow_pos (mul_pos hX hY) 2
    nlinarith
  calc |c| ≤ √((δ ^ 2 - r ^ 2) * (X * Y) ^ 2) := Real.abs_le_sqrt hc
    _ = √(δ ^ 2 - r ^ 2) * X * Y := by
      rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity), mul_assoc]

/-- The first step of the restricted isometry estimate of the leading block: with `u`, `w k`
and `r` as in `Matrix.HasRIP.abs_inner_le_sqrt`,
`‖A u‖² ≤ ‖A u‖ ‖A (u + ∑ₖ wₖ)‖ + √(δ² - r²) ‖u‖ ∑ₖ ‖wₖ‖`. -/
theorem sq_norm_le_add {κ : Type*} {t : ℕ} (hA : A.HasRIP (s + t) δ)
    {u : EuclideanSpace ℝ ι} {w : κ → EuclideanSpace ℝ ι} {K : Finset κ}
    (hu : hammingNorm (WithLp.ofLp u) ≤ s) (hw : ∀ k ∈ K, hammingNorm (WithLp.ofLp (w k)) ≤ t)
    (huw : ∀ k ∈ K, ⟪u, w k⟫ = 0) {r : ℝ}
    (hr : ‖toEuclideanLin A u‖ ^ 2 = (1 + r) * ‖u‖ ^ 2) :
    ‖toEuclideanLin A u‖ ^ 2 ≤ ‖toEuclideanLin A u‖ * ‖toEuclideanLin A (u + ∑ k ∈ K, w k)‖ +
      √(δ ^ 2 - r ^ 2) * ‖u‖ * ∑ k ∈ K, ‖w k‖ := by
  have hinner : ⟪toEuclideanLin A u, toEuclideanLin A (u + ∑ k ∈ K, w k)⟫ =
      ‖toEuclideanLin A u‖ ^ 2 + ∑ k ∈ K, ⟪toEuclideanLin A u, toEuclideanLin A (w k)⟫ := by
    simp only [map_add, map_sum, inner_add_right, inner_sum, real_inner_self_eq_norm_sq]
  have hb : ∑ k ∈ K, -(√(δ ^ 2 - r ^ 2) * ‖u‖ * ‖w k‖) ≤
      ∑ k ∈ K, ⟪toEuclideanLin A u, toEuclideanLin A (w k)⟫ :=
    Finset.sum_le_sum fun k hk ↦ (abs_le.1 (hA.abs_inner_le_sqrt hu (hw k hk) (huw k hk) hr)).1
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hb
  have := real_inner_le_norm (toEuclideanLin A u) (toEuclideanLin A (u + ∑ k ∈ K, w k))
  linarith

/-- **The restricted isometry estimate of the leading block** (Foucart–Rauhut, proof of
Thm 6.13). Let `A` have the restricted isometry property of order `s + t` with constant
`δ ≥ 0`, `u` be `s`-sparse, the `w k` be `t`-sparse and orthogonal to `u`, and
`∑ₖ ‖wₖ‖ ≤ c + ‖u‖ / 4`. Then
`(4 √(1 - δ²) - δ) ‖u‖ ≤ 4 δ c + 4 √(1 + δ) ‖A (u + ∑ₖ wₖ)‖`. -/
theorem mul_norm_le_of_sum_norm_le {κ : Type*} {t : ℕ} (hA : A.HasRIP (s + t) δ) (hδ : 0 ≤ δ)
    {u : EuclideanSpace ℝ ι} {w : κ → EuclideanSpace ℝ ι} {K : Finset κ}
    (hu : hammingNorm (WithLp.ofLp u) ≤ s) (hw : ∀ k ∈ K, hammingNorm (WithLp.ofLp (w k)) ≤ t)
    (huw : ∀ k ∈ K, ⟪u, w k⟫ = 0) {c : ℝ} (hc : ∑ k ∈ K, ‖w k‖ ≤ c + ‖u‖ / 4) :
    (4 * √(1 - δ ^ 2) - δ) * ‖u‖ ≤
      4 * δ * c + 4 * √(1 + δ) * ‖toEuclideanLin A (u + ∑ k ∈ K, w k)‖ := by
  set z := ‖toEuclideanLin A (u + ∑ k ∈ K, w k)‖
  set X := ∑ k ∈ K, ‖w k‖
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have hP := Real.sqrt_nonneg (1 + δ)
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0] at hc ⊢
    nlinarith
  rcases le_or_gt 1 δ with h1 | h1
  · rw [Real.sqrt_eq_zero'.2 (by nlinarith)]
    nlinarith
  set N := ‖u‖
  set r := ‖toEuclideanLin A u‖ ^ 2 / N ^ 2 - 1
  have hr : ‖toEuclideanLin A u‖ ^ 2 = (1 + r) * N ^ 2 := by
    simp only [r]; field_simp; ring
  have hlow : 1 - δ ≤ 1 + r := by
    have := hA.le_norm_sq (hu.trans (by omega))
    rw [hr] at this
    exact le_of_mul_le_mul_right this (by positivity)
  set q := √(1 + r)
  have hq2 : q ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
  have hq : 0 < q := Real.sqrt_pos.2 (by linarith)
  have hAu : ‖toEuclideanLin A u‖ = q * N := by
    rw [← Real.sqrt_sq (norm_nonneg (toEuclideanLin A u)), hr, Real.sqrt_mul (by linarith),
      Real.sqrt_sq h0.le]
  have hmain := hA.sq_norm_le_add hu hw huw hr
  rw [hAu] at hmain
  -- Divide by `‖u‖`: `q² ‖u‖ ≤ q z + √(δ² - r²) X`.
  have h2 : q ^ 2 * N ≤ q * z + √(δ ^ 2 - r ^ 2) * X :=
    le_of_mul_le_mul_left (by nlinarith) h0
  -- `√(δ² - r²) √(1 - δ²) ≤ q² δ`, since `(1 + r)² δ² - (δ² - r²)(1 - δ²) = (r + δ²)²`.
  have hDR : √(δ ^ 2 - r ^ 2) * √(1 - δ ^ 2) ≤ q ^ 2 * δ := by
    rw [← Real.sqrt_mul' _ (by nlinarith), hq2]
    calc √((δ ^ 2 - r ^ 2) * (1 - δ ^ 2)) ≤ √(((1 + r) * δ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (r + δ ^ 2)])
      _ = (1 + r) * δ := Real.sqrt_sq (mul_nonneg (by linarith) hδ)
  -- `√(1 - δ²) ≤ q √(1 + δ)`, since `1 - δ ≤ 1 + r`.
  have hRq : √(1 - δ ^ 2) ≤ q * √(1 + δ) := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have e1 := mul_le_mul_of_nonneg_left hRq (by positivity : 0 ≤ 4 * q * z)
  have e2 := mul_le_mul_of_nonneg_left hDR (by positivity : 0 ≤ 4 * X)
  have e3 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 4 * q ^ 2 * δ)
  have e4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * √(1 - δ ^ 2))
  have h4 : q ^ 2 * ((4 * √(1 - δ ^ 2) - δ) * N) ≤ q ^ 2 * (4 * δ * c + 4 * √(1 + δ) * z) := by
    nlinarith
  exact le_of_mul_le_mul_left h4 (by positivity)

open Finset EuclideanSpace in
/-- **The block estimate on a cone.** Let `A` have the restricted isometry property of order
`s + t` with constant `δ`, let `S` have at most `s` elements, and let `v` lie in the cone
`‖v_{Sᶜ}‖₁ ≤ L ‖v_S‖₁`. Then `(√(1 - δ) √t - L √s √(1 + δ)) ‖v‖ ≤ (√t + L √s) ‖A v‖`
(compare Foucart–Rauhut, proof of Thm 6.9, for kernel vectors). -/
theorem mul_norm_le_mul_norm_toEuclideanLin {A : Matrix m ι ℝ} {s t : ℕ} {δ : ℝ}
    (hA : A.HasRIP (s + t) δ) {S : Finset ι} (hS : #S ≤ s) {L : ℝ} {v : EuclideanSpace ℝ ι}
    (hv : v.restrictedL1Norm Sᶜ ≤ L * v.restrictedL1Norm S) :
    (√(1 - δ) * √(t : ℝ) - L * √(s : ℝ) * √(1 + δ)) * ‖v‖ ≤
      (√(t : ℝ) + L * √(s : ℝ)) * ‖toEuclideanLin A v‖ := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  -- A nonzero vector of the cone has `‖v_S‖₁ > 0`, so `L ≥ 0`.
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_left
    ((v.restrictedL1Norm_nonneg _).trans hv) (restrictedL1Norm_pos_of_compl_le hv0 hv)
  have hM : 0 ≤ L * √(s : ℝ) := by positivity
  have hP := Real.sqrt_nonneg (1 - δ)
  have hQ := Real.sqrt_nonneg (1 + δ)
  have hZ := norm_nonneg (toEuclideanLin A v)
  have hD := norm_nonneg v
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [CharP.cast_eq_zero, Real.sqrt_zero, mul_zero, zero_sub, zero_add]
    nlinarith [mul_nonneg (mul_nonneg hM hQ) hD, mul_nonneg hM hZ]
  obtain ⟨u, w, hdecomp, hsp0, hsp, hSu, hlater⟩ := v.exists_add_sum_eq_sparse S ht
  set V := ∑ k ∈ range (Fintype.card ι), ‖w k‖
  have hT : 0 < √(t : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 ht)
  -- `√t ∑ₖ ‖wₖ‖ ≤ ‖v_{Sᶜ}‖₁ ≤ L ‖v_S‖₁ ≤ L √s ‖u‖`.
  have hVU : √(t : ℝ) * V ≤ L * √(s : ℝ) * ‖u‖ := by
    have h1 := v.restrictedL1Norm_le_sqrt_card_mul_norm_toLp_indicator S
    have h2 : √(#S : ℝ) ≤ √(s : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hS)
    calc √(t : ℝ) * V ≤ L * v.restrictedL1Norm S := hlater.trans hv
      _ ≤ L * (√(s : ℝ) * ‖u‖) := by
          gcongr
          exact h1.trans (mul_le_mul h2 hSu (norm_nonneg _) (Real.sqrt_nonneg _))
      _ = L * √(s : ℝ) * ‖u‖ := by ring
  -- `‖v‖ ≤ ‖u‖ + ∑ₖ ‖wₖ‖`.
  have hnorm : ‖v‖ ≤ ‖u‖ + V := by
    conv_lhs => rw [← hdecomp]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  -- Restricted isometry on the blocks: `√(1 - δ) ‖u‖ ≤ ‖A v‖ + √(1 + δ) ∑ₖ ‖wₖ‖`.
  have hAv : √(1 - δ) * ‖u‖ ≤ ‖toEuclideanLin A v‖ + √(1 + δ) * V := by
    have h : toEuclideanLin A u =
        toEuclideanLin A v - ∑ k ∈ range (Fintype.card ι), toEuclideanLin A (w k) := by
      rw [← hdecomp, map_add, map_sum, add_sub_cancel_right]
    refine (hA.sqrt_one_sub_mul_norm_le (hsp0.trans (by omega))).trans ?_
    rw [h, mul_sum]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_sum
      fun k _ ↦ hA.norm_le_sqrt_one_add_mul ((hsp k).trans (by omega)))))
  -- Combine: when the coefficient of `‖v‖` is positive, the right side minus the left side is
  -- at least `(√(1 - δ) + √(1 + δ)) (L √s ‖u‖ - √t ∑ₖ ‖wₖ‖) ≥ 0`.
  rcases le_or_gt (√(1 - δ) * √(t : ℝ) - L * √(s : ℝ) * √(1 + δ)) 0 with hc | hc
  · nlinarith [mul_nonneg (add_nonneg hT.le hM) hZ]
  nlinarith [mul_le_mul_of_nonneg_left hnorm hc.le,
    mul_le_mul_of_nonneg_left hAv (add_nonneg hT.le hM),
    mul_nonneg (add_nonneg hP hQ) (sub_nonneg.2 hVU)]

end HasRIP

/-- For `x` vanishing off `T`, `‖A x‖²` differs from `‖x‖²` by at most `‖A_Tᵀ A_T - 1‖ ‖x‖²`, where
`A_T` is the column submatrix of `A` on `T` and the norm is the Euclidean operator norm. -/
theorem abs_norm_toEuclideanLin_sq_sub_norm_sq_le (A : Matrix m ι ℝ) (T : Finset ι)
    {x : EuclideanSpace ℝ ι} (hx : ∀ j ∉ T, x j = 0) :
    |‖toEuclideanLin A x‖ ^ 2 - ‖x‖ ^ 2| ≤
      ‖(A.submatrix id (Subtype.val : T → ι))ᵀ * A.submatrix id (Subtype.val : T → ι) - 1‖ *
        ‖x‖ ^ 2 := by
  classical
  set B := A.submatrix id (Subtype.val : T → ι)
  let f : T ↪ ι := Function.Embedding.subtype _
  set z : EuclideanSpace ℝ T := WithLp.toLp 2 fun j ↦ x j
  have hxz : LinearIsometry.piLpExtendByZero 2 ℝ ℝ f z = x := by
    ext j
    by_cases hj : j ∈ T
    · obtain ⟨i, rfl⟩ : ∃ i : T, f i = j := ⟨⟨j, hj⟩, rfl⟩
      rw [LinearIsometry.piLpExtendByZero_apply_apply]
      simp only [z, f, Function.Embedding.coe_subtype]
    · rw [LinearIsometry.piLpExtendByZero_apply_eq_zero (by simpa [f] using hj), hx j hj]
  have hgram : (Aᴴ * A - 1).submatrix f f = Bᴴ * B - 1 := by
    simpa only [B, f, Function.Embedding.coe_subtype] using
      submatrix_conjTranspose_mul_self_sub_one A f
  rw [norm_toEuclideanLin_sq_sub_norm_sq, ← hxz,
    inner_toEuclideanLin_piLpExtendByZero, hgram, LinearIsometry.norm_map]
  simpa only [conjTranspose_eq_transpose_of_trivial, l2_opNorm_def, LinearEquiv.trans_apply] using
    (Bᴴ * B - 1).toEuclideanLin.toContinuousLinearMap.abs_re_inner_map_self_le_opNorm z

/-- If the Gram matrix `A_Tᵀ A_T` of every column submatrix on at most `s` columns is within `δ`
of the identity in the Euclidean operator norm, then `A` has the restricted isometry property of
order `s` with constant `δ` (Foucart–Rauhut, §6.1). -/
theorem hasRIP_of_forall_norm_transpose_mul_sub_one_le {A : Matrix m ι ℝ} {s : ℕ} {δ : ℝ}
    (h : ∀ T : Finset ι, T.card ≤ s →
      ‖(A.submatrix id (Subtype.val : T → ι))ᵀ * A.submatrix id (Subtype.val : T → ι) - 1‖ ≤ δ) :
    A.HasRIP s δ := by
  intro x hx
  -- The support `T` of `x` has `hammingNorm x` elements, and `x` vanishes off it.
  set T : Finset ι := {j | x j ≠ 0}
  have hT := h T (by simpa [hammingNorm, T] using hx)
  have hle := (A.abs_norm_toEuclideanLin_sq_sub_norm_sq_le T
    (x := x) fun j hj ↦ by simpa [T] using hj).trans (mul_le_mul_of_nonneg_right hT (sq_nonneg _))
  rw [abs_le] at hle
  constructor <;> linarith [hle.1, hle.2]

/-- The rescaled form of `hasRIP_of_forall_norm_transpose_mul_sub_one_le`: if `c > 0` and
`‖A_Tᵀ A_T - c • 1‖ ≤ δ c` for every set `T` of at most `s` columns, then `c^{-1/2} A` has the
restricted isometry property of order `s` with constant `δ`. -/
theorem hasRIP_inv_sqrt_smul_of_forall_norm_transpose_mul_sub_smul_one_le {A : Matrix m ι ℝ}
    {c : ℝ} (hc : 0 < c) {s : ℕ} {δ : ℝ}
    (h : ∀ T : Finset ι, T.card ≤ s →
      ‖(A.submatrix id (Subtype.val : T → ι))ᵀ * A.submatrix id (Subtype.val : T → ι) - c • 1‖ ≤
        δ * c) :
    ((√c)⁻¹ • A).HasRIP s δ := by
  refine hasRIP_of_forall_norm_transpose_mul_sub_one_le fun T hT ↦ ?_
  set B := A.submatrix id (Subtype.val : T → ι)
  -- The Gram matrix of the rescaled submatrix is `c⁻¹ Bᵀ B`.
  have hgram : (((√c)⁻¹ • A).submatrix id (Subtype.val : T → ι))ᵀ *
      ((√c)⁻¹ • A).submatrix id (Subtype.val : T → ι) - 1 = c⁻¹ • (Bᵀ * B - c • 1) := by
    have hsq : (√c)⁻¹ * (√c)⁻¹ = c⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hc.le]
    simp [B, submatrix_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, hsq,
      hc.ne']
  rw [hgram, norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc, mul_comm]
  exact h T hT

/-! ### Restricted isometry constants -/

/-- The deviation `‖A_Sᵀ A_S - 1‖₊` of the Gram matrix of the columns of `A` in `S` from the
identity, in the Euclidean operator norm; `A_S` is the column submatrix of `A` on `S`. -/
def restrictedGramDeviation (A : Matrix m ι ℝ) (S : Finset ι) : ℝ≥0 :=
  ‖(A.submatrix id (Subtype.val : S → ι))ᵀ * A.submatrix id (Subtype.val : S → ι) - 1‖₊

omit [Fintype ι] in
/-- The defining formula of `Matrix.restrictedGramDeviation`. -/
theorem restrictedGramDeviation_def (A : Matrix m ι ℝ) (S : Finset ι) :
    A.restrictedGramDeviation S =
      ‖(A.submatrix id (Subtype.val : S → ι))ᵀ * A.submatrix id (Subtype.val : S → ι) - 1‖₊ :=
  (rfl)

omit [Fintype ι] in
/-- The Gram deviation as a real number is the operator norm `‖A_Sᵀ A_S - 1‖`. -/
theorem coe_restrictedGramDeviation (A : Matrix m ι ℝ) (S : Finset ι) :
    (A.restrictedGramDeviation S : ℝ) =
      ‖(A.submatrix id (Subtype.val : S → ι))ᵀ * A.submatrix id (Subtype.val : S → ι) - 1‖ := by
  rw [restrictedGramDeviation_def, coe_nnNorm]

/-- The **restricted isometry constant** `δₛ` of `A`: the largest Gram deviation
`‖A_Sᵀ A_S - 1‖` over the sets `S` of at most `s` columns (Foucart–Rauhut, (6.2)). -/
def restrictedIsometryConstant (A : Matrix m ι ℝ) (s : ℕ) : ℝ :=
  (((Finset.univ : Finset (Finset ι)).filter fun S ↦ S.card ≤ s).sup
    (restrictedGramDeviation A) : ℝ≥0)

/-- The defining formula of `Matrix.restrictedIsometryConstant`. -/
theorem restrictedIsometryConstant_def (A : Matrix m ι ℝ) (s : ℕ) :
    A.restrictedIsometryConstant s =
      (((Finset.univ : Finset (Finset ι)).filter fun S ↦ S.card ≤ s).sup
        (restrictedGramDeviation A) : ℝ≥0) :=
  (rfl)

/-- The restricted isometry constants are nonnegative. -/
theorem restrictedIsometryConstant_nonneg (A : Matrix m ι ℝ) (s : ℕ) :
    0 ≤ A.restrictedIsometryConstant s := by
  rw [restrictedIsometryConstant_def]
  exact NNReal.coe_nonneg _

/-- The restricted isometry constant of order `s` is at most `δ` exactly when the Gram deviation
of every set of at most `s` columns is at most `δ`. For `δ < 0` both sides fail, at the empty
set of columns. -/
theorem restrictedIsometryConstant_le_iff {A : Matrix m ι ℝ} {s : ℕ} {δ : ℝ} :
    A.restrictedIsometryConstant s ≤ δ ↔
      ∀ S : Finset ι, S.card ≤ s → (A.restrictedGramDeviation S : ℝ) ≤ δ := by
  rcases lt_or_ge δ 0 with hδ | hδ
  · exact ⟨fun h ↦ absurd ((A.restrictedIsometryConstant_nonneg s).trans h) hδ.not_ge,
      fun h ↦ absurd ((NNReal.coe_nonneg _).trans
        (h ∅ (Finset.card_empty.trans_le (Nat.zero_le s)))) hδ.not_ge⟩
  · lift δ to ℝ≥0 using hδ
    simp only [restrictedIsometryConstant_def, NNReal.coe_le_coe, Finset.sup_le_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]

/-- The Gram deviation of a set of at most `s` columns is at most the restricted isometry
constant of order `s`. -/
theorem restrictedGramDeviation_le_restrictedIsometryConstant (A : Matrix m ι ℝ) {s : ℕ}
    {S : Finset ι} (hS : S.card ≤ s) :
    (A.restrictedGramDeviation S : ℝ) ≤ A.restrictedIsometryConstant s :=
  restrictedIsometryConstant_le_iff.mp le_rfl S hS

/-- The restricted isometry constants are nondecreasing in the order. -/
theorem restrictedIsometryConstant_mono (A : Matrix m ι ℝ) {s t : ℕ} (h : s ≤ t) :
    A.restrictedIsometryConstant s ≤ A.restrictedIsometryConstant t :=
  restrictedIsometryConstant_le_iff.mpr fun _ hS ↦
    A.restrictedGramDeviation_le_restrictedIsometryConstant (hS.trans h)

/-- Under the restricted isometry property of order `s` with a constant `δ ≥ 0`, the Gram matrix
of every set of at most `s` columns is within `δ` of the identity in the Euclidean operator norm. -/
theorem HasRIP.restrictedGramDeviation_le {A : Matrix m ι ℝ} {s : ℕ} {δ : ℝ}
    (hA : A.HasRIP s δ) (hδ : 0 ≤ δ) {S : Finset ι} (hS : S.card ≤ s) :
    (A.restrictedGramDeviation S : ℝ) ≤ δ := by
  classical
  -- The quadratic form of `A_Sᵀ A_S - 1` at `z` is `‖A x‖² - ‖x‖²` for the
  -- `s`-sparse extension `x` of `z` by zero.
  rw [coe_restrictedGramDeviation, ← conjTranspose_eq_transpose_of_trivial]
  set B := A.submatrix id (Subtype.val : S → ι)
  have hherm : (Bᴴ * B - 1).IsHermitian :=
    (isHermitian_conjTranspose_mul_self B).sub isHermitian_one
  refine hherm.l2_opNorm_le_of_forall_abs_re_inner_le hδ fun z ↦ ?_
  let f : S ↪ ι := Function.Embedding.subtype _
  set x : EuclideanSpace ℝ ι := LinearIsometry.piLpExtendByZero 2 ℝ ℝ f z with hx
  -- The extension `x` of `z` by zero vanishes off `S`, so it is `s`-sparse.
  have hsparse : hammingNorm (WithLp.ofLp x) ≤ s := by
    refine le_trans ?_ hS
    rw [TauCeti.hammingNorm_eq_ncard_support, ← Set.ncard_coe_finset S]
    refine Set.ncard_le_ncard (fun j hj ↦ ?_) S.finite_toSet
    by_contra hjS
    exact hj (LinearIsometry.piLpExtendByZero_apply_eq_zero (by simpa [f] using hjS) z)
  have hgram : (Aᴴ * A - 1).submatrix f f = Bᴴ * B - 1 := by
    simpa only [B, f, Function.Embedding.coe_subtype] using
      submatrix_conjTranspose_mul_self_sub_one A f
  have hnorm : ‖x‖ = ‖z‖ := LinearIsometry.norm_map _ z
  have h := hA x hsparse
  rw [← hgram, ← inner_toEuclideanLin_piLpExtendByZero, ← hx,
    ← norm_toEuclideanLin_sq_sub_norm_sq, ← hnorm, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- Every matrix has the restricted isometry property of order `s` with its restricted isometry
constant `δₛ`. -/
theorem hasRIP_restrictedIsometryConstant (A : Matrix m ι ℝ) (s : ℕ) :
    A.HasRIP s (A.restrictedIsometryConstant s) :=
  hasRIP_of_forall_norm_transpose_mul_sub_one_le fun T hT ↦
    A.coe_restrictedGramDeviation T ▸ A.restrictedGramDeviation_le_restrictedIsometryConstant hT

/-- For `δ ≥ 0`, the restricted isometry property of order `s` with constant `δ` holds exactly
when the restricted isometry constant `δₛ` is at most `δ` (Foucart–Rauhut, (6.2)). -/
theorem hasRIP_iff_restrictedIsometryConstant_le {A : Matrix m ι ℝ} {s : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) : A.HasRIP s δ ↔ A.restrictedIsometryConstant s ≤ δ :=
  ⟨fun hA ↦ restrictedIsometryConstant_le_iff.mpr fun _ hS ↦
      hA.restrictedGramDeviation_le hδ hS,
    fun h ↦ (A.hasRIP_restrictedIsometryConstant s).mono le_rfl h⟩

/-- The restricted isometry constant of order `0` is `0`: only the zero vector is `0`-sparse. -/
@[simp]
theorem restrictedIsometryConstant_zero (A : Matrix m ι ℝ) :
    A.restrictedIsometryConstant 0 = 0 :=
  le_antisymm ((hasRIP_iff_restrictedIsometryConstant_le le_rfl).mp fun x hx ↦ by
    have hx0 : x = 0 := by simpa using hx
    simp [hx0]) (A.restrictedIsometryConstant_nonneg 0)

/-- **Near-orthogonality of disjointly supported sparse vectors** (Foucart–Rauhut, Prop 6.3): if
`u` is `s`-sparse, `v` is `t`-sparse and their supports are disjoint, then
`|⟪A u, A v⟫| ≤ δₛ₊ₜ ‖u‖ ‖v‖`. -/
theorem abs_inner_le_restrictedIsometryConstant {A : Matrix m ι ℝ} {s t : ℕ}
    (u v : EuclideanSpace ℝ ι) (hu : hammingNorm (WithLp.ofLp u) ≤ s)
    (hv : hammingNorm (WithLp.ofLp v) ≤ t) (huv : ∀ j, u j = 0 ∨ v j = 0) :
    |⟪toEuclideanLin A u, toEuclideanLin A v⟫| ≤
      A.restrictedIsometryConstant (s + t) * ‖u‖ * ‖v‖ := by
  refine (A.hasRIP_restrictedIsometryConstant (s + t)).abs_inner_le hu hv ?_
  rw [PiLp.inner_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rcases huv j with h | h <;> simp [h]

/-! ### Restricted isometry constants from coherence -/

/-- The coherence `μ = max_{j ≠ k} |⟪a_j, a_k⟫|` is at most the restricted isometry constant
`δₛ` of every order `s ≥ 2`. The columns need not be normalized. -/
theorem coherence_le_restrictedIsometryConstant (A : Matrix m ι ℝ) {s : ℕ} (hs : 2 ≤ s) :
    A.coherence ≤ A.restrictedIsometryConstant s := by
  refine (A.coherence_le_iff (A.restrictedIsometryConstant_nonneg s)).mpr fun j k hjk ↦ ?_
  -- Near-orthogonality of the disjointly supported `1`-sparse vectors `e_j` and `e_k`, whose
  -- images are the columns `a_j` and `a_k`.
  have h := abs_inner_le_restrictedIsometryConstant (A := A) (s := 1) (t := 1)
    (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
    (TauCeti.hammingNorm_single_le_one j 1) (TauCeti.hammingNorm_single_le_one k 1)
    fun l ↦ by
      by_cases hl : l = j
      · subst hl
        exact Or.inr (by simp [hjk])
      · exact Or.inl (by simp [hl])
  simp only [toEuclideanLin_apply_single, PiLp.norm_single, norm_one, mul_one] at h
  rw [Real.norm_eq_abs]
  exact h.trans (A.restrictedIsometryConstant_mono hs)

/-- If the columns of `A` in `S` are unit vectors and `|S| ≤ s`, then the Gram deviation
`‖A_Sᵀ A_S - 1‖` is at most the `ℓ¹`-coherence function `μ₁(s - 1)`. -/
theorem restrictedGramDeviation_le_coherenceFunction {A : Matrix m ι ℝ} {s : ℕ} {S : Finset ι}
    (hcol : ∀ j ∈ S, ‖A.designCol j‖ = 1) (hS : S.card ≤ s) :
    (A.restrictedGramDeviation S : ℝ) ≤ A.coherenceFunction (s - 1) := by
  -- `A_Sᵀ A_S - 1` is symmetric with zero diagonal, and its row for `j ∈ S` consists of the
  -- inner products of `a_j` with the at most `s - 1` other columns in `S`; a symmetric matrix
  -- has operator norm at most its largest absolute row sum (Gershgorin).
  rw [coe_restrictedGramDeviation]
  set B := A.submatrix id (Subtype.val : S → ι)
  -- The Gram matrix of the columns in `S` has the inner products of the columns as entries.
  have hgram (j k : S) : (Bᵀ * B) j k = ⟪A.designCol j, A.designCol k⟫ := by
    rw [designCol_def, designCol_def, ← conjTranspose_eq_transpose_of_trivial]
    exact (inner_matrix_col_col B B j k).symm
  have hentry (j k : S) :
      ‖(Bᵀ * B - 1 : Matrix S S ℝ) j k‖ =
        if (j : ι) = k then 0 else ‖⟪A.designCol j, A.designCol k⟫‖ := by
    rw [Matrix.sub_apply, hgram, Matrix.one_apply]
    split_ifs with h₁ h₂ h₂
    · rw [h₁, real_inner_self_eq_norm_sq, hcol k k.property]
      simp
    · exact absurd (congrArg Subtype.val h₁) h₂
    · exact absurd (Subtype.ext h₂) h₁
    · rw [sub_zero]
  have hherm : (Bᵀ * B - 1).IsHermitian := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (isHermitian_conjTranspose_mul_self B).sub isHermitian_one
  refine hherm.l2_opNorm_le_of_row_sum_le (A.coherenceFunction_nonneg _) fun j ↦ ?_
  have hj : (j : ι) ∈ S := j.property
  calc
    ∑ k, ‖(Bᵀ * B - 1 : Matrix S S ℝ) j k‖ =
        ∑ k ∈ S, if (j : ι) = k then 0 else ‖⟪A.designCol j, A.designCol k⟫‖ := by
      simp_rw [hentry]
      exact Finset.sum_coe_sort S
        fun k ↦ if (j : ι) = k then 0 else ‖⟪A.designCol j, A.designCol k⟫‖
    _ = ∑ k ∈ S.erase j, ‖⟪A.designCol j, A.designCol k⟫‖ := by
      rw [← Finset.sum_erase_add S _ hj]
      simp only [↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.ne_of_mem_erase hk).symm]
    _ ≤ A.coherenceFunction (s - 1) :=
      A.sum_norm_inner_designCol_le_coherenceFunction (Finset.notMem_erase _ _)
        (by rw [Finset.card_erase_of_mem hj]; omega)

/-- For unit columns, the restricted isometry constant is bounded by the `ℓ¹`-coherence
function: `δₛ ≤ μ₁(s - 1)` (Foucart–Rauhut, Thm 5.3 and Prop 6.2). -/
theorem restrictedIsometryConstant_le_coherenceFunction {A : Matrix m ι ℝ}
    (hcol : ∀ j, ‖A.designCol j‖ = 1) (s : ℕ) :
    A.restrictedIsometryConstant s ≤ A.coherenceFunction (s - 1) :=
  restrictedIsometryConstant_le_iff.mpr fun _ hS ↦
    restrictedGramDeviation_le_coherenceFunction (fun j _ ↦ hcol j) hS

/-- For unit columns, `A` has the restricted isometry property of order `s` with constant
`μ₁(s - 1)`: `(1 - μ₁(s - 1)) ‖x‖² ≤ ‖A x‖² ≤ (1 + μ₁(s - 1)) ‖x‖²` for every `s`-sparse `x`
(Foucart–Rauhut, Thm 5.3). -/
theorem hasRIP_coherenceFunction {A : Matrix m ι ℝ} (hcol : ∀ j, ‖A.designCol j‖ = 1) (s : ℕ) :
    A.HasRIP s (A.coherenceFunction (s - 1)) :=
  (A.hasRIP_restrictedIsometryConstant s).mono le_rfl
    (restrictedIsometryConstant_le_coherenceFunction hcol s)

/-- For unit columns, the restricted isometry constant of order `1` vanishes: `δ₁ = 0`. -/
theorem restrictedIsometryConstant_one_eq_zero {A : Matrix m ι ℝ}
    (hcol : ∀ j, ‖A.designCol j‖ = 1) : A.restrictedIsometryConstant 1 = 0 :=
  le_antisymm (by simpa using restrictedIsometryConstant_le_coherenceFunction hcol 1)
    (A.restrictedIsometryConstant_nonneg 1)

/-- For unit columns, `δ₂ = μ`: the restricted isometry constant of order `2` is the coherence
(Foucart–Rauhut, Prop 6.2). -/
theorem restrictedIsometryConstant_two_eq_coherence {A : Matrix m ι ℝ}
    (hcol : ∀ j, ‖A.designCol j‖ = 1) : A.restrictedIsometryConstant 2 = A.coherence :=
  le_antisymm (by simpa using restrictedIsometryConstant_le_coherenceFunction hcol 2)
    (A.coherence_le_restrictedIsometryConstant le_rfl)

end Matrix
