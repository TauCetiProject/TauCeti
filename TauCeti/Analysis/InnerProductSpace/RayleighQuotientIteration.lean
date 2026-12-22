/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.InverseIteration
public import TauCeti.Analysis.InnerProductSpace.Spectral.RayleighQuotient
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Local cubic convergence of Rayleigh quotient iteration

Rayleigh quotient iteration is shifted inverse iteration in which the shift is the Rayleigh
quotient of the current vector: starting from `x₀`, it sets
`x_{k+1} = (T - T.rayleigh x_k)⁻¹ x_k`. The inverse is Mathlib's `Ring.inverse`, so that
`x_{k+1} = 0` when the shift is an eigenvalue; the iterates are not normalized, which changes
neither the shifts (`ContinuousLinearMap.rayleigh_apply_smul`) nor the angles with an eigenspace
(`ContinuousLinearMap.tanToEigenspace_apply_smul`).

Let `T` have an orthonormal basis `b` of eigenvectors, `T (b i) = d i • b i`, let `P` be the
orthogonal projection onto the eigenspace of `λ`, and measure the angle between `x` and that
eigenspace by its tangent `t(x) = ‖x - P x‖ / ‖P x‖` (`ContinuousLinearMap.tanToEigenspace`).
Suppose that every eigenvalue `d i ≠ λ` lies within `c` of `λ` and at distance at least `δ` from
`λ`, and that the starting vector satisfies `2 c ‖x₀ - P x₀‖² < δ ‖P x₀‖²`, that is
`2 c t(x₀)² < δ`. Then the tangents `t_k` of the iterates satisfy

  `t_{k+1} ≤ (2 c / δ) t_k³`,

and they tend to `0`, at least as fast as `qᵏ t₀` with `q = 2 c t₀² / δ < 1`. The eigenvalue `λ`
may be multiple: the tangents measure the angle to its whole eigenspace. Inside the basin an
iterate can still be `0`, when a shift equals an eigenvalue exactly; no angle is defined there,
and the bounds hold for it only through the convention `t(0) = 0`.

One step combines two earlier bounds. With `σ` the Rayleigh quotient of `x`, its quadratic
accuracy (`ContinuousLinearMap.sq_norm_mul_norm_rayleigh_sub_le`) gives `‖σ - λ‖ ≤ c t(x)²`,
which is less than `δ / 2` inside the basin; the bound for one step of shifted inverse iteration
(`ContinuousLinearMap.sub_mul_norm_starProjection_mul_norm_inverse_apply_sub_le`) then multiplies
the tangent by at most `‖λ - σ‖ / (δ - ‖λ - σ‖) ≤ (2 c / δ) t(x)²`.

For `T = diag(0, 1)`, `λ = 0` and `c = δ = 1`, one step maps the tangent `t` to exactly `t³`;
from `x₀ = (1, 1/2)` the tangents are `1/2, 1/8, 1/512, …`.

## Main definitions

* `ContinuousLinearMap.rqiSeq`: the sequence of Rayleigh quotient iterates.
* `ContinuousLinearMap.tanToEigenspace`: the tangent `‖x - P x‖ / ‖P x‖` of the angle between `x`
  and the eigenspace of `λ`, with the value `0` when `P x = 0`.

## Main statements

* `ContinuousLinearMap.norm_rayleigh_sub_le_mul_tanToEigenspace_sq`: the error of the Rayleigh
  quotient is at most `c t²`.
* `ContinuousLinearMap.tanToEigenspace_rqiSeq_succ_le`: the local cubic bound
  `t_{k+1} ≤ (2 c / δ) t_k³`.
* `ContinuousLinearMap.tanToEigenspace_rqiSeq_le`: the geometric bound
  `t_k ≤ (2 c t₀² / δ)ᵏ t₀`.
* `ContinuousLinearMap.tendsto_tanToEigenspace_rqiSeq`: the tangents tend to `0`.

## References

* Peter Arbenz, *Lecture Notes on Solving Large Scale Eigenvalue Problems*, ETH Zürich (2016),
  Theorem 7.14 and its proof, pp. 141–142, for the cubic rate for Hermitian matrices under the
  assumption that the iterates converge to an eigenvector.
* Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd edition, SIAM (2011),
  p. 90, recalling the cubic convergence of Rayleigh quotient iteration after Parlett.
-/

public section

open Filter Module.End Topology

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The Rayleigh quotient iterates of `T` from `x₀`, left unnormalized: `x 0 = x₀` and
`x (k + 1) = (T - T.rayleigh (x k))⁻¹ (x k)`, with Mathlib's `Ring.inverse`, so that
`x (k + 1) = 0` when the shift `T.rayleigh (x k)` is an eigenvalue of `T`. -/
noncomputable def rqiSeq (T : E →L[𝕜] E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => Ring.inverse (T - T.rayleigh (rqiSeq T x₀ k) • 1) (rqiSeq T x₀ k)

/-- The tangent `‖x - P x‖ / ‖P x‖` of the angle between `x` and the eigenspace of `T` for `lam`,
where `P` is the orthogonal projection onto that eigenspace; it is `0` when `P x = 0`. -/
noncomputable def tanToEigenspace (T : E →L[𝕜] E) (lam : 𝕜)
    [(eigenspace (T : E →ₗ[𝕜] E) lam).HasOrthogonalProjection] (x : E) : ℝ :=
  ‖x - (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖ /
    ‖(eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖

variable (T : E →L[𝕜] E)

@[simp]
theorem rqiSeq_zero (x₀ : E) : T.rqiSeq x₀ 0 = x₀ :=
  (rfl)

theorem rqiSeq_succ (x₀ : E) (k : ℕ) :
    T.rqiSeq x₀ (k + 1) = Ring.inverse (T - T.rayleigh (T.rqiSeq x₀ k) • 1) (T.rqiSeq x₀ k) :=
  (rfl)

/-- The iterates from `0` all vanish. -/
@[simp]
theorem rqiSeq_zero_left (k : ℕ) : T.rqiSeq 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rqiSeq_succ, ih, map_zero]

section Tangent

variable (lam : 𝕜) [(eigenspace (T : E →ₗ[𝕜] E) lam).HasOrthogonalProjection]

theorem tanToEigenspace_def (x : E) :
    T.tanToEigenspace lam x = ‖x - (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖ /
      ‖(eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖ :=
  (rfl)

theorem tanToEigenspace_nonneg (x : E) : 0 ≤ T.tanToEigenspace lam x := by
  rw [tanToEigenspace_def]
  positivity

@[simp]
theorem tanToEigenspace_apply_zero : T.tanToEigenspace lam 0 = 0 := by
  simp [tanToEigenspace_def]

/-- A vector whose projection onto the eigenspace vanishes has tangent `0`, by convention. -/
theorem tanToEigenspace_of_starProjection_eq_zero {x : E}
    (hx : (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x = 0) :
    T.tanToEigenspace lam x = 0 := by
  rw [tanToEigenspace_def, hx, norm_zero, div_zero]

/-- The tangent vanishes exactly for the vectors of the eigenspace, where the angle is `0`, and
for the vectors whose projection onto the eigenspace vanishes, by convention. -/
theorem tanToEigenspace_eq_zero_iff {x : E} :
    T.tanToEigenspace lam x = 0 ↔
      x ∈ eigenspace (T : E →ₗ[𝕜] E) lam ∨
        (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x = 0 := by
  rw [tanToEigenspace_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero, eq_comm,
    Submodule.starProjection_eq_self_iff]

/-- A vector of the eigenspace makes the angle `0` with it. -/
theorem tanToEigenspace_of_mem_eigenspace {x : E} (hx : x ∈ eigenspace (T : E →ₗ[𝕜] E) lam) :
    T.tanToEigenspace lam x = 0 := by
  rw [tanToEigenspace_def, Submodule.starProjection_eq_self_iff.2 hx, sub_self, norm_zero,
    zero_div]

/-- The tangent of the angle with an eigenspace is invariant under nonzero scaling. -/
theorem tanToEigenspace_apply_smul (x : E) {a : 𝕜} (ha : a ≠ 0) :
    T.tanToEigenspace lam (a • x) = T.tanToEigenspace lam x := by
  rw [tanToEigenspace_def, tanToEigenspace_def, map_smul, ← smul_sub, norm_smul, norm_smul,
    mul_div_mul_left _ _ (norm_ne_zero_iff.2 ha)]

/-- Multiplying the tangent back by `‖P x‖` recovers `‖x - P x‖` when `P x ≠ 0`. -/
theorem norm_starProjection_mul_tanToEigenspace {x : E}
    (hx : (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x ≠ 0) :
    ‖(eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖ * T.tanToEigenspace lam x =
      ‖x - (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖ := by
  rw [tanToEigenspace_def, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hx)]

end Tangent

section Iteration

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 E) (d : ι → 𝕜)
  (hbd : ∀ i, T (b i) = d i • b i) {lam : 𝕜} {c δ : ℝ}
  [(eigenspace (T : E →ₗ[𝕜] E) lam).HasOrthogonalProjection]

include hbd in
/-- If every eigenvalue `d i ≠ λ` lies within a negative `c` of `λ`, there is no such eigenvalue,
so every vector lies in the eigenspace of `λ` and makes the angle `0` with it. -/
private theorem tanToEigenspace_eq_zero_of_neg (hc : ∀ i, d i ≠ lam → ‖d i - lam‖ ≤ c)
    (hc0 : c < 0) (x : E) : T.tanToEigenspace lam x = 0 := by
  have h0 : 0 ≤ c * ‖x - (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖ ^ 2 :=
    (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans
      (T.sq_norm_mul_norm_rayleigh_sub_le b d hbd hc x)
  have hz : ‖x - (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖ ^ 2 = 0 :=
    (nonpos_of_mul_nonneg_right h0 hc0).antisymm (sq_nonneg _)
  rw [tanToEigenspace_def, pow_eq_zero_iff two_ne_zero |>.1 hz, zero_div]

/-- In the basin `2 c ‖x - P x‖² < δ ‖P x‖²` with `0 ≤ c`, the projection `P x` is nonzero and
the tangent `t` of the angle between `x` and the eigenspace satisfies `2 c t² < δ`. -/
private theorem pos_and_lt_of_basin (hc0 : 0 ≤ c) {x : E}
    (hx : 2 * c * ‖x - (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖ ^ 2 <
      δ * ‖(eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖ ^ 2) :
    0 < ‖(eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖ ∧
      2 * c * T.tanToEigenspace lam x ^ 2 < δ := by
  set P := (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection
  have hp : 0 < ‖P x‖ := by
    refine (norm_nonneg _).lt_of_ne fun h ↦ ?_
    rw [← h] at hx
    nlinarith [norm_nonneg (x - P x)]
  refine ⟨hp, lt_of_mul_lt_mul_left (a := ‖P x‖ ^ 2) ?_ (by positivity)⟩
  rw [← T.norm_starProjection_mul_tanToEigenspace lam (norm_pos_iff.1 hp)] at hx
  linarith

include hbd in
/-- **The Rayleigh quotient error in terms of the tangent.** Let `T` have an orthonormal
eigenbasis `(b, d)` and let every eigenvalue `d i ≠ λ` lie within `c` of `λ`. If the projection
`P x` of `x` onto the eigenspace of `λ` is nonzero, then `‖T.rayleigh x - λ‖ ≤ c t²`, where `t` is
the tangent of the angle between `x` and the eigenspace. -/
theorem norm_rayleigh_sub_le_mul_tanToEigenspace_sq (hc : ∀ i, d i ≠ lam → ‖d i - lam‖ ≤ c)
    {x : E} (hx : (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x ≠ 0) :
    ‖T.rayleigh x - lam‖ ≤ c * T.tanToEigenspace lam x ^ 2 := by
  set P := (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection
  have h := T.sq_norm_mul_norm_rayleigh_sub_le b d hbd hc x
  -- Pythagoras: `‖P x‖² ≤ ‖x‖²`, and `‖x - P x‖ = ‖P x‖ t`.
  have hnorm := (eigenspace (T : E →ₗ[𝕜] E) lam).norm_sq_eq_add_norm_sq_starProjection x
  rw [Submodule.starProjection_orthogonal_val] at hnorm
  rw [← T.norm_starProjection_mul_tanToEigenspace lam hx] at h hnorm
  refine le_of_mul_le_mul_left (a := ‖P x‖ ^ 2) ?_ (by positivity)
  nlinarith [norm_nonneg (T.rayleigh x - lam), sq_nonneg (‖P x‖ * T.tanToEigenspace lam x)]

include hbd in
/-- One step of Rayleigh quotient iteration from a vector `x` in the basin
`2 c ‖x - P x‖² < δ ‖P x‖²`: the tangent satisfies the cubic bound, and the next iterate is `0` or
again lies in the basin. -/
private theorem rqi_step (hc : ∀ i, d i ≠ lam → ‖d i - lam‖ ≤ c)
    (hδ : ∀ i, d i ≠ lam → δ ≤ ‖d i - lam‖) (hc0 : 0 ≤ c) {x : E}
    (hx : 2 * c * ‖x - (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖ ^ 2 <
      δ * ‖(eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖ ^ 2) :
    T.tanToEigenspace lam (Ring.inverse (T - T.rayleigh x • 1) x) ≤
        2 * c / δ * T.tanToEigenspace lam x ^ 3 ∧
      (Ring.inverse (T - T.rayleigh x • 1) x = 0 ∨
        2 * c * ‖Ring.inverse (T - T.rayleigh x • 1) x -
            (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection
              (Ring.inverse (T - T.rayleigh x • 1) x)‖ ^ 2 <
          δ * ‖(eigenspace (T : E →ₗ[𝕜] E) lam).starProjection
              (Ring.inverse (T - T.rayleigh x • 1) x)‖ ^ 2) := by
  obtain ⟨hp, hbasin⟩ := T.pos_and_lt_of_basin hc0 hx
  set P := (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection
  set σ := T.rayleigh x
  set y := Ring.inverse (T - σ • 1) x
  set t := T.tanToEigenspace lam x
  have ht0 : 0 ≤ t := T.tanToEigenspace_nonneg lam x
  have hδ0 : 0 < δ := (by positivity : 0 ≤ 2 * c * t ^ 2).trans_lt hbasin
  have hzt : ‖x - P x‖ = ‖P x‖ * t :=
    (T.norm_starProjection_mul_tanToEigenspace lam (norm_pos_iff.1 hp)).symm
  have he : ‖lam - σ‖ ≤ c * t ^ 2 := by
    rw [norm_sub_rev]
    exact T.norm_rayleigh_sub_le_mul_tanToEigenspace_sq b d hbd hc (norm_pos_iff.1 hp)
  by_cases hu : IsUnit (T - σ • 1)
  · -- The step of shifted inverse iteration.
    have hstep := T.sub_mul_norm_starProjection_mul_norm_inverse_apply_sub_le b d hbd
      (σ := σ) hδ x
    have hxy : (T : E →ₗ[𝕜] E) y - σ • y = x := by
      simpa using congr($(Ring.mul_inverse_cancel _ hu) x)
    have hpp : ‖P x‖ = ‖lam - σ‖ * ‖P y‖ := by
      rw [← hxy, map_sub, map_smul, b.starProjection_eigenspace_apply_apply_of_eigenbasis hbd,
        ← sub_smul, norm_smul]
    have hpy : 0 < ‖P y‖ := pos_of_mul_pos_right (hpp ▸ hp) (norm_nonneg _)
    -- `δ ‖y - P y‖ ≤ 2 c t³ ‖P y‖`, from the step bound, `‖λ - σ‖ ≤ c t²` and
    -- `2 ‖λ - σ‖ ≤ 2 c t² < δ`.
    have hmain : δ * ‖y - P y‖ ≤ 2 * c * t ^ 3 * ‖P y‖ := by
      rw [hzt] at hstep
      have h1 : (δ - ‖lam - σ‖) * ‖y - P y‖ ≤ ‖lam - σ‖ * t * ‖P y‖ := by
        refine le_of_mul_le_mul_left (a := ‖P x‖) ?_ hp
        linarith
      nlinarith [mul_nonneg (sub_nonneg.2 he) (mul_nonneg ht0 hpy.le),
        mul_nonneg (by linarith : 0 ≤ δ - 2 * ‖lam - σ‖) (norm_nonneg (y - P y))]
    have hty : T.tanToEigenspace lam y ≤ 2 * c / δ * t ^ 3 := by
      rw [tanToEigenspace_def, div_le_iff₀ hpy,
        show 2 * c / δ * t ^ 3 * ‖P y‖ = 2 * c * t ^ 3 * ‖P y‖ / δ by ring, le_div_iff₀ hδ0]
      linarith
    refine ⟨hty, Or.inr ?_⟩
    -- The tangent does not increase, so `y` lies in the basin again.
    have hle : ‖y - P y‖ ≤ ‖P y‖ * t := by
      refine le_of_mul_le_mul_left (a := δ) ?_ hδ0
      nlinarith [mul_le_mul_of_nonneg_right hbasin.le (mul_nonneg ht0 hpy.le)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2)
      (by positivity : 0 ≤ 2 * c), mul_lt_mul_of_pos_right hbasin (pow_pos hpy 2)]
  · -- The shift is an eigenvalue: the next iterate is `0`.
    have hy : y = 0 := by simp [y, Ring.inverse_non_unit _ hu]
    refine ⟨?_, Or.inl hy⟩
    rw [hy, tanToEigenspace_apply_zero]
    positivity

include hbd in
/-- Inside the basin, every iterate is `0` or again lies in the basin. -/
private theorem rqiSeq_basin (hc : ∀ i, d i ≠ lam → ‖d i - lam‖ ≤ c)
    (hδ : ∀ i, d i ≠ lam → δ ≤ ‖d i - lam‖) (hc0 : 0 ≤ c) {x₀ : E}
    (h₀ : 2 * c * ‖x₀ - (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x₀‖ ^ 2 <
      δ * ‖(eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x₀‖ ^ 2) (k : ℕ) :
    T.rqiSeq x₀ k = 0 ∨
      2 * c * ‖T.rqiSeq x₀ k - (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection
          (T.rqiSeq x₀ k)‖ ^ 2 <
        δ * ‖(eigenspace (T : E →ₗ[𝕜] E) lam).starProjection (T.rqiSeq x₀ k)‖ ^ 2 := by
  induction k with
  | zero => exact Or.inr h₀
  | succ k ih =>
    rw [rqiSeq_succ]
    rcases ih with h | h
    · rw [h, map_zero]
      exact Or.inl rfl
    · exact (T.rqi_step b d hbd hc hδ hc0 h).2

include hbd in
/-- **Local cubic convergence of Rayleigh quotient iteration.** Let `T` have an orthonormal
eigenbasis `(b, d)`, let every eigenvalue `d i ≠ λ` lie within `c` of `λ` and at distance at least
`δ` from `λ`, and let `P` be the orthogonal projection onto the eigenspace of `λ`. If
`2 c ‖x₀ - P x₀‖² < δ ‖P x₀‖²`, then the tangents `t_k = T.tanToEigenspace lam (T.rqiSeq x₀ k)`
of the Rayleigh quotient iterates satisfy `t_{k+1} ≤ (2 c / δ) t_k³` for every `k`
(Arbenz, Theorem 7.14). An iterate can be `0`, when a shift equals an eigenvalue exactly; it makes
no angle with the eigenspace, and its tangent is `0` only by convention. -/
theorem tanToEigenspace_rqiSeq_succ_le (hc : ∀ i, d i ≠ lam → ‖d i - lam‖ ≤ c)
    (hδ : ∀ i, d i ≠ lam → δ ≤ ‖d i - lam‖) {x₀ : E}
    (h₀ : 2 * c * ‖x₀ - (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x₀‖ ^ 2 <
      δ * ‖(eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x₀‖ ^ 2) (k : ℕ) :
    T.tanToEigenspace lam (T.rqiSeq x₀ (k + 1)) ≤
      2 * c / δ * T.tanToEigenspace lam (T.rqiSeq x₀ k) ^ 3 := by
  rcases lt_or_ge c 0 with hc0 | hc0
  · simp [T.tanToEigenspace_eq_zero_of_neg b d hbd hc hc0]
  rw [rqiSeq_succ]
  rcases T.rqiSeq_basin b d hbd hc hδ hc0 h₀ k with h | h
  · simp [h]
  · exact (T.rqi_step b d hbd hc hδ hc0 h).1

include hbd in
/-- Under the hypotheses of `ContinuousLinearMap.tanToEigenspace_rqiSeq_succ_le`, the tangents of
the Rayleigh quotient iterates decay at least geometrically, with ratio `2 c t₀² / δ < 1`:
`t_k ≤ (2 c t₀² / δ)ᵏ t₀`. -/
theorem tanToEigenspace_rqiSeq_le (hc : ∀ i, d i ≠ lam → ‖d i - lam‖ ≤ c)
    (hδ : ∀ i, d i ≠ lam → δ ≤ ‖d i - lam‖) {x₀ : E}
    (h₀ : 2 * c * ‖x₀ - (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x₀‖ ^ 2 <
      δ * ‖(eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x₀‖ ^ 2) (k : ℕ) :
    T.tanToEigenspace lam (T.rqiSeq x₀ k) ≤
      (2 * c * T.tanToEigenspace lam x₀ ^ 2 / δ) ^ k * T.tanToEigenspace lam x₀ := by
  rcases lt_or_ge c 0 with hc0 | hc0
  · simp [T.tanToEigenspace_eq_zero_of_neg b d hbd hc hc0]
  set t₀ := T.tanToEigenspace lam x₀
  have hbasin := (T.pos_and_lt_of_basin hc0 h₀).2
  have ht₀ : 0 ≤ t₀ := T.tanToEigenspace_nonneg lam x₀
  have hδ0 : 0 < δ := (by positivity : 0 ≤ 2 * c * t₀ ^ 2).trans_lt hbasin
  have hq0 : 0 ≤ 2 * c * t₀ ^ 2 / δ := by positivity
  have hq1 : 2 * c * t₀ ^ 2 / δ < 1 := (div_lt_one hδ0).2 hbasin
  induction k with
  | zero => simp [t₀]
  | succ k ih =>
    have htk := T.tanToEigenspace_nonneg lam (T.rqiSeq x₀ k)
    -- The tangents never exceed `t₀`, so the cubic bound gives the ratio `2 c t₀² / δ`.
    have hkt₀ : T.tanToEigenspace lam (T.rqiSeq x₀ k) ≤ t₀ :=
      ih.trans (mul_le_of_le_one_left ht₀ (pow_le_one₀ hq0 hq1.le))
    calc T.tanToEigenspace lam (T.rqiSeq x₀ (k + 1))
        ≤ 2 * c / δ * T.tanToEigenspace lam (T.rqiSeq x₀ k) ^ 3 :=
          T.tanToEigenspace_rqiSeq_succ_le b d hbd hc hδ h₀ k
      _ = 2 * c * T.tanToEigenspace lam (T.rqiSeq x₀ k) ^ 2 / δ *
            T.tanToEigenspace lam (T.rqiSeq x₀ k) := by ring
      _ ≤ 2 * c * t₀ ^ 2 / δ * T.tanToEigenspace lam (T.rqiSeq x₀ k) := by gcongr
      _ ≤ 2 * c * t₀ ^ 2 / δ * ((2 * c * t₀ ^ 2 / δ) ^ k * t₀) := by gcongr
      _ = (2 * c * t₀ ^ 2 / δ) ^ (k + 1) * t₀ := by ring

include hbd in
/-- Under the hypotheses of `ContinuousLinearMap.tanToEigenspace_rqiSeq_succ_le`, the tangents
`T.tanToEigenspace lam (T.rqiSeq x₀ k)` tend to `0`. An iterate can be `0`, when a shift equals
an eigenvalue exactly; its tangent is then `0` only by convention. -/
theorem tendsto_tanToEigenspace_rqiSeq (hc : ∀ i, d i ≠ lam → ‖d i - lam‖ ≤ c)
    (hδ : ∀ i, d i ≠ lam → δ ≤ ‖d i - lam‖) {x₀ : E}
    (h₀ : 2 * c * ‖x₀ - (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x₀‖ ^ 2 <
      δ * ‖(eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x₀‖ ^ 2) :
    Tendsto (fun k ↦ T.tanToEigenspace lam (T.rqiSeq x₀ k)) atTop (𝓝 0) := by
  rcases lt_or_ge c 0 with hc0 | hc0
  · simp [T.tanToEigenspace_eq_zero_of_neg b d hbd hc hc0]
  set t₀ := T.tanToEigenspace lam x₀
  have hbasin := (T.pos_and_lt_of_basin hc0 h₀).2
  have hδ0 : 0 < δ := (by positivity : 0 ≤ 2 * c * t₀ ^ 2).trans_lt hbasin
  have hlim : Tendsto (fun k : ℕ ↦ (2 * c * t₀ ^ 2 / δ) ^ k * t₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hδ0).2 hbasin)).mul_const t₀
  exact squeeze_zero (fun k ↦ T.tanToEigenspace_nonneg lam _)
    (T.tanToEigenspace_rqiSeq_le b d hbd hc hδ h₀) hlim

end Iteration

end ContinuousLinearMap
