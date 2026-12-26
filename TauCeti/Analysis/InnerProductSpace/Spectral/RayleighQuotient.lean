/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-!
# The scalar-valued Rayleigh quotient and its quadratic accuracy

For a continuous linear operator `T` on an inner product space `E` over `𝕜 = ℝ` or `ℂ`, the
Rayleigh quotient `T.rayleigh x = ⟪x, T x⟫ / ‖x‖²` takes values in `𝕜`, with the value `0` at
`x = 0`. Its real part is Mathlib's real-valued `ContinuousLinearMap.rayleighQuotient`, and for a
symmetric operator the two agree. For a normal operator on a complex space the quotient is a
point of the numerical range, which the real part alone does not determine. It is the shift used
by Rayleigh quotient iteration.

The main result is the quadratic accuracy of the Rayleigh quotient as an eigenvalue estimate.
Let `T` have an orthonormal basis `b` of eigenvectors, `T (b i) = d i • b i`, let `P` be the
orthogonal projection onto the eigenspace of `λ`, and let every eigenvalue `d i ≠ λ` lie within
`c` of `λ`. Then `‖x‖² ‖T.rayleigh x - λ‖ ≤ c ‖x - P x‖²` for every `x`: if `x ≠ 0` makes the
angle `θ` with the eigenspace of `λ`, the Rayleigh quotient differs from `λ` by at most
`c sin² θ`. A vector at angle `θ` from an eigenvector thus gives the eigenvalue to order `θ²`.
The orthonormal eigenbasis is needed: for `T = [[0, 1], [0, 1]]`, `λ = 0`, `c = 1` and
`x = (1, 1/2)`, the left side is `3/4` and the right side `1/4`.

## Main definitions

* `ContinuousLinearMap.rayleigh`: the `𝕜`-valued Rayleigh quotient `⟪x, T x⟫ / ‖x‖²`.

## Main statements

* `ContinuousLinearMap.sq_norm_mul_rayleigh_sub`: `‖x‖² (T.rayleigh x - μ) = ⟪x, T x - μ • x⟫`,
  including at `x = 0`.
* `ContinuousLinearMap.re_rayleigh`, `ContinuousLinearMap.rayleigh_eq_ofReal_rayleighQuotient`:
  the comparison with Mathlib's real Rayleigh quotient.
* `ContinuousLinearMap.rayleigh_eq_of_mem_eigenspace`: at an eigenvector, the Rayleigh quotient is
  its eigenvalue.
* `ContinuousLinearMap.sq_norm_mul_norm_rayleigh_sub_le`: the quadratic error bound
  `‖x‖² ‖T.rayleigh x - λ‖ ≤ c ‖x - P x‖²`.

## References

* Peter Arbenz, *Lecture Notes on Solving Large Scale Eigenvalue Problems*, ETH Zürich (2016),
  (7.21)–(7.23), pp. 132–133, for the largest eigenvalue of a symmetric matrix, and the identity
  `λ − ρ_k = (λ − ρ(u_k)) sin² φ_k` on p. 141.
-/

public section

open Filter Module.End RCLike
open scoped InnerProductSpace Topology

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The Rayleigh quotient `⟪x, T x⟫ / ‖x‖²` of `T` at `x`, with values in `𝕜`; it is `0` at
`x = 0`. Its real part is `T.rayleighQuotient x` (`ContinuousLinearMap.re_rayleigh`). -/
noncomputable def rayleigh (T : E →L[𝕜] E) (x : E) : 𝕜 :=
  ⟪x, T x⟫_𝕜 / (‖x‖ : 𝕜) ^ 2

variable (T : E →L[𝕜] E)

theorem rayleigh_def (x : E) : T.rayleigh x = ⟪x, T x⟫_𝕜 / (‖x‖ : 𝕜) ^ 2 :=
  (rfl)

@[simp]
theorem rayleigh_apply_zero : T.rayleigh 0 = 0 := by
  simp [rayleigh_def]

@[simp]
theorem rayleigh_zero_apply (x : E) : (0 : E →L[𝕜] E).rayleigh x = 0 := by
  simp [rayleigh_def]

theorem rayleigh_add (S : E →L[𝕜] E) (x : E) :
    (T + S).rayleigh x = T.rayleigh x + S.rayleigh x := by
  simp [rayleigh_def, inner_add_right, add_div]

@[simp]
theorem rayleigh_neg_apply (x : E) : (-T).rayleigh x = -T.rayleigh x := by
  simp [rayleigh_def, neg_div]

@[simp]
theorem rayleigh_apply_neg (x : E) : T.rayleigh (-x) = T.rayleigh x := by
  simp [rayleigh_def]

theorem rayleigh_smul_apply (a : 𝕜) (x : E) : (a • T).rayleigh x = a * T.rayleigh x := by
  simp [rayleigh_def, inner_smul_right, mul_div_assoc]

/-- `‖x‖² (T.rayleigh x - μ) = ⟪x, T x - μ • x⟫` for every `x`, including `x = 0`. -/
theorem sq_norm_mul_rayleigh_sub (x : E) (μ : 𝕜) :
    (‖x‖ : 𝕜) ^ 2 * (T.rayleigh x - μ) = ⟪x, T x - μ • x⟫_𝕜 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : (‖x‖ : 𝕜) ^ 2 ≠ 0 := by simpa using hx
  rw [rayleigh_def, mul_sub, mul_div_cancel₀ _ hx', inner_sub_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, mul_comm]

/-- `‖x‖² T.rayleigh x = ⟪x, T x⟫` for every `x`, including `x = 0`. -/
theorem sq_norm_mul_rayleigh (x : E) : (‖x‖ : 𝕜) ^ 2 * T.rayleigh x = ⟪x, T x⟫_𝕜 := by
  simpa using T.sq_norm_mul_rayleigh_sub x 0

/-- The Rayleigh quotient is invariant under nonzero scaling of the vector. -/
theorem rayleigh_apply_smul (x : E) {c : 𝕜} (hc : c ≠ 0) : T.rayleigh (c • x) = T.rayleigh x := by
  have hc' : (‖c‖ : 𝕜) ≠ 0 := by simpa using hc
  simp only [rayleigh_def, map_smul, inner_smul_left, inner_smul_right, norm_smul, ofReal_mul,
    mul_pow, ← mul_assoc, RCLike.mul_conj]
  field_simp

/-- The real part of the `𝕜`-valued Rayleigh quotient is Mathlib's real Rayleigh quotient. -/
@[simp]
theorem re_rayleigh (x : E) : re (T.rayleigh x) = T.rayleighQuotient x := by
  rw [rayleigh_def, ← ofReal_pow, div_re_ofReal, inner_re_symm, rayleighQuotient,
    reApplyInnerSelf_apply]

/-- For a symmetric operator, the `𝕜`-valued Rayleigh quotient is the real one. -/
theorem rayleigh_eq_ofReal_rayleighQuotient (hT : (T : E →ₗ[𝕜] E).IsSymmetric) (x : E) :
    T.rayleigh x = (T.rayleighQuotient x : 𝕜) := by
  have hsymm : ⟪T x, x⟫_𝕜 = ⟪x, T x⟫_𝕜 := hT x x
  rw [rayleigh_def, rayleighQuotient, ofReal_div, hT.coe_reApplyInnerSelf_apply, hsymm,
    ofReal_pow]

/-- At an eigenvector, the Rayleigh quotient is its eigenvalue. -/
theorem rayleigh_eq_of_mem_eigenspace {μ : 𝕜} {x : E} (hx : x ∈ eigenspace (T : E →ₗ[𝕜] E) μ)
    (hx0 : x ≠ 0) : T.rayleigh x = μ := by
  have h := T.sq_norm_mul_rayleigh_sub x μ
  have hTx : T x = μ • x := by rw [← coe_coe]; exact mem_eigenspace_iff.1 hx
  rw [hTx, sub_self, inner_zero_right] at h
  have hx' : (‖x‖ : 𝕜) ^ 2 ≠ 0 := by simpa using hx0
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hx')

/-- If the rescaled vectors `a i • x i` converge along `l` to a nonzero eigenvector of `T`
for `λ`, then the Rayleigh quotients of `x i` converge along `l` to `λ`. -/
theorem tendsto_rayleigh_of_tendsto_smul {α : Type*} {l : Filter α} {x : α → E} {a : α → 𝕜}
    {lam : 𝕜} {u : E} (hu : HasEigenvector (T : E →ₗ[𝕜] E) lam u)
    (ha : Tendsto (fun i ↦ a i • x i) l (𝓝 u)) :
    Tendsto (fun i ↦ T.rayleigh (x i)) l (𝓝 lam) := by
  have h : Tendsto (fun i ↦ T.rayleigh (a i • x i)) l (𝓝 (T.rayleigh u)) := by
    simp only [rayleigh_def]
    exact (ha.inner ((T.continuous.tendsto u).comp ha)).div (ha.norm.ofReal'.pow 2)
      (by simpa using hu.2)
  rw [T.rayleigh_eq_of_mem_eigenspace hu.1 hu.2] at h
  refine h.congr' ?_
  filter_upwards [ha.eventually_ne hu.2] with i hi
  exact T.rayleigh_apply_smul _ (left_ne_zero_of_smul hi)

/-- The Rayleigh quotient is bounded by the operator norm. -/
theorem norm_rayleigh_le (x : E) : ‖T.rayleigh x‖ ≤ ‖T‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : 0 < ‖x‖ ^ 2 := by positivity
  rw [rayleigh_def, norm_div, norm_pow, norm_ofReal, abs_norm, div_le_iff₀ hx']
  calc ‖⟪x, T x⟫_𝕜‖ ≤ ‖x‖ * (‖T‖ * ‖x‖) :=
        (norm_inner_le_norm x (T x)).trans (by gcongr; exact T.le_opNorm x)
    _ = ‖T‖ * ‖x‖ ^ 2 := by ring

/-- **The Rayleigh quotient is quadratically accurate.** Let `T` have an orthonormal basis `b` of
eigenvectors, `T (b i) = d i • b i`, and let every eigenvalue `d i ≠ λ` lie within `c` of `λ`.
With `P` the orthogonal projection onto the eigenspace of `λ`,
`‖x‖² ‖T.rayleigh x - λ‖ ≤ c ‖x - P x‖²` for every `x`. For `x ≠ 0` this says that the Rayleigh
quotient differs from `λ` by at most `c sin² θ`, where `θ` is the angle between `x` and the
eigenspace of `λ`. -/
theorem sq_norm_mul_norm_rayleigh_sub_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 E)
    (d : ι → 𝕜) (hbd : ∀ i, T (b i) = d i • b i) {lam : 𝕜} {c : ℝ}
    (hc : ∀ i, d i ≠ lam → ‖d i - lam‖ ≤ c)
    [(eigenspace (T : E →ₗ[𝕜] E) lam).HasOrthogonalProjection] (x : E) :
    ‖x‖ ^ 2 * ‖T.rayleigh x - lam‖ ≤
      c * ‖x - (eigenspace (T : E →ₗ[𝕜] E) lam).starProjection x‖ ^ 2 := by
  set K := eigenspace (T : E →ₗ[𝕜] E) lam
  set z := x - K.starProjection x
  -- In the eigenbasis, `T - λ` scales the `i`-th coordinate by `d i - λ`.
  have hcoord (y : E) (i : ι) : ⟪b i, T y - lam • y⟫_𝕜 = (d i - lam) * ⟪b i, y⟫_𝕜 := by
    have h := b.repr_apply_of_eigenbasis (T : E →ₗ[𝕜] E) hbd y i
    rw [coe_coe, b.repr_apply_apply, b.repr_apply_apply] at h
    rw [inner_sub_right, inner_smul_right, h, sub_mul]
  -- Each term of `⟪x, T x - λ x⟫ = ∑ i, ⟪x, b i⟫ ⟪b i, T x - λ x⟫` is at most `c ‖⟪b i, z⟫‖²`:
  -- for `d i = λ` it vanishes and `⟪b i, z⟫ = 0` as `z ⊥ K`, and for `d i ≠ λ` the component
  -- of `P x ∈ K` vanishes, so `⟪b i, x⟫ = ⟪b i, z⟫`.
  have hterm (i : ι) :
      ‖⟪x, b i⟫_𝕜 * ⟪b i, T x - lam • x⟫_𝕜‖ ≤ c * ‖⟪b i, z⟫_𝕜‖ ^ 2 := by
    rw [hcoord, norm_mul, norm_mul, norm_inner_symm]
    by_cases hi : d i = lam
    · have hbK : b i ∈ K := mem_eigenspace_iff.2 (by rw [coe_coe, hbd, hi])
      rw [Submodule.inner_right_of_mem_orthogonal hbK (K.sub_starProjection_mem_orthogonal x),
        hi, sub_self]
      simp
    · have hP : ⟪b i, K.starProjection x⟫_𝕜 = 0 := by
        have h := hcoord (K.starProjection x) i
        have hTP : T (K.starProjection x) = lam • K.starProjection x := by
          rw [← coe_coe]; exact mem_eigenspace_iff.1 (K.starProjection_apply_mem x)
        rw [hTP, sub_self, inner_zero_right] at h
        exact (mul_eq_zero.1 h.symm).resolve_left (sub_ne_zero.2 hi)
      have hx : ⟪b i, x⟫_𝕜 = ⟪b i, z⟫_𝕜 := by rw [inner_sub_right, hP, sub_zero]
      rw [hx]
      calc ‖⟪b i, z⟫_𝕜‖ * (‖d i - lam‖ * ‖⟪b i, z⟫_𝕜‖) = ‖d i - lam‖ * ‖⟪b i, z⟫_𝕜‖ ^ 2 := by
            ring
        _ ≤ c * ‖⟪b i, z⟫_𝕜‖ ^ 2 := by gcongr; exact hc i hi
  calc ‖x‖ ^ 2 * ‖T.rayleigh x - lam‖ = ‖⟪x, T x - lam • x⟫_𝕜‖ := by
        rw [← T.sq_norm_mul_rayleigh_sub, norm_mul, norm_pow, norm_ofReal, abs_norm]
    _ = ‖∑ i, ⟪x, b i⟫_𝕜 * ⟪b i, T x - lam • x⟫_𝕜‖ := by rw [b.sum_inner_mul_inner]
    _ ≤ ∑ i, ‖⟪x, b i⟫_𝕜 * ⟪b i, T x - lam • x⟫_𝕜‖ := norm_sum_le _ _
    _ ≤ ∑ i, c * ‖⟪b i, z⟫_𝕜‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = c * ‖z‖ ^ 2 := by rw [← Finset.mul_sum, b.sum_sq_norm_inner_right]

end ContinuousLinearMap
