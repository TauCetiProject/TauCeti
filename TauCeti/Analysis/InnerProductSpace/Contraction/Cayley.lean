/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Algebra.Ring.CayleyChart
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.InnerProductSpace.Contraction.DiscAlgebra

/-!
# Cayley transform and rational von Neumann inequality

For a bounded operator `A : H →L[ℂ] H` on a complex Hilbert space `H` with nonpositive numerical
range (`∀ x, (⟪A x, x⟫_ℂ).re ≤ 0`), the operator `z • 1 - A` is invertible for every `z : ℂ`
with `0 < z.re`, and the Cayley transform
`TauCeti.cayleyCoord (1 : H →L[ℂ] H) (-A) = (1 + A) * Ring.inverse (1 - A)` is a contraction
(`‖TauCeti.cayleyCoord 1 (-A)‖ ≤ 1`).

Combining this contraction property with the disc-algebra form of von Neumann's inequality
(`ContinuousLinearMap.norm_discAlgebraCalculus_le`), we prove von Neumann's inequality for
rational functions of `A` bounded on the closed left half-plane `{z : ℂ | z.re ≤ 0}`:
`‖Polynomial.aeval A p * Ring.inverse (Polynomial.aeval A q)‖ ≤ c` whenever `q` has no roots in
`{z | z.re ≤ 0}` and `‖p.eval z / q.eval z‖ ≤ c` there.

## Main statements

* `ContinuousLinearMap.isUnit_smul_sub_of_re_pos`: `z • 1 - A` is invertible for `0 < z.re`.
* `ContinuousLinearMap.isUnit_aeval_of_eval_ne_zero`: `Polynomial.aeval A q` is invertible when
  `q` has no roots in `{z : ℂ | z.re ≤ 0}`.
* `ContinuousLinearMap.norm_cayleyCoord_one_neg_le_one`: the Cayley transform
  `TauCeti.cayleyCoord 1 (-A)` is a contraction.
* `ContinuousLinearMap.norm_aeval_mul_inverse_le_of_re_inner_nonpos`: **von Neumann's inequality
  for rational functions of operators with nonpositive numerical range**.

## References

* J. von Neumann, *Eine Spektraltheorie für allgemeine Operatoren eines unitären Raumes*,
  Math. Nachr. **4** (1951), 258–281.
-/

public section

namespace ContinuousLinearMap

open Complex Filter Metric Polynomial Set TauCeti TauCeti.DiscAlgebra Topology
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Invertibility

/-- Lower bound `z.re * ‖x‖ ≤ ‖(z • 1 - A) x‖` when `Re ⟪A x, x⟫ ≤ 0`. -/
theorem re_mul_norm_le_norm_smul_sub_apply {A : H →L[ℂ] H}
    (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0) (z : ℂ) (x : H) :
    z.re * ‖x‖ ≤ ‖(z • (1 : H →L[ℂ] H) - A) x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hre : z.re * ‖x‖ ^ 2 ≤ (⟪(z • (1 : H →L[ℂ] H) - A) x, x⟫_ℂ).re := by
    have h1 : ⟪(z • (1 : H →L[ℂ] H) - A) x, x⟫_ℂ =
        starRingEnd ℂ z * ((‖x‖ ^ 2 : ℝ) : ℂ) - ⟪A x, x⟫_ℂ := by
      simp [sub_apply, smul_apply, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K]
    rw [h1, Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    linarith [hA x]
  have hcs : (⟪(z • (1 : H →L[ℂ] H) - A) x, x⟫_ℂ).re ≤
      ‖(z • (1 : H →L[ℂ] H) - A) x‖ * ‖x‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hsq : z.re * ‖x‖ * ‖x‖ ≤ ‖(z • (1 : H →L[ℂ] H) - A) x‖ * ‖x‖ := by
    linarith [sq ‖x‖]
  exact le_of_mul_le_mul_right hsq hx_pos

variable [CompleteSpace H]

/-- If `A` has nonpositive numerical range, so does its adjoint `A†`. -/
theorem re_inner_adjoint_nonpos {A : H →L[ℂ] H}
    (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0) (x : H) :
    (⟪adjoint A x, x⟫_ℂ).re ≤ 0 := by
  have h : ⟪adjoint A x, x⟫_ℂ = starRingEnd ℂ ⟪A x, x⟫_ℂ := by
    rw [adjoint_inner_left, inner_conj_symm]
  rw [h, Complex.conj_re]
  exact hA x

/-- If `A` has nonpositive numerical range on a complex Hilbert space, then `z • 1 - A` is
invertible for every `z : ℂ` with `0 < z.re`. -/
theorem isUnit_smul_sub_of_re_pos {A : H →L[ℂ] H}
    (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0) {z : ℂ} (hz : 0 < z.re) :
    IsUnit (z • (1 : H →L[ℂ] H) - A) := by
  set T : H →L[ℂ] H := z • (1 : H →L[ℂ] H) - A
  have hbound : ∀ x : H, z.re * ‖x‖ ≤ ‖T x‖ := re_mul_norm_le_norm_smul_sub_apply hA z
  -- Step 1: `T` is antilipschitz, hence injective with closed range.
  set c₀ : NNReal := ⟨z.re⁻¹, inv_nonneg.mpr hz.le⟩
  have hc₀ : (c₀ : ℝ) = z.re⁻¹ := rfl
  have hanti : AntilipschitzWith c₀ T := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    rw [hc₀, dist_eq_norm, dist_eq_norm, ← map_sub, inv_mul_eq_div, le_div_iff₀' hz]
    exact hbound (x - y)
  have hinj : Function.Injective T := hanti.injective
  have hclosed : IsClosed (LinearMap.range T.toLinearMap : Set H) :=
    hanti.isClosed_range T.uniformContinuous
  -- Step 2: `T† = conj z • 1 - A†` is also injective, so `(range T)ᗮ = ⊥` and `T` is surjective.
  have hadj_inj : Function.Injective (adjoint T) := by
    have hadj_eq : adjoint T = starRingEnd ℂ z • (1 : H →L[ℂ] H) - adjoint A := by
      simp only [T, map_sub, map_smulₛₗ, one_def, adjoint_id]
    intro x y hxy
    have h0 : adjoint T (x - y) = 0 := by simp [map_sub, hxy]
    have hle := re_mul_norm_le_norm_smul_sub_apply (re_inner_adjoint_nonpos hA) (starRingEnd ℂ z)
      (x - y)
    rw [← hadj_eq, h0, norm_zero, Complex.conj_re] at hle
    have hnorm0 : ‖x - y‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hz) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have horth : (LinearMap.range T.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have h0 : adjoint T y = 0 := by
      have hinner : ⟪adjoint T y, adjoint T y⟫_ℂ = 0 := by
        rw [adjoint_inner_right]
        exact hy (T (adjoint T y)) ⟨adjoint T y, rfl⟩
      exact inner_self_eq_zero.mp hinner
    exact hadj_inj (by rw [h0, map_zero])
  have htop : LinearMap.range T.toLinearMap = ⊤ := by
    have : CompleteSpace (LinearMap.range T.toLinearMap) := hclosed.completeSpace_coe
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range T.toLinearMap), horth,
      Submodule.bot_orthogonal_eq_top]
  -- Step 3: Open mapping turns the bijective continuous linear map `T` into a unit.
  let e : H ≃L[ℂ] H :=
    ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hinj) htop
  exact ⟨⟨T, e.symm.toContinuousLinearMap, by ext x; exact e.apply_symm_apply x,
    by ext x; exact e.symm_apply_apply x⟩, rfl⟩

/-- If `A` has nonpositive numerical range on a complex Hilbert space, then `1 - A` is
invertible. -/
theorem isUnit_one_sub_of_re_inner_nonpos {A : H →L[ℂ] H}
    (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0) :
    IsUnit ((1 : H →L[ℂ] H) - A) := by
  simpa using isUnit_smul_sub_of_re_pos hA (z := 1) (by simp)

/-- If `A` has nonpositive numerical range and `q : ℂ[X]` has no roots in `{z : ℂ | z.re ≤ 0}`,
then `Polynomial.aeval A q` is invertible. -/
theorem isUnit_aeval_of_eval_ne_zero {A : H →L[ℂ] H}
    (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0) (q : ℂ[X])
    (hq : ∀ z : ℂ, z.re ≤ 0 → q.eval z ≠ 0) :
    IsUnit (Polynomial.aeval (R := ℂ) A q) := by
  -- Induct on the degree of `q`, factoring out roots in the open right half-plane.
  suffices ∀ n : ℕ, ∀ q : ℂ[X], q.natDegree ≤ n →
      (∀ z : ℂ, z.re ≤ 0 → q.eval z ≠ 0) → IsUnit (Polynomial.aeval (R := ℂ) A q) from
    this q.natDegree q le_rfl hq
  intro n
  induction n with
  | zero =>
    intro q hdeg hq
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)]
    have hc : q.coeff 0 ≠ 0 := by
      have h0 := hq 0 (by simp)
      rwa [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg), Polynomial.eval_C] at h0
    rw [Polynomial.aeval_C]
    exact (IsUnit.mk0 (q.coeff 0) hc).map (algebraMap ℂ (H →L[ℂ] H))
  | succ n ih =>
    intro q hdeg hq
    by_cases h0 : q.natDegree = 0
    · exact ih q (by omega) hq
    · -- Extract a complex root `z₀`, which must satisfy `0 < z₀.re`, and divide by `X - C z₀`.
      obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root q (by
        intro hdeg0
        exact h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hdeg0)))
      have hz₀_re : 0 < z₀.re := by
        by_contra hle
        exact hq z₀ (not_lt.mp hle) hz₀
      obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hz₀
      have hq₁_ne : q₁ ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hq₁
        exact hq 0 (by simp) (by simp [hq₁])
      have hq₁_deg : q₁.natDegree ≤ n := by
        have hmul : q.natDegree = (Polynomial.X - Polynomial.C z₀).natDegree + q₁.natDegree := by
          rw [hq₁, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z₀) hq₁_ne]
        rw [Polynomial.natDegree_X_sub_C] at hmul
        omega
      have hq₁_nz : ∀ z : ℂ, z.re ≤ 0 → q₁.eval z ≠ 0 := by
        intro z hz hval
        exact hq z hz (by simp [hq₁, hval])
      rw [hq₁, map_mul]
      refine IsUnit.mul ?_ (ih q₁ hq₁_deg hq₁_nz)
      have hlin : Polynomial.aeval (R := ℂ) A (Polynomial.X - Polynomial.C z₀) =
          -(z₀ • (1 : H →L[ℂ] H) - A) := by
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hlin]
      exact (isUnit_smul_sub_of_re_pos hA hz₀_re).neg

end Invertibility

section Cayley

variable [CompleteSpace H]

/-- The Cayley transform `TauCeti.cayleyCoord 1 (-A) = (1 + A) * Ring.inverse (1 - A)` of a
bounded operator `A` with nonpositive numerical range is a contraction. -/
theorem norm_cayleyCoord_one_neg_le_one {A : H →L[ℂ] H}
    (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0) :
    ‖cayleyCoord (1 : H →L[ℂ] H) (-A)‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  set x : H := Ring.inverse ((1 : H →L[ℂ] H) - A) y
  have hxy : ((1 : H →L[ℂ] H) - A) x = y := by
    have hmul : (((1 : H →L[ℂ] H) - A) * Ring.inverse ((1 : H →L[ℂ] H) - A)) y = y := by
      rw [Ring.mul_inverse_cancel _ (isUnit_one_sub_of_re_inner_nonpos hA), one_def, id_apply]
    exact hmul
  have hVy : cayleyCoord (1 : H →L[ℂ] H) (-A) y = ((1 : H →L[ℂ] H) + A) x := by
    rw [cayleyCoord_neg]; rfl
  rw [hVy, ← hxy]
  have hadd : ‖((1 : H →L[ℂ] H) + A) x‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * (⟪A x, x⟫_ℂ).re + ‖A x‖ ^ 2 := by
    have h := norm_add_sq (𝕜 := ℂ) (A x) x
    simp only [RCLike.re_to_complex] at h
    rw [add_apply, one_def, id_apply, add_comm]
    linarith
  have hsub : ‖((1 : H →L[ℂ] H) - A) x‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * (⟪A x, x⟫_ℂ).re + ‖A x‖ ^ 2 := by
    have h := norm_sub_sq (𝕜 := ℂ) x (A x)
    simp only [RCLike.re_to_complex] at h
    have hre : (⟪x, A x⟫_ℂ).re = (⟪A x, x⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    rw [sub_apply, one_def, id_apply]
    linarith
  have hsq : ‖((1 : H →L[ℂ] H) + A) x‖ ^ 2 ≤ ‖((1 : H →L[ℂ] H) - A) x‖ ^ 2 := by
    linarith [hA x]
  nlinarith [norm_nonneg (((1 : H →L[ℂ] H) + A) x), norm_nonneg (((1 : H →L[ℂ] H) - A) x)]

end Cayley

section RationalVonNeumann

variable [CompleteSpace H]

/-- Homogenized Cayley-transformed polynomial `∑_{k=0}^d p_k (X - 1)^k (X + 1)^{d - k}`. -/
private noncomputable def cayleyPoly (d : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (p.coeff k) * (Polynomial.X - 1) ^ k * (Polynomial.X + 1) ^ (d - k)

private theorem eval_cayleyPoly_of_ne_neg_one {d : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ d)
    {ζ : ℂ} (hζ : ζ ≠ -1) :
    (cayleyPoly d p).eval ζ = (ζ + 1) ^ d * p.eval ((ζ - 1) / (ζ + 1)) := by
  have hζ1 : ζ + 1 ≠ 0 := by intro h; exact hζ (eq_neg_of_add_eq_zero_left h)
  rw [cayleyPoly, ← Polynomial.coe_evalRingHom, map_sum,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  rw [div_pow]
  have hpow : (ζ + 1) ^ d = (ζ + 1) ^ k * (ζ + 1) ^ (d - k) := by
    rw [← pow_add, add_tsub_cancel_of_le hkd]
  rw [hpow]
  field_simp [hζ1]

private theorem eval_cayleyPoly_neg_one (d : ℕ) (p : ℂ[X]) :
    (cayleyPoly d p).eval (-1) = p.coeff d * (-2 : ℂ) ^ d := by
  rw [cayleyPoly, ← Polynomial.coe_evalRingHom, map_sum]
  rw [Finset.sum_eq_single d]
  · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, tsub_self, pow_zero, mul_one]
    norm_num
  · intro k hk hkd
    have hlt : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    rw [neg_add_cancel, zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
  · intro hd
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd

private theorem re_cayley_div_nonpos {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) (hne : ζ ≠ -1) :
    ((ζ - 1) / (ζ + 1)).re ≤ 0 := by
  have hnorm : ‖ζ‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hζ
  have hζ1 : ζ + 1 ≠ 0 := by intro h; exact hne (eq_neg_of_add_eq_zero_left h)
  rw [Complex.div_re]
  have hnum : (ζ - 1).re * (ζ + 1).re + (ζ - 1).im * (ζ + 1).im = ‖ζ‖ ^ 2 - 1 := by
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.one_im, sub_zero, add_zero, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hden : 0 < Complex.normSq (ζ + 1) := Complex.normSq_pos.mpr hζ1
  rw [← add_div, hnum]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg ζ]) hden.le

private theorem tendsto_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a : ι → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun t => ∑ i ∈ s, f i t) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem tendsto_eval_div_pow_neg_real (r : ℂ[X]) :
    Tendsto (fun t : ℝ => r.eval (-(t : ℂ)) / (-(t : ℂ)) ^ r.natDegree)
      atTop (𝓝 r.leadingCoeff) := by
  -- Expand `r(-t) / (-t)^d` as a sum of monomials whose lower-degree terms vanish as `t → ∞`.
  have hsum : ∀ᶠ t : ℝ in atTop,
      r.eval (-(t : ℂ)) / (-(t : ℂ)) ^ r.natDegree =
        ∑ k ∈ Finset.range (r.natDegree + 1),
          r.coeff k * (-(t : ℂ)) ^ k / (-(t : ℂ)) ^ r.natDegree := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    rw [Polynomial.eval_eq_sum_range, Finset.sum_div]
  rw [tendsto_congr' hsum]
  have hfin : r.leadingCoeff = ∑ k ∈ Finset.range (r.natDegree + 1),
      if k = r.natDegree then r.leadingCoeff else 0 := by simp
  rw [hfin]
  refine tendsto_finset_sum_complex _ _ _ fun k hk => ?_
  have hkle : k ≤ r.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hkeq : k = r.natDegree
  · subst hkeq
    simp only [↓reduceIte, Polynomial.leadingCoeff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hne : (-(t : ℂ)) ^ r.natDegree ≠ 0 :=
      pow_ne_zero _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht.ne'))
    exact (mul_div_cancel_right₀ _ hne).symm
  · simp only [hkeq, ↓reduceIte]
    have hklt : k < r.natDegree := lt_of_le_of_ne hkle hkeq
    have htend : Tendsto (fun t : ℝ => ‖r.coeff k‖ * (t ^ (r.natDegree - k))⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_pow_atTop (α := ℝ) (Nat.sub_ne_zero_of_lt hklt)).inv_tendsto_atTop)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine htend.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    have hpow : t ^ r.natDegree = t ^ k * t ^ (r.natDegree - k) := by
      rw [← pow_add, add_tsub_cancel_of_le hkle]
    rw [hpow]
    field_simp [ht.ne']

private theorem natDegree_le_of_norm_div_bdd {p q : ℂ[X]} (hp : p ≠ 0)
    (hq : ∀ z : ℂ, z.re ≤ 0 → q.eval z ≠ 0) {c : ℝ}
    (hc : ∀ z : ℂ, z.re ≤ 0 → ‖p.eval z / q.eval z‖ ≤ c) :
    p.natDegree ≤ q.natDegree := by
  by_contra hlt
  push Not at hlt
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hq 0 (by simp) (by simp)
  -- Along the negative real axis `z = -(t : ℂ)` (`t → +∞`), `‖p(-t)‖ / ‖q(-t)‖ → +∞`.
  have hlead_p : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hlead_q : 0 < ‖q.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq0)
  have hratio : Tendsto (fun t : ℝ => ‖p.eval (-(t : ℂ)) / q.eval (-(t : ℂ))‖) atTop atTop := by
    have h1 : Tendsto (fun t : ℝ =>
        ‖p.eval (-(t : ℂ)) / (-(t : ℂ)) ^ p.natDegree‖ /
          ‖q.eval (-(t : ℂ)) / (-(t : ℂ)) ^ q.natDegree‖ *
          t ^ (p.natDegree - q.natDegree)) atTop atTop := by
      have hconst : Tendsto (fun t : ℝ =>
          ‖p.eval (-(t : ℂ)) / (-(t : ℂ)) ^ p.natDegree‖ /
            ‖q.eval (-(t : ℂ)) / (-(t : ℂ)) ^ q.natDegree‖)
          atTop (𝓝 (‖p.leadingCoeff‖ / ‖q.leadingCoeff‖)) :=
        (tendsto_eval_div_pow_neg_real p).norm.div (tendsto_eval_div_pow_neg_real q).norm
          hlead_q.ne'
      exact hconst.pos_mul_atTop (div_pos hlead_p hlead_q)
        (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hlt))
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_div, norm_div, norm_div, norm_pow, norm_pow, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    have hpow : t ^ p.natDegree = t ^ q.natDegree * t ^ (p.natDegree - q.natDegree) := by
      rw [← pow_add, add_tsub_cancel_of_le hlt.le]
    rw [hpow]
    have hqt : ‖q.eval (-(t : ℂ))‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (hq (-(t : ℂ)) (by simp [ht.le]))
    field_simp [ht.ne', hqt]
  obtain ⟨t, ht0, htc⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hratio.eventually (eventually_gt_atTop c))).exists
  exact not_lt.mpr (hc (-(t : ℂ)) (by simp [ht0.le])) htc

omit [CompleteSpace H] in
private theorem isUnit_two_clm : IsUnit (2 : H →L[ℂ] H) := by
  have h2 : (2 : H →L[ℂ] H) = algebraMap ℂ (H →L[ℂ] H) 2 := (map_ofNat _ 2).symm
  rw [h2]
  exact (IsUnit.mk0 (2 : ℂ) two_ne_zero).map (algebraMap ℂ (H →L[ℂ] H))

private theorem aeval_cayleyPoly_eq {A : H →L[ℂ] H}
    (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0) {d : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ d) :
    Polynomial.aeval (R := ℂ) (cayleyCoord (1 : H →L[ℂ] H) (-A)) (cayleyPoly d p) =
      ((1 : H →L[ℂ] H) + cayleyCoord (1 : H →L[ℂ] H) (-A)) ^ d *
        Polynomial.aeval (R := ℂ) A p := by
  -- Use the involution `cayleyCoord 1 V = -A`, i.e., `A = (V - 1) * Ring.inverse (1 + V)`.
  set V : H →L[ℂ] H := cayleyCoord (1 : H →L[ℂ] H) (-A)
  have hu1 : IsUnit ((1 : H →L[ℂ] H) + (-A)) := by
    simpa [sub_eq_add_neg] using isUnit_one_sub_of_re_inner_nonpos hA
  have hu : IsUnit ((1 : H →L[ℂ] H) + V) :=
    isUnit_one_add_cayleyCoord_one isUnit_two_clm (-A)
  have hAeq : A = (V - 1) * Ring.inverse (1 + V) := by
    have hinv := cayleyCoord_one_cayleyCoord_one isUnit_two_clm hu1
    have hneg : A = -cayleyCoord (1 : H →L[ℂ] H) V := by rw [hinv, neg_neg]
    rw [hneg, cayleyCoord_def, ← neg_mul, neg_sub]
  have hcomm_V : Commute (1 + V) (V - 1) := by
    simp only [Commute, SemiconjBy, mul_sub, sub_mul, add_mul, mul_add, one_mul, mul_one]; abel
  have hcomm_inv : Commute (1 + V) (Ring.inverse (1 + V)) := by
    rw [Commute, SemiconjBy, Ring.mul_inverse_cancel _ hu, Ring.inverse_mul_cancel _ hu]
  have hcomm_inv_V : Commute (Ring.inverse (1 + V)) (V - 1) := by
    rw [Commute, SemiconjBy]
    refine hu.mul_left_cancel (hu.mul_right_cancel ?_)
    calc (1 + V) * (Ring.inverse (1 + V) * (V - 1)) * (1 + V)
        = ((1 + V) * Ring.inverse (1 + V)) * ((V - 1) * (1 + V)) := by simp [mul_assoc]
      _ = (V - 1) * (1 + V) := by rw [Ring.mul_inverse_cancel _ hu, one_mul]
      _ = (1 + V) * (V - 1) := hcomm_V.eq.symm
      _ = (1 + V) * (V - 1) * (Ring.inverse (1 + V) * (1 + V)) := by
          rw [Ring.inverse_mul_cancel _ hu, mul_one]
      _ = (1 + V) * ((V - 1) * Ring.inverse (1 + V)) * (1 + V) := by simp [mul_assoc]
  -- Compare term by term in the degree-`d` expansion.
  rw [cayleyPoly, map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [map_mul, map_pow, map_sub, map_add, Polynomial.aeval_C, Polynomial.aeval_X, map_one,
    Algebra.smul_def]
  rw [← mul_assoc ((1 + V) ^ d), (Algebra.commutes (p.coeff k) ((1 + V) ^ d)).symm, mul_assoc,
    mul_assoc]
  congr 1
  have hV_add : V + 1 = 1 + V := add_comm V 1
  rw [hV_add, hAeq, hcomm_inv_V.symm.mul_pow]
  have hpow : (1 + V) ^ d = (1 + V) ^ (d - k) * (1 + V) ^ k := by
    rw [← pow_add, tsub_add_cancel_of_le hkd]
  calc (V - 1) ^ k * (1 + V) ^ (d - k)
      = (1 + V) ^ (d - k) * (V - 1) ^ k := ((hcomm_V.pow_left (d - k)).pow_right k).symm
    _ = (1 + V) ^ (d - k) * (((1 + V) ^ k * (Ring.inverse (1 + V)) ^ k) * (V - 1) ^ k) := by
          have h1 : (1 + V) ^ k * (Ring.inverse (1 + V)) ^ k = 1 := by
            rw [← hcomm_inv.mul_pow, Ring.mul_inverse_cancel _ hu, one_pow]
          rw [h1, one_mul]
    _ = (1 + V) ^ d * ((V - 1) ^ k * (Ring.inverse (1 + V)) ^ k) := by
          rw [hpow, mul_assoc, mul_assoc, ((hcomm_inv_V.pow_left k).pow_right k).eq]

/-- If `g` is continuous on `closedBall 0 1` and `‖g ζ‖ ≤ c` for all `ζ ∈ closedBall 0 1` with
`ζ ≠ -1`, then `‖g (-1)‖ ≤ c`. -/
private theorem norm_le_at_neg_one_of_continuousOn {g : ℂ → ℂ} {c : ℝ}
    (hg : ContinuousOn g (closedBall (0 : ℂ) 1))
    (hbound : ∀ ζ ∈ closedBall (0 : ℂ) 1, ζ ≠ -1 → ‖g ζ‖ ≤ c) :
    ‖g (-1)‖ ≤ c := by
  set s : ℕ → ℂ := fun n => (-1 : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have hs_lim : Tendsto s atTop (𝓝 (-1 : ℂ)) := by
    have h0 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [s] using tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp h0)
  have hs_mem : ∀ n, s n ∈ closedBall (0 : ℂ) 1 := fun n => by
    rw [mem_closedBall, dist_zero_right]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have heq : s n = (((-1 : ℝ) + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by simp [s]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [inv_pos.mpr hn]
  have hs_ne : ∀ n, s n ≠ -1 := fun n h => by
    have h0 : ((n : ℝ) + 1)⁻¹ = 0 := Complex.ofReal_eq_zero.mp (by linear_combination h)
    exact inv_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0) h0
  have hmem1 : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hlim : Tendsto (fun n => ‖g (s n)‖) atTop (𝓝 ‖g (-1)‖) :=
    ((hg.continuousWithinAt hmem1).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
        (Eventually.of_forall hs_mem))).norm
  exact le_of_tendsto hlim (Eventually.of_forall fun n => hbound (s n) (hs_mem n) (hs_ne n))

/-- Given `p, q : ℂ[X]` with `p.natDegree ≤ q.natDegree`, `q` nonvanishing on `{z | z.re ≤ 0}`,
and `‖p(z) / q(z)‖ ≤ c` there, the Cayley-transformed rational function `cayleyPoly d p /
cayleyPoly d q` defines an element `G : discAlgebra 0 1` bounded by `c`. -/
private theorem exists_discAlgebra_cayleyRational {p q : ℂ[X]} (hq0 : q ≠ 0)
    (hdeg : p.natDegree ≤ q.natDegree) (hq : ∀ z : ℂ, z.re ≤ 0 → q.eval z ≠ 0)
    {c : ℝ} (hc : ∀ z : ℂ, z.re ≤ 0 → ‖p.eval z / q.eval z‖ ≤ c) :
    ∃ G : discAlgebra 0 1,
      (∀ ζ ∈ closedBall (0 : ℂ) 1, ‖DiscAlgebra.extend G ζ‖ ≤ c) ∧
      G * Polynomial.aeval (R := ℂ) (coord 0 1) (cayleyPoly q.natDegree q) =
        Polynomial.aeval (R := ℂ) (coord 0 1) (cayleyPoly q.natDegree p) := by
  set d : ℕ := q.natDegree
  set P : ℂ[X] := cayleyPoly d p
  set Q : ℂ[X] := cayleyPoly d q
  have hQ_ne : ∀ ζ ∈ closedBall (0 : ℂ) 1, Q.eval ζ ≠ 0 := by
    intro ζ hζ
    by_cases hne : ζ = -1
    · subst hne
      rw [eval_cayleyPoly_neg_one]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0) (pow_ne_zero d (by norm_num))
    · rw [eval_cayleyPoly_of_ne_neg_one (d := d) (p := q) le_rfl hne]
      have hζ1 : ζ + 1 ≠ 0 := by intro h; exact hne (eq_neg_of_add_eq_zero_left h)
      exact mul_ne_zero (pow_ne_zero d hζ1) (hq _ (re_cayley_div_nonpos hζ hne))
  set g : ℂ → ℂ := fun ζ => P.eval ζ / Q.eval ζ
  have hg_cont : ContinuousOn g (closedBall (0 : ℂ) 1) :=
    P.continuous.continuousOn.div Q.continuous.continuousOn hQ_ne
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    P.differentiable.differentiableOn.div Q.differentiable.differentiableOn fun ζ hζ =>
      hQ_ne ζ (ball_subset_closedBall hζ)
  have hg_eq : ∀ {ζ : ℂ}, ζ ≠ -1 →
      g ζ = p.eval ((ζ - 1) / (ζ + 1)) / q.eval ((ζ - 1) / (ζ + 1)) := by
    intro ζ hne
    have hζ1 : ζ + 1 ≠ 0 := by intro h; exact hne (eq_neg_of_add_eq_zero_left h)
    simp only [g, P, Q]
    rw [eval_cayleyPoly_of_ne_neg_one (d := d) (p := p) hdeg hne,
      eval_cayleyPoly_of_ne_neg_one (d := d) (p := q) le_rfl hne]
    exact mul_div_mul_left _ _ (pow_ne_zero d hζ1)
  refine ⟨DiscAlgebra.of 0 1 g hg_cont hg_diff, fun ζ hζ => ?_, ?_⟩
  · -- Pointwise bound `‖g ζ‖ ≤ c` on `closedBall 0 1`, using continuity at `ζ = -1`.
    rw [DiscAlgebra.extend_of g hg_cont hg_diff hζ]
    by_cases hne : ζ = -1
    · subst hne
      exact norm_le_at_neg_one_of_continuousOn hg_cont fun w hw hwn => by
        rw [hg_eq hwn]
        exact hc _ (re_cayley_div_nonpos hw hwn)
    · rw [hg_eq hne]
      exact hc _ (re_cayley_div_nonpos hζ hne)
  · refine DiscAlgebra.ext fun ζ hζ => ?_
    rw [extend_mul, Pi.mul_apply, DiscAlgebra.extend_of g hg_cont hg_diff hζ,
      extend_aeval_coord Q hζ, extend_aeval_coord P hζ]
    exact div_mul_cancel₀ _ (hQ_ne ζ hζ)

/-- **Von Neumann's inequality for rational functions of operators with nonpositive numerical
range.** Let `A : H →L[ℂ] H` be a bounded operator on a complex Hilbert space with
`∀ x, (⟪A x, x⟫_ℂ).re ≤ 0`, and let `p, q : ℂ[X]` be complex polynomials such that `q` has no
roots in `{z : ℂ | z.re ≤ 0}` and `‖p.eval z / q.eval z‖ ≤ c` for all `z` with `z.re ≤ 0`.
Then `‖Polynomial.aeval A p * Ring.inverse (Polynomial.aeval A q)‖ ≤ c`. -/
theorem norm_aeval_mul_inverse_le_of_re_inner_nonpos
    {A : H →L[ℂ] H} (hA : ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0)
    (p q : ℂ[X]) (hq : ∀ z : ℂ, z.re ≤ 0 → q.eval z ≠ 0)
    {c : ℝ} (hc : ∀ z : ℂ, z.re ≤ 0 → ‖p.eval z / q.eval z‖ ≤ c) :
    ‖Polynomial.aeval (R := ℂ) A p * Ring.inverse (Polynomial.aeval (R := ℂ) A q)‖ ≤ c := by
  by_cases hp : p = 0
  · subst hp
    simpa using (norm_nonneg _).trans (hc 0 (by simp))
  have hdeg : p.natDegree ≤ q.natDegree := natDegree_le_of_norm_div_bdd hp hq hc
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hq 0 (by simp) (by simp)
  obtain ⟨G, hG_bound, hG_mul⟩ := exists_discAlgebra_cayleyRational hq0 hdeg hq hc
  set V : H →L[ℂ] H := cayleyCoord (1 : H →L[ℂ] H) (-A)
  have hV : ‖V‖ ≤ 1 := norm_cayleyCoord_one_neg_le_one hA
  have hcalc_mul : discAlgebraCalculus V hV G *
      Polynomial.aeval (R := ℂ) V (cayleyPoly q.natDegree q) =
      Polynomial.aeval (R := ℂ) V (cayleyPoly q.natDegree p) := by
    rw [← discAlgebraCalculus_aeval_coord hV, ← discAlgebraCalculus_aeval_coord hV, ← map_mul,
      hG_mul]
  rw [aeval_cayleyPoly_eq hA le_rfl, aeval_cayleyPoly_eq hA hdeg] at hcalc_mul
  have hcomm_G : Commute (discAlgebraCalculus V hV G) ((1 : H →L[ℂ] H) + V) := by
    have h1V : (1 : H →L[ℂ] H) + V = discAlgebraCalculus V hV (1 + coord 0 1) := by simp
    rw [h1V, Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
  have huV : IsUnit ((1 : H →L[ℂ] H) + V) :=
    isUnit_one_add_cayleyCoord_one isUnit_two_clm (-A)
  have hcancel : discAlgebraCalculus V hV G * Polynomial.aeval (R := ℂ) A q =
      Polynomial.aeval (R := ℂ) A p := by
    refine (huV.pow q.natDegree).mul_left_cancel ?_
    rw [← mul_assoc, ← (hcomm_G.pow_right q.natDegree).eq, mul_assoc]
    exact hcalc_mul
  have hG_eq : discAlgebraCalculus V hV G =
      Polynomial.aeval (R := ℂ) A p * Ring.inverse (Polynomial.aeval (R := ℂ) A q) := by
    rw [← hcancel, mul_assoc, Ring.mul_inverse_cancel _ (isUnit_aeval_of_eval_ne_zero hA q hq),
      mul_one]
  rw [← hG_eq]
  exact norm_discAlgebraCalculus_le_of_forall_norm_le_one hV G hG_bound

end RationalVonNeumann

end ContinuousLinearMap
