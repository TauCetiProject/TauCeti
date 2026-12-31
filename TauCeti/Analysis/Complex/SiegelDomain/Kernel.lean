/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Complex.SiegelDomain.Parabolic
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.ImInner

/-!
# The Hermitian kernel of the Siegel domain

Let `E` be a complex inner product space. The height `ρ(u, v) = Im v - ‖u‖²` of the Siegel domain
over `E` is the restriction to the diagonal of the kernel

`K((u, v), (u', v')) = i / 2 * (conj v - v') - ⟪u, u'⟫`,

which is antiholomorphic in the first point and holomorphic in the second. The parabolic group
`P = N ⋊ (M × A)` multiplies `K` by the square of its dilation factor. Under the Cayley transform
`K` corresponds to the kernel `1 - ⟪w, w'⟫` of the unit ball, up to the factor
`1 / (conj (1 - w.snd) * (1 - w'.snd))`. So the invariant distance of two points of the Siegel
domain is a function of `‖K(p, q)‖² / (ρ(p) ρ(q))`.

The real part of `K(p, q)` is the mean of the two heights plus half the square of the horizontal
distance.

## Main definitions

* `TauCeti.siegelKernel`: the kernel `K`.

## Main results

* `TauCeti.siegelKernel_self`: `K(p, p) = ρ(p)`.
* `TauCeti.re_siegelKernel` and `TauCeti.im_siegelKernel`: the real and imaginary parts.
* `TauCeti.SiegelParabolic.siegelKernel_smul_smul`: the transformation rule.
* `TauCeti.siegelKernel_siegelCayley`: the comparison with the ball.
* `TauCeti.SiegelParabolic.exists_le_norm_sub_or_le_abs_im_siegelKernel`: a rotation followed by a
  Heisenberg translation, without fixed point in the Siegel domain, moves the horizontal coordinate
  or changes the kernel by an amount bounded below.
-/

public section

open Complex
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti

attribute [local instance] trivialMulDistribMulAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The **Hermitian kernel of the Siegel domain**,
`K(p, q) = i / 2 * (conj p.2 - q.2) - ⟪p.1, q.1⟫`, whose value at `(p, p)` is the height of `p`. -/
noncomputable def siegelKernel (p q : E × ℂ) : ℂ :=
  I / 2 * (conj p.2 - q.2) - ⟪p.1, q.1⟫_ℂ

theorem siegelKernel_def (p q : E × ℂ) :
    siegelKernel p q = I / 2 * (conj p.2 - q.2) - ⟪p.1, q.1⟫_ℂ :=
  (rfl)

/-- The kernel is Hermitian. -/
@[simp]
theorem conj_siegelKernel (p q : E × ℂ) : conj (siegelKernel p q) = siegelKernel q p := by
  simp only [siegelKernel_def, map_sub, map_mul, map_div₀, conj_I, conj_conj, map_ofNat,
    inner_conj_symm]
  ring

/-- The real part of the kernel is the mean of the two heights plus half the square of the
horizontal distance. -/
theorem re_siegelKernel (p q : E × ℂ) :
    (siegelKernel p q).re = (siegelHeight p + siegelHeight q + ‖p.1 - q.1‖ ^ 2) / 2 := by
  have h := norm_sub_sq (𝕜 := ℂ) p.1 q.1
  have h1 : (I / 2 * (conj p.2 - q.2)).re = (p.2.im + q.2.im) / 2 := by
    rw [div_mul_eq_mul_div, div_ofNat_re, I_mul_re, sub_im, conj_im]
    ring
  rw [RCLike.re_eq_complex_re] at h
  rw [siegelKernel_def, sub_re, h1, siegelHeight_def, siegelHeight_def]
  linarith

/-- The imaginary part of the kernel is `(Re p.2 - Re q.2) / 2 - Im ⟪p.1, q.1⟫`. -/
theorem im_siegelKernel (p q : E × ℂ) :
    (siegelKernel p q).im = (p.2.re - q.2.re) / 2 - (⟪p.1, q.1⟫_ℂ).im := by
  rw [siegelKernel_def, sub_im, div_mul_eq_mul_div, div_ofNat_im, I_mul_im, sub_re, conj_re]

/-- The value of the kernel on the diagonal is the height. -/
@[simp]
theorem siegelKernel_self (p : E × ℂ) : siegelKernel p p = siegelHeight p := by
  apply Complex.ext
  · rw [re_siegelKernel, sub_self, norm_zero, ofReal_re]
    ring
  · have h : (⟪p.1, p.1⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) p.1
    rw [im_siegelKernel, h, ofReal_im]
    ring

/-- Heisenberg translations preserve the kernel. -/
@[simp]
theorem SiegelHeisenberg.siegelKernel_smul_smul (n : SiegelHeisenberg E) (p q : E × ℂ) :
    siegelKernel (n • p) (n • q) = siegelKernel p q := by
  obtain ⟨a, t, rfl⟩ : ∃ a t, n = of a t := ⟨_, _, (of_right_left n).symm⟩
  have ha : ⟪a, a⟫_ℂ = (‖a‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K a
  simp only [SiegelHeisenberg.of_smul, siegelKernel_def, inner_add_left, inner_add_right, ha,
    map_add, map_mul, map_pow, map_ofNat, conj_I, conj_ofReal, inner_conj_symm]
  linear_combination (-(⟪p.1, a⟫_ℂ + (‖a‖ : ℂ) ^ 2 + ⟪a, q.1⟫_ℂ)) * I_sq

/-- **The transformation rule of the kernel**: the element `(n, U, s)` of the parabolic group
multiplies it by `s²`. -/
@[simp]
theorem SiegelParabolic.siegelKernel_smul_smul (g : SiegelParabolic E) (p q : E × ℂ) :
    siegelKernel (g • p) (g • q) = (g.scale : ℂ) ^ 2 * siegelKernel p q := by
  rw [SiegelParabolic.smul_def, SiegelParabolic.smul_def, SiegelHeisenberg.siegelKernel_smul_smul]
  simp only [siegelKernel_def, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map,
    map_mul, map_pow, conj_ofReal]
  ring

/-- **The kernel under the Cayley transform** `C`:
`K(C w, C w') = (1 - ⟪w, w'⟫) / (conj (1 - w.snd) * (1 - w'.snd))`. -/
theorem siegelKernel_siegelCayley {w w' : WithLp 2 (E × ℂ)} (hw : w ∈ siegelCayley.source)
    (hw' : w' ∈ siegelCayley.source) :
    siegelKernel (siegelCayley w) (siegelCayley w') =
      (1 - ⟪w, w'⟫_ℂ) / (conj (1 - w.snd) * (1 - w'.snd)) := by
  have h' : 1 - w'.snd ≠ 0 := sub_ne_zero_of_ne (mem_siegelCayley_source.1 hw').symm
  have h : 1 - conj w.snd ≠ 0 := by
    rw [← map_one conj, ← map_sub, map_ne_zero]
    exact sub_ne_zero_of_ne (mem_siegelCayley_source.1 hw).symm
  have hi : ⟪w, w'⟫_ℂ = ⟪w.fst, w'.fst⟫_ℂ + w'.snd * conj w.snd := WithLp.prod_inner_apply _ _
  rw [siegelKernel_def, siegelCayley_apply, siegelCayley_apply, hi]
  simp only [inner_smul_left, inner_smul_right, map_div₀, map_mul, map_add, map_sub, map_one,
    map_inv₀, conj_I]
  field_simp
  linear_combination (-(2 - 2 * conj w.snd * w'.snd)) * I_sq

/-! ### Elements without fixed point -/

/-- An element of `M ⬝ N` without fixed point in the Siegel domain moves the horizontal coordinate
of every point by at least `δ`, or the kernel of the point and its image has imaginary part at
least `δ` in absolute value. -/
theorem SiegelParabolic.exists_le_norm_sub_or_le_abs_im_siegelKernel [FiniteDimensional ℂ E]
    {p : SiegelParabolic E} (hs : p.scale = 1) (hfix : ∀ z ∈ siegelDomain E, p • z ≠ z) :
    ∃ δ > 0, ∀ z : E × ℂ, δ ≤ ‖(p • z).1 - z.1‖ ∨ δ ≤ |(siegelKernel z (p • z)).im| := by
  obtain ⟨a, t, U, rfl⟩ : ∃ (a : E) (t : ℝ) (U : E ≃ₗᵢ[ℂ] E),
      p = .inl (.of a t) * .inr (U, 1) := by
    refine ⟨p.left.right.toAdd, p.left.left.toAdd, p.right.1, ?_⟩
    rw [SiegelHeisenberg.of_right_left, ← eq_inl_mul_inr_of_scale_eq_one hs]
  let S : E →ₗ[ℂ] E := LinearMap.id - U.toLinearEquiv.toLinearMap
  have hS (u : E) : S u = u - U u := by simp [S]
  by_cases ha : a ∈ LinearMap.range S
  · obtain ⟨u₀, rfl⟩ := ha
    obtain ⟨τ, hτ⟩ := exists_inl_of_sub_mul_inr_smul_of_smul_eq U u₀ t
    rw [← hS] at hτ
    -- After conjugation the element is `(u, v) ↦ (U u, v + τ)`, with `τ ≠ 0`.
    have hτ0 : τ ≠ 0 := by
      rintro rfl
      refine hfix (SiegelHeisenberg.of u₀ 0 • ((0 : E), I)) (by simp [mem_siegelDomain]) ?_
      rw [hτ]
      simp
    obtain ⟨C, hC, hCU⟩ := U.toLinearIsometry.exists_abs_im_inner_apply_le
    refine ⟨min 1 (|τ| / (4 * (C + 1))), by positivity, fun z ↦ or_iff_not_imp_left.2 fun hz ↦ ?_⟩
    obtain ⟨w, rfl⟩ : ∃ w, SiegelHeisenberg.of u₀ 0 • w = z :=
      ⟨(SiegelHeisenberg.of u₀ 0)⁻¹ • z, smul_inv_smul _ _⟩
    rw [hτ] at hz ⊢
    rw [SiegelHeisenberg.siegelKernel_smul_smul, im_siegelKernel]
    simp only [SiegelHeisenberg.of_smul, add_sub_add_right_eq_sub, not_le, lt_min_iff] at hz
    obtain ⟨hz1, hz2⟩ := hz
    have h1 : |(⟪w.1, U w.1⟫_ℂ).im| ≤ C * ‖U w.1 - w.1‖ ^ 2 := by
      simpa only [LinearIsometryEquiv.coe_toLinearIsometry, RCLike.im_eq_complex_im] using hCU w.1
    have h2 : C * ‖U w.1 - w.1‖ ^ 2 ≤ |τ| / 4 := by
      rw [lt_div_iff₀ (by positivity)] at hz2
      nlinarith [norm_nonneg (U w.1 - w.1), mul_nonneg hC (norm_nonneg (U w.1 - w.1))]
    have h3 : |τ| / (4 * (C + 1)) ≤ |τ| / 4 := by gcongr; linarith
    have h4 : (w.2.re - (w.2 + (τ : ℂ)).re) / 2 - (⟪w.1, U w.1⟫_ℂ).im =
        -(τ / 2 + (⟪w.1, U w.1⟫_ℂ).im) := by
      rw [add_re, ofReal_re]
      ring
    have h5 := abs_sub_abs_le_abs_add (τ / 2) (⟪w.1, U w.1⟫_ℂ).im
    rw [abs_div, abs_two] at h5
    rw [h4, abs_neg]
    linarith [min_le_right 1 (|τ| / (4 * (C + 1)))]
  · -- The horizontal displacement is the distance from `a` to a point of the range of `1 - U`.
    have hcl : IsClosed (LinearMap.range S : Set E) := Submodule.isClosed_of_finiteDimensional _
    refine ⟨Metric.infDist a (LinearMap.range S), (hcl.notMem_iff_infDist_pos ⟨0, zero_mem _⟩).1 ha,
      fun z ↦ .inl ((Metric.infDist_le_dist_of_mem (LinearMap.mem_range_self S z.1)).trans_eq ?_)⟩
    rw [inl_mul_inr_smul, SiegelHeisenberg.of_smul, hS, dist_eq_norm]
    dsimp only
    congr 1
    abel

end TauCeti
