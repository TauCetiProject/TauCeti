/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Module
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Module.Basic

/-!
# Basic lemmas on normed scalar actions and modules

This file collects elementary facts about scalar actions on seminormed additive groups and real
normed spaces:

* `LinearMap.eq_zero_of_norm_apply_le`: a linear map with globally bounded values over a
  nontrivially normed field is zero.
* `TauCeti.isOpen_exists_mem_norm_sum_lt`: existence of a small finite linear combination
  with coefficients in a fixed set is an open condition on a family of vectors.
* `RingHomIsometric.intCastRingHom`: in a seminormed ring in which `ℤ` acts isometrically and
  `‖1‖ = 1`, such as `ℝ` or `ℂ`, `Int.castRingHom R` preserves norms, making lemmas stated for a
  `RingHomIsometric` ring homomorphism (such as `Polynomial.supNorm_map`) apply to integer
  polynomials.
* `TauCeti.norm_sum_smul_le_sum_div_mul`: when scalar coefficients satisfy `‖a i‖ * r i ≤ b`
  against positive weights `r i`, the combination `∑ i ∈ s, a i • u i` has norm at most
  `(∑ i ∈ s, ‖u i‖ / r i) * b`; in particular, strict-generator representations yield uniformly
  norm-bounded preimages along linear maps.
* `TauCeti.norm_sum_smul_le_sum_norm_mul` and `TauCeti.norm_sum_smul_sub_smul_le`: when vectors
  satisfy `‖u i‖ ≤ C` (or perturbations satisfy `‖u i - v i‖ ≤ δ`) on `s`, the scalar-weighted sum
  `∑ i ∈ s, a i • u i` (or difference `∑ i ∈ s, a i • u i - ∑ i ∈ s, a i • v i`) has norm at most
  `(∑ i ∈ s, ‖a i‖) * C` (respectively `(∑ i ∈ s, ‖a i‖) * δ`).
* `TauCeti.norm_sub_sum_smul_le`: if `a = ∑ i ∈ s, χ i • a` with `∑ i ∈ s, ‖χ i‖ ≤ 1`, then
  `∑ i ∈ s, g i • b i` is close to `a` when `b i` is close to `a` wherever `χ i ≠ 0`, and `g i` is
  close to `χ i`.
* `TauCeti.norm_sum_smul_le_add_of_norm_sub_le`: moving each coefficient by at most `r`
  changes the norm of the finite sum by at most `r ∑ i ∈ s, ‖x i‖`.
* `TauCeti.norm_sum_range_smul_le_of_bounded_prefix` bounds a weighted sum by the prefix bound
  times the sum of the last weight's norm and the variation, using `Finset.sum_range_by_parts`.
  The nonnegative decreasing case gives `TauCeti.norm_sum_range_smul_le_of_antitoneOn` and
  its finite-tuple form `TauCeti.norm_sum_fin_smul_le_of_antitone`, as well as the interval
  bound `TauCeti.norm_sum_Ioc_smul_le`.
* `TauCeti.norm_sqrt_smul_sq`: scaling a vector by `√a`, `a ≥ 0`, multiplies its squared norm by
  `a`.
* `TauCeti.norm_inv_sqrt_smul_sq`: scaling a vector by `(√a)⁻¹`, `a ≥ 0`, divides its squared
  norm by `a`.
* `TauCeti.norm_smul_sq_div`: `‖c • x‖² / c = c ‖x‖²` for every real `c`.
* `TauCeti.mul_norm_inv_smul_sq_le`: if `‖x‖² ≤ b c` with `0 ≤ c`, then `b ‖b⁻¹ • x‖² ≤ c`, also
  for `b = 0`.
* `TauCeti.sum_norm_inv_sqrt_smul_sq_le`: replacing each vector of a finite family by `n` copies
  scaled by `(√n)⁻¹` does not increase the sum of the squared norms.
* `TauCeti.norm_inv_norm_smul_smul`, `TauCeti.norm_sqrt_inv_norm_smul_smul`: rescaling `r • x` by
  `‖x‖⁻¹` gives norm `‖r‖` when `‖x‖ ≠ 0`, and rescaling it by `‖x‖^{-1/2}` gives norm
  `‖r‖ ‖x‖^{1/2}`.
* `TauCeti.norm_inv_norm_sq_smul`: rescaling `x` by `(‖x‖ ^ 2)⁻¹` gives norm `‖x‖⁻¹`.
* `TauCeti.norm_inv_smul_le_of_le_mul_norm_smul`: for `t ≠ 0`, a bound
  `‖v‖ ≤ C * ‖t • e‖` implies `‖t⁻¹ • v‖ ≤ C * ‖e‖`.
* `TauCeti.norm_sum_choose_smul_le`: a binomially weighted sum `∑ j ≤ r, (r choose j) • w j` of
  vectors of norm at most `c` has norm at most `2 ^ r * c`.
* `TauCeti.norm_neg_one_pow_smul`: the sign `(-1) ^ n` does not change norms.
* `TauCeti.eNorm_smul_sub_self_le`: `‖c • x - x‖ₑ ≤ (‖c‖ₑ + 1) ‖x‖ₑ`, the domination of the
  error of a scalar multiplier by `x` itself.
* `TauCeti.norm_smul_sq_div_add_norm_smul_sq`: the ratio `‖u‖² / (‖u‖² + ‖v‖²)` is unchanged when
  `u` and `v` are scaled by the same nonzero scalar.
* `TauCeti.norm_sq_add_norm_sq_ne_zero`: a nonzero pair `p` has `‖p.1‖² + ‖p.2‖² ≠ 0`.
* `TauCeti.ne_zero_and_one_half_le_norm_fst_sq_div_or`: at a nonzero pair `p`, one of the
  components is nonzero and its squared norm is at least half of `‖p.1‖² + ‖p.2‖²`.
* `TauCeti.norm_smul_add_smul_sq_le`: the Cauchy–Schwarz bound
  `‖a • v + b • w‖² ≤ (a² + b²) (‖v‖² + ‖w‖²)` for real scalars.
* `TauCeti.norm_one_sub_smul_add_smul_le`: closed balls are convex, so `‖(1 - s) • x + s • y‖ ≤ C`
  when `‖x‖ ≤ C`, `‖y‖ ≤ C` and `s ∈ [0, 1]`.
* `TauCeti.mul_norm_le_two_mul_norm_of_norm_sub_smul_le`: a vector within `K * a ^ 2` of the real
  multiple `a • v`, with `|a| * (2 * K) ≤ ‖v‖`, still has norm at least half of `|a| * ‖v‖`.
* `TauCeti.norm_smul_le_mul_norm_of_support_subset`: a multiplier bounded by `K` on a set
  containing the support of `f` gives `‖g • f‖ ≤ K ‖f‖` everywhere.
* `TauCeti.norm_smul_add_smul_sq_add_norm_neg_smul_add_smul_sq_le` and
  `TauCeti.le_two_mul_norm_smul_add_smul_sq_add_norm_neg_smul_add_smul_sq`: for the conformal
  linear map `(1, 0) ↦ (a, b)`, `(0, 1) ↦ (-b, a)` of the plane, the sum `‖X‖² + ‖Y‖²` of the
  squared norms of the values of a linear map on the coordinate vectors and the same sum
  `‖a • X + b • Y‖² + ‖(-b) • X + a • Y‖²` after composing with the conformal map agree up to the
  conformal factor `a² + b²` and a factor `2`. These compare `W^{1,2}` densities under a
  holomorphic change of coordinates.
* `TauCeti.edist_map_smul`: evaluating two linear maps at `r • a` scales their extended
  distance by `‖r‖ₑ`.
* `TauCeti.norm_div_norm_smul_le`: for a bounded real scalar action, rescaling a vector `y` by
  `τ / ‖y‖` gives a vector of norm at most `‖τ‖`, for any real `τ` (exactly `‖τ‖` when `‖y‖ ≠ 0`
  and the action preserves norms; `0` when `‖y‖ = 0`). In particular
  `TauCeti.norm_inv_norm_smul_le_one`: normalizing `y` by its norm gives a vector of norm at
  most `1`.
* `Continuous.div_norm_smul`: for a continuous real scalar action and continuous `τ` and `y`, the
  radial rescaling `p ↦ (τ p / ‖y p‖) • y p` is continuous as long as `τ` vanishes on the frontier
  of the locus where `‖y‖` vanishes.
* `TauCeti.norm_le_norm_inv_two_smul_add_add_norm_inv_two_smul_sub`: splitting `x` into the
  midpoint `2⁻¹ • (x + y)` and the half difference `2⁻¹ • (x - y)` bounds `‖x‖` by the sum of
  their norms, for instance `‖F‖ ≤ ‖F⁺‖ + ‖F⁻‖` for the self-dual and anti-self-dual parts.
* `TauCeti.enorm_le_max_enorm_sub_enorm_neg_sub`: on a real seminormed space, a point `c` is at
  extended distance at least `‖x‖ₑ` from `x` or from `-x`.
* `TauCeti.two_mul_norm_le_norm_add_norm_of_add_eq` and `TauCeti.lt_norm_or_lt_norm_of_add_eq`:
  on a real seminormed space, if `a + b = v + v` then `2 ‖v‖ ≤ ‖a‖ + ‖b‖`, so one of `‖a‖` and
  `‖b‖` exceeds any `t < ‖v‖`.
* `TauCeti.exists_nsmul_eq_and_norm_eq_div`: on a real normed space every `x` is `n • y` with
  `‖y‖ = ‖x‖ / n`, for `n ≠ 0`.
* `TauCeti.nonneg_of_forall_norm_eq_abs_le`: a bound on the absolute values of a real function on
  a sphere of nonnegative radius in a nontrivial real normed space is nonnegative.
* `IsOpen.diam_pos`: a nonempty bounded open set in a nontrivial real normed space has positive
  diameter.
* `Metric.norm_inv_diam_smul_sub_le_one`: the difference of two points of a set, rescaled by its
  diameter, has norm at most one.
* `Units.norm_coe_zpow_smul`, `Units.exists_zpow_smul_mem_annulus`: on the nonzero vectors of a
  normed space, the dilation by `cᵏ` for a unit `c` of the scalar field multiplies norms by
  `‖c‖ ^ k`, so for `1 < ‖c‖` every orbit meets the annulus `1 ≤ ‖v‖ < ‖c‖`.
* `Units.coe_zpow_smul_of_eq_algebraMap`: a unit that is the image of a real `r` acts on nonzero
  vectors by powers of `r`.
* `LipschitzWith.smul_const`: if a scalar function `f` is `K`-Lipschitz, then `y ↦ f y • c` is
  `K ‖c‖`-Lipschitz.
* `LinearMap.norm_apply_le_sum_norm_mul`: for a semilinear map `L : (ι → R) →ₛₗ[σ] F` on a
  finite product over a semiring, into a seminormed group with a bounded scalar action of a
  seminormed ring `S`, the values at the coordinate vectors bound every value:
  `‖L v‖ ≤ ∑ j, ‖σ (v j)‖ * ‖L (Pi.single j 1)‖`. For the sup norm, `‖σ r‖ ≤ ‖r‖` and a bound `M`
  on the values at the coordinate vectors this gives `‖L v‖ ≤ #ι * ‖v‖ * M`.
* `LinearMap.norm_inv_smul_sub_apply`: for a semilinear map `L : E →ₛₗ[σ] F` from any module `E`
  over a semiring, neither of which needs a norm, into a seminormed group with a bounded scalar
  action of a normed division ring, and `σ t ≠ 0`, rescaling by `(σ t)⁻¹` turns the error at
  `t • v` into the error at `v`: `‖(σ t)⁻¹ • w - L v‖ = ‖σ t‖⁻¹ * ‖w - L (t • v)‖`. No continuity
  of `L` is needed.
* `NormedSpace.Core.induced`: pulling back a `NormedSpace.Core` along an injective
  norm-preserving linear map.
* `NormedAddCommGroup.ofCore_toPseudoMetricSpace`,
  `NormedAddCommGroup.ofCore_toTopologicalSpace`, and
  `NormedAddCommGroup.completeSpace_ofCore`: constructing a `NormedAddCommGroup` via `ofCore`
  on a type already carrying a `SeminormedAddCommGroup` recovers the same pseudometric,
  topological, and completeness structures.
* `NormedSpace.exists_embedding_lt_norm`: in a family of normed spaces over a common nontrivially
  normed field with infinitely many nontrivial fibres, there is an embedding `f : ℕ ↪ ι` and vectors
  `w n : E (f n)` with `r n < ‖w n‖` for any prescribed `r : ℕ → ℝ`.

The coordinate bound is adapted from [KLS](https://github.com/human-ai-mathematics/kls-lean),
commit `65810c73f9dd7945fc646ab484cb19d673f5291d`,
`formalization/FunctionalInequalities/Analysis/Sard/Disk.lean`.
-/

public section

/-- The cast from `ℤ` is norm-preserving in a normed ring in which `ℤ` acts isometrically and
`‖1‖ = 1`, such as `ℝ` or `ℂ`. -/
instance RingHomIsometric.intCastRingHom {R : Type*} [SeminormedRing R]
    [NormSMulClass ℤ R] [NormOneClass R] : RingHomIsometric (Int.castRingHom R) where
  norm_map {n} := by simp [norm_intCast_eq_abs_mul_norm_one, Int.norm_eq_abs]

namespace TauCeti

/-- Dividing an increment bound by a nonzero step cancels the scale of the direction. -/
theorem norm_inv_smul_le_of_le_mul_norm_smul {𝕜 E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {v : F} {e : E} {t : 𝕜} {C : ℝ} (ht : t ≠ 0) (h : ‖v‖ ≤ C * ‖t • e‖) :
    ‖t⁻¹ • v‖ ≤ C * ‖e‖ := by
  calc
    _ = ‖t‖⁻¹ * ‖v‖ := by rw [norm_smul, norm_inv]
    _ ≤ ‖t‖⁻¹ * (C * ‖t • e‖) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [norm_smul]; field_simp

/-- Having a small linear combination with coefficients in any fixed set is an open condition
on a family of vectors, with a fixed finite set of indices. -/
theorem isOpen_exists_mem_norm_sum_lt {𝕜 E ι : Type*} [SeminormedAddCommGroup E]
    [SMul 𝕜 E] [ContinuousConstSMul 𝕜 E] (s : Finset ι) (S : Set (ι → 𝕜)) (t : ℝ) :
    IsOpen {v : ι → E | ∃ c ∈ S, ‖∑ i ∈ s, c i • v i‖ < t} := by
  simp only [← exists_prop, Set.ofPred_exists]
  exact isOpen_biUnion fun c _ ↦ isOpen_lt (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).const_smul (c i)).norm continuous_const

/-- If scalar coefficients `a i` satisfy `‖a i‖ * r i ≤ b` against positive weights `r i`, then
`‖∑ i ∈ s, a i • u i‖ ≤ (∑ i ∈ s, ‖u i‖ / r i) * b`. -/
theorem norm_sum_smul_le_sum_div_mul {ι A E : Type*} [SeminormedAddGroup A]
    [SeminormedAddCommGroup E] [SMulZeroClass A E] [IsBoundedSMul A E] {s : Finset ι}
    {r : ι → ℝ} (hr : ∀ i ∈ s, 0 < r i) {u : ι → E} {a : ι → A} {b : ℝ}
    (ha : ∀ i ∈ s, ‖a i‖ * r i ≤ b) :
    ‖∑ i ∈ s, a i • u i‖ ≤ (∑ i ∈ s, ‖u i‖ / r i) * b := by
  calc ‖∑ i ∈ s, a i • u i‖
      ≤ ∑ i ∈ s, ‖a i • u i‖ := norm_sum_le s _
    _ ≤ ∑ i ∈ s, ‖a i‖ * ‖u i‖ := Finset.sum_le_sum fun _ _ ↦ norm_smul_le _ _
    _ ≤ ∑ i ∈ s, ‖u i‖ / r i * b := Finset.sum_le_sum fun i hi ↦ by
        calc ‖a i‖ * ‖u i‖
            ≤ b / r i * ‖u i‖ :=
              mul_le_mul_of_nonneg_right ((le_div_iff₀ (hr i hi)).mpr (ha i hi)) (norm_nonneg _)
          _ = ‖u i‖ / r i * b := by ring
    _ = (∑ i ∈ s, ‖u i‖ / r i) * b := (Finset.sum_mul s _ b).symm

/-- If each vector `u i` on `s` has norm at most `C`, then
`‖∑ i ∈ s, a i • u i‖ ≤ (∑ i ∈ s, ‖a i‖) * C`. -/
theorem norm_sum_smul_le_sum_norm_mul {ι A E : Type*} [SeminormedAddGroup A]
    [SeminormedAddCommGroup E] [SMulZeroClass A E] [IsBoundedSMul A E] {s : Finset ι}
    {a : ι → A} {u : ι → E} {C : ℝ} (hu : ∀ i ∈ s, ‖u i‖ ≤ C) :
    ‖∑ i ∈ s, a i • u i‖ ≤ (∑ i ∈ s, ‖a i‖) * C := by
  rw [Finset.sum_mul]
  exact norm_sum_le_of_le s fun i hi ↦
    (norm_smul_le (a i) (u i)).trans (mul_le_mul_of_nonneg_left (hu i hi) (norm_nonneg (a i)))

/-- Perturbing each vector in `∑ i ∈ s, a i • u i` by at most `δ` in norm changes the sum by at
most `(∑ i ∈ s, ‖a i‖) * δ`. -/
theorem norm_sum_smul_sub_smul_le {ι A E : Type*} [SeminormedAddGroup A]
    [SeminormedAddCommGroup E] [DistribSMul A E] [IsBoundedSMul A E] {s : Finset ι}
    {a : ι → A} {u v : ι → E} {δ : ℝ} (huv : ∀ i ∈ s, ‖u i - v i‖ ≤ δ) :
    ‖∑ i ∈ s, a i • u i - ∑ i ∈ s, a i • v i‖ ≤ (∑ i ∈ s, ‖a i‖) * δ := by
  simpa only [smul_sub, Finset.sum_sub_distrib] using
    norm_sum_smul_le_sum_norm_mul (a := a) huv

/-- **Approximation by a subpartition of unity with perturbed coefficients.** Let
`a = ∑ i ∈ s, χ i • a` with `∑ i ∈ s, ‖χ i‖ ≤ 1`. If `‖a - b i‖ ≤ ε` whenever `χ i ≠ 0`, and
`‖χ i - g i‖ * ‖b i‖ ≤ δ` for all `i ∈ s`, then `∑ i ∈ s, g i • b i` is within `ε + #s * δ` of
`a`. -/
theorem norm_sub_sum_smul_le {ι A E : Type*} [SeminormedRing A] [SeminormedAddCommGroup E]
    [Module A E] [IsBoundedSMul A E] {s : Finset ι} {a : E} {b : ι → E} {χ g : ι → A} {ε δ : ℝ}
    (hε : 0 ≤ ε) (hχ : ∑ i ∈ s, ‖χ i‖ ≤ 1) (ha : ∑ i ∈ s, χ i • a = a)
    (hb : ∀ i ∈ s, χ i ≠ 0 → ‖a - b i‖ ≤ ε) (hg : ∀ i ∈ s, ‖χ i - g i‖ * ‖b i‖ ≤ δ) :
    ‖a - ∑ i ∈ s, g i • b i‖ ≤ ε + s.card * δ := by
  have h : a - ∑ i ∈ s, g i • b i = ∑ i ∈ s, χ i • (a - b i) + ∑ i ∈ s, (χ i - g i) • b i := by
    simp only [smul_sub, sub_smul, Finset.sum_sub_distrib, ha]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖∑ i ∈ s, χ i • (a - b i)‖ ≤ ∑ i ∈ s, ‖χ i‖ * ε := norm_sum_le_of_le _ fun i hi ↦ by
          rcases eq_or_ne (χ i) 0 with h₀ | h₀
          · simp [h₀]
          · exact (norm_smul_le _ _).trans
              (mul_le_mul_of_nonneg_left (hb i hi h₀) (norm_nonneg _))
      _ ≤ ε := by
          rw [← Finset.sum_mul]
          exact mul_le_of_le_one_left hε hχ
  · calc ‖∑ i ∈ s, (χ i - g i) • b i‖ ≤ ∑ _i ∈ s, δ :=
          norm_sum_le_of_le _ fun i hi ↦ (norm_smul_le _ _).trans (hg i hi)
      _ = s.card * δ := by simp

/-- Moving coefficients by at most `r` changes the norm of their finite sum by at most
`r ∑ i ∈ s, ‖x i‖`. -/
theorem norm_sum_smul_le_add_of_norm_sub_le {ι A E : Type*} [SeminormedRing A]
    [SeminormedAddCommGroup E] [Module A E] [IsBoundedSMul A E] {s : Finset ι}
    {u θ : ι → A} {r : ℝ}
    (h : ∀ i ∈ s, ‖u i - θ i‖ ≤ r) (x : ι → E) :
    ‖∑ i ∈ s, u i • x i‖ ≤ ‖∑ i ∈ s, θ i • x i‖ + r * ∑ i ∈ s, ‖x i‖ := by
  calc ‖∑ i ∈ s, u i • x i‖ = ‖∑ i ∈ s, θ i • x i + ∑ i ∈ s, (u i - θ i) • x i‖ := by
        simp [sub_smul, Finset.sum_sub_distrib]
    _ ≤ ‖∑ i ∈ s, θ i • x i‖ + r * ∑ i ∈ s, ‖x i‖ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        simpa only [div_one, mul_comm] using
          norm_sum_smul_le_sum_div_mul (r := fun _ ↦ 1) (fun _ _ ↦ one_pos)
            (a := fun i ↦ u i - θ i) (fun i hi ↦ by simpa using h i hi)

section SummationByParts

open Finset

/-- If the prefix sums of `a` through length `n` have norm at most `B`, the weighted sum is
bounded by `B` times the sum of `‖w (n - 1)‖` and the variation of the weights. -/
theorem norm_sum_range_smul_le_of_bounded_prefix {R E : Type*} [SeminormedRing R]
    [SeminormedAddCommGroup E] [Module R E] [IsBoundedSMul R E] {a : ℕ → E} {w : ℕ → R}
    {B : ℝ} {n : ℕ} (ha : ∀ k ≤ n, ‖∑ i ∈ range k, a i‖ ≤ B) :
    ‖∑ i ∈ range n, w i • a i‖ ≤
      B * (‖w (n - 1)‖ + ∑ i ∈ range (n - 1), ‖w (i + 1) - w i‖) := by
  rw [sum_range_by_parts, mul_add, mul_comm B ‖w (n - 1)‖, mul_comm B (∑ _ ∈ _, _)]
  refine norm_sub_le_of_le ((norm_smul_le _ _).trans ?_) ?_
  · exact mul_le_mul_of_nonneg_left (ha n le_rfl) (norm_nonneg _)
  · exact norm_sum_smul_le_sum_norm_mul fun i hi ↦ ha (i + 1) (by
      have hi' := mem_range.mp hi
      lia)

/-- **Abel's inequality** for a finite sum. If the prefix sums of `a` through length `n` have
norm at most `B` and the weights are antitone on `Set.Iio n` with `0 ≤ w (n - 1)`, the
weighted sum has norm at most `B * w 0`. For `n = 0`, the weight condition is `0 ≤ w 0`. -/
theorem norm_sum_range_smul_le_of_antitoneOn {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    [IsBoundedSMul ℝ E] {a : ℕ → E} {w : ℕ → ℝ} {B : ℝ} {n : ℕ}
    (ha : ∀ k ≤ n, ‖∑ i ∈ range k, a i‖ ≤ B)
    (hw : AntitoneOn w (Set.Iio n)) (hw₀ : 0 ≤ w (n - 1)) :
    ‖∑ i ∈ range n, w i • a i‖ ≤ B * w 0 := by
  have hvar : ∑ i ∈ range (n - 1), ‖w (i + 1) - w i‖ = w 0 - w (n - 1) := by
    rw [← sum_range_sub' w (n - 1)]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    have h := hw (Set.mem_Iio.mpr (by lia : i < n))
      (Set.mem_Iio.mpr (by lia : i + 1 < n)) (Nat.le_succ i)
    rw [Real.norm_of_nonpos (sub_nonpos.mpr h), neg_sub]
  have htotal : ‖w (n - 1)‖ + ∑ i ∈ range (n - 1), ‖w (i + 1) - w i‖ = w 0 := by
    rw [Real.norm_of_nonneg hw₀, hvar]
    ring
  simpa only [htotal] using norm_sum_range_smul_le_of_bounded_prefix (w := w) ha

/-- **Abel's inequality** for a finite tuple. If every prefix sum `∑ j ∈ Iic k, x j` has norm at
most `B` and the weights decrease in `[0, C]`, then the full weighted sum `∑ i, a i • x i` has
norm at most `B * C`, where `B` and `C` are nonnegative. -/
theorem norm_sum_fin_smul_le_of_antitone {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    [IsBoundedSMul ℝ E] {n : ℕ} {x : Fin n → E} {a : Fin n → ℝ} {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : ∀ k, ‖∑ j ∈ Iic k, x j‖ ≤ B) (ha : Antitone a)
    (ha₀ : ∀ i, 0 ≤ a i) (ha₁ : ∀ i, a i ≤ C) :
    ‖∑ i, a i • x i‖ ≤ B * C := by
  let w (i : ℕ) := if hi : i < n then a ⟨i, hi⟩ else 0
  let v (i : ℕ) := if hi : i < n then x ⟨i, hi⟩ else 0
  have hpref (k : ℕ) (hk : k ≤ n) : ‖∑ j ∈ range k, v j‖ ≤ B := by
    rcases k with _ | k
    · simpa using hB
    · let i : Fin n := ⟨k, hk⟩
      rw [← Fin.sum_Iic_eq_sum_range v i]
      simpa [v] using hx i
  have hw : AntitoneOn w (Set.Iio n) := by
    intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    simpa [w, hi, hj] using ha (Fin.mk_le_mk.mpr hij : (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩)
  have hw₀ : 0 ≤ w (n - 1) := by simp only [w]; split <;> simp [ha₀]
  have hw₁ : w 0 ≤ C := by simp only [w]; split <;> simp [ha₁, hC]
  have h := (norm_sum_range_smul_le_of_antitoneOn hpref hw hw₀).trans
    (mul_le_mul_of_nonneg_left hw₁ hB)
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ w i • v i)] at h
  simpa [w, v] using h

/-- **Abel's inequality** for a block of a series. If the partial sums `∑ k ∈ Icc 1 n, a k`
for `K ≤ n ≤ max K M` have norm at most `B`, and the real weights are antitone on `(K, M]` with
nonnegative last weight, then `‖∑ n ∈ Ioc K M, w n • a n‖ ≤ 2 * B * w (K + 1)`.
For an empty block the weight condition is `0 ≤ w (K + 1)`. Mathlib's
`Finset.abs_sum_mul_le_mul_of_abs_sum_range_le` is the corresponding inequality in a linearly
ordered ring. -/
theorem norm_sum_Ioc_smul_le {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    [IsBoundedSMul ℝ E] {a : ℕ → E} {w : ℕ → ℝ} {B : ℝ} {K M : ℕ}
    (hw : AntitoneOn w (Set.Ioc K M)) (hw₀ : 0 ≤ w (max (K + 1) M))
    (ha : ∀ n, K ≤ n → n ≤ max K M → ‖∑ k ∈ Icc 1 n, a k‖ ≤ B) :
    ‖∑ n ∈ Ioc K M, w n • a n‖ ≤ 2 * B * w (K + 1) := by
  have hshift (n : ℕ) : ∑ i ∈ Icc 1 n, a i = ∑ i ∈ range n, a (1 + i) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have hprefix (k : ℕ) (hk : k ≤ M - K) : ‖∑ i ∈ range k, a (K + 1 + i)‖ ≤ 2 * B := by
    have hsub := sum_range_add_sub_sum_range (fun i ↦ a (1 + i)) K k
    simp only [← hshift, ← Nat.add_assoc, Nat.add_comm 1 K] at hsub
    rw [← hsub, two_mul]
    exact norm_sub_le_of_le (ha _ (by omega) (by omega)) (ha K le_rfl (le_max_left _ _))
  have hanti : AntitoneOn (fun i ↦ w (K + 1 + i)) (Set.Iio (M - K)) := by
    intro i hi j hj hij
    have hi' := Set.mem_Iio.mp hi
    have hj' := Set.mem_Iio.mp hj
    exact hw (Set.mem_Ioc.mpr ⟨by omega, by omega⟩)
      (Set.mem_Ioc.mpr ⟨by omega, by omega⟩) (by omega)
  have hlast : K + 1 + (M - K - 1) = max (K + 1) M := by omega
  rw [sum_Ioc_eq_sum_range]
  have h := norm_sum_range_smul_le_of_antitoneOn (n := M - K)
    hprefix hanti (by simpa only [hlast] using hw₀)
  simpa only [Nat.add_zero] using h

end SummationByParts

/-- The squared norm of a vector scaled by the square root of `a ≥ 0` is multiplied by `a`. -/
theorem norm_sqrt_smul_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ}
    (ha : 0 ≤ a) (x : E) : ‖√a • x‖ ^ 2 = a * ‖x‖ ^ 2 := by
  simp [norm_smul, mul_pow, Real.sq_sqrt ha]

/-- The squared norm of a vector scaled by the inverse square root of `a ≥ 0` is divided by `a`. -/
theorem norm_inv_sqrt_smul_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ}
    (ha : 0 ≤ a) (x : E) : ‖(√a)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / a := by
  simp [norm_smul, mul_pow, Real.sq_sqrt ha, div_eq_inv_mul]

/-- Dividing the squared norm of `c • x` by the real scalar `c` gives `c ‖x‖²`; for `c = 0` both
sides vanish. -/
theorem norm_smul_sq_div {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    (x : E) : ‖c • x‖ ^ 2 / c = c * ‖x‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_sq_cancel]

/-- If `0 ≤ c`, then dividing `x` with `‖x‖² ≤ b c` by `b` gives an element whose squared norm,
weighted by `b`, is at most `c`. The degenerate case `b = 0` is included. -/
theorem mul_norm_inv_smul_sq_le {E : Type*} [Norm E] [SMul ℝ E] [NormSMulClass ℝ E]
    {b c : ℝ} (hc : 0 ≤ c) {x : E} (hx : ‖x‖ ^ 2 ≤ b * c) : b * ‖b⁻¹ • x‖ ^ 2 ≤ c := by
  rcases le_or_gt b 0 with hb | hb
  · exact (mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg _)).trans hc
  · have h : b * ‖b⁻¹ • x‖ ^ 2 = b⁻¹ * ‖x‖ ^ 2 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hb.le]
      field_simp
    rwa [h, inv_mul_le_iff₀ hb]

/-- Replacing each vector of a finite family by `n` copies scaled by `(√n)⁻¹` does not increase
the sum of the squared norms. -/
theorem sum_norm_inv_sqrt_smul_sq_le {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (v : ι → E) (n : ℕ) :
    ∑ j : ι × Fin n, ‖(√(n : ℝ))⁻¹ • v j.1‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
  simp only [norm_inv_sqrt_smul_sq (Nat.cast_nonneg n), Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rw [mul_div_cancel₀ _ (by positivity)]

/-- Rescaling `r • x` by `‖x‖⁻¹` gives a vector of norm `‖r‖`, when `‖x‖ ≠ 0`. -/
theorem norm_inv_norm_smul_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : ‖x‖ ≠ 0) (r : ℝ) : ‖‖x‖⁻¹ • (r • x)‖ = ‖r‖ := by
  rw [norm_smul, norm_smul, norm_inv, norm_norm, mul_left_comm, inv_mul_cancel₀ hx, mul_one]

/-- Rescaling `r • x` by `‖x‖^{-1/2}` gives a vector of norm `‖r‖ ‖x‖^{1/2}`. -/
theorem norm_sqrt_inv_norm_smul_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (r : ℝ) : ‖√‖x‖⁻¹ • (r • x)‖ = ‖r‖ * √‖x‖ := by
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_left_comm,
    Real.sqrt_inv, inv_mul_eq_div, Real.div_sqrt]

/-- Rescaling `x` by `(‖x‖ ^ 2)⁻¹` gives a vector of norm `‖x‖⁻¹`. -/
@[simp]
theorem norm_inv_norm_sq_smul {E : Type*} [Norm E] [SMul ℝ E] [NormSMulClass ℝ E] (x : E) :
    ‖(‖x‖ ^ 2)⁻¹ • x‖ = ‖x‖⁻¹ := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (sq_nonneg _), sq, ← div_eq_inv_mul,
    div_self_mul_self']

/-- A binomially weighted sum `∑ j ≤ r, (r choose j) • w j` of vectors of norm at most `c` has norm
at most `2 ^ r * c`. -/
theorem norm_sum_choose_smul_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℕ} {w : ℕ → V} {c : ℝ} (hw : ∀ j ∈ Finset.range (r + 1), ‖w j‖ ≤ c) :
    ‖∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) • w j‖ ≤ 2 ^ r * c := by
  refine (norm_sum_smul_le_sum_norm_mul hw).trans_eq ?_
  simp only [Real.norm_natCast]
  rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

/-- The sign `(-1) ^ n` does not change norms. -/
@[simp]
theorem norm_neg_one_pow_smul {R G : Type*} [SeminormedRing R] [NormOneClass R] [Norm G]
    [SMul R G] [NormSMulClass R G] (n : ℕ) (y : G) : ‖(-1 : R) ^ n • y‖ = ‖y‖ := by
  rcases neg_one_pow_eq_or R n with h | h <;> simp [h, norm_smul]

/-- The ratio `‖u‖² / (‖u‖² + ‖v‖²)` is unchanged when `u` and `v` are scaled by the same nonzero
scalar. -/
theorem norm_smul_sq_div_add_norm_smul_sq {𝕜 E F : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E] [SeminormedAddCommGroup F]
    [Module 𝕜 F] [NormSMulClass 𝕜 F] (u : E) (v : F) {t : 𝕜} (ht : t ≠ 0) :
    ‖t • u‖ ^ 2 / (‖t • u‖ ^ 2 + ‖t • v‖ ^ 2) = ‖u‖ ^ 2 / (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simp only [norm_smul, mul_pow, ← mul_add]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 ht))

/-- A nonzero pair has nonzero squared norm `‖p.1‖² + ‖p.2‖²`. -/
theorem norm_sq_add_norm_sq_ne_zero {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {p : E × F} (hp : p ≠ 0) : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≠ 0 := by
  rcases not_and_or.1 (mt Prod.ext_iff.2 hp) with h | h
  · exact (add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 h) 2) (sq_nonneg _)).ne'
  · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.2 h) 2)).ne'

/-- At a nonzero pair `p` one of the components is nonzero and carries at least half of the
squared norm `‖p.1‖² + ‖p.2‖²`: either `p.1 ≠ 0` and `1 / 2 ≤ ‖p.1‖² / (‖p.1‖² + ‖p.2‖²)`, or
`p.2 ≠ 0` and `1 / 2 ≤ ‖p.2‖² / (‖p.1‖² + ‖p.2‖²)`. -/
theorem ne_zero_and_one_half_le_norm_fst_sq_div_or {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {p : E × F} (hp : p ≠ 0) :
    (p.1 ≠ 0 ∧ 1 / 2 ≤ ‖p.1‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ∨
      (p.2 ≠ 0 ∧ 1 / 2 ≤ ‖p.2‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by
  have hpos : 0 < ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
    (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne (norm_sq_add_norm_sq_ne_zero hp).symm
  rw [le_div_iff₀ hpos, le_div_iff₀ hpos]
  rcases le_total (‖p.2‖ ^ 2) (‖p.1‖ ^ 2) with h | h
  · refine .inl ⟨fun h₁ ↦ ?_, by linarith⟩
    rw [h₁, norm_zero] at h hpos
    linarith
  · refine .inr ⟨fun h₂ ↦ ?_, by linarith⟩
    rw [h₂, norm_zero] at h hpos
    linarith

/-- **Cauchy–Schwarz for a combination of two vectors.** For real scalars `a`, `b`,
`‖a • v + b • w‖² ≤ (a² + b²) (‖v‖² + ‖w‖²)`. -/
theorem norm_smul_add_smul_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (v w : E) :
    ‖a • v + b • w‖ ^ 2 ≤ (a ^ 2 + b ^ 2) * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h : ‖a • v + b • w‖ ≤ |a| * ‖v‖ + |b| * ‖w‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
  have hab : (|a| * ‖v‖ + |b| * ‖w‖) ^ 2 ≤ (a ^ 2 + b ^ 2) * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    nlinarith [sq_nonneg (|a| * ‖w‖ - |b| * ‖v‖), sq_abs a, sq_abs b]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hab

/-- **Closed balls in a real normed space are convex.** If `‖x‖ ≤ C` and `‖y‖ ≤ C`, then every
point `(1 - s) • x + s • y`, `s ∈ [0, 1]`, of the segment between them has norm at most `C`.
This is the convexity of the closed ball (`convex_closedBall`) in elementary form; applied in a
space of operators, it bounds the operator norm along a segment of operators. -/
theorem norm_one_sub_smul_add_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {C : ℝ} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖(1 - s) • x + s • y‖ ≤ C :=
  calc ‖(1 - s) • x + s • y‖ ≤ (1 - s) * C + s * C :=
        norm_add_le_of_le ((norm_smul_of_nonneg (sub_nonneg.2 hs.2) x).trans_le
          (mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hs.2)))
          ((norm_smul_of_nonneg hs.1 y).trans_le (mul_le_mul_of_nonneg_left hy hs.1))
    _ = C := by ring

/-- **A quadratic error cannot swallow the linear term.** If `z` lies within `K * a ^ 2` of the
real multiple `a • v`, and `a` is small enough that `|a| * (2 * K) ≤ ‖v‖`, then `z` still inherits
half of the length `|a| * ‖v‖` of that multiple. -/
theorem mul_norm_le_two_mul_norm_of_norm_sub_smul_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {z v : E} {a K : ℝ} (hR : ‖z - a • v‖ ≤ K * a ^ 2)
    (ha : |a| * (2 * K) ≤ ‖v‖) :
    |a| * ‖v‖ ≤ 2 * ‖z‖ := by
  have h1 : ‖a • v‖ - ‖z - a • v‖ ≤ ‖z‖ := by
    simpa [norm_sub_rev z (a • v)] using norm_sub_norm_le (a • v) (a • v - z)
  rw [norm_smul, Real.norm_eq_abs] at h1
  rw [← sq_abs a] at hR
  nlinarith [mul_le_mul_of_nonneg_left ha (abs_nonneg a),
    mul_nonneg (abs_nonneg a) (norm_nonneg v)]

/-- A multiplier bounded by `K` on a set containing the support of `f` gives `‖g • f‖ ≤ K ‖f‖`
everywhere. -/
theorem norm_smul_le_mul_norm_of_support_subset {α A E : Type*} [SeminormedAddGroup A]
    [SeminormedAddCommGroup E] [SMulZeroClass A E] [IsBoundedSMul A E] {f : α → E} {g : α → A}
    {s : Set α} {K : ℝ} (hsupp : Function.support f ⊆ s) (hK : ∀ x ∈ s, ‖g x‖ ≤ K) (x : α) :
    ‖g x • f x‖ ≤ K * ‖f x‖ := by
  by_cases hx : f x = 0
  · simp [hx]
  · exact (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hK x (hsupp hx)) (norm_nonneg _))

/-- Evaluating two linear maps at `r • a` scales their extended distance by `‖r‖ₑ`. -/
theorem edist_map_smul {𝕜 E G H : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [SeminormedAddCommGroup G] [Module 𝕜 G] [NormSMulClass 𝕜 G] [FunLike H E G]
    [LinearMapClass H 𝕜 E G] (φ ψ : H) (r : 𝕜) (a : E) :
    edist (φ (r • a)) (ψ (r • a)) = ‖r‖ₑ * edist (φ a) (ψ a) := by
  rw [map_smul, map_smul, edist_smul₀, ENNReal.smul_def, smul_eq_mul, eNorm_eq_nnNorm]

/-- The elementary inequality behind the comparison of `W^{1,2}` densities under conformal
changes of coordinates. -/
private theorem add_sq_add_add_sq_le (a b x y : ℝ) :
    (|a| * x + |b| * y) ^ 2 + (|b| * x + |a| * y) ^ 2 ≤
      2 * ((a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2)) := by
  nlinarith [mul_nonneg (sq_nonneg (|a| - |b|)) (add_nonneg (sq_nonneg x) (sq_nonneg y)),
    mul_nonneg (mul_nonneg (abs_nonneg a) (abs_nonneg b)) (sq_nonneg (x - y)), sq_abs a, sq_abs b]

/-- Under the conformal linear map `(1, 0) ↦ (a, b)`, `(0, 1) ↦ (-b, a)` of the plane, the sum of
the squared norms of the two partial derivatives `X`, `Y` of a map grows at most by twice the
conformal factor `a² + b²`. -/
theorem norm_smul_add_smul_sq_add_norm_neg_smul_add_smul_sq_le {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) (X Y : E) :
    ‖a • X + b • Y‖ ^ 2 + ‖(-b) • X + a • Y‖ ^ 2 ≤
      2 * ((a ^ 2 + b ^ 2) * (‖X‖ ^ 2 + ‖Y‖ ^ 2)) := by
  linarith [norm_smul_add_smul_sq_le a b X Y, norm_smul_add_smul_sq_le (-b) a X Y, neg_sq b]

/-- Conversely, under the conformal linear map `(1, 0) ↦ (a, b)`, `(0, 1) ↦ (-b, a)`, the sum of
the squared norms of the two partial derivatives of a map, times the conformal factor `a² + b²`, is
at most twice the sum after the change of coordinates. -/
theorem le_two_mul_norm_smul_add_smul_sq_add_norm_neg_smul_add_smul_sq {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) (X Y : E) :
    (a ^ 2 + b ^ 2) * (‖X‖ ^ 2 + ‖Y‖ ^ 2) ≤
      2 * (‖a • X + b • Y‖ ^ 2 + ‖(-b) • X + a • Y‖ ^ 2) := by
  set P := a • X + b • Y
  set Q := (-b) • X + a • Y
  set d := a ^ 2 + b ^ 2
  have hd : 0 ≤ d := by positivity
  -- Inverting the conformal map: `d X = a P - b Q` and `d Y = b P + a Q`.
  have hX : d * ‖X‖ ≤ |a| * ‖P‖ + |b| * ‖Q‖ := by
    have h : d • X = a • P - b • Q := by simp only [P, Q, d]; module
    rw [← Real.norm_of_nonneg hd, ← norm_smul, h]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs])
  have hY : d * ‖Y‖ ≤ |b| * ‖P‖ + |a| * ‖Q‖ := by
    have h : d • Y = b • P + a • Q := by simp only [P, Q, d]; module
    rw [← Real.norm_of_nonneg hd, ← norm_smul, h]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs])
  have hX' := pow_le_pow_left₀ (by positivity) hX 2
  have hY' := pow_le_pow_left₀ (by positivity) hY 2
  have key := add_sq_add_add_sq_le a b ‖P‖ ‖Q‖
  rcases hd.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    positivity
  · refine le_of_mul_le_mul_left ?_ hpos
    nlinarith

/-- For a bounded real scalar action, rescaling a vector `y` by `τ / ‖y‖` gives a vector of norm
at most `‖τ‖`, for any real `τ`. -/
theorem norm_div_norm_smul_le {F : Type*} [SeminormedAddGroup F] [SMulZeroClass ℝ F]
    [IsBoundedSMul ℝ F] (y : F) (τ : ℝ) : ‖(τ / ‖y‖) • y‖ ≤ ‖τ‖ :=
  (norm_smul_le _ _).trans <| by
    rw [norm_div, Real.norm_of_nonneg (norm_nonneg y), div_eq_mul_inv, mul_assoc]
    exact mul_le_of_le_one_right (norm_nonneg τ) inv_mul_le_one

/-- For a bounded real scalar action, normalizing a vector `y` by its norm gives a vector of norm
at most `1` (exactly `1` when `‖y‖ ≠ 0` and the action preserves norms; `0` when `‖y‖ = 0`). -/
theorem norm_inv_norm_smul_le_one {F : Type*} [SeminormedAddGroup F] [SMulZeroClass ℝ F]
    [IsBoundedSMul ℝ F] (y : F) : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
  simpa using norm_div_norm_smul_le y 1

/-- The norm of `x` is at most the sum of the norms of the midpoint `2⁻¹ • (x + y)` and the half
difference `2⁻¹ • (x - y)`, which add up to `x`
(`TauCeti.inv_two_smul_add_add_inv_two_smul_sub`). -/
theorem norm_le_norm_inv_two_smul_add_add_norm_inv_two_smul_sub {R E : Type*}
    [DivisionSemiring R] [NeZero (2 : R)] [SeminormedAddCommGroup E] [Module R E] (x y : E) :
    ‖x‖ ≤ ‖(2⁻¹ : R) • (x + y)‖ + ‖(2⁻¹ : R) • (x - y)‖ :=
  (norm_add_le _ _).trans_eq' (by rw [inv_two_smul_add_add_inv_two_smul_sub])

/-- The extended norm of `x` is at most the larger of those of `x - c` and `-x - c`, since the
two differ by `2 • x`: a point `c` cannot be close to both `x` and `-x`. -/
theorem enorm_le_max_enorm_sub_enorm_neg_sub {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x c : E) : ‖x‖ₑ ≤ max ‖x - c‖ₑ ‖-x - c‖ₑ := by
  have h := norm_sub_le (x - c) (-x - c)
  have hsub : x - c - (-x - c) = (2 : ℝ) • x := by module
  rw [hsub, norm_smul, Real.norm_two] at h
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_max]
  exact ENNReal.ofReal_le_ofReal <| by
    linarith [le_max_left ‖x - c‖ ‖-x - c‖, le_max_right ‖x - c‖ ‖-x - c‖]

/-- A bound on the absolute values of a real function on the sphere of radius `R ≥ 0` about the
origin of a nontrivial real normed space is nonnegative, since that sphere is nonempty. -/
theorem nonneg_of_forall_norm_eq_abs_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {f : E → ℝ} {R M : ℝ} (hR : 0 ≤ R) (hbd : ∀ z, ‖z‖ = R → |f z| ≤ M) :
    0 ≤ M := by
  obtain ⟨z, hz⟩ := NormedSpace.sphere_nonempty (x := (0 : E)).2 hR
  exact (abs_nonneg _).trans (hbd z (mem_sphere_zero_iff_norm.1 hz))


/-- **Dividing out a positive scalar.** If `‖J • x - B • y‖ ≤ S` with `0 < J`, then
`x - (B / J) • y` has norm at most `D * S` for every `D ≥ J⁻¹`. -/
theorem norm_sub_div_smul_le_of_norm_smul_sub_smul_le {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] {J : ℝ} (hJ : 0 < J) {D S B : ℝ} {x y : V} (hD : J⁻¹ ≤ D) (hS : 0 ≤ S)
    (h : ‖J • x - B • y‖ ≤ S) : ‖x - (B / J) • y‖ ≤ D * S := by
  have hmul : J • (x - (B / J) • y) = J • x - B • y := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ hJ.ne']
  rw [← hmul, norm_smul, Real.norm_of_nonneg hJ.le] at h
  have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hJ.le)
  rw [← mul_assoc, inv_mul_cancel₀ hJ.ne', one_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hD hS)

/-- A scalar multiple `c • x` differs from `x` by at most `‖c‖ + 1` times `‖x‖`, in extended
norms: `‖c • x - x‖ₑ ≤ (‖c‖ₑ + 1) ‖x‖ₑ`. -/
theorem eNorm_smul_sub_self_le {R E : Type*} [SeminormedRing R] [NormOneClass R]
    [SeminormedAddCommGroup E] [Module R E] [NormSMulClass R E] (c : R) (x : E) :
    ‖c • x - x‖ₑ ≤ (‖c‖ₑ + 1) * ‖x‖ₑ := by
  calc ‖c • x - x‖ₑ = ‖c - 1‖ₑ * ‖x‖ₑ := by rw [← eNorm_smul, sub_smul, one_smul]
    _ ≤ (‖c‖ₑ + 1) * ‖x‖ₑ := by
      gcongr
      exact eNorm_sub_le.trans_eq (by rw [eNorm_one])

/-- On a real seminormed space, if `a + b = v + v` then `2 ‖v‖ ≤ ‖a‖ + ‖b‖`. -/
theorem two_mul_norm_le_norm_add_norm_of_add_eq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {a b v : E} (h : a + b = v + v) : 2 * ‖v‖ ≤ ‖a‖ + ‖b‖ := by
  rw [← Real.norm_two, ← norm_smul, two_smul, ← h]
  exact norm_add_le a b

/-- On a real seminormed space, if `a + b = v + v` and `t < ‖v‖`, then `t < ‖a‖` or `t < ‖b‖`. -/
theorem lt_norm_or_lt_norm_of_add_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a b v : E} {t : ℝ} (h : a + b = v + v) (hv : t < ‖v‖) : t < ‖a‖ ∨ t < ‖b‖ := by
  by_contra! h'
  linarith [two_mul_norm_le_norm_add_norm_of_add_eq h, h'.1, h'.2]

/-- On a real normed space every `x` is `n` times `n⁻¹ • x`, a point of norm `‖x‖ / n`, for
`n ≠ 0`. -/
theorem exists_nsmul_eq_and_norm_eq_div {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {n : ℕ} (hn : n ≠ 0) : ∃ y : E, n • y = x ∧ ‖y‖ = ‖x‖ / n :=
  ⟨(n : ℝ)⁻¹ • x, by simp [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn],
    by simp [norm_smul, div_eq_inv_mul]⟩

end TauCeti

/-- A nonempty bounded open set in a nontrivial real normed space has positive diameter. -/
theorem IsOpen.diam_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {s : Set E} (hs : IsOpen s) (hb : Bornology.IsBounded s) {x : E} (hx : x ∈ s) :
    0 < Metric.diam s := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hs x hx
  calc 0 < 2 * r := by positivity
    _ = Metric.diam (Metric.ball x r) := (Metric.diam_ball_eq x hr.le).symm
    _ ≤ Metric.diam s := Metric.diam_mono hball hb

/-- The difference of two points of a set, rescaled by its diameter, has norm at most one. For an
unbounded set the diameter is `0`, so the rescaled difference is `0`. -/
theorem Metric.norm_inv_diam_smul_sub_le_one {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖(diam s)⁻¹ • (x - y)‖ ≤ 1 := by
  by_cases hs : Bornology.IsBounded s
  · rw [norm_smul_of_nonneg (inv_nonneg.2 diam_nonneg), ← dist_eq_norm]
    exact inv_mul_le_one_of_le₀ (dist_le_diam_of_mem hs hx hy) diam_nonneg
  · simp [diam_eq_zero_of_unbounded hs]

namespace Units

section Norm

/-! ### Norms of dilated nonzero vectors -/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- The dilation by `cᵏ` multiplies the norm of a nonzero vector by `‖c‖ ^ k`. -/
theorem norm_coe_zpow_smul (c : 𝕜ˣ) (k : ℤ) (v : {v : E // v ≠ 0}) :
    ‖((c ^ k • v : {v : E // v ≠ 0}) : E)‖ = ‖(c : 𝕜)‖ ^ k * ‖(v : E)‖ := by
  rw [Units.smul_coe, Units.smul_def, norm_smul, Units.val_zpow_eq_zpow_val, norm_zpow]

/-- For `1 < ‖c‖` every nonzero vector has a multiple by a power of `c` in the annulus
`1 ≤ ‖v‖ < ‖c‖`. -/
theorem exists_zpow_smul_mem_annulus {c : 𝕜ˣ} (hc : 1 < ‖(c : 𝕜)‖) (v : {v : E // v ≠ 0}) :
    ∃ k : ℤ, 1 ≤ ‖((c ^ k • v : {v : E // v ≠ 0}) : E)‖ ∧
      ‖((c ^ k • v : {v : E // v ≠ 0}) : E)‖ < ‖(c : 𝕜)‖ := by
  obtain ⟨k, -, hk₂, hk₁, -⟩ := rescale_to_shell_zpow hc (one_pos.trans hc) v.property
  rw [div_self (one_pos.trans hc).ne'] at hk₁
  refine ⟨k, ?_, ?_⟩ <;>
    rwa [Units.smul_coe, Units.smul_def, Units.val_zpow_eq_zpow_val]

/-- A power of a unit of a normed `ℝ`-algebra `𝕜` that is the image of a real `r` acts on
nonzero vectors as the real scalar `r ^ k`. -/
theorem coe_zpow_smul_of_eq_algebraMap [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ E]
    [IsScalarTower ℝ 𝕜 E] {c : 𝕜ˣ} {r : ℝ} (hc : (c : 𝕜) = algebraMap ℝ 𝕜 r) (k : ℤ)
    (v : {v : E // v ≠ 0}) : ((c ^ k • v : {v : E // v ≠ 0}) : E) = (r ^ k) • (v : E) := by
  rw [Units.smul_coe, Units.smul_def, Units.val_zpow_eq_zpow_val, hc, ← map_zpow₀,
    algebraMap_smul]

end Norm

end Units
/-- If a scalar function `f` is `K`-Lipschitz, then `y ↦ f y • c` is `K ‖c‖`-Lipschitz. -/
theorem LipschitzWith.smul_const {α 𝕜 E : Type*} [PseudoEMetricSpace α] [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {K : NNReal} {f : α → 𝕜}
    (hf : LipschitzWith K f) (c : E) : LipschitzWith (K * ‖c‖₊) fun y ↦ f y • c := by
  have hc : LipschitzWith ‖c‖₊ fun r : 𝕜 ↦ r • c := .of_dist_le_mul fun r s ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, coe_nnNorm, mul_comm]
    exact norm_smul_le _ _
  rw [mul_comm]
  exact hc.comp hf

namespace LinearMap

/-- A linear map over a nontrivially normed field with uniformly bounded values is zero.
The domain needs no topology. -/
theorem eq_zero_of_norm_apply_le {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (L : E →ₗ[𝕜] F) {C : ℝ} (h : ∀ x, ‖L x‖ ≤ C) : L = 0 := by
  ext x
  rw [LinearMap.zero_apply]
  by_contra hn
  have hp : 0 < ‖L x‖ := norm_pos_iff.mpr hn
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm 𝕜 (C / ‖L x‖)
  have hax := h (a • x)
  rw [map_smul, norm_smul] at hax
  exact (not_lt_of_ge hax) ((div_lt_iff₀ hp).mp ha)

/-- The value of a semilinear map `L : (ι → R) →ₛₗ[σ] F` on a finite product at a vector `v` is
bounded by `∑ j, ‖σ (v j)‖ * ‖L (Pi.single j 1)‖`, its values at the coordinate vectors weighted
by the coordinates of `v`, when `S` acts on `F` with bounded scalar action. -/
theorem norm_apply_le_sum_norm_mul {ι R S F : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    [SeminormedRing S] [SeminormedAddCommGroup F] [Module S F] [IsBoundedSMul S F] {σ : R →+* S}
    (L : (ι → R) →ₛₗ[σ] F) (v : ι → R) :
    ‖L v‖ ≤ ∑ j, ‖σ (v j)‖ * ‖L (Pi.single j 1)‖ := by
  -- Expand `v` in the coordinate vectors.
  have hv : L v = ∑ j, σ (v j) • L (Pi.single j 1) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    simp only [map_sum, ← map_smulₛₗ, ← Pi.single_smul', smul_eq_mul, mul_one]
  exact hv ▸ norm_sum_le_of_le _ fun j _ ↦ norm_smul_le _ _

section Rescale

variable {𝕜 𝕜₂ E F : Type*} [Semiring 𝕜] [NormedDivisionRing 𝕜₂] {σ : 𝕜 →+* 𝕜₂}
  [AddCommMonoid E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜₂ F] [IsBoundedSMul 𝕜₂ F]

/-- A first-order error at `t • v` rescales to one at `v`: for a semilinear map `L` into a
seminormed group with a bounded scalar action of a normed division ring `𝕜₂`, and `σ t ≠ 0`, the
distance from `(σ t)⁻¹ • w` to `L v` is `‖σ t‖⁻¹` times the distance from `w` to `L (t • v)`.
Neither `E` nor `𝕜` needs a norm. -/
theorem norm_inv_smul_sub_apply (L : E →ₛₗ[σ] F) {t : 𝕜} (ht : σ t ≠ 0) (w : F) (v : E) :
    ‖(σ t)⁻¹ • w - L v‖ = ‖σ t‖⁻¹ * ‖w - L (t • v)‖ := by
  have := NormedDivisionRing.toNormSMulClass (α := 𝕜₂) (β := F)
  rw [← norm_inv, ← norm_smul, smul_sub, map_smulₛₗ, inv_smul_smul₀ ht]

end Rescale

end LinearMap

open Filter Topology in
/-- **Continuity of a radial rescaling.** If `τ` and `y` are continuous and `τ` vanishes on the
frontier of the locus `{p | ‖y p‖ = 0}`, then `p ↦ (τ p / ‖y p‖) • y p` is continuous. The map
vanishes on that locus, and it tends to `0` at a point of its frontier. Only continuity of the
scalar action is assumed, not a bound on it. -/
theorem Continuous.div_norm_smul {X F : Type*} [TopologicalSpace X] [SeminormedAddCommGroup F]
    [Module ℝ F] [ContinuousSMul ℝ F] {τ : X → ℝ} {y : X → F} (hτ : Continuous τ)
    (hy : Continuous y) (hτ0 : ∀ p ∈ frontier {q | ‖y q‖ = 0}, τ p = 0) :
    Continuous fun p ↦ (τ p / ‖y p‖) • y p := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  rcases eq_or_ne ‖y p‖ 0 with hp | hp
  swap
  · exact (hτ.continuousAt.div hy.norm.continuousAt hp).smul hy.continuousAt
  suffices Tendsto (fun q ↦ (τ q / ‖y q‖) • y q) (𝓝 p) (𝓝 0) by
    simpa [ContinuousAt, hp] using this
  by_cases hpf : p ∈ frontier {q | ‖y q‖ = 0}
  swap
  · -- at an interior point of the locus, the map vanishes nearby
    have hint : p ∈ interior {q | ‖y q‖ = 0} := by
      rw [← self_sdiff_frontier]
      exact ⟨hp, hpf⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_interior_iff_mem_nhds.1 hint] with q hq
    simp [show ‖y q‖ = 0 from hq]
  -- At a frontier point, split `c = τ q / ‖y q‖` as `⌊c⌋ + fract c`. The integer part moves
  -- `y q` by at most `(|c| + 1) * ‖y q‖ ≤ |τ q| + ‖y q‖`, and by compactness of `[0, 1]`,
  -- `r • y q` tends to `0` uniformly in `r ∈ [0, 1]`, which covers the fractional part.
  have hle (q : X) : ‖(τ q / ‖y q‖) • y q‖ ≤
      ‖τ q‖ + ‖y q‖ + ‖Int.fract (τ q / ‖y q‖) • y q‖ := by
    set c := τ q / ‖y q‖
    have hc : |c| * ‖y q‖ ≤ ‖τ q‖ := by
      simpa only [norm_smul, Real.norm_eq_abs, abs_norm] using
        TauCeti.norm_div_norm_smul_le ‖y q‖ (τ q)
    have hfl : |(⌊c⌋ : ℝ)| ≤ |c| + 1 := abs_le.2
      ⟨by linarith [Int.sub_one_lt_floor c, neg_abs_le c],
        by linarith [Int.floor_le c, le_abs_self c]⟩
    calc ‖c • y q‖ = ‖⌊c⌋ • y q + Int.fract c • y q‖ := by
          rw [← Int.cast_smul_eq_zsmul ℝ, ← add_smul, Int.floor_add_fract]
      _ ≤ |(⌊c⌋ : ℝ)| * ‖y q‖ + ‖Int.fract c • y q‖ := by
          grw [norm_add_le, norm_zsmul_le, Int.norm_eq_abs]
      _ ≤ ‖τ q‖ + ‖y q‖ + ‖Int.fract c • y q‖ := by nlinarith [norm_nonneg (y q)]
  have hfract : Tendsto (fun q ↦ Int.fract (τ q / ‖y q‖) • y q) (𝓝 p) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hK : ∀ᶠ v in 𝓝 (y p), ∀ r ∈ Set.Icc (0 : ℝ) 1, ‖r • v‖ < ε :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun r _ ↦ by
        have h0 : ‖r • y p‖ = 0 := by
          have h := (inseparable_zero_iff_norm.2 hp).map (continuous_const_smul r)
          rw [smul_zero] at h
          exact inseparable_zero_iff_norm.1 h
        exact ((continuous_snd.smul continuous_fst).norm.tendsto (y p, r)).eventually
          (gt_mem_nhds (h0.symm ▸ hε))
    filter_upwards [hy.tendsto p hK] with q hq
    simpa using hq _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine squeeze_zero_norm hle ?_
  simpa [hτ0 p hpf, hp] using
    ((hτ.norm.tendsto p).add (hy.norm.tendsto p)).add hfract.norm

/-- Pull back a `NormedSpace.Core` along an injective norm-preserving linear map. -/
theorem NormedSpace.Core.induced {𝕜 E F : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Norm E]
    [AddCommGroup F] [Module 𝕜 F] [Norm F]
    (core : NormedSpace.Core 𝕜 F) (f : E →ₗ[𝕜] F) (hf : Function.Injective f)
    (hnorm : ∀ x : E, ‖f x‖ = ‖x‖) : NormedSpace.Core 𝕜 E where
  norm_nonneg x := hnorm x ▸ core.norm_nonneg (f x)
  norm_smul c x := by
    rw [← hnorm (c • x), map_smul, core.norm_smul, hnorm]
  norm_triangle x y := by
    rw [← hnorm (x + y), map_add, ← hnorm x, ← hnorm y]
    exact core.norm_triangle (f x) (f y)
  norm_eq_zero_iff x := by
    rw [← hnorm x, core.norm_eq_zero_iff, map_eq_zero_iff f hf]

/-- Constructing a `NormedAddCommGroup` via `ofCore` on a type that already carries a
`SeminormedAddCommGroup` instance recovers the same underlying pseudometric space. -/
theorem NormedAddCommGroup.ofCore_toPseudoMetricSpace {𝕜 E : Type*} [NormedField 𝕜]
    [hE : SeminormedAddCommGroup E] [Module 𝕜 E] (core : NormedSpace.Core 𝕜 E) :
    (NormedAddCommGroup.ofCore core).toPseudoMetricSpace = hE.toPseudoMetricSpace := by
  ext f g
  rw [@dist_eq_norm_neg_add _
      (NormedAddCommGroup.ofCore core).toSeminormedAddCommGroup.toSeminormedAddGroup,
    norm_neg_add, dist_eq_norm]

/-- Constructing a `NormedAddCommGroup` via `ofCore` on a type that already carries a
`SeminormedAddCommGroup` instance recovers the same topology. -/
theorem NormedAddCommGroup.ofCore_toTopologicalSpace {𝕜 E : Type*} [NormedField 𝕜]
    [hE : SeminormedAddCommGroup E] [Module 𝕜 E] (core : NormedSpace.Core 𝕜 E) :
    (NormedAddCommGroup.ofCore core).toUniformSpace.toTopologicalSpace =
      hE.toUniformSpace.toTopologicalSpace :=
  congrArg (fun m : PseudoMetricSpace E => m.toUniformSpace.toTopologicalSpace)
    (NormedAddCommGroup.ofCore_toPseudoMetricSpace core)

/-- Constructing a `NormedAddCommGroup` via `ofCore` on a type that already carries a complete
`SeminormedAddCommGroup` instance preserves completeness. -/
theorem NormedAddCommGroup.completeSpace_ofCore {𝕜 E : Type*} [NormedField 𝕜]
    [hE : SeminormedAddCommGroup E] [Module 𝕜 E] [hc : CompleteSpace E]
    (core : NormedSpace.Core 𝕜 E) :
    @CompleteSpace E (NormedAddCommGroup.ofCore core).toUniformSpace := by
  have := NormedAddCommGroup.ofCore_toPseudoMetricSpace core
  convert hc using 2

/-- Given a family of normed spaces over a common nontrivially normed field `𝕜` with infinitely
many nontrivial fibres, there is an embedding `f : ℕ ↪ ι` and vectors `w n : E (f n)` whose
norms strictly exceed any prescribed sequence `r : ℕ → ℝ`. -/
theorem NormedSpace.exists_embedding_lt_norm (𝕜 : Type*) {ι : Type*} {E : ι → Type*}
    [NontriviallyNormedField 𝕜] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    (hinf : {i | Nontrivial (E i)}.Infinite) (r : ℕ → ℝ) :
    ∃ (f : ℕ ↪ ι) (w : ∀ n, E (f n)), ∀ n, r n < ‖w n‖ := by
  let f : ℕ ↪ ι := (Set.Infinite.natEmbedding _ hinf).trans (Function.Embedding.subtype _)
  have hw (n : ℕ) : ∃ w : E (f n), r n < ‖w‖ := by
    have : Nontrivial (E (f n)) := (Set.Infinite.natEmbedding _ hinf n).property
    exact NormedSpace.exists_lt_norm 𝕜 (E (f n)) (r n)
  choose w hw using hw
  exact ⟨f, w, hw⟩

end
