/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Dunkl.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Joint eigenfunctions of the type-A Dunkl operators

A joint eigenfunction of the Dunkl operators with spectral parameter `z` is a function `f` with
`Dᵢ f = zᵢ f` for every `i`. For multiplicities `k` with `0 ≤ re k` this file bounds such a
function by its value at the origin, on every open set which is star-shaped about the origin and
invariant under the permutations of the coordinates. In particular it is determined by that value.
This is the uniqueness statement for the Dunkl kernel, the normalized joint eigenfunction, and its
growth estimate.

The reflection terms of `∑ᵢ xᵢ Dᵢ` form, on the values of `f` on the orbit `σ ↦ f (x ∘ σ)` of a
point, `k` times a positive semidefinite operator. Along a ray they therefore only decrease the sum
of the squares of these values.

## Main results

* `TauCeti.two_mul_sum_mul_dunklFun`: the operator `∑ᵢ xᵢ Dᵢ` is the Euler field plus the
  reflection terms `k ∑_{i < j} (1 - sᵢⱼ)`.
* `TauCeti.sum_re_conj_mul_le`: the energy inequality on an orbit, expressing that these reflection
  terms are positive semidefinite on functions on the symmetric group.
* `TauCeti.norm_le_of_dunklFun_eq`: the growth estimate for a joint eigenfunction.
* `TauCeti.eqOn_of_dunklFun_eq`: a joint eigenfunction is determined by its value at the origin.

## References

* M. Rösler, *Dunkl operators: theory and applications*, arXiv:math/0210366v1 (2002), §2.
* M. F. E. de Jeu, *The Dunkl transform*, Invent. Math. 113 (1993), 147–162, for the energy
  estimate along rays and the factor `√n!`.
* E. M. Opdam, *Dunkl operators, Bessel functions and the discriminant of a finite Coxeter group*,
  Compositio Math. 85 (1993), 333–373, §6, for the joint eigenvalue problem.
-/

public section

open Set Equiv
open scoped ComplexConjugate

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator `∑ᵢ xᵢ Dᵢ` is the Euler field plus `k` times the sum of the terms `f - sᵢⱼ f`.
Both sides are doubled, so that the sum runs over ordered pairs and no division by `2` occurs. -/
theorem two_mul_sum_mul_dunklFun {𝕜 : Type*} [NontriviallyNormedField 𝕜] (k : 𝕜)
    (f : (ι → 𝕜) → 𝕜) (x : ι → 𝕜) :
    2 * ∑ i, x i * dunklFun k i f x =
      2 * fderiv 𝕜 f x x + k * ∑ i, ∑ j, (f x - f (x ∘ swap i j)) := by
  have hx : ∑ i, x i * fderiv 𝕜 f x (Pi.single i 1) = fderiv 𝕜 f x x := by
    have h := congrArg (fderiv 𝕜 f x) (Finset.univ_sum_single x)
    rw [map_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hr : ∑ i, ∑ j, (f x - f (x ∘ swap i j)) =
      2 * ∑ i, ∑ j, x i * swapDividedDiff i j f x := by
    simp_rw [← sub_mul_swapDividedDiff, sub_mul, Finset.sum_sub_distrib]
    rw [two_mul, sub_eq_add_neg, Finset.sum_comm (f := fun i j ↦ x j * swapDividedDiff i j f x)]
    simp_rw [← Finset.sum_neg_distrib, ← mul_neg, ← swapDividedDiff_anticomm]
  rw [hr, ← hx]
  simp only [dunklFun_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For an involution `e` the quadratic form of `u ↦ u - u ∘ e` is half the sum of the squares
of the differences. -/
private theorem sum_conj_mul_sub_comp {α : Type*} [Fintype α] {e : Perm α}
    (he : Function.Involutive e) (u : α → 𝕜) :
    ∑ a, conj (u a) * (u a - u (e a)) = ((∑ a, ‖u a - u (e a)‖ ^ 2 / 2 : ℝ) : 𝕜) := by
  have h : ∑ a, conj (u (e a)) * (u (e a) - u a) = ∑ a, conj (u a) * (u a - u (e a)) := by
    simpa [he _] using Equiv.sum_comp e fun a ↦ conj (u a) * (u a - u (e a))
  have h2 : ∑ a, ((‖u a - u (e a)‖ ^ 2 : ℝ) : 𝕜) =
      2 * ∑ a, conj (u a) * (u a - u (e a)) := by
    rw [two_mul]
    nth_rewrite 2 [← h]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    push_cast
    rw [← RCLike.conj_mul, map_sub]
    ring
  rw [← Finset.sum_div, RCLike.ofReal_div, RCLike.ofReal_sum, h2]
  push_cast
  field_simp

/-- **The reflection terms are positive semidefinite**: for `0 ≤ re k` the operator
`u ↦ k ∑_{i,j} (u - u (· * sᵢⱼ))` on functions on the symmetric group has nonnegative real part. -/
private theorem re_sum_conj_mul_sum_sub_swap_nonneg {k : 𝕜} (hk : 0 ≤ RCLike.re k)
    (u : Perm ι → 𝕜) :
    0 ≤ RCLike.re (∑ σ, conj (u σ) * (k * ∑ i, ∑ j, (u σ - u (σ * swap i j)))) := by
  have h (i j : ι) := sum_conj_mul_sub_comp (e := Equiv.mulRight (swap i j))
    (fun σ ↦ by simp [mul_assoc]) u
  simp only [Equiv.coe_mulRight] at h
  have hsum : ∑ σ, conj (u σ) * (k * ∑ i, ∑ j, (u σ - u (σ * swap i j))) =
      ((∑ i, ∑ j, ∑ σ, ‖u σ - u (σ * swap i j)‖ ^ 2 / 2 : ℝ) : 𝕜) * k := by
    simp_rw [RCLike.ofReal_sum _ fun i ↦ ∑ j, ∑ σ, ‖u σ - u (σ * swap i j)‖ ^ 2 / 2,
      RCLike.ofReal_sum _ fun j ↦ ∑ σ, ‖u σ - u (σ * swap _ j)‖ ^ 2 / 2, ← h]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    ring
  rw [hsum, RCLike.re_ofReal_mul]
  positivity

/-- **The energy inequality.** If `d` and `w` differ by the reflection terms of `u`, then dropping
these terms can only increase the real part of the pairing with `u`. The hypothesis is the form in
which `TauCeti.two_mul_sum_mul_dunklFun` compares the Euler field with `∑ᵢ xᵢ Dᵢ` on the orbit of a
point. -/
theorem sum_re_conj_mul_le {k : 𝕜} (hk : 0 ≤ RCLike.re k) {u d w : Perm ι → 𝕜}
    (h : ∀ σ, 2 * d σ = 2 * w σ - k * ∑ i, ∑ j, (u σ - u (σ * swap i j))) :
    ∑ σ, RCLike.re (conj (u σ) * d σ) ≤ ∑ σ, RCLike.re (conj (u σ) * w σ) := by
  have key : ((2 : ℝ) : 𝕜) * ∑ σ, conj (u σ) * d σ = ((2 : ℝ) : 𝕜) * ∑ σ, conj (u σ) * w σ -
      ∑ σ, conj (u σ) * (k * ∑ i, ∑ j, (u σ - u (σ * swap i j))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    push_cast
    linear_combination conj (u σ) * h σ
  have hre := congrArg RCLike.re key
  rw [map_sub, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, map_sum, map_sum] at hre
  linarith [re_sum_conj_mul_sum_sub_swap_nonneg hk u]

/-- The sum of the squares of a function over the orbit of `t • x` under the permutations of the
coordinates. -/
private def orbitSq (f : (ι → 𝕜) → 𝕜) (x : ι → 𝕜) (t : ℝ) : ℝ :=
  ∑ σ : Perm ι, ‖f (t • (x ∘ σ))‖ ^ 2

/-- The Dunkl equations at `t • (x ∘ σ)` determine the radial derivative there up to the reflection
terms. -/
private theorem radial_fderiv_eq {k : 𝕜} {f : (ι → 𝕜) → 𝕜} {z x : ι → 𝕜} {t : ℝ} {σ : Perm ι}
    (h : ∀ i, dunklFun k i f (t • (x ∘ σ)) = z i * f (t • (x ∘ σ))) :
    2 * ((t : 𝕜) * fderiv 𝕜 f (t • (x ∘ σ)) (x ∘ σ)) =
      2 * (t * ((∑ i, z i * x (σ i)) * f (t • (x ∘ σ)))) -
        k * ∑ i, ∑ j, (f (t • (x ∘ σ)) - f (t • (x ∘ (σ * swap i j : Perm ι)))) := by
  have h1 := two_mul_sum_mul_dunklFun k f (t • (x ∘ σ))
  have h2 : fderiv 𝕜 f (t • (x ∘ σ)) (t • (x ∘ σ)) =
      (t : 𝕜) * fderiv 𝕜 f (t • (x ∘ σ)) (x ∘ σ) := by
    rw [← smul_eq_mul, ← map_smul]
    exact congrArg _ (RCLike.real_smul_eq_coe_smul (K := 𝕜) t (x ∘ σ))
  have h3 (i j : ι) : (t • (x ∘ σ)) ∘ swap i j = t • (x ∘ (σ * swap i j : Perm ι)) := by
    ext l
    simp
  have h4 : ∑ i, (t • (x ∘ σ)) i * dunklFun k i f (t • (x ∘ σ)) =
      t * ((∑ i, z i * x (σ i)) * f (t • (x ∘ σ))) := by
    simp_rw [h, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, Function.comp_apply, RCLike.real_smul_eq_coe_mul]
    ring
  simp only [h2, h3, h4] at h1
  linear_combination -h1

/-- Along a ray the logarithmic derivative of the orbit sum of a joint eigenfunction is bounded by
twice the real part of the eigenvalue: the reflection terms have the favourable sign. -/
private theorem hasDerivAt_orbitSq_le {k : 𝕜} (hk : 0 ≤ RCLike.re k) {f : (ι → 𝕜) → 𝕜}
    {z x : ι → 𝕜} {M t : ℝ} (ht : 0 < t)
    (hf : ∀ σ : Perm ι, DifferentiableAt 𝕜 f (t • (x ∘ σ)))
    (h : ∀ (σ : Perm ι) i, dunklFun k i f (t • (x ∘ σ)) = z i * f (t • (x ∘ σ)))
    (hM : ∀ σ : Perm ι, RCLike.re (∑ i, z i * x (σ i)) ≤ M) :
    ∃ S', HasDerivAt (orbitSq f x) S' t ∧ S' ≤ 2 * M * orbitSq f x t := by
  let u : Perm ι → 𝕜 := fun σ ↦ f (t • (x ∘ σ))
  let d : Perm ι → 𝕜 := fun σ ↦ fderiv 𝕜 f (t • (x ∘ σ)) (x ∘ σ)
  have hd (σ : Perm ι) : HasDerivAt (fun s : ℝ ↦ f (s • (x ∘ σ))) (d σ) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • (x ∘ σ)) (x ∘ σ) t := by
      simpa using (hasDerivAt_id t).smul_const (x ∘ σ)
    exact ((hf σ).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1
  refine ⟨∑ σ, 2 * RCLike.re (conj (u σ) * d σ), HasDerivAt.fun_sum fun σ _ ↦ ?_, ?_⟩
  · convert (hd σ).norm_sq using 2
    rw [real_inner_eq_re_inner 𝕜, RCLike.inner_apply, mul_comm]
  have hle : ∑ σ, RCLike.re (conj (u σ) * (t * d σ)) ≤
      ∑ σ, RCLike.re (conj (u σ) * (t * ((∑ i, z i * x (σ i)) * u σ))) :=
    sum_re_conj_mul_le hk fun σ ↦ radial_fderiv_eq (h σ)
  have hre (a b : 𝕜) : RCLike.re (a * (t * b)) = t * RCLike.re (a * b) := by
    rw [mul_left_comm, RCLike.re_ofReal_mul]
  simp only [hre, ← Finset.mul_sum] at hle ⊢
  have hbound (σ : Perm ι) :
      RCLike.re (conj (u σ) * ((∑ i, z i * x (σ i)) * u σ)) ≤ M * ‖u σ‖ ^ 2 := by
    rw [mul_left_comm, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_mul_ofReal]
    exact mul_le_mul_of_nonneg_right (hM σ) (sq_nonneg _)
  have hsum := (le_of_mul_le_mul_left hle ht).trans
    (Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦ hbound σ)
  rw [← Finset.mul_sum] at hsum
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum zero_le_two

variable {k : 𝕜} {U : Set (ι → 𝕜)} {f g : (ι → 𝕜) → 𝕜} {z x : ι → 𝕜}

/-- **Growth of a joint eigenfunction of the Dunkl operators.** Let `0 ≤ re k` and let `U` be an
open set which is star-shaped about the origin and invariant under the permutations of the
coordinates. If `Dᵢ f = zᵢ f` on `U` for every `i`, then `|f x|` is at most `√n! e^M |f 0|`, where
`n` is the number of coordinates and `M` bounds the real parts of the pairings `∑ᵢ zᵢ x_{σ i}` of
`z` with the permutations of `x`. -/
theorem norm_le_of_dunklFun_eq (hk : 0 ≤ RCLike.re k) (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (hperm : ∀ σ : Perm ι, ∀ y ∈ U, y ∘ σ ∈ U) (hf : DifferentiableOn 𝕜 f U)
    (h : ∀ i, ∀ y ∈ U, dunklFun k i f y = z i * f y) (hx : x ∈ U) {M : ℝ}
    (hM : ∀ σ : Perm ι, RCLike.re (∑ i, z i * x (σ i)) ≤ M) :
    ‖f x‖ ≤ √(Fintype.card ι).factorial * Real.exp M * ‖f 0‖ := by
  have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (σ : Perm ι) : t • (x ∘ σ) ∈ U :=
    hstar.smul_mem (hperm σ x hx) ht.1 ht.2
  have hdiff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (σ : Perm ι) :
      DifferentiableAt 𝕜 f (t • (x ∘ σ)) := hf.differentiableAt (hU.mem_nhds (hmem ht σ))
  have hcont : ContinuousOn (fun t ↦ Real.exp (-(2 * M) * t) * orbitSq f x t) (Icc 0 1) := by
    refine ContinuousOn.mul (by fun_prop) (continuousOn_finsetSum _ fun σ _ ↦ ?_)
    refine ((hf.continuousOn.comp (by fun_prop) fun t ht ↦ hmem ht σ).norm).pow 2
  have hanti : AntitoneOn (fun t ↦ Real.exp (-(2 * M) * t) * orbitSq f x t) (Icc 0 1) := by
    have hd {t : ℝ} (ht : t ∈ interior (Icc (0 : ℝ) 1)) :
        ∃ d ≤ 0, HasDerivAt (fun t ↦ Real.exp (-(2 * M) * t) * orbitSq f x t) d t := by
      rw [interior_Icc] at ht
      have ht' := Ioo_subset_Icc_self ht
      obtain ⟨S', hS', hle⟩ := hasDerivAt_orbitSq_le hk ht.1 (hdiff ht')
        (fun σ i ↦ h i _ (hmem ht' σ)) hM
      have he : HasDerivAt (fun t ↦ Real.exp (-(2 * M) * t))
          (Real.exp (-(2 * M) * t) * -(2 * M)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-(2 * M))).exp
      refine ⟨_, ?_, he.mul hS'⟩
      nlinarith [mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(2 * M) * t)).le]
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont
      (fun t ht ↦ (hd ht).choose_spec.2.differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    obtain ⟨d, hd0, hd⟩ := hd ht
    rwa [hd.deriv]
  have h01 := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  have h0 : orbitSq f x 0 = (Fintype.card ι).factorial * ‖f 0‖ ^ 2 := by
    simp [orbitSq, Fintype.card_perm]
  have h1 : ‖f x‖ ^ 2 ≤ orbitSq f x 1 := by
    refine le_trans (by simp) (Finset.single_le_sum
      (f := fun σ : Perm ι ↦ ‖f ((1 : ℝ) • (x ∘ σ))‖ ^ 2) (fun _ _ ↦ by positivity)
      (Finset.mem_univ 1))
  simp only [mul_one, mul_zero, Real.exp_zero, one_mul, h0] at h01
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖f x‖ ^ 2 ≤ Real.exp M ^ 2 * (Real.exp (-(2 * M)) * orbitSq f x 1) := by
        rw [← Real.exp_natCast_mul, ← mul_assoc, ← Real.exp_add]
        simpa using h1
    _ ≤ Real.exp M ^ 2 * ((Fintype.card ι).factorial * ‖f 0‖ ^ 2) := by gcongr
    _ = (√(Fintype.card ι).factorial * Real.exp M * ‖f 0‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring

/-- **Uniqueness of joint eigenfunctions of the Dunkl operators.** For `0 ≤ re k`, two solutions of
`Dᵢ f = zᵢ f` on an open set `U` which is star-shaped about the origin and invariant under the
permutations of the coordinates agree on `U` as soon as they agree at the origin. -/
theorem eqOn_of_dunklFun_eq (hk : 0 ≤ RCLike.re k) (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (hperm : ∀ σ : Perm ι, ∀ y ∈ U, y ∘ σ ∈ U) (hf : DifferentiableOn 𝕜 f U)
    (hg : DifferentiableOn 𝕜 g U) (hf' : ∀ i, ∀ y ∈ U, dunklFun k i f y = z i * f y)
    (hg' : ∀ i, ∀ y ∈ U, dunklFun k i g y = z i * g y) (h0 : f 0 = g 0) : EqOn f g U := by
  intro x hx
  have h := norm_le_of_dunklFun_eq (f := f - g) hk hU hstar hperm (hf.sub hg)
    (fun i y hy ↦ by
      rw [dunklFun_sub k i (hf.differentiableAt (hU.mem_nhds hy))
        (hg.differentiableAt (hU.mem_nhds hy)), hf' i y hy, hg' i y hy, Pi.sub_apply, mul_sub])
    hx (fun σ ↦ (RCLike.re_le_norm _).trans <|
      Finset.single_le_sum (f := fun σ : Perm ι ↦ ‖∑ i, z i * x (σ i)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ σ))
  simpa [h0, sub_eq_zero] using h

end TauCeti
