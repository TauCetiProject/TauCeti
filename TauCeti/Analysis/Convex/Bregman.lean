/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Convex.SecondDeriv
import TauCeti.Analysis.Convex.Strong

/-!
# Bregman divergences and extended-real distances

The Bregman divergence of a function `ψ : F → ℝ` on a real normed space measures how far `ψ` lies
above its tangent hyperplane: for points `u` and `v`,

`bregmanDiv ψ u v = ψ u - ψ v - fderiv ℝ ψ v (u - v)`.

For `ψ = ‖·‖ ^ 2` on a real inner product space it is `‖u - v‖ ^ 2`, and for the negative entropy
on the probability simplex it is the Kullback–Leibler divergence whenever all coordinates of `v`
are positive. Bregman divergences are the
proximity terms of mirror descent, whose analysis rests on two facts proved here: the three-point
identity, which only uses the linearity of the derivatives, and the lower bound
`m / 2 * ‖u - v‖ ^ 2 ≤ bregmanDiv ψ u v` for an `m`-strongly convex `ψ` differentiable at `v`.

Where `ψ` is not differentiable at `v`, `fderiv ℝ ψ v` is `0` and the divergence is `ψ u - ψ v`;
the lower bound therefore asks for differentiability at `v`.

For an extended-real function `J` and a continuous linear functional `p₀`, the Bregman distance
`bregmanDist J p₀ u u₀ = J u - J u₀ - p₀ (u - u₀)` is nonnegative when `p₀` is a subgradient
at `u₀`. The symmetric distance `(p - p₀) (u - u₀)` is the sum of the two directed distances
where `J` is finite. For a real function and its derivative, `bregmanDist` agrees with `bregmanDiv`.

## Main definitions

* `TauCeti.bregmanDist`, `TauCeti.symmetricBregmanDist`: the extended-real distance and its
  real symmetric form, with nonnegativity for subgradients.
* `TauCeti.bregmanDiv ψ u v`: the Bregman divergence of `ψ` from `u` to `v`.

## Main results

* `TauCeti.bregmanDiv_add_bregmanDiv`: the three-point identity
  `bregmanDiv ψ u v + bregmanDiv ψ v w = bregmanDiv ψ u w + (fderiv ℝ ψ w - fderiv ℝ ψ v) (u - v)`.
* `TauCeti.bregmanDiv_const_mul`, `TauCeti.bregmanDiv_add`: the divergence is homogeneous in `ψ`,
  and additive in `ψ` for summands differentiable at `v`.
* `StrongConvexOn.mul_norm_sub_sq_le_bregmanDiv`: the Bregman divergence of a function
  `m`-strongly convex on `K` is at least `m / 2 * ‖u - v‖ ^ 2` for `u, v ∈ K` with `ψ`
  differentiable at `v`; so for `m > 0` it dominates `C * ‖u - v‖ ^ 2` up to the factor
  `2 / m` (`StrongConvexOn.mul_norm_sub_sq_le_mul_bregmanDiv`).
* `ConvexOn.bregmanDiv_nonneg`: the Bregman divergence of a function convex on `K` is nonnegative
  for `u, v ∈ K` with `ψ` differentiable at `v`.
* `TauCeti.bregmanDiv_pos_of_fderiv_fderiv_pos`: the Bregman divergence of a function
  differentiable on a convex set `K`, with positive definite second derivative there, is positive
  for distinct `u, v ∈ K`.
* `TauCeti.bregmanDiv_norm_sq`, `TauCeti.bregmanDiv_norm_sq_div_two`: the Bregman divergence of
  `‖·‖ ^ 2` is `‖u - v‖ ^ 2`, and that of `‖·‖ ^ 2 / 2` is `‖u - v‖ ^ 2 / 2`.
* `TauCeti.bregmanDiv_norm_sq_div_two_zero`: in every real normed space, the Bregman divergence of
  `‖·‖ ^ 2 / 2` to the origin is `‖u‖ ^ 2 / 2`.
* `TauCeti.bregmanDiv_sum_mul_log`: the Bregman divergence of the negative entropy
  `q ↦ ∑ a, q a * log (q a)` to a point with nonzero coordinates is
  `∑ a, (u a * log (u a / v a) - u a + v a)`.

## References

* M. Benning and M. Burger, *Modern regularization methods for inverse problems*, Acta Numerica
  27 (2018), Definition 3.3, p. 18; p. 19; Lemma 5.13, p. 34; Example 5.16, p. 36.

* F. Orabona, *A modern introduction to online learning*, arXiv:1912.13213, Definition 6.4,
  Lemma 6.7 (the three-point identity, after Chen and Teboulle) and equation (6.4).
* S. Bubeck, *Convex optimization: algorithms and complexity*, Foundations and Trends in Machine
  Learning 8 (2015), equation (4.1).
* G. Chen and M. Teboulle, *Convergence analysis of a proximal-like minimization algorithm using
  Bregman functions*, SIAM J. Optim. 3 (1993).
-/

public section

open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set F} {m : ℝ} {ψ : F → ℝ}
  {u v : F}

namespace TauCeti

/-- The **Bregman divergence** of `ψ` from `u` to `v`: the gap
`ψ u - ψ v - fderiv ℝ ψ v (u - v)` between `ψ` at `u` and its tangent hyperplane at `v`. Where `ψ`
is not differentiable at `v` the derivative is `0`, and the divergence is `ψ u - ψ v`. -/
noncomputable def bregmanDiv (ψ : F → ℝ) (u v : F) : ℝ :=
  ψ u - ψ v - fderiv ℝ ψ v (u - v)

theorem bregmanDiv_def (ψ : F → ℝ) (u v : F) :
    bregmanDiv ψ u v = ψ u - ψ v - fderiv ℝ ψ v (u - v) :=
  (rfl)

@[simp]
theorem bregmanDiv_self (ψ : F → ℝ) (u : F) : bregmanDiv ψ u u = 0 := by
  simp [bregmanDiv_def]

/-- **The three-point identity** for Bregman divergences:
`bregmanDiv ψ u v + bregmanDiv ψ v w = bregmanDiv ψ u w + (fderiv ℝ ψ w - fderiv ℝ ψ v) (u - v)`.
No differentiability is needed. -/
theorem bregmanDiv_add_bregmanDiv (ψ : F → ℝ) (u v w : F) :
    bregmanDiv ψ u v + bregmanDiv ψ v w =
      bregmanDiv ψ u w + (fderiv ℝ ψ w - fderiv ℝ ψ v) (u - v) := by
  have h : u - w = (u - v) + (v - w) := by abel
  simp only [bregmanDiv_def, sub_apply, h, map_add]
  ring

/-- The Bregman divergence is homogeneous in the function: that of `c * ψ` is `c` times that of
`ψ`. No differentiability is needed. -/
theorem bregmanDiv_const_mul (c : ℝ) (ψ : F → ℝ) (u v : F) :
    bregmanDiv (fun y ↦ c * ψ y) u v = c * bregmanDiv ψ u v := by
  have h : (fun y ↦ c * ψ y) = c • ψ := funext fun y ↦ by rw [Pi.smul_apply, smul_eq_mul]
  rw [bregmanDiv_def, bregmanDiv_def, h, fderiv_const_smul_field]
  simp only [smul_apply, smul_eq_mul, Pi.smul_apply]
  ring

/-- The Bregman divergence is additive in the function, for summands differentiable at `v`. -/
theorem bregmanDiv_add {φ : F → ℝ} (hψ : DifferentiableAt ℝ ψ v) (hφ : DifferentiableAt ℝ φ v)
    (u : F) : bregmanDiv (fun y ↦ ψ y + φ y) u v = bregmanDiv ψ u v + bregmanDiv φ u v := by
  simp only [bregmanDiv_def, fderiv_fun_add hψ hφ, add_apply]
  ring

/-- The Bregman divergence of `‖·‖ ^ 2` on a real inner product space is the squared distance. -/
@[simp]
theorem bregmanDiv_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    bregmanDiv (fun x : E ↦ ‖x‖ ^ 2) u v = ‖u - v‖ ^ 2 := by
  rw [bregmanDiv_def, fderiv_norm_sq_apply, norm_sub_sq_real]
  simp only [smul_apply, innerSL_apply_apply, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm u v, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The Bregman divergence of `‖·‖ ^ 2 / 2` on a real inner product space is half the squared
distance. -/
@[simp]
theorem bregmanDiv_norm_sq_div_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : bregmanDiv (fun x : E ↦ ‖x‖ ^ 2 / 2) u v = ‖u - v‖ ^ 2 / 2 := by
  have h : (fun x : E ↦ ‖x‖ ^ 2 / 2) = fun x ↦ 2⁻¹ * ‖x‖ ^ 2 := funext fun x ↦ by ring
  rw [h, bregmanDiv_const_mul, bregmanDiv_norm_sq]
  ring

/-- In every real normed space, the Bregman divergence of `‖·‖ ^ 2 / 2` from `u` to the origin is
`‖u‖ ^ 2 / 2`. -/
@[simp]
theorem bregmanDiv_norm_sq_div_two_zero (u : F) :
    bregmanDiv (fun x : F ↦ ‖x‖ ^ 2 / 2) u 0 = ‖u‖ ^ 2 / 2 := by
  have h : IsLocalMin (fun x : F ↦ ‖x‖ ^ 2 / 2) 0 :=
    Filter.Eventually.of_forall fun x ↦ by simpa using div_nonneg (sq_nonneg ‖x‖) zero_le_two
  simp [bregmanDiv_def, h.fderiv_eq_zero]

/-- The Bregman divergence of the negative entropy `q ↦ ∑ a, q a * log (q a)` on `ι → ℝ`, from `u`
to a point `v` with nonzero coordinates, is `∑ a, (u a * log (u a / v a) - u a + v a)`. When `u`
and `v` both have coordinate sum `1`, as on the probability simplex, this is the Kullback–Leibler
divergence `∑ a, u a * log (u a / v a)`. -/
theorem bregmanDiv_sum_mul_log {ι : Type*} [Fintype ι] (u : ι → ℝ) {v : ι → ℝ}
    (hv : ∀ a, v a ≠ 0) :
    bregmanDiv (fun q : ι → ℝ ↦ ∑ a, q a * Real.log (q a)) u v =
      ∑ a, (u a * Real.log (u a / v a) - u a + v a) := by
  have hd : HasFDerivAt (fun q : ι → ℝ ↦ ∑ a, q a * Real.log (q a))
      (∑ a, (Real.log (v a) + 1) • ContinuousLinearMap.proj a) v :=
    HasFDerivAt.fun_sum fun a _ ↦ by
      have h := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι ↦ ℝ) a v
      exact (Real.hasDerivAt_mul_log (hv a)).comp_hasFDerivAt v h
  rw [bregmanDiv_def, hd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases eq_or_ne (u a) 0 with hu | hu
  · simp only [hu, zero_mul, zero_sub]
    ring
  · rw [Real.log_div hu (hv a)]
    ring

end TauCeti

open TauCeti

/-- **The lower bound on the Bregman divergence of a strongly convex function.** If `ψ` is
`m`-strongly convex on `K`, `u, v ∈ K` and `ψ` is differentiable at `v`, then
`m / 2 * ‖u - v‖ ^ 2 ≤ bregmanDiv ψ u v`. -/
theorem StrongConvexOn.mul_norm_sub_sq_le_bregmanDiv (hψ : StrongConvexOn K m ψ) (hu : u ∈ K)
    (hv : v ∈ K) (hd : DifferentiableAt ℝ ψ v) : m / 2 * ‖u - v‖ ^ 2 ≤ bregmanDiv ψ u v := by
  have h := hψ.add_add_le_of_hasFDerivWithinAt hv hu hd.hasFDerivAt.hasFDerivWithinAt
  rw [bregmanDiv_def]
  linarith

/-- **A strongly convex Bregman divergence dominates quadratic quantities.** If `ψ` is
`m`-strongly convex on `K` with `m > 0`, `u, v ∈ K`, `ψ` is differentiable at `v` and `C ≥ 0`, then
`C * ‖u - v‖ ^ 2 ≤ 2 * C / m * bregmanDiv ψ u v`. -/
theorem StrongConvexOn.mul_norm_sub_sq_le_mul_bregmanDiv (hψ : StrongConvexOn K m ψ) (hm : 0 < m)
    {C : ℝ} (hC : 0 ≤ C) (hu : u ∈ K) (hv : v ∈ K) (hd : DifferentiableAt ℝ ψ v) :
    C * ‖u - v‖ ^ 2 ≤ 2 * C / m * bregmanDiv ψ u v :=
  calc C * ‖u - v‖ ^ 2 = 2 * C / m * (m / 2 * ‖u - v‖ ^ 2) := by field_simp
    _ ≤ 2 * C / m * bregmanDiv ψ u v := by
      gcongr
      exact hψ.mul_norm_sub_sq_le_bregmanDiv hu hv hd

/-- The Bregman divergence of a function convex on `K` from `u ∈ K` to a point `v ∈ K` at which it
is differentiable is nonnegative. -/
theorem ConvexOn.bregmanDiv_nonneg (hψ : ConvexOn ℝ K ψ) (hu : u ∈ K) (hv : v ∈ K)
    (hd : DifferentiableAt ℝ ψ v) : 0 ≤ bregmanDiv ψ u v := by
  simpa using (strongConvexOn_zero.2 hψ).mul_norm_sub_sq_le_bregmanDiv hu hv hd

/-- **The tangent hyperplanes lie strictly below the graph.** If `ψ` is differentiable on a convex
set `K` on which its second derivative is positive definite, its Bregman divergence
`ψ u − ψ v − Dψ(v)(u − v)` is positive for distinct `u, v ∈ K`. -/
theorem TauCeti.bregmanDiv_pos_of_fderiv_fderiv_pos (hK : Convex ℝ K)
    (hd : ∀ x ∈ K, DifferentiableAt ℝ ψ x)
    (hpos : ∀ x ∈ K, ∀ w, w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ ψ) x w w) (hu : u ∈ K) (hv : v ∈ K)
    (huv : u ≠ v) : 0 < bregmanDiv ψ u v := by
  -- `φ t = ψ (v + t (u − v)) − t Dψ(v)(u − v)` has derivative
  -- `Dψ(v + t (u − v))(u − v) − Dψ(v)(u − v)`, positive for `t ∈ (0, 1]`.
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ ψ (v + t • (u - v)) - t * fderiv ℝ ψ v (u - v))
        (fderiv ℝ ψ (v + t • (u - v)) (u - v) - fderiv ℝ ψ v (u - v)) t := by
    intro t ht
    have hline : HasDerivAt (fun t : ℝ ↦ v + t • (u - v)) (u - v) t := by
      simpa using ((hasDerivAt_id t).smul_const (u - v)).const_add v
    have h := ((hd _ (hK.add_smul_sub_mem hv hu ht)).hasFDerivAt.comp_hasDerivAt t
      hline).sub ((hasDerivAt_id t).mul_const (fderiv ℝ ψ v (u - v)))
    simp only [id_eq, one_mul] at h
    exact h
  have hmono := strictMonoOn_fderiv_add_smul_apply hK hpos hu hv huv
  have hstrict : StrictMonoOn (fun t : ℝ ↦ ψ (v + t • (u - v)) - t * fderiv ℝ ψ v (u - v))
      (Set.Icc 0 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
      (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    simpa [sub_pos] using
      hmono (Set.left_mem_Icc.2 zero_le_one) (Set.Ioo_subset_Icc_self ht) ht.1
  have h := hstrict (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_lt_one
  simp only [zero_smul, add_zero, zero_mul, sub_zero, one_smul, add_sub_cancel, one_mul] at h
  rw [bregmanDiv_def]
  linarith

noncomputable section

namespace TauCeti

section Bregman

variable {U : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]

/-- **The Bregman distance** `D_J^p(u, u₀) = J u - J u₀ - p (u - u₀)` of an extended real function
`J`, for a functional `p`; it is used with `p` a subgradient of `J` at `u₀`. -/
def bregmanDist (J : U → EReal) (p : StrongDual ℝ U) (u u₀ : U) : EReal :=
  J u - J u₀ - ((p (u - u₀) : ℝ) : EReal)

/-- The Bregman distance is `J u - J u₀ - p (u - u₀)`. -/
theorem bregmanDist_def (J : U → EReal) (p : StrongDual ℝ U) (u u₀ : U) :
    bregmanDist J p u u₀ = J u - J u₀ - ((p (u - u₀) : ℝ) : EReal) := (rfl)

/-- **The symmetric Bregman distance** `(p - p₀) (u - u₀)`; it is used with subgradients `p` of
`J` at `u` and `p₀` of `J` at `u₀`, and is then the sum of the two Bregman distances. -/
def symmetricBregmanDist (p p₀ : StrongDual ℝ U) (u u₀ : U) : ℝ :=
  (p - p₀) (u - u₀)

/-- The symmetric Bregman distance is `(p - p₀) (u - u₀)`. -/
theorem symmetricBregmanDist_def (p p₀ : StrongDual ℝ U) (u u₀ : U) :
    symmetricBregmanDist p p₀ u u₀ = (p - p₀) (u - u₀) := (rfl)

/-- The symmetric Bregman distance at coinciding points is zero. -/
@[simp]
theorem symmetricBregmanDist_self (p p₀ : StrongDual ℝ U) (u : U) :
    symmetricBregmanDist p p₀ u u = 0 := by
  simp [symmetricBregmanDist_def]

/-- The symmetric Bregman distance for coinciding functionals is zero. -/
@[simp]
theorem symmetricBregmanDist_self_left (p : StrongDual ℝ U) (u u₀ : U) :
    symmetricBregmanDist p p u u₀ = 0 := by
  simp [symmetricBregmanDist_def]

/-- The symmetric Bregman distance is symmetric under exchanging the two pairs. -/
theorem symmetricBregmanDist_comm (p p₀ : StrongDual ℝ U) (u u₀ : U) :
    symmetricBregmanDist p p₀ u u₀ = symmetricBregmanDist p₀ p u₀ u := by
  simp only [symmetricBregmanDist_def, sub_apply, map_sub]
  ring

variable {J : U → EReal} {p p₀ : StrongDual ℝ U} {u u₀ : U}

/-- The Bregman distance at coinciding points is zero where `J` is finite. -/
@[simp]
theorem bregmanDist_self (hu : J u ≠ ⊤) (hu' : J u ≠ ⊥) :
    bregmanDist J p u u = 0 := by
  simp [bregmanDist_def, EReal.sub_self hu hu']

/-- The Bregman distance between two points where `J` is finite, as a real number. -/
theorem bregmanDist_of_eq_coe {a b : ℝ} (hu : J u = a) (hu₀ : J u₀ = b) :
    bregmanDist J p u u₀ = ((a - b - p (u - u₀) : ℝ) : EReal) := by
  rw [bregmanDist_def, hu, hu₀, EReal.coe_sub, EReal.coe_sub]

/-- The Bregman distance from a point where `J` is `⊤` to a point where it is not is `⊤`. -/
theorem bregmanDist_of_eq_top (hu : J u = ⊤) (hu₀ : J u₀ ≠ ⊤) : bregmanDist J p u u₀ = ⊤ := by
  rw [bregmanDist_def, hu, EReal.top_sub hu₀, EReal.top_sub_coe]

/-- Where `J` is finite at both points, the symmetric Bregman distance is the sum of the two
Bregman distances `D_J^{p₀}(u, u₀) + D_J^{p}(u₀, u)`. -/
theorem bregmanDist_add_bregmanDist (hu : J u ≠ ⊤) (hu' : J u ≠ ⊥) (hu₀ : J u₀ ≠ ⊤)
    (hu₀' : J u₀ ≠ ⊥) :
    bregmanDist J p₀ u u₀ + bregmanDist J p u₀ u = (symmetricBregmanDist p p₀ u u₀ : ℝ) := by
  rw [bregmanDist_of_eq_coe (EReal.coe_toReal hu hu').symm (EReal.coe_toReal hu₀ hu₀').symm,
    bregmanDist_of_eq_coe (EReal.coe_toReal hu₀ hu₀').symm (EReal.coe_toReal hu hu').symm,
    symmetricBregmanDist_def, sub_apply, ← neg_sub u u₀, map_neg]
  norm_cast
  ring

/-- **Symmetric Bregman distances are nonnegative**: `(p - p₀) (u - u₀) ≥ 0` for subgradients
`p ∈ ∂J(u)` and `p₀ ∈ ∂J(u₀)`. -/
theorem symmetricBregmanDist_nonneg
    (hp : p ∈ subdifferential (topDualPairing ℝ U).flip J u)
    (hp₀ : p₀ ∈ subdifferential (topDualPairing ℝ U).flip J u₀) :
    0 ≤ symmetricBregmanDist p p₀ u u₀ := by
  have h := apply_le_apply_of_mem_subdifferential _ hp₀ hp
  rw [LinearMap.flip_apply, LinearMap.flip_apply, topDualPairing_apply,
    topDualPairing_apply] at h
  rw [symmetricBregmanDist_def, sub_apply]
  exact sub_nonneg.mpr h

/-- **Bregman distances are nonnegative**: `D_J^{p₀}(u, u₀) ≥ 0` for a subgradient
`p₀ ∈ ∂J(u₀)`. -/
theorem bregmanDist_nonneg (hp₀ : p₀ ∈ subdifferential (topDualPairing ℝ U).flip J u₀) (u : U) :
    0 ≤ bregmanDist J p₀ u u₀ := by
  have hbot := ne_bot_of_mem_subdifferential _ hp₀
  have htop := ne_top_of_mem_subdifferential _ hp₀
  rcases eq_or_ne (J u) ⊤ with hu | hu
  · rw [bregmanDist_of_eq_top hu htop]
    exact le_top
  have hu' := apply_ne_bot_of_mem_subdifferential _ hp₀ u
  have h := toReal_add_le_toReal_of_mem_subdifferential _ hp₀ hu
  rw [LinearMap.flip_apply, topDualPairing_apply] at h
  rw [bregmanDist_of_eq_coe (EReal.coe_toReal hu hu').symm (EReal.coe_toReal htop hbot).symm,
    EReal.coe_nonneg]
  linarith

end Bregman

/-- For a real function `ψ` and its derivative at `u₀`, the Bregman distance is the Bregman
divergence `TauCeti.bregmanDiv ψ u u₀`. -/
theorem bregmanDist_coe_fderiv {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (ψ : U → ℝ)
    (u u₀ : U) :
    bregmanDist (fun x ↦ (ψ x : EReal)) (fderiv ℝ ψ u₀) u u₀ = (bregmanDiv ψ u u₀ : ℝ) := by
  rw [bregmanDist_of_eq_coe (J := fun x ↦ (ψ x : EReal)) (a := ψ u) (b := ψ u₀) rfl rfl,
    bregmanDiv_def]

section Quadratic

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For `½ ‖·‖²` the symmetric Bregman distance between the subgradients `⟪u, ·⟫` and `⟪u₀, ·⟫`
is `‖u - u₀‖²`. -/
@[simp]
theorem symmetricBregmanDist_innerSL (u u₀ : H) :
    symmetricBregmanDist (innerSL ℝ u) (innerSL ℝ u₀) u u₀ = ‖u - u₀‖ ^ 2 := by
  rw [symmetricBregmanDist_def, ← map_sub, innerSL_apply_apply, real_inner_self_eq_norm_sq]

end Quadratic

end TauCeti

end
