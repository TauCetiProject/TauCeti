/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple
public import TauCeti.Analysis.InnerProductSpace.SquaredDistance
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Topology.Frontier

/-!
# The weak maximum principle for elliptic operators in non-divergence form

Let `K` be a compact subset of `ℝⁿ = EuclideanSpace ℝ ι`. This file proves the classical weak
maximum principle for the second-order operator in non-divergence form

`L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu`

with a variable coefficient matrix `a`, elliptic with constant `λ > 0` in the sense that
`λ ‖ξ‖² ≤ ξᵀ a(x) ξ`, and a drift `b` bounded by `β`, both on the interior of `K`. In Lean,
`∂ᵢ∂ⱼu` at `x` is `fderiv ℝ (fderiv ℝ u) x eᵢ eⱼ` for the standard basis vectors
`eᵢ = EuclideanSpace.single i 1`, and `bⁱ ∂ᵢu` is `fderiv ℝ u x (b x)`.

If `c ≥ 0` and a function `u`, continuous on `K` and `C²` in its interior, satisfies
`c u ≤ L u` there, then every nonnegative upper bound for `u` on `frontier K` bounds `u` on all of
`K`. The coefficients need no regularity, not even measurability, since the argument is pointwise;
`a` need not be symmetric; and nothing beyond `c ≥ 0` is asked of the zeroth-order coefficient.

The principle, the comparison principle and uniqueness for the Dirichlet problem also hold in
Gilbarg–Trudinger's form, on a bounded open set `Ω` for `u ∈ C²(Ω) ∩ C⁰(closure Ω)`: continuous on
`closure Ω`, `C²` on `Ω`, with every hypothesis imposed on `Ω` only and the boundary values taken
on `frontier Ω`. This is the general form, and the one on `K` is its case `Ω = interior K`. It says
more when `interior (closure Ω)` is larger than `Ω`, as for a disc with a slit removed, where
nothing is assumed of `u` along the slit beyond continuity.

The minimum principle and the two-sided bound for solutions follow, and so does the quantitative
form: if instead
`c u - F ≤ L u` for a constant `F ≥ 0`, then `u ≤ m + (exp ((β / λ + 1) diam K) - 1) F / λ`, with
a constant depending only on `β / λ`, `λ` and the diameter of `K`. Applied to `-u` it gives the
matching lower bound, and together the two give the bound on `sup |u|` in terms of
`sup_{frontier K} |u|` and `sup |L u - c u|` that the Schauder theory of the Dirichlet problem uses.

Only the lower ellipticity bound is used, so a coefficient field with
`TauCeti.PDE.UniformlyEllipticOn (interior K) a λ Λ` supplies the hypotheses through
`UniformlyEllipticOn.pos` and `UniformlyEllipticOn.lower_bound`. The same principles with a
positive function `λ` in place of the constant, under the structural condition `‖b‖ ≤ β λ`, are in
`TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.VariableEllipticity`.

The Laplacian is the case `a = 1`, treated in
`TauCeti.Analysis.InnerProductSpace.Laplacian.LowerOrderMaximumPrinciple`. The weak maximum
principle for weak solutions of equations in divergence form is
`TauCeti.Analysis.PDE.MaximumPrinciple.Weak`; neither form of the principle implies the other.

## The argument

At an interior local maximum of a `C²` function the gradient vanishes and the Hessian is negative
semidefinite. The negated Hessian is then a sum of rank-one matrices `vₖ vₖᵀ`
(`Matrix.posSemidef_iff_eq_sum_vecMulVec`), so `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu = -∑ₖ vₖᵀ a vₖ ≤ 0`, and a strict
subsolution `L u > 0` has no interior local maximum. For the weak principle one perturbs `u` by
`ε w`, where `w = exp (α ⟪e, ·⟫)` for a unit vector `e` and `α = β / λ + 1`, so that
`L w = (α² eᵀ a e + α ⟪e, b⟫) w ≥ α λ w > 0`, and lets `ε → 0`. For the a priori bound one
compares `u` with `m + (F / λ) (exp (α d) - exp (α (⟪e, ·⟫ - s)))`, where `K` lies in the slab
`s ≤ ⟪e, ·⟫ ≤ s + d` and `d` is the diameter of `K`.

## Main declarations

* `TauCeti.PDE.posSemidef_neg_fderiv_fderiv`: where the second derivative of a `C²` function is
  nonpositive on the diagonal, for instance at a local maximum, the negated Hessian matrix is
  positive semidefinite.
* `TauCeti.PDE.sum_mul_fderiv_fderiv_nonpos`: where the second derivative of a `C²` function is
  nonpositive on the diagonal, the principal part of an elliptic operator is nonpositive.
* `TauCeti.PDE.sum_mul_fderiv_fderiv_nonpos_of_isLocalMax`: at a local maximum of a `C²` function,
  the principal part of an elliptic operator is nonpositive.
* `TauCeti.PDE.not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos`: a strict subsolution of
  `L` has no local maximum.
* `TauCeti.PDE.mul_exp_le_sum_mul_fderiv_fderiv_add_fderiv_exp_inner`: the exponential barrier is
  a strict subsolution of `L`, with an explicit lower bound for `L w`.
* `TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_add_smul`,
  `TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_neg`: linearity of `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v`.
* `TauCeti.PDE.sum_smul_mul_fderiv_fderiv_add_fderiv_smul`: homogeneity of `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v`
  in its coefficients.
* `TauCeti.PDE.sum_mul_fderiv_fderiv_const_mul`: the principal part commutes with multiplication
  by a constant.
* `TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_norm_sq`: the operator `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v`
  applied to `‖x‖²` is `2 tr A + 2 ⟪x, v⟫`.
* `TauCeti.PDE.sum_coefficientSymmetricPart_mul_fderiv_fderiv`: the principal part only sees the
  symmetric part of the coefficient matrix.
* `TauCeti.PDE.sum_mul_fderiv_fderiv_mul`: the principal part of a product.
* `TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_comp`: the chain rule for
  `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v` applied to `F ∘ f` with scalar `F`.
* `TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_fin_one`: the operator `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v` on
  the line `ℝ¹`, applied to a function of the coordinate.
* `TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_log`: the operator `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v` applied
  to a logarithm.
* `TauCeti.PDE.exp_mul_sum_mul_fderiv_fderiv_add_fderiv_add_mul_eq`: conjugation of
  `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_b + c` by a weight `exp ∘ ℓ`, for functions that are `C²` at a point.
* `TauCeti.PDE.le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_isOpen`: **the weak
  maximum principle** for `-L + c`, `c ≥ 0`, on a bounded open set.
* `TauCeti.PDE.le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier`: the weak maximum
  principle on a compact set.
* `TauCeti.PDE.le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_pos`: the weak
  maximum principle for `-L + c` with `c > 0`, for degenerate `a` and arbitrary drift.
* `TauCeti.PDE.ge_of_sum_mul_fderiv_fderiv_add_fderiv_le_mul_ge_frontier`: the weak minimum
  principle.
* `TauCeti.PDE.abs_le_of_sum_mul_fderiv_fderiv_add_fderiv_eq_mul_abs_le_frontier`: the two-sided
  bound for solutions.
* `TauCeti.PDE.le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier_of_isOpen`,
  `TauCeti.PDE.le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier`: the comparison
  principle, on a bounded open set and on a compact set.
* `TauCeti.PDE.eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_eqOn_frontier_of_isOpen`,
  `TauCeti.PDE.eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_eqOn_frontier`: uniqueness
  for the Dirichlet problem, on a bounded open set and on a compact set.
* `TauCeti.PDE.le_add_of_mul_sub_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier`: the a priori
  bound.
* `TauCeti.PDE.sub_le_of_sum_mul_fderiv_fderiv_add_fderiv_le_mul_add_ge_frontier`: the a priori
  lower bound.
* `TauCeti.PDE.abs_le_add_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_abs_le_frontier`: the
  a priori bound on `sup |u|`.
* `TauCeti.PDE.abs_le_mul_of_abs_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_eq_zero_frontier`:
  the same bound for zero boundary values on the closure of a bounded domain `Ω` with
  `interior (closure Ω) = Ω`, for the operator `L u + c u` with `c ≤ 0`.
* `TauCeti.PDE.abs_le_mul_of_abs_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_tendsto_frontier`:
  the same bound on an open `Ω` for functions that are `C²` on `Ω` and tend to `0` at `frontier Ω`,
  with nothing assumed of them outside `Ω`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 3.1 (Theorem 3.1 and Corollaries 3.2 and 3.3) and Section 3.3 (Theorem 3.7).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter Matrix RealInnerProductSpace
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The negated Hessian matrix.** If `f` is `C²` at `x` and its second derivative there is
nonpositive on the diagonal, `D²f(x)(w, w) ≤ 0` for every `w`, as at a local maximum, then the
negated Hessian matrix `(-∂ᵢ∂ⱼf(x))ᵢⱼ` is positive semidefinite. -/
theorem posSemidef_neg_fderiv_fderiv {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hneg : ∀ w, fderiv ℝ (fderiv ℝ f) x w w ≤ 0) :
    (Matrix.of fun i j ↦ -fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)).PosSemidef := by
  let H := fderiv ℝ (fderiv ℝ f) x
  -- The Hessian in coordinates.
  have hH (v w : EuclideanSpace ℝ ι) :
      H v w = ∑ i, ∑ j, v i * w j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr v,
      ← (EuclideanSpace.basisFun ι ℝ).sum_repr w]
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_sum, map_smul,
      _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by ring)
  refine .of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j
    simpa using hf.isSymmSndFDerivAt (by simp) (EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1)
  · have h := hneg (WithLp.toLp 2 v)
    rw [hH] at h
    have : star v ⬝ᵥ ((Matrix.of fun i j ↦ -H (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) *ᵥ v) = -∑ i, ∑ j, v i * v j *
        H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      simp only [dotProduct, mulVec, star_trivial, of_apply, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith

/-- **The principal part at a point of nonpositive Hessian.** If the matrix `A` has nonnegative
quadratic form, `f` is `C²` at `x` and `D²f(x)(w, w) ≤ 0` for every `w`, then
`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼf(x) ≤ 0`. The matrix need not be symmetric. -/
theorem sum_mul_fderiv_fderiv_nonpos {A : Matrix ι ι ℝ}
    (hA : ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ A.toQuadraticForm' ξ) {f : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f x)
    (hneg : ∀ w, fderiv ℝ (fderiv ℝ f) x w w ≤ 0) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) ≤ 0 := by
  let H := fderiv ℝ (fderiv ℝ f) x
  -- The negated Hessian matrix is positive semidefinite, hence a sum of rank-one matrices.
  let M : Matrix ι ι ℝ :=
    Matrix.of fun i j ↦ -H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hM : M.PosSemidef := posSemidef_neg_fderiv_fderiv hf hneg
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hM
  have hMv (i j : ι) : H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      -∑ k, v k i * v k j := by
    have h := congrFun (congrFun hv i) j
    simp only [M, of_apply, Matrix.sum_apply, vecMulVec_apply, star_trivial] at h
    linarith
  -- Pairing `A` with `-∑ₖ vₖ vₖᵀ` gives `-∑ₖ vₖᵀ A vₖ`.
  have key : ∑ i, ∑ j, A i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      -∑ k, A.toQuadraticForm' (v k) := by
    simp only [hMv, toQuadraticForm'_apply, dotProduct, mulVec, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    calc _ = ∑ i, ∑ k, ∑ j, A i j * -(v k i * v k j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [key, neg_nonpos]
  exact Finset.sum_nonneg fun k _ ↦ by simpa using hA (WithLp.toLp 2 (v k))

/-- **The principal part at a local maximum.** If the matrix `A` has nonnegative quadratic form
and `f` is `C²` at a local maximum `x`, then `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼf(x) ≤ 0`. The matrix need not be
symmetric. -/
theorem sum_mul_fderiv_fderiv_nonpos_of_isLocalMax {A : Matrix ι ι ℝ}
    (hA : ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ A.toQuadraticForm' ξ) {f : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) ≤ 0 :=
  sum_mul_fderiv_fderiv_nonpos hA hf (fderiv_fderiv_self_nonpos_of_isLocalMax
    (hf.eventually_differentiableAt (by norm_num)) hmax)

/-- **Strict interior obstruction.** If `A` has nonnegative quadratic form, `f` is `C²` at `x`
and `0 < ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼf(x) + ∂_v f(x)`, then `f` has no local maximum at `x`. The direction `v` is
arbitrary: at a local maximum the derivative of `f` vanishes. -/
theorem not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos {A : Matrix ι ι ℝ}
    (hA : ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ A.toQuadraticForm' ξ) {f : EuclideanSpace ℝ ι → ℝ}
    {x v : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f x)
    (hpos : 0 < ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + fderiv ℝ f x v) :
    ¬IsLocalMax f x := by
  intro hmax
  rw [hmax.fderiv_eq_zero, _root_.zero_apply, add_zero] at hpos
  exact (sum_mul_fderiv_fderiv_nonpos_of_isLocalMax hA hf hmax).not_gt hpos

/-- **The exponential barrier.** Let `A` satisfy `λ ‖ξ‖² ≤ ξᵀ A ξ` with `0 < λ`, let `e` be a unit
vector and let `‖b‖ ≤ β`. Then `w = exp (α ⟪e, ·⟫)` with `α = β / λ + 1` satisfies
`α λ w ≤ ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼw + ∂_b w` at every point; in particular it is a strict subsolution. -/
theorem mul_exp_le_sum_mul_fderiv_fderiv_add_fderiv_exp_inner {A : Matrix ι ι ℝ} {lam β : ℝ}
    (hlam : 0 < lam) (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    {e b : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) (hb : ‖b‖ ≤ β) (x : EuclideanSpace ℝ ι) :
    (β / lam + 1) * lam * Real.exp ((β / lam + 1) * ⟪e, x⟫) ≤
      ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun y ↦ Real.exp ((β / lam + 1) * ⟪e, y⟫)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun y ↦ Real.exp ((β / lam + 1) * ⟪e, y⟫)) x b := by
  set α := β / lam + 1
  have hβ : 0 ≤ β := (norm_nonneg b).trans hb
  have hα : 0 < α := by positivity
  have hαlam : α * lam - β = lam := by
    simp only [α]
    field_simp
    ring
  have hinner : -β ≤ ⟪e, b⟫ := by
    have h := (abs_le.mp (abs_real_inner_le_norm e b)).1
    rw [he, one_mul] at h
    linarith
  have hQ : lam ≤ A.toQuadraticForm' e := by simpa [he] using hA e
  -- The principal part of the barrier is `α² (eᵀ A e) w`.
  have hprin : ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun y ↦ Real.exp (α * ⟪e, y⟫)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      α ^ 2 * A.toQuadraticForm' e * Real.exp (α * ⟪e, x⟫) := by
    simp only [fderiv_fderiv_exp_inner_apply, EuclideanSpace.inner_single_right, one_mul,
      conj_trivial, toQuadraticForm'_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hprin, fderiv_exp_inner_apply]
  have hw := Real.exp_pos (α * ⟪e, x⟫)
  nlinarith [mul_le_mul_of_nonneg_right hQ (mul_nonneg (sq_nonneg α) hw.le),
    mul_le_mul_of_nonneg_right hinner (mul_nonneg hα.le hw.le),
    congrArg (· * (α * Real.exp (α * ⟪e, x⟫))) hαlam]

/-- The operator `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v` is linear on functions that are `C²` at the point. -/
theorem sum_mul_fderiv_fderiv_add_fderiv_add_smul {A : Matrix ι ι ℝ}
    {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (r : ℝ) (v : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (f + r • g)) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + fderiv ℝ (f + r • g) x v =
    (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + fderiv ℝ f x v) +
    r * (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + fderiv ℝ g x v) := by
  have hg' : ContDiffAt ℝ 2 (r • g) x := hg.const_smul r
  rw [fderiv_fderiv_add hf hg', fderiv_fderiv_const_smul,
    fderiv_add (hf.differentiableAt two_ne_zero) (hg'.differentiableAt two_ne_zero),
    fderiv_const_smul_field]
  simp only [_root_.add_apply, Pi.smul_apply, _root_.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  have h : ∑ i, ∑ j, A i j * (r * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) = ∑ i, ∑ j, r * (A i j * fderiv ℝ (fderiv ℝ g) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h]
  ring

/-- The operator `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v` commutes with negation. -/
theorem sum_mul_fderiv_fderiv_add_fderiv_neg (A : Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι → ℝ) (x v : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (-f)) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + fderiv ℝ (-f) x v =
    -(∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + fderiv ℝ f x v) := by
  have h : fderiv ℝ (-f) = -fderiv ℝ f := funext fun _ ↦ fderiv_neg
  simp only [h, fderiv_neg, _root_.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_add]

/-- The operator `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v` is homogeneous in its coefficients: scaling `A` and `v` by
`r` scales its value by `r`. -/
theorem sum_smul_mul_fderiv_fderiv_add_fderiv_smul (A : Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι → ℝ) (r : ℝ) (x v : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, (r • A) i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + fderiv ℝ f x (r • v) =
    r * (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + fderiv ℝ f x v) := by
  simp only [Matrix.smul_apply, smul_eq_mul, map_smul, mul_add, Finset.mul_sum, mul_assoc]

/-- The operator `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ` commutes with multiplication by a constant. -/
theorem sum_mul_fderiv_fderiv_const_mul (A : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι → ℝ)
    (r : ℝ) (x : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun y ↦ r * u y) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      r * ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have h : (fun y ↦ r * u y) = r • u := rfl
  simp only [h, fderiv_fderiv_const_smul, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The operator `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v` applied to the squared norm `‖x‖²` is `2 tr A + 2 ⟪x, v⟫`. -/
theorem sum_mul_fderiv_fderiv_add_fderiv_norm_sq {A : Matrix ι ι ℝ}
    {x v : EuclideanSpace ℝ ι} :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x v = 2 * A.trace + 2 * ⟪x, v⟫ := by
  simp only [fderiv_fderiv_norm_sq_apply]
  simp [EuclideanSpace.inner_single_left, Matrix.trace, Finset.mul_sum, mul_comm]

/-- Since the Hessian of a `C²` function is symmetric, the principal part `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼf` only sees
the symmetric part `(A + Aᵀ) / 2` of the coefficient matrix. -/
theorem sum_coefficientSymmetricPart_mul_fderiv_fderiv {A : Matrix ι ι ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f x) :
    ∑ i, ∑ j, coefficientSymmetricPart A i j * fderiv ℝ (fderiv ℝ f) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  have hswap : ∑ i, ∑ j, A j i * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm]
  simp only [coefficientSymmetricPart_apply, add_div, add_mul, Finset.sum_add_distrib,
    div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hswap, add_halves]

/-- **The principal part of a product.** For `η` and `u` that are `C²` at the point,
`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ(η u) = η ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu + u ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼη + ∑ᵢⱼ Aᵢⱼ (∂ᵢη ∂ⱼu + ∂ᵢu ∂ⱼη)`. -/
theorem sum_mul_fderiv_fderiv_mul (A : Matrix ι ι ℝ) {η u : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hη : ContDiffAt ℝ 2 η x) (hu : ContDiffAt ℝ 2 u x) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (η * u)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) =
      η x * ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
        u x * ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
        ∑ i, ∑ j, A i j * (fderiv ℝ η x (EuclideanSpace.single i 1) *
          fderiv ℝ u x (EuclideanSpace.single j 1) + fderiv ℝ u x (EuclideanSpace.single i 1) *
            fderiv ℝ η x (EuclideanSpace.single j 1)) := by
  simp only [fderiv_fderiv_mul_apply hη hu, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The chain rule for `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v`.** For a function `f` that is `C²` at `x` and a
scalar function `F` that is `C²` at `f x`, with `L = ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v`,

`L (F ∘ f) = F' (f) L f + F'' (f) ∑ᵢⱼ Aᵢⱼ ∂ᵢf ∂ⱼf`

at `x`. For `A = 1` and `v = 0` this is `ContDiffAt.laplacian_comp`. -/
theorem sum_mul_fderiv_fderiv_add_fderiv_comp (A : Matrix ι ι ℝ) {F : ℝ → ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hF : ContDiffAt ℝ 2 F (f x))
    (hf : ContDiffAt ℝ 2 f x) (v : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (F ∘ f)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (F ∘ f) x v =
      deriv F (f x) * (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ f x v) +
        deriv (deriv F) (f x) * ∑ i, ∑ j, A i j * (fderiv ℝ f x (EuclideanSpace.single i 1) *
          fderiv ℝ f x (EuclideanSpace.single j 1)) := by
  have hD1 : fderiv ℝ (F ∘ f) x v = deriv F (f x) * fderiv ℝ f x v := by
    rw [fderiv_comp x (hF.differentiableAt two_ne_zero) (hf.differentiableAt two_ne_zero),
      ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  simp only [hD1, fderiv_fderiv_scalar_comp_apply hF hf, iteratedDeriv_succ, iteratedDeriv_zero,
    smul_eq_mul, Finset.mul_sum, mul_add]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  refine congrArg (· + _) <| Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **The operator `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v` on the line.** On `ℝ¹ = EuclideanSpace ℝ (Fin 1)`, for
a function `f` of one variable, the operator with `1 × 1` coefficient matrix `A` and drift `v`
sends `y ↦ f (y 0)` to `A₀₀ f'' + v₀ f'` at `x 0`. No differentiability of `f` is needed, since
the coordinate is a linear equivalence (`ContinuousLinearEquiv.fderiv_fderiv_comp_right_apply`). -/
theorem sum_mul_fderiv_fderiv_add_fderiv_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) (f : ℝ → ℝ)
    (x v : EuclideanSpace ℝ (Fin 1)) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x v =
      A 0 0 * deriv (deriv f) (x 0) + v 0 * deriv f (x 0) := by
  -- The coordinate `y ↦ y 0` is the linear equivalence `PiLp.equivOfUnique`.
  have he : (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) =
      f ∘ PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ := by
    funext y
    simp
  rw [he, ContinuousLinearEquiv.comp_right_fderiv]
  simp [ContinuousLinearEquiv.fderiv_fderiv_comp_right_apply, mul_comm]

/-- **The operator `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v` applied to a logarithm.** For a function `f` that is `C²`
at `x` with `f x ≠ 0`, with `L = ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v`,

`L (log f) = L f / f - ∑ᵢⱼ Aᵢⱼ ∂ᵢf ∂ⱼf / f²`

at `x`. For `A = 1` and `v = 0` this is `ContDiffAt.laplacian_log`. -/
theorem sum_mul_fderiv_fderiv_add_fderiv_log (A : Matrix ι ι ℝ) {f : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f x) (hfx : f x ≠ 0) (v : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun y ↦ Real.log (f y)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (fun y ↦ Real.log (f y)) x v =
      (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ f x v) / f x -
        (∑ i, ∑ j, A i j * (fderiv ℝ f x (EuclideanSpace.single i 1) *
          fderiv ℝ f x (EuclideanSpace.single j 1))) / f x ^ 2 := by
  have h := sum_mul_fderiv_fderiv_add_fderiv_comp A (Real.contDiffAt_log.mpr hfx) hf v
  rw [Real.deriv_log', deriv_inv, Function.comp_def] at h
  rw [h]
  ring

omit [DecidableEq ι] in
/-- The algebra behind conjugation by a weight `W = exp ℓ`. Writing `A`, `c` for the
coefficients, `L = ∂ℓ`, `M = ∂²ℓ`, `D`, `H`, `V` for the gradient, Hessian and value of `v`, and
`Db`, `Lb` for the derivatives of `v` and `ℓ` along the drift, the operator
`∑ᵢⱼ Aⁱʲ ∂ᵢ∂ⱼ + ∂_b + c` applied to `W v` is `W` times the operator with drift
`b + ∑ᵢ (∑ⱼ (Aⁱʲ + Aʲⁱ) Lⱼ) eᵢ` and zeroth-order coefficient `c + ∑ Aⁱʲ (Mᵢⱼ + Lᵢ Lⱼ) + Lb`
applied to `v`. -/
private theorem weighted_expression_eq (W V c Db Lb : ℝ) (A H M : ι → ι → ℝ) (L D : ι → ℝ) :
    W * (∑ i, ∑ j, A i j * H i j + (Db + ∑ i, (∑ j, (A i j + A j i) * L j) * D i) +
      (c + ∑ i, ∑ j, A i j * (M i j + L i * L j) + Lb) * V) =
    ∑ i, ∑ j, A i j * (W * H i j + V * (W * (M i j + L i * L j)) + W * L i * D j +
      D i * (W * L j)) + (W * Db + V * (W * Lb)) + c * (W * V) := by
  have hswap : ∑ i, ∑ j, A i j * (L i * D j) = ∑ i, ∑ j, A j i * (L j * D i) := Finset.sum_comm
  have hsplit : ∑ i, ∑ j, A i j * (W * H i j + V * (W * (M i j + L i * L j)) + W * L i * D j +
      D i * (W * L j)) = W * (∑ i, ∑ j, A i j * H i j + ∑ i, ∑ j, A i j * (L i * D j) +
        ∑ i, ∑ j, A i j * (L j * D i) + (∑ i, ∑ j, A i j * (M i j + L i * L j)) * V) := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hdrift : ∑ i, (∑ j, (A i j + A j i) * L j) * D i =
      ∑ i, ∑ j, A j i * (L j * D i) + ∑ i, ∑ j, A i j * (L j * D i) := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, hdrift, ← hswap]
  ring

/-- **Conjugation of a non-divergence-form operator by a weight.** Let `ℓ` and `v` be `C²` at
`x`. For the operator `∑ᵢⱼ Aⁱʲ ∂ᵢ∂ⱼ + ∂_b + c`, with a constant matrix `A`, a vector `b` and a
scalar `c`, the operator applied to the weighted function `exp ℓ * v` at `x` is `exp (ℓ x)` times
the operator with the same principal part, the drift `b + ∑ᵢ (∑ⱼ (Aⁱʲ + Aʲⁱ) ∂ⱼℓ) eᵢ` and the
zeroth-order coefficient `c + ∑ᵢⱼ Aⁱʲ (∂ᵢ∂ⱼℓ + ∂ᵢℓ ∂ⱼℓ) + ∂_b ℓ`, applied to `v`. No symmetry of
`A` is assumed. -/
theorem exp_mul_sum_mul_fderiv_fderiv_add_fderiv_add_mul_eq (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (c : ℝ) {ℓ v : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hℓ : ContDiffAt ℝ 2 ℓ x) (hv : ContDiffAt ℝ 2 v x) :
    Real.exp (ℓ x) * (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) +
      fderiv ℝ v x (b + ∑ i, (∑ j, (A i j + A j i) * fderiv ℝ ℓ x (EuclideanSpace.single j 1)) •
        EuclideanSpace.single i 1) +
      (c + ∑ i, ∑ j, A i j * (fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
        fderiv ℝ ℓ x (EuclideanSpace.single i 1) * fderiv ℝ ℓ x (EuclideanSpace.single j 1)) +
        fderiv ℝ ℓ x b) * v x) =
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun y ↦ Real.exp (ℓ y) * v y) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun y ↦ Real.exp (ℓ y) * v y) x b + c * (Real.exp (ℓ x) * v x) := by
  set W : EuclideanSpace ℝ ι → ℝ := fun y ↦ Real.exp (ℓ y)
  have hW : ContDiffAt ℝ 2 W x := hℓ.exp
  -- The first two derivatives of the weight.
  have hDW (h : EuclideanSpace ℝ ι) : fderiv ℝ W x h = W x * fderiv ℝ ℓ x h := by
    rw [((hℓ.differentiableAt two_ne_zero).hasFDerivAt.exp).fderiv]
    simp [W]
  have hD2W (h k : EuclideanSpace ℝ ι) : fderiv ℝ (fderiv ℝ W) x h k =
      W x * (fderiv ℝ (fderiv ℝ ℓ) x h k + fderiv ℝ ℓ x h * fderiv ℝ ℓ x k) := by
    have hcomp : W = Real.exp ∘ ℓ := rfl
    rw [hcomp, fderiv_fderiv_scalar_comp_apply Real.contDiff_exp.contDiffAt hℓ h k]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Real.deriv_exp, smul_eq_mul,
      Function.comp_apply]
    ring
  -- The first two derivatives of the weighted function, by the product rule.
  have hprod : (fun y ↦ Real.exp (ℓ y) * v y) = W * v := rfl
  have hD1 (h : EuclideanSpace ℝ ι) : fderiv ℝ (W * v) x h =
      W x * fderiv ℝ v x h + v x * (W x * fderiv ℝ ℓ x h) := by
    rw [fderiv_mul (hW.differentiableAt two_ne_zero) (hv.differentiableAt two_ne_zero)]
    simp [hDW]
  have hD2 (h k : EuclideanSpace ℝ ι) : fderiv ℝ (fderiv ℝ (W * v)) x h k =
      W x * fderiv ℝ (fderiv ℝ v) x h k +
        v x * (W x * (fderiv ℝ (fderiv ℝ ℓ) x h k + fderiv ℝ ℓ x h * fderiv ℝ ℓ x k)) +
        W x * fderiv ℝ ℓ x h * fderiv ℝ v x k + fderiv ℝ v x h * (W x * fderiv ℝ ℓ x k) := by
    rw [fderiv_fderiv_mul_apply hW hv, hD2W, hDW, hDW]
  rw [hprod, hD1]
  simp only [hD2, map_add, map_sum, map_smul, smul_eq_mul]
  exact weighted_expression_eq (W x) (v x) c (fderiv ℝ v x b) (fderiv ℝ ℓ x b) A
    (fun i j ↦ fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (fun i j ↦ fderiv ℝ (fderiv ℝ ℓ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (fun i ↦ fderiv ℝ ℓ x (EuclideanSpace.single i 1))
    (fun i ↦ fderiv ℝ v x (EuclideanSpace.single i 1))

/-- **The weak maximum principle with a positive zeroth-order coefficient.** Let `K` be compact,
and on its interior let `a` have nonnegative quadratic form, `0 ≤ ξᵀ a(x) ξ`, and let `c > 0`. If
`f` is continuous on `K`, `C²` on its interior, and satisfies
`c f ≤ ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼf + bⁱ ∂ᵢf` there, then every nonnegative bound `m` for `f` on `frontier K`
bounds `f` on `K`.

Unlike `le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier`, the operator may be
degenerate, the drift `b` is arbitrary and the index type may be empty: the positivity of `c`
alone rules out an interior maximum above `m`. -/
theorem le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_pos
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f : EuclideanSpace ℝ ι → ℝ} {m : ℝ}
    (ha : ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι, 0 ≤ (a x).toQuadraticForm' ξ)
    (hc : ∀ ⦃x⦄, x ∈ interior K → 0 < c x) (hm : 0 ≤ m) (hcont : ContinuousOn f K)
    (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hsub : ∀ ⦃x⦄, x ∈ interior K → c x * f x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x))
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ m) :
    ∀ ⦃x⦄, x ∈ K → f x ≤ m := by
  intro x hx
  obtain ⟨z, hzK, hzmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hcont
  refine (isMaxOn_iff.mp hzmax x hx).trans (not_lt.mp fun hlt ↦ ?_)
  -- A maximizer above `m` lies in the interior, where `L f ≥ c f > 0` forbids a local maximum.
  have hzint : z ∈ interior K := by
    by_contra hz
    exact hlt.not_ge (hbdry ⟨subset_closure hzK, hz⟩)
  exact not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos (ha hzint) (hcd hzint)
    ((mul_pos (hc hzint) (hm.trans_lt hlt)).trans_le (hsub hzint))
    (hzmax.isLocalMax (mem_interior_iff_mem_nhds.mp hzint))

variable [Nonempty ι]

/-- **The weak maximum principle for elliptic operators in non-divergence form on a bounded open
set.** Let `Ω` be a bounded open set, and on `Ω` let `a` satisfy `λ ‖ξ‖² ≤ ξᵀ a(x) ξ` with
`0 < λ`, let `‖b‖ ≤ β` and `c ≥ 0`. If `f` is continuous on `closure Ω`, `C²` on `Ω`, and satisfies
`c f ≤ ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼf + bⁱ ∂ᵢf` there, then every nonnegative bound `m` for `f` on `frontier Ω`
bounds `f` on `closure Ω`.

This is Gilbarg–Trudinger's setting `f ∈ C²(Ω) ∩ C⁰(closure Ω)`. Nothing is assumed of `f` at
points of `interior (closure Ω)` outside `Ω`, such as the points of a slit removed from a disc; the
form on a compact set is `le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier`.

The index type `ι` is nonempty: in dimension zero the whole space is a bounded open set with
empty frontier, and the statement fails. -/
theorem le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_isOpen
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩo : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f : EuclideanSpace ℝ ι → ℝ} {lam β m : ℝ} (hlam : 0 < lam)
    (ha : ∀ ⦃x⦄, x ∈ Ω → ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ Ω → ‖b x‖ ≤ β) (hc : ∀ ⦃x⦄, x ∈ Ω → 0 ≤ c x)
    (hm : 0 ≤ m) (hcont : ContinuousOn f (closure Ω)) (hcd : ∀ ⦃x⦄, x ∈ Ω → ContDiffAt ℝ 2 f x)
    (hsub : ∀ ⦃x⦄, x ∈ Ω → c x * f x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x))
    (hbdry : ∀ ⦃x⦄, x ∈ frontier Ω → f x ≤ m) :
    ∀ ⦃x⦄, x ∈ closure Ω → f x ≤ m := by
  intro x hxK
  have hK : IsCompact (closure Ω) := hΩ.isCompact_closure
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ ι)
  set e : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := norm_smul_inv_norm hv
  set w : EuclideanSpace ℝ ι → ℝ := fun y ↦ Real.exp ((β / lam + 1) * ⟪e, y⟫)
  have hwpos (y : EuclideanSpace ℝ ι) : 0 < w y := Real.exp_pos _
  have hwcd : ContDiff ℝ 2 w := (contDiff_exp_inner _ e).of_le (by norm_cast)
  refine BddAbove.le_of_forall_pos_exists_add_mul_le
    (hK.bddAbove_image hwcd.continuous.continuousOn) fun ε hε => ?_
  obtain ⟨z, hzK, hzmax⟩ := hK.exists_isMaxOn ⟨x, hxK⟩
    (hcont.add (hwcd.continuous.continuousOn.const_smul ε))
  -- A maximizer `z` of `f + ε w` over `closure Ω` satisfies `f z ≤ m`: in `Ω` it would be a local
  -- maximum of a strict subsolution, and the rest of `closure Ω` is `frontier Ω`.
  have hfz : f z ≤ m := by
    by_cases hzΩ : z ∈ Ω
    · by_contra hlt
      have hfzpos : 0 ≤ f z := hm.trans (not_le.mp hlt).le
      have hβ : 0 ≤ β := (norm_nonneg _).trans (hb hzΩ)
      have hLw := (mul_pos (mul_pos (by positivity) hlam) (hwpos z)).trans_le
        (mul_exp_le_sum_mul_fderiv_fderiv_add_fderiv_exp_inner hlam (ha hzΩ) he (hb hzΩ) z)
      have hgcd : ContDiffAt ℝ 2 (f + ε • w) z :=
        (hcd hzΩ).add (hwcd.contDiffAt.const_smul ε)
      refine not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos (v := b z)
        (fun ξ ↦ (mul_nonneg hlam.le (sq_nonneg _)).trans (ha hzΩ ξ)) hgcd ?_
        (hzmax.isLocalMax (Filter.mem_of_superset (hΩo.mem_nhds hzΩ) subset_closure))
      rw [sum_mul_fderiv_fderiv_add_fderiv_add_smul (hcd hzΩ) hwcd.contDiffAt]
      nlinarith [mul_nonneg (hc hzΩ) hfzpos, hsub hzΩ, mul_pos hε hLw]
    · exact hbdry (by rw [hΩo.frontier_eq]; exact ⟨hzK, hzΩ⟩)
  refine ⟨z, hzK, ?_, hfz⟩
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using isMaxOn_iff.mp hzmax x hxK

/-- **The weak maximum principle for elliptic operators in non-divergence form.** Let `K` be
compact, and on its interior let `a` satisfy `λ ‖ξ‖² ≤ ξᵀ a(x) ξ` with `0 < λ`, let `‖b‖ ≤ β`
and `c ≥ 0`. If `f` is continuous on `K`, `C²` on its interior, and satisfies
`c f ≤ ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼf + bⁱ ∂ᵢf` there, then every nonnegative bound `m` for `f` on `frontier K`
bounds `f` on `K`.

This is `le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_isOpen` on the bounded open
set `interior K`. The index type `ι` is nonempty: in dimension zero every compact set is open, its
frontier is empty, and the statement fails. -/
theorem le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f : EuclideanSpace ℝ ι → ℝ} {lam β m : ℝ}
    (hlam : 0 < lam)
    (ha : ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β) (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x)
    (hm : 0 ≤ m) (hcont : ContinuousOn f K) (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hsub : ∀ ⦃x⦄, x ∈ interior K → c x * f x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x))
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ m) :
    ∀ ⦃x⦄, x ∈ K → f x ≤ m := by
  intro x hx
  rw [← hK.isClosed.closure_eq, closure_eq_interior_union_frontier] at hx
  rcases hx with hx | hx
  · exact le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_isOpen isOpen_interior
      (hK.isBounded.subset interior_subset) hlam ha hb hc hm
      (hcont.mono (closure_minimal interior_subset hK.isClosed)) hcd hsub
      (fun _ hy ↦ hbdry (frontier_interior_subset hy)) (subset_closure hx)
  · exact hbdry hx

/-- **The weak minimum principle for elliptic operators in non-divergence form.** Under the
hypotheses of `le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier`, a supersolution
`∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼf + bⁱ ∂ᵢf ≤ c f` is bounded below on `K` by every nonpositive lower bound `m` of
its values on `frontier K`. -/
theorem ge_of_sum_mul_fderiv_fderiv_add_fderiv_le_mul_ge_frontier
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f : EuclideanSpace ℝ ι → ℝ} {lam β m : ℝ}
    (hlam : 0 < lam)
    (ha : ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β) (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x)
    (hm : m ≤ 0) (hcont : ContinuousOn f K) (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hsuper : ∀ ⦃x⦄, x ∈ interior K →
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x) ≤ c x * f x)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → m ≤ f x) :
    ∀ ⦃x⦄, x ∈ K → m ≤ f x := by
  intro x hx
  have h := le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier (f := -f) (m := -m) hK
    hlam ha hb hc (neg_nonneg.mpr hm) hcont.neg (fun y hy ↦ (hcd hy).neg)
    (fun y hy ↦ by
      rw [sum_mul_fderiv_fderiv_add_fderiv_neg, Pi.neg_apply, mul_neg]
      exact neg_le_neg (hsuper hy))
    (fun y hy ↦ by simpa using hbdry hy) hx
  simpa using h

/-- **The maximum principle for solutions.** Under the hypotheses of
`le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier`, a solution of
`∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼf + bⁱ ∂ᵢf = c f` is bounded in absolute value on `K` by every bound for its absolute
value on `frontier K`. -/
theorem abs_le_of_sum_mul_fderiv_fderiv_add_fderiv_eq_mul_abs_le_frontier
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f : EuclideanSpace ℝ ι → ℝ} {lam β M : ℝ}
    (hlam : 0 < lam)
    (ha : ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β) (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x)
    (hcont : ContinuousOn f K) (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hsol : ∀ ⦃x⦄, x ∈ interior K →
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x) = c x * f x)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → |f x| ≤ M) :
    ∀ ⦃x⦄, x ∈ K → |f x| ≤ M := by
  intro x hx
  have hM : 0 ≤ M := nonneg_of_forall_abs_le_frontier hK ⟨x, hx⟩ hbdry
  exact abs_le.mpr
    ⟨ge_of_sum_mul_fderiv_fderiv_add_fderiv_le_mul_ge_frontier hK hlam ha hb hc
      (neg_nonpos.mpr hM) hcont hcd (fun _ hy ↦ (hsol hy).le) (fun _ hy ↦ (abs_le.mp (hbdry hy)).1)
      hx,
    le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier hK hlam ha hb hc hM hcont hcd
      (fun _ hy ↦ (hsol hy).ge) (fun _ hy ↦ (abs_le.mp (hbdry hy)).2) hx⟩

/-- **The comparison principle for elliptic operators in non-divergence form on a bounded open
set.** Write `L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu - c u` with `a`, `b`, `c` as in
`le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_isOpen`. If `f` and `g` are
continuous on `closure Ω` and `C²` on `Ω`, `L g ≤ L f` there and `f ≤ g` on `frontier Ω`, then
`f ≤ g` on `closure Ω`. -/
theorem le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier_of_isOpen
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩo : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f g : EuclideanSpace ℝ ι → ℝ} {lam β : ℝ} (hlam : 0 < lam)
    (ha : ∀ ⦃x⦄, x ∈ Ω → ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ Ω → ‖b x‖ ≤ β) (hc : ∀ ⦃x⦄, x ∈ Ω → 0 ≤ c x)
    (hfcont : ContinuousOn f (closure Ω)) (hgcont : ContinuousOn g (closure Ω))
    (hfcd : ∀ ⦃x⦄, x ∈ Ω → ContDiffAt ℝ 2 f x) (hgcd : ∀ ⦃x⦄, x ∈ Ω → ContDiffAt ℝ 2 g x)
    (hL : ∀ ⦃x⦄, x ∈ Ω →
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ g x (b x) - c x * g x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x) - c x * f x)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier Ω → f x ≤ g x) :
    ∀ ⦃x⦄, x ∈ closure Ω → f x ≤ g x := by
  intro x hx
  have hfg : f - g = f + (-1 : ℝ) • g := by rw [neg_one_smul, sub_eq_add_neg]
  have h := le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier_of_isOpen (f := f - g)
    (m := 0) hΩo hΩ hlam ha hb hc le_rfl (hfcont.sub hgcont)
    (fun y hy ↦ (hfcd hy).sub (hgcd hy))
    (fun y hy ↦ by
      rw [hfg, sum_mul_fderiv_fderiv_add_fderiv_add_smul (hfcd hy) (hgcd hy), ← hfg,
        Pi.sub_apply]
      linarith [hL hy])
    (fun y hy ↦ sub_nonpos.mpr (hbdry hy)) hx
  exact sub_nonpos.mp h

/-- **The comparison principle for elliptic operators in non-divergence form.** Write
`L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu - c u` with `a`, `b`, `c` as in
`le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier`. If `f` and `g` are continuous on `K`
and `C²` on its interior, `L g ≤ L f` there and `f ≤ g` on `frontier K`, then `f ≤ g` on `K`. This
is `le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier_of_isOpen` on the bounded
open set `interior K`. -/
theorem le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f g : EuclideanSpace ℝ ι → ℝ} {lam β : ℝ}
    (hlam : 0 < lam)
    (ha : ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β) (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x)
    (hfcont : ContinuousOn f K) (hgcont : ContinuousOn g K)
    (hfcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hgcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 g x)
    (hL : ∀ ⦃x⦄, x ∈ interior K →
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ g x (b x) - c x * g x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x) - c x * f x)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ g x) :
    ∀ ⦃x⦄, x ∈ K → f x ≤ g x := by
  intro x hx
  have hcl : closure (interior K) ⊆ K := closure_minimal interior_subset hK.isClosed
  rw [← hK.isClosed.closure_eq, closure_eq_interior_union_frontier] at hx
  rcases hx with hx | hx
  · exact le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier_of_isOpen
      isOpen_interior (hK.isBounded.subset interior_subset) hlam ha hb hc (hfcont.mono hcl)
      (hgcont.mono hcl) hfcd hgcd hL (fun _ hy ↦ hbdry (frontier_interior_subset hy))
      (subset_closure hx)
  · exact hbdry hx

/-- **Uniqueness for the Dirichlet problem on a bounded open set.** With `L` as in
`le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier_of_isOpen`, two functions that are
continuous on `closure Ω`, `C²` on `Ω`, have the same values of `L` there and agree on
`frontier Ω` agree on `closure Ω`. -/
theorem eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_eqOn_frontier_of_isOpen
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩo : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f g : EuclideanSpace ℝ ι → ℝ} {lam β : ℝ} (hlam : 0 < lam)
    (ha : ∀ ⦃x⦄, x ∈ Ω → ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ Ω → ‖b x‖ ≤ β) (hc : ∀ ⦃x⦄, x ∈ Ω → 0 ≤ c x)
    (hfcont : ContinuousOn f (closure Ω)) (hgcont : ContinuousOn g (closure Ω))
    (hfcd : ∀ ⦃x⦄, x ∈ Ω → ContDiffAt ℝ 2 f x) (hgcd : ∀ ⦃x⦄, x ∈ Ω → ContDiffAt ℝ 2 g x)
    (hL : ∀ ⦃x⦄, x ∈ Ω →
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x) - c x * f x =
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ g x (b x) - c x * g x)
    (hbdry : Set.EqOn f g (frontier Ω)) : Set.EqOn f g (closure Ω) := fun _ hx ↦ le_antisymm
  (le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier_of_isOpen hΩo hΩ hlam ha hb hc
    hfcont hgcont hfcd hgcd (fun _ hy ↦ (hL hy).ge) (fun _ hy ↦ (hbdry hy).le) hx)
  (le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier_of_isOpen hΩo hΩ hlam ha hb hc
    hgcont hfcont hgcd hfcd (fun _ hy ↦ (hL hy).le) (fun _ hy ↦ (hbdry hy).ge) hx)

/-- **Uniqueness for the Dirichlet problem.** With `L` as in
`le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier`, two functions that are
continuous on `K`, `C²` on its interior, have the same values of `L` there and agree on
`frontier K` agree on `K`. This is
`eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_eqOn_frontier_of_isOpen` on the bounded
open set `interior K`. -/
theorem eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_eqOn_frontier
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f g : EuclideanSpace ℝ ι → ℝ} {lam β : ℝ}
    (hlam : 0 < lam)
    (ha : ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β) (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x)
    (hfcont : ContinuousOn f K) (hgcont : ContinuousOn g K)
    (hfcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hgcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 g x)
    (hL : ∀ ⦃x⦄, x ∈ interior K →
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x) - c x * f x =
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ g x (b x) - c x * g x)
    (hbdry : Set.EqOn f g (frontier K)) : Set.EqOn f g K := by
  intro x hx
  have hcl : closure (interior K) ⊆ K := closure_minimal interior_subset hK.isClosed
  rw [← hK.isClosed.closure_eq, closure_eq_interior_union_frontier] at hx
  rcases hx with hx | hx
  · exact eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_eqOn_frontier_of_isOpen
      isOpen_interior (hK.isBounded.subset interior_subset) hlam ha hb hc (hfcont.mono hcl)
      (hgcont.mono hcl) hfcd hgcd hL (fun _ hy ↦ hbdry (frontier_interior_subset hy))
      (subset_closure hx)
  · exact hbdry hx

omit [Nonempty ι] in
/-- The supersolution estimate for the comparison function `g = C - r exp (α ⟪e, ·⟫)` with
`α = β / λ + 1`: if `r w ≥ F / λ` at `y`, `0 ≤ c` and `0 ≤ g y`, then
`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼg + ∂_b g - c g ≤ -F` at `y`. -/
private theorem sum_mul_fderiv_fderiv_add_fderiv_sub_mul_const_sub_smul_exp_inner_le
    {A : Matrix ι ι ℝ} {lam β C r F c : ℝ} {e b y : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) (he : ‖e‖ = 1)
    (hb : ‖b‖ ≤ β) (hF : 0 ≤ F) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hrw : F / lam ≤ r * Real.exp ((β / lam + 1) * ⟪e, y⟫))
    (hgdef : g = (fun _ ↦ C) + (-r) • fun z ↦ Real.exp ((β / lam + 1) * ⟪e, z⟫))
    (hgy : 0 ≤ g y) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + fderiv ℝ g y b - c * g y ≤ -F := by
  set α := β / lam + 1
  set w : EuclideanSpace ℝ ι → ℝ := fun z ↦ Real.exp (α * ⟪e, z⟫)
  have hwcd : ContDiff ℝ 2 w := (contDiff_exp_inner _ e).of_le (by norm_cast)
  have hβ : 0 ≤ β := (norm_nonneg _).trans hb
  have hα : 1 ≤ α := le_add_of_nonneg_left (div_nonneg hβ hlam.le)
  have hLw : α * lam * w y ≤ ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ w) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ w y b :=
    mul_exp_le_sum_mul_fderiv_fderiv_add_fderiv_exp_inner hlam hA he hb y
  have hcg : 0 ≤ c * g y := mul_nonneg hc hgy
  rw [hgdef, sum_mul_fderiv_fderiv_add_fderiv_add_smul contDiffAt_const hwcd.contDiffAt]
  simp only [fderiv_fun_const, fderiv_zero, Pi.zero_apply, _root_.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, neg_mul]
  -- `r L w ≥ α λ (r w) ≥ α λ (F / λ) = α F ≥ F`.
  have h1 : r * (α * lam * w y) = α * lam * (r * w y) := by ring
  have h2 : α * lam * (F / lam) = α * F := by field_simp
  have h3 := mul_le_mul_of_nonneg_left hrw (by positivity : 0 ≤ α * lam)
  have h4 : F ≤ α * F := le_mul_of_one_le_left hF hα
  rw [hgdef] at hcg
  linarith [mul_le_mul_of_nonneg_left hLw hr]

/-- **The a priori bound for elliptic operators in non-divergence form.** Let `a`, `b`, `c` be as
in `le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier`, and let `f`, continuous on `K` and
`C²` on its interior, satisfy `c f - F ≤ ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼf + bⁱ ∂ᵢf` there for a constant `F ≥ 0`.
Then every nonnegative bound `m` for `f` on `frontier K` gives

`f ≤ m + (exp ((β / λ + 1) diam K) - 1) F / λ` on `K`.

The constant depends only on `β / λ`, `λ` and the diameter of `K`. The hypothesis `0 ≤ β`, automatic
when `K` has interior points, keeps the bound valid when it has none. -/
theorem le_add_of_mul_sub_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f : EuclideanSpace ℝ ι → ℝ} {lam β m F : ℝ}
    (hlam : 0 < lam)
    (ha : ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β) (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x)
    (hβ : 0 ≤ β) (hm : 0 ≤ m) (hF : 0 ≤ F) (hcont : ContinuousOn f K)
    (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hsub : ∀ ⦃x⦄, x ∈ interior K → c x * f x - F ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x))
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ m) :
    ∀ ⦃x⦄, x ∈ K → f x ≤ m + (Real.exp ((β / lam + 1) * Metric.diam K) - 1) * F / lam := by
  intro x hxK
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ ι)
  set e : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := norm_smul_inv_norm hv
  set α := β / lam + 1
  set d := Metric.diam K
  -- Place `K` in the slab `s ≤ ⟪e, ·⟫ ≤ s + d`.
  obtain ⟨x₀, hx₀K, hx₀⟩ := hK.exists_isMinOn ⟨x, hxK⟩
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ ι ↦ ⟪e, y⟫).continuousOn
  have hslab (y : EuclideanSpace ℝ ι) (hy : y ∈ K) :
      0 ≤ ⟪e, y⟫ - ⟪e, x₀⟫ ∧ ⟪e, y⟫ - ⟪e, x₀⟫ ≤ d := by
    refine ⟨sub_nonneg.mpr (hx₀ hy), ?_⟩
    rw [← inner_sub_right]
    calc ⟪e, y - x₀⟫ ≤ ‖e‖ * ‖y - x₀‖ := real_inner_le_norm _ _
      _ = dist y x₀ := by rw [he, one_mul, dist_eq_norm]
      _ ≤ d := Metric.dist_le_diam_of_mem hK.isBounded hy hx₀K
  -- The comparison function `g = m + (F / λ) (exp (α d) - exp (α (⟪e, ·⟫ - s)))`.
  set w : EuclideanSpace ℝ ι → ℝ := fun y ↦ Real.exp (α * ⟪e, y⟫)
  have hwcd : ContDiff ℝ 2 w := (contDiff_exp_inner _ e).of_le (by norm_cast)
  set r := F / lam * Real.exp (-(α * ⟪e, x₀⟫))
  set g : EuclideanSpace ℝ ι → ℝ := (fun _ ↦ m + F / lam * Real.exp (α * d)) + (-r) • w
  have hrw (y : EuclideanSpace ℝ ι) : r * w y = F / lam * Real.exp (α * (⟪e, y⟫ - ⟪e, x₀⟫)) := by
    simp only [r, w, mul_assoc, ← Real.exp_add]
    ring_nf
  have hg (y : EuclideanSpace ℝ ι) : g y = m + F / lam * Real.exp (α * d) - r * w y := by
    simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hFl : 0 ≤ F / lam := div_nonneg hF hlam.le
  -- On `K`, `F / λ ≤ r w ≤ (F / λ) exp (α d)`, so `m ≤ g ≤ m + (exp (α d) - 1) F / λ`.
  have hrwK (y : EuclideanSpace ℝ ι) (hy : y ∈ K) :
      F / lam ≤ r * w y ∧ r * w y ≤ F / lam * Real.exp (α * d) := by
    rw [hrw]
    obtain ⟨h0, hd⟩ := hslab y hy
    exact ⟨le_mul_of_one_le_right hFl (Real.one_le_exp (by positivity)),
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hd (by positivity))) hFl⟩
  have hgcd : ContDiff ℝ 2 g := contDiff_const.add (hwcd.const_smul (-r))
  -- `g` is a supersolution: `L g - c g ≤ -F`.
  have hLg (y : EuclideanSpace ℝ ι) (hy : y ∈ interior K) :
      ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ g y (b y) - c y * g y ≤ -F :=
    sum_mul_fderiv_fderiv_add_fderiv_sub_mul_const_sub_smul_exp_inner_le hlam (ha hy) he (hb hy)
      hF (by positivity) (hc hy) (hrwK y (interior_subset hy)).1 rfl
      (by linarith [hg y, (hrwK y (interior_subset hy)).2])
  have hfg : f x ≤ g x := le_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_frontier hK hlam
    ha hb hc hcont hgcd.continuous.continuousOn hcd (fun _ _ ↦ hgcd.contDiffAt)
    (fun y hy ↦ (hLg y hy).trans (by linarith [hsub hy]))
    (fun y hy ↦ (hbdry hy).trans (by
      linarith [hg y, (hrwK y (hK.isClosed.frontier_subset hy)).2]))
    hxK
  have hbound : (Real.exp (α * d) - 1) * F / lam = F / lam * Real.exp (α * d) - F / lam := by
    ring
  linarith [hg x, (hrwK x hxK).1]

/-- **The a priori lower bound for elliptic operators in non-divergence form.** Under the
hypotheses of `le_add_of_mul_sub_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier`, but with
`∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼf + bⁱ ∂ᵢf ≤ c f + F` on the interior of `K`, every nonpositive lower bound `m` for
`f` on `frontier K` gives

`m - (exp ((β / λ + 1) diam K) - 1) F / λ ≤ f` on `K`. -/
theorem sub_le_of_sum_mul_fderiv_fderiv_add_fderiv_le_mul_add_ge_frontier
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f : EuclideanSpace ℝ ι → ℝ} {lam β m F : ℝ}
    (hlam : 0 < lam)
    (ha : ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β) (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x)
    (hβ : 0 ≤ β) (hm : m ≤ 0) (hF : 0 ≤ F) (hcont : ContinuousOn f K)
    (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hsuper : ∀ ⦃x⦄, x ∈ interior K →
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x) ≤ c x * f x + F)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → m ≤ f x) :
    ∀ ⦃x⦄, x ∈ K → m - (Real.exp ((β / lam + 1) * Metric.diam K) - 1) * F / lam ≤ f x := by
  intro x hx
  have h := le_add_of_mul_sub_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier (f := -f) (m := -m)
    hK hlam ha hb hc hβ (neg_nonneg.mpr hm) hF hcont.neg (fun y hy ↦ (hcd hy).neg)
    (fun y hy ↦ by
      rw [sum_mul_fderiv_fderiv_add_fderiv_neg, Pi.neg_apply, mul_neg]
      linarith [hsuper hy])
    (fun y hy ↦ by simpa using hbdry hy) hx
  rw [Pi.neg_apply] at h
  linarith

/-- **The a priori bound on `sup |u|` for elliptic operators in non-divergence form.** Let `a`,
`b`, `c` be as in `le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier`, and let `f`,
continuous on `K` and `C²` on its interior, satisfy `|∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼf + bⁱ ∂ᵢf - c f| ≤ F` there.
Then every bound `M` for `|f|` on `frontier K` gives

`|f| ≤ M + (exp ((β / λ + 1) diam K) - 1) F / λ` on `K`. -/
theorem abs_le_add_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_abs_le_frontier
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f : EuclideanSpace ℝ ι → ℝ} {lam β M F : ℝ}
    (hlam : 0 < lam)
    (ha : ∀ ⦃x⦄, x ∈ interior K → ∀ ξ : EuclideanSpace ℝ ι,
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ interior K → ‖b x‖ ≤ β) (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x)
    (hβ : 0 ≤ β) (hF : 0 ≤ F) (hcont : ContinuousOn f K)
    (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hL : ∀ ⦃x⦄, x ∈ interior K →
      |∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x) - c x * f x| ≤ F)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → |f x| ≤ M) :
    ∀ ⦃x⦄, x ∈ K → |f x| ≤ M + (Real.exp ((β / lam + 1) * Metric.diam K) - 1) * F / lam := by
  intro x hx
  have hM : 0 ≤ M := nonneg_of_forall_abs_le_frontier hK ⟨x, hx⟩ hbdry
  have hle := le_add_of_mul_sub_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier hK hlam ha hb hc
    hβ hM hF hcont hcd (fun _ hy ↦ by linarith [(abs_le.mp (hL hy)).1])
    (fun _ hy ↦ (abs_le.mp (hbdry hy)).2) hx
  have hge := sub_le_of_sum_mul_fderiv_fderiv_add_fderiv_le_mul_add_ge_frontier hK hlam ha hb hc
    hβ (neg_nonpos.mpr hM) hF hcont hcd (fun _ hy ↦ by linarith [(abs_le.mp (hL hy)).2])
    (fun _ hy ↦ (abs_le.mp (hbdry hy)).1) hx
  exact abs_le.mpr ⟨by linarith, hle⟩

/-- **The bound on `sup |u|` for zero boundary values.** Let `Ω` be a bounded subset of
`ℝⁿ = EuclideanSpace ℝ ι` that is the interior of its closure, for instance a Lipschitz domain
(`Set.IsLipschitzDomain.interior_closure`). Let `a` be elliptic with constant `λ > 0`, let the drift
`b` be bounded by `β` and let `c ≤ 0`, all on `Ω`. If `f` is continuous on `closure Ω`, `C²` on `Ω`
and zero on `frontier Ω`, and `|∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼf + bⁱ ∂ᵢf + c f| ≤ F` on `Ω`, then

`|f| ≤ (exp ((β / λ + 1) diam (closure Ω)) - 1) / λ * F` on `closure Ω`.

This is `abs_le_add_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_abs_le_frontier` on the
compact set `closure Ω`, for the operator `L f + c f` with `c ≤ 0`, the sign convention of the
Schauder theory. -/
theorem abs_le_mul_of_abs_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_eq_zero_frontier
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : Bornology.IsBounded Ω) (hint : interior (closure Ω) = Ω)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f : EuclideanSpace ℝ ι → ℝ} {lam β F : ℝ} (hlam : 0 < lam)
    (ha : ∀ ⦃x⦄, x ∈ Ω → ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ Ω → ‖b x‖ ≤ β) (hc : ∀ ⦃x⦄, x ∈ Ω → c x ≤ 0)
    (hcont : ContinuousOn f (closure Ω)) (hcd : ∀ ⦃x⦄, x ∈ Ω → ContDiffAt ℝ 2 f x)
    (hL : ∀ ⦃x⦄, x ∈ Ω →
      |∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x) + c x * f x| ≤ F)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier Ω → f x = 0) :
    ∀ ⦃x⦄, x ∈ closure Ω →
      |f x| ≤ (Real.exp ((β / lam + 1) * Metric.diam (closure Ω)) - 1) / lam * F := by
  intro x hx
  -- `Ω` is nonempty, so `β` and `F` are nonnegative.
  obtain ⟨y, hy⟩ : Ω.Nonempty := closure_nonempty_iff.1 ⟨x, hx⟩
  have h := abs_le_add_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_abs_le_frontier
    (c := -c) (M := 0) hΩ.isCompact_closure hlam (fun _ hy ↦ ha (hint ▸ hy))
    (fun _ hy ↦ hb (hint ▸ hy)) (fun _ hy ↦ neg_nonneg.2 (hc (hint ▸ hy)))
    ((norm_nonneg _).trans (hb hy)) ((abs_nonneg _).trans (hL hy)) hcont
    (fun _ hy ↦ hcd (hint ▸ hy))
    (fun _ hy ↦ by simpa only [Pi.neg_apply, neg_mul, sub_neg_eq_add] using hL (hint ▸ hy))
    (fun _ hy ↦ by rw [hbdry (frontier_closure_subset hy), abs_zero]) hx
  rwa [zero_add, mul_div_right_comm] at h

/-- **The bound on `sup |u|` for functions tending to zero at the boundary.** Let `Ω` be a bounded
open subset of `ℝⁿ = EuclideanSpace ℝ ι` that is the interior of its closure, and let `a`, `b`, `c`
be as in `abs_le_mul_of_abs_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_eq_zero_frontier`. If
`f` is `C²` on `Ω`, tends to `0` at every frontier point of `Ω` from inside `Ω`, and
`|∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼf + bⁱ ∂ᵢf + c f| ≤ F` on `Ω`, then

`|f| ≤ (exp ((β / λ + 1) diam (closure Ω)) - 1) / λ * F` on `Ω`.

Nothing is assumed of `f` outside `Ω`, and no bound on `f` or its derivatives: the zero boundary
value bound applies to `f` cut off to zero outside `Ω`, which is continuous on `closure Ω`. -/
theorem abs_le_mul_of_abs_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_tendsto_frontier
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩo : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    (hint : interior (closure Ω) = Ω) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f : EuclideanSpace ℝ ι → ℝ} {lam β F : ℝ}
    (hlam : 0 < lam)
    (ha : ∀ ⦃x⦄, x ∈ Ω → ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hb : ∀ ⦃x⦄, x ∈ Ω → ‖b x‖ ≤ β) (hc : ∀ ⦃x⦄, x ∈ Ω → c x ≤ 0)
    (hf : ContDiffOn ℝ 2 f Ω)
    (hL : ∀ ⦃x⦄, x ∈ Ω →
      |∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ f x (b x) + c x * f x| ≤ F)
    (hbdry : ∀ ⦃z⦄, z ∈ frontier Ω → Tendsto f (𝓝[Ω] z) (𝓝 0)) :
    ∀ ⦃x⦄, x ∈ Ω →
      |f x| ≤ (Real.exp ((β / lam + 1) * Metric.diam (closure Ω)) - 1) / lam * F := by
  classical
  intro x hx
  have hfr : ∀ ⦃z⦄, z ∈ frontier Ω → z ∉ Ω := fun _ hz ↦
    (disjoint_frontier_iff_isOpen.2 hΩo).notMem_of_mem_left hz
  -- `f` cut off to zero outside `Ω`, which agrees with `f` near each point of `Ω`.
  set g := Ω.piecewise f 0
  have hgf : ∀ ⦃y⦄, y ∈ Ω → g =ᶠ[𝓝 y] f := fun y hy ↦ by
    filter_upwards [hΩo.mem_nhds hy] with z hz using Set.piecewise_eq_of_mem _ _ _ hz
  have hg : ContinuousOn g (closure Ω) := by
    refine ContinuousOn.piecewise' (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      (hf.continuousOn.mono Set.inter_subset_right) continuousOn_const
    · rw [Set.inter_eq_right.2 subset_closure, Set.piecewise_eq_of_notMem _ _ _ (hfr hz.2)]
      exact hbdry hz.2
    · rw [Set.piecewise_eq_of_notMem _ _ _ (hfr hz.2)]
      exact tendsto_const_nhds
  have h := abs_le_mul_of_abs_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_eq_zero_frontier
    hΩ hint hlam ha hb hc hg
    (fun y hy ↦ (hf.contDiffAt (hΩo.mem_nhds hy)).congr_of_eventuallyEq (hgf hy))
    (fun y hy ↦ by
      rw [(hgf hy).fderiv.fderiv_eq, (hgf hy).fderiv_eq, (hgf hy).eq_of_nhds]
      exact hL hy)
    (fun _ hy ↦ Set.piecewise_eq_of_notMem _ _ _ (hfr hy)) (subset_closure hx)
  rwa [(hgf hx).eq_of_nhds] at h

end PDE

end TauCeti
