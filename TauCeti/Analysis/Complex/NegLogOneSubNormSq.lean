/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# The Levi form of `-log (1 - ‖g‖²)`

For a smooth map `g` into a real inner product space, the function `y ↦ -log (1 - ‖g y‖²)` is
smooth where `‖g‖ < 1`. For a holomorphic map `g` from a complex normed space into a complex
inner product space, writing this function as `h ∘ ‖g‖²` with
`h t = -log (1 - t)` convex and increasing, its Levi diagonal at `v` is at least
`h'(‖g‖²) ‖Dg(v)‖² ≥ ‖Dg(v)‖²`, since the Levi diagonal of `‖g‖²` is exactly `‖Dg(v)‖²`
(`TauCeti.re_leviForm_norm_sq_sub_comp_apply_self`). Such functions are the building blocks of
plurisubharmonic exhaustions of domains cut out by inequalities `‖g‖ < 1`.

On the open unit ball of a complex inner product space, `-log (1 - ‖z‖²)` is the Kähler potential
of complex hyperbolic space, and its Levi form is the Bergman-type Hermitian metric

`h_x(v, w) = ⟪v, w⟫ / (1 - ‖x‖²) + ⟪v, x⟫ ⟪x, w⟫ / (1 - ‖x‖²)²`,

whose determinant in an orthonormal basis of `ℂⁿ` is `(1 - ‖x‖²)^(-(n + 1))`.

## Main declarations

* `TauCeti.contDiffAt_neg_log_one_sub_norm_sq`: `-log (1 - ‖g‖²)` is as smooth as `g` where
  `‖g‖ < 1`.
* `TauCeti.hasFDerivAt_inv_one_sub_norm_sq`: the derivative of `(1 - ‖y‖²)⁻¹`, which is a
  coefficient of the metric below.
* `TauCeti.norm_fderiv_apply_sq_le_re_leviForm_neg_log_one_sub_norm_sq`: the Levi form of
  `-log (1 - ‖g‖²)` dominates `‖Dg(·)‖²` for holomorphic `g` with `‖g‖ < 1`.
* `TauCeti.leviForm_neg_log_one_sub_norm_sq_apply`: the Levi form of `-log (1 - ‖z‖²)` on the unit
  ball of a complex inner product space, in closed form.
* `TauCeti.det_toMatrix₂_leviForm_neg_log_one_sub_norm_sq`: its determinant in an orthonormal
  basis is `(1 - ‖x‖²)^(-(n + 1))`.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §2.6.
-/

public section

open scoped Nat

namespace TauCeti

/-- `y ↦ -log (1 - ‖g y‖²)` is as smooth as the map `g` into a real or complex inner product space
where `‖g‖ < 1`. -/
theorem contDiffAt_neg_log_one_sub_norm_sq (𝕜 : Type*) {G F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [NormedSpace ℝ F] {g : G → F} {x : G} {n : WithTop ℕ∞} (hg : ContDiffAt ℝ n g x)
    (hx : ‖g x‖ < 1) : ContDiffAt ℝ n (fun y ↦ -Real.log (1 - ‖g y‖ ^ 2)) x := by
  have hpos : 0 < 1 - ‖g x‖ ^ 2 := by nlinarith [norm_nonneg (g x)]
  exact ((contDiffAt_const.sub (hg.norm_sq 𝕜)).log hpos.ne').neg

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {g : V → E} {x : V}

/-- **The Levi form of `-log (1 - ‖g‖²)`.** For a holomorphic map `g` into a complex inner product
space with `‖g x‖ < 1`, the Levi diagonal of `y ↦ -log (1 - ‖g y‖²)` at `x` in the direction `v`
is at least `‖Dg(x) v‖²`. In particular its Levi form at `x` is positive semidefinite, and
positive definite (the function is strictly plurisubharmonic at `x`) when `Dg(x)` is injective. -/
theorem norm_fderiv_apply_sq_le_re_leviForm_neg_log_one_sub_norm_sq (hg : ContDiffAt ℂ 2 g x)
    (hx : ‖g x‖ < 1) (v : V) :
    ‖fderiv ℂ g x v‖ ^ 2 ≤ (leviForm (fun y ↦ -Real.log (1 - ‖g y‖ ^ 2)) x v v).re := by
  set t := ‖g x‖ ^ 2
  have ht : t < 1 := by nlinarith [norm_nonneg (g x)]
  have hf : ContDiffAt ℝ 2 (fun y ↦ ‖g y‖ ^ 2) x := (hg.restrict_scalars ℝ).norm_sq ℂ
  have hh₂ : 0 ≤ iteratedDeriv 2 (fun t ↦ -Real.log (1 - t)) t := by
    rw [Real.iteratedDeriv_neg_log_one_sub one_le_two]
    positivity
  -- Write the function as `h ∘ f` with `f = ‖g‖²` and `h t = -log (1 - t)`.
  have key := le_re_leviForm_scalar_comp_apply_self (f := fun y ↦ ‖g y‖ ^ 2)
    (Real.contDiffAt_neg_log_one_sub ht.ne) hf hh₂ v
  have hLf : (leviForm (fun y ↦ ‖g y‖ ^ 2) x v v).re = ‖fderiv ℂ g x v‖ ^ 2 := by
    simpa using re_leviForm_norm_sq_sub_comp_apply_self (a := 0) hg v
  rw [Real.deriv_neg_log_one_sub, hLf] at key
  refine le_trans ?_ key
  rw [← div_eq_inv_mul]
  exact le_div_self (sq_nonneg _) (sub_pos.2 ht) (by linarith [sq_nonneg ‖g x‖])

section InnerProductSpace

variable {x : E}

/-- The derivative of `y ↦ (1 - ‖y‖²)⁻¹`, as a complex-valued function on a complex inner product
space, is `u ↦ 2 Re ⟪x, u⟫ / (1 - ‖x‖²)²` at every point `x` with `‖x‖ ≠ 1`. -/
theorem hasFDerivAt_inv_one_sub_norm_sq (hx : 1 - ‖x‖ ^ 2 ≠ 0) :
    HasFDerivAt (fun y : E ↦ (1 - ‖y‖ ^ 2 : ℂ)⁻¹)
      ((2 * (1 - ‖x‖ ^ 2 : ℂ)⁻¹ ^ 2) •
        (Complex.ofRealCLM ∘L Complex.reCLM ∘L (innerSL ℂ x).restrictScalars ℝ)) x := by
  have hn (y : E) : (inner ℂ y y : ℂ) = (‖y‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K y
  have h0 : (1 - inner ℂ x x : ℂ) ≠ 0 := by
    rw [hn]
    exact_mod_cast hx
  have h := (hasFDerivAt_inv' (𝕜 := ℝ) h0).comp x
    (((hasFDerivAt_id (𝕜 := ℝ) x).inner ℂ (hasFDerivAt_id (𝕜 := ℝ) x)).const_sub 1)
  refine (h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp only [Function.comp_apply, id_eq, hn]
  · ext u
    simp only [id_eq, hn, ContinuousLinearMap.comp_apply, neg_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.mulLeftRight_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
      Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.re_eq_add_conj, inner_conj_symm]
    ring

/-- **The Levi form of `-log (1 - ‖z‖²)`** on the open unit ball of a complex inner product space:
`h_x(v, w) = ⟪v, w⟫ / (1 - ‖x‖²) + ⟪v, x⟫ ⟪x, w⟫ / (1 - ‖x‖²)²`. This is the invariant Kähler
metric of complex hyperbolic space in the ball model. -/
theorem leviForm_neg_log_one_sub_norm_sq_apply (hx : ‖x‖ < 1) (v w : E) :
    leviForm (fun z ↦ -Real.log (1 - ‖z‖ ^ 2)) x v w =
      inner ℂ v w / (1 - ‖x‖ ^ 2 : ℂ) + inner ℂ v x * inner ℂ x w / (1 - ‖x‖ ^ 2 : ℂ) ^ 2 := by
  have ht : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have h := leviForm_scalar_comp_apply (f := fun z : E ↦ ‖z‖ ^ 2) (x := x)
    (Real.contDiffAt_neg_log_one_sub ht.ne) (contDiff_norm_sq ℂ).contDiffAt v w
  simp only [Function.comp_def] at h
  rw [h, Real.deriv_neg_log_one_sub, Real.iteratedDeriv_neg_log_one_sub one_le_two,
    leviForm_norm_sq]
  simp [extendRCLike_fderiv_norm_sq, inner_conj_symm, map_ofNat]
  ring

/-- **The determinant of the Levi form of `-log (1 - ‖z‖²)`**: in an orthonormal basis of an
`n`-dimensional complex inner product space, the matrix of its Levi form at a point `x` of the
open unit ball has determinant `(1 - ‖x‖²)^(-(n + 1))`. -/
theorem det_toMatrix₂_leviForm_neg_log_one_sub_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ E) (hx : ‖x‖ < 1) :
    (LinearMap.toMatrix₂ b.toBasis b.toBasis
        (leviForm (fun z ↦ -Real.log (1 - ‖z‖ ^ 2)) x)).det =
      ((1 - ‖x‖ ^ 2 : ℂ) ^ (Fintype.card ι + 1))⁻¹ := by
  have ht : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have hr : (1 - ‖x‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 ht).ne'
  -- The matrix is `r⁻¹ (1 + c (r⁻¹ c)ᴴ)`, with `r = 1 - ‖x‖²` and `c i = ⟪b i, x⟫` the
  -- coordinates of `x`; conclude by the matrix determinant lemma.
  set c : ι → ℂ := fun i ↦ inner ℂ (b i) x
  have hM : LinearMap.toMatrix₂ b.toBasis b.toBasis
      (leviForm (fun z ↦ -Real.log (1 - ‖z‖ ^ 2)) x) =
      (1 - ‖x‖ ^ 2 : ℂ)⁻¹ • (1 + Matrix.replicateCol Unit c *
        Matrix.replicateRow Unit ((1 - ‖x‖ ^ 2 : ℂ)⁻¹ • star c)) := by
    ext i j
    rw [LinearMap.toMatrix₂_apply, OrthonormalBasis.coe_toBasis,
      leviForm_neg_log_one_sub_norm_sq_apply hx, orthonormal_iff_ite.1 b.orthonormal]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Finset.univ_unique,
      Finset.sum_singleton, Pi.smul_apply, Pi.star_apply, smul_eq_mul, c, RCLike.star_def,
      inner_conj_symm]
    split_ifs <;> field_simp
  have hsum : star c ⬝ᵥ c = ‖x‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, c, RCLike.star_def, inner_conj_symm]
    rw [b.sum_inner_mul_inner x x, inner_self_eq_norm_sq_to_K]
    simp
  rw [hM, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit),
    smul_dotProduct, hsum, smul_eq_mul]
  have key : 1 + (1 - ‖x‖ ^ 2 : ℂ)⁻¹ * ‖x‖ ^ 2 = (1 - ‖x‖ ^ 2 : ℂ)⁻¹ := by
    field_simp
    ring
  rw [key, ← pow_succ, inv_pow]

end InnerProductSpace

end TauCeti
