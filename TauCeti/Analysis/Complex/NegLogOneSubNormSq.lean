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

namespace TauCeti

/-- `y ↦ -log (1 - ‖g y‖²)` is as smooth as the map `g` into a real or complex inner product space
where `‖g‖ < 1`. -/
theorem contDiffAt_neg_log_one_sub_norm_sq (𝕜 : Type*) {G F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [NormedSpace ℝ F] {g : G → F} {x : G} {n : WithTop ℕ∞} (hg : ContDiffAt ℝ n g x)
    (hx : ‖g x‖ < 1) : ContDiffAt ℝ n (fun y ↦ -Real.log (1 - ‖g y‖ ^ 2)) x := by
  have hpos : 0 < 1 - ‖g x‖ ^ 2 := by nlinarith [norm_nonneg (g x)]
  exact ((contDiffAt_const.sub (hg.norm_sq 𝕜)).log hpos.ne').neg

/-- `t ↦ -log (1 - t)` is smooth on `t < 1`. -/
private theorem contDiffAt_neg_log_one_sub {t : ℝ} (ht : t < 1) :
    ContDiffAt ℝ 2 (fun t ↦ -Real.log (1 - t)) t :=
  ((contDiffAt_const.sub contDiffAt_id).log (sub_pos.2 ht).ne').neg

private theorem hasDerivAt_neg_log_one_sub {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun t ↦ -Real.log (1 - t)) (1 - t)⁻¹ t := by
  simpa [Pi.neg_def, div_eq_inv_mul] using
    (((hasDerivAt_id t).const_sub 1).log (sub_pos.2 ht).ne').neg

private theorem deriv_neg_log_one_sub {t : ℝ} (ht : t < 1) :
    deriv (fun t ↦ -Real.log (1 - t)) t = (1 - t)⁻¹ :=
  (hasDerivAt_neg_log_one_sub ht).deriv

private theorem iteratedDeriv_two_neg_log_one_sub {t : ℝ} (ht : t < 1) :
    iteratedDeriv 2 (fun t ↦ -Real.log (1 - t)) t = ((1 - t) ^ 2)⁻¹ := by
  have heq : deriv (fun t ↦ -Real.log (1 - t)) =ᶠ[nhds t] fun u ↦ (1 - u)⁻¹ :=
    (eventually_lt_nhds ht).mono fun u hu ↦ deriv_neg_log_one_sub hu
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq ?_ heq)
  simpa [Pi.inv_def] using ((hasDerivAt_id t).const_sub 1).inv (sub_pos.2 ht).ne'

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
    rw [iteratedDeriv_two_neg_log_one_sub ht]
    positivity
  -- Write the function as `h ∘ f` with `f = ‖g‖²` and `h t = -log (1 - t)`.
  have key := le_re_leviForm_scalar_comp_apply_self (f := fun y ↦ ‖g y‖ ^ 2)
    (contDiffAt_neg_log_one_sub ht) hf hh₂ v
  have hLf : (leviForm (fun y ↦ ‖g y‖ ^ 2) x v v).re = ‖fderiv ℂ g x v‖ ^ 2 := by
    simpa using re_leviForm_norm_sq_sub_comp_apply_self (a := 0) hg v
  rw [deriv_neg_log_one_sub ht, hLf] at key
  refine le_trans ?_ key
  rw [← div_eq_inv_mul]
  exact le_div_self (sq_nonneg _) (sub_pos.2 ht) (by linarith [sq_nonneg ‖g x‖])

section InnerProductSpace

/-- The complex-linear extension of the real differential of `‖·‖²` at `x` is `2 ⟪x, ·⟫`. -/
private theorem extendRCLike_fderiv_norm_sq (x w : E) :
    StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun z : E ↦ ‖z‖ ^ 2) x) w = 2 * inner ℂ x w := by
  -- The real inner product of the underlying real inner product space is `Re ⟪v, w⟫_ℂ`.
  let := InnerProductSpace.complexToReal (G := E)
  rw [StrongDual.extendRCLike_apply, (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
  apply Complex.ext <;> simp [real_inner_eq_re_inner, inner_smul_right]

variable {x : E}

/-- **The Levi form of `-log (1 - ‖z‖²)`** on the open unit ball of a complex inner product space:
`h_x(v, w) = ⟪v, w⟫ / (1 - ‖x‖²) + ⟪v, x⟫ ⟪x, w⟫ / (1 - ‖x‖²)²`. This is the invariant Kähler
metric of complex hyperbolic space in the ball model. -/
theorem leviForm_neg_log_one_sub_norm_sq_apply (hx : ‖x‖ < 1) (v w : E) :
    leviForm (fun z ↦ -Real.log (1 - ‖z‖ ^ 2)) x v w =
      inner ℂ v w / (1 - ‖x‖ ^ 2 : ℂ) + inner ℂ v x * inner ℂ x w / (1 - ‖x‖ ^ 2 : ℂ) ^ 2 := by
  have ht : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have h := leviForm_scalar_comp_apply (f := fun z : E ↦ ‖z‖ ^ 2) (x := x)
    (contDiffAt_neg_log_one_sub ht) (contDiff_norm_sq ℂ).contDiffAt v w
  simp only [Function.comp_def] at h
  rw [h, deriv_neg_log_one_sub ht, iteratedDeriv_two_neg_log_one_sub ht, leviForm_norm_sq,
    innerₛₗ_apply_apply, extendRCLike_fderiv_norm_sq, extendRCLike_fderiv_norm_sq, map_mul,
    map_ofNat, inner_conj_symm]
  push_cast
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
