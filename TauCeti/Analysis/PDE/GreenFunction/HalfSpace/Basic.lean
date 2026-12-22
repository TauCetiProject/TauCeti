/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# The Green kernel of a Euclidean half-space

The method of images gives a Dirichlet Green kernel for the half-space on the positive side
of a hyperplane. Reflect the pole through the hyperplane and subtract its Newtonian kernel.
The reflected pole lies outside the half-space, so the correction is harmonic inside
(`TauCeti.harmonicOnNhd_newtonianKernel_sub_reflection`), while the two kernels agree on the
boundary. The construction works for any unit normal vector.
In dimension `n = 2`, the underlying `newtonianKernel` is degenerate; the Green-kernel
interpretation here is for `n = 1` or `n ≥ 3`.

The Poisson kernel, the negative normal derivative of the Green kernel on the hyperplane, is
harmonic in its pole away from the hyperplane. On the hyperplane, a lower bound
`‖y - x₁‖ ≤ A ‖y - x‖` on distances compares the Poisson kernels with poles `x` and `x₁`
(`TauCeti.halfSpacePoissonKernel_le_mul`); in particular, near a pole `x₀` in the open half-space
the kernel is dominated by a fixed multiple of the kernel with pole `x₀`
(`TauCeti.halfSpacePoissonKernel_le_of_norm_sub_le`).

The normalization follows Evans, *Partial Differential Equations*, Section 2.2.4.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "U" => {w : EuclideanSpace ℝ (Fin n) // ‖w‖ = 1}

/-- The method-of-images Dirichlet Green kernel for the half-space with unit inward normal
`v`, evaluated at the pole `x` and variable `y`. The Newtonian normalization gives a genuine
Green kernel for `n = 1` or `n ≥ 3`; at `n = 2` the Newtonian kernel is degenerate. -/
def halfSpaceGreenKernel (n : ℕ) (v : {w : EuclideanSpace ℝ (Fin n) // ‖w‖ = 1})
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  newtonianKernel n (y - x) -
    newtonianKernel n (y - (ℝ ∙ (v : EuclideanSpace ℝ (Fin n)))ᗮ.reflection x)

/-- The method-of-images formula for the half-space Green kernel. -/
theorem halfSpaceGreenKernel_def (v : U) (x y : E) :
    halfSpaceGreenKernel n v x y =
      newtonianKernel n (y - x) - newtonianKernel n (y - (ℝ ∙ (v : E))ᗮ.reflection x) := by
  rw [halfSpaceGreenKernel]

/-- The image Green kernel is symmetric in its pole and variable. -/
theorem halfSpaceGreenKernel_comm (v : U) (x y : E) :
    halfSpaceGreenKernel n v x y = halfSpaceGreenKernel n v y x := by
  rw [halfSpaceGreenKernel_def, halfSpaceGreenKernel_def,
    newtonianKernel_sub_comm n y x]
  have hnorm : ‖y - (ℝ ∙ (v : E))ᗮ.reflection x‖ = ‖x - (ℝ ∙ (v : E))ᗮ.reflection y‖ := by
    rw [Submodule.norm_sub_reflection, norm_sub_rev]
  simp only [newtonianKernel_def, hnorm]

/-- The Green kernel vanishes when its variable is on the bounding hyperplane. -/
@[simp] theorem halfSpaceGreenKernel_eq_zero_of_inner_eq_zero_right {v : U}
    (x : E) {y : E} (hy : ⟪(v : E), y⟫_ℝ = 0) :
    halfSpaceGreenKernel n v x y = 0 := by
  rw [halfSpaceGreenKernel_def]
  have hnorm := norm_sub_reflection_orthogonal_singleton_eq_of_inner_eq_zero x hy
  rw [newtonianKernel_def, newtonianKernel_def, hnorm, sub_self]

/-- The Green kernel also vanishes when its pole lies on the bounding hyperplane. -/
@[simp] theorem halfSpaceGreenKernel_eq_zero_of_inner_eq_zero_left {v : U}
    {x : E} (hx : ⟪(v : E), x⟫_ℝ = 0) (y : E) :
    halfSpaceGreenKernel n v x y = 0 := by
  rw [halfSpaceGreenKernel_def,
    reflection_orthogonal_singleton_eq_self_iff.2 hx, sub_self]

/-- Outside dimension two, the half-space Green kernel is positive at distinct
interior points. -/
theorem halfSpaceGreenKernel_pos (hn : n ≠ 2) {v : U} {x y : E}
    (hx : 0 < ⟪(v : E), x⟫_ℝ) (hy : 0 < ⟪(v : E), y⟫_ℝ) (hxy : y ≠ x) :
    0 < halfSpaceGreenKernel n v x y := by
  have hlt := norm_sub_lt_norm_sub_reflection_orthogonal_singleton hx hy
  rw [halfSpaceGreenKernel_def]
  exact sub_pos.mpr (newtonianKernel_lt_newtonianKernel_of_norm_lt n hn
    (sub_ne_zero.mpr hxy) hlt)

/-- The Green kernel is harmonic away from its pole and the reflected pole. -/
theorem harmonicAt_halfSpaceGreenKernel {v : U} {x y : E} (hxy : y ≠ x)
    (hxy' : y ≠ (ℝ ∙ (v : E))ᗮ.reflection x) :
    HarmonicAt (halfSpaceGreenKernel n v x) y := by
  exact (harmonicAt_newtonianKernel_sub n hxy).sub
    (harmonicAt_newtonianKernel_sub n hxy')

/-- The Green kernel is harmonic throughout the punctured positive half-space. -/
theorem harmonicOnNhd_halfSpaceGreenKernel {v : U} {x : E}
    (hx : 0 < ⟪(v : E), x⟫_ℝ) :
    HarmonicOnNhd (halfSpaceGreenKernel n v x)
      ({y : E | 0 < ⟪(v : E), y⟫_ℝ} \ {x}) := by
  intro y hy
  exact harmonicAt_halfSpaceGreenKernel (Set.mem_compl_singleton_iff.mp hy.2)
    (ne_reflection_orthogonal_singleton_of_inner_ne_neg (by
      intro h
      have hypos : 0 < ⟪(v : E), y⟫_ℝ := hy.1
      linarith))

/-- The image corrector `Φ(· - x*)` of a pole `x` in the closed half-space, with `x*` the
reflection of `x` in the bounding hyperplane, is harmonic on the open half-space. -/
theorem harmonicOnNhd_newtonianKernel_sub_reflection {v : U} {x : E}
    (hx : 0 ≤ ⟪(v : E), x⟫_ℝ) :
    HarmonicOnNhd (fun z ↦ newtonianKernel n (z - (ℝ ∙ (v : E))ᗮ.reflection x))
      {z : E | 0 < ⟪(v : E), z⟫_ℝ} := fun z (hz : 0 < _) ↦
  harmonicAt_newtonianKernel_sub n (ne_reflection_orthogonal_singleton_of_inner_ne_neg
    (by linarith))

/-- The Green kernel is harmonic in its pole away from the variable point and its reflection. -/
theorem harmonicAt_halfSpaceGreenKernel_left {v : U} {x y : E}
    (hxy : x ≠ y) (hxy' : x ≠ (ℝ ∙ (v : E))ᗮ.reflection y) :
    HarmonicAt (fun z => halfSpaceGreenKernel n v z y) x := by
  have hfun : (fun z => halfSpaceGreenKernel n v z y) = halfSpaceGreenKernel n v y := by
    funext z
    exact halfSpaceGreenKernel_comm v z y
  rw [hfun]
  exact harmonicAt_halfSpaceGreenKernel hxy hxy'

/-- The Poisson kernel for the half-space with unit inward normal `v`. Its boundary
normalization is `2 ⟪v,x⟫ / (n ωₙ ‖y-x‖ⁿ)`, where `ωₙ` is the volume of the unit ball. -/
def halfSpacePoissonKernel (n : ℕ)
    (v : {w : EuclideanSpace ℝ (Fin n) // ‖w‖ = 1})
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2 * ⟪(v : EuclideanSpace ℝ (Fin n)), x⟫_ℝ *
    (((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
      ‖y - x‖ ^ (-(n : ℝ)))

/-- The defining formula for the half-space Poisson kernel. -/
theorem halfSpacePoissonKernel_def (v : {w : E // ‖w‖ = 1}) (x y : E) :
    halfSpacePoissonKernel n v x y =
      2 * ⟪(v : E), x⟫_ℝ *
        (((n : ℝ) * volume.real (ball (0 : E) 1))⁻¹ * ‖y - x‖ ^ (-(n : ℝ))) := by
  rw [halfSpacePoissonKernel]

/-- The usual quotient form of the half-space Poisson kernel. -/
theorem halfSpacePoissonKernel_eq_div (v : {w : E // ‖w‖ = 1}) (x y : E) :
    halfSpacePoissonKernel n v x y =
      (2 * ⟪(v : E), x⟫_ℝ) /
        ((n : ℝ) * volume.real (ball (0 : E) 1) * ‖y - x‖ ^ n) := by
  rw [halfSpacePoissonKernel_def, Real.rpow_neg (norm_nonneg _) _,
    Real.rpow_natCast]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- **The half-space Poisson kernel through the Gamma function.** The normalizing factor
`2 / (n ωₙ)` is `Γ(n / 2) / π ^ (n / 2)`, since `n ωₙ = 2 π ^ (n / 2) / Γ(n / 2)` is the area of
the unit sphere, so `K(x, y) = Γ(n / 2) / π ^ (n / 2) · ⟪v, x⟫ ‖y - x‖ ^ (-n)`. -/
theorem halfSpacePoissonKernel_eq_Gamma (v : U) (x y : E) :
    halfSpacePoissonKernel n v x y =
      Real.Gamma (n / 2) / Real.pi ^ ((n : ℝ) / 2) * ⟪(v : E), x⟫_ℝ * ‖y - x‖ ^ (-(n : ℝ)) := by
  rw [halfSpacePoissonKernel_def, volume_real_unitBall, finrank_euclideanSpace_fin]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.Gamma_zero]
  have hn' : (0 : ℝ) < n / 2 := by positivity
  rw [Real.Gamma_add_one hn'.ne']
  have hΓ := (Real.Gamma_pos_of_pos hn').ne'
  have hπ := (Real.rpow_pos_of_pos Real.pi_pos ((n : ℝ) / 2)).ne'
  field_simp

/-- The half-space Poisson kernel is positive for an interior pole and a distinct point. -/
theorem halfSpacePoissonKernel_pos {v : {w : E // ‖w‖ = 1}} {x y : E}
    (hx : 0 < ⟪(v : E), x⟫_ℝ) (hxy : y ≠ x) :
    0 < halfSpacePoissonKernel n v x y := by
  rw [halfSpacePoissonKernel_def]
  have hn : 0 < n := pos_of_ne_euclideanSpace hxy
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  exact mul_pos (mul_pos (by norm_num) hx)
    (mul_pos (inv_pos.mpr (mul_pos hnreal (volume_real_unitBall_pos n)))
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _))

/-- For a point `y` of the hyperplane, the Poisson kernel `x ↦ K(x, y)` is harmonic in its pole
away from `y`. -/
theorem harmonicAt_halfSpacePoissonKernel_left (v : U) {x y : E} (hy : ⟪(v : E), y⟫_ℝ = 0)
    (hxy : x ≠ y) : HarmonicAt (fun z ↦ halfSpacePoissonKernel n v z y) x := by
  set c := 2 * ((n : ℝ) * volume.real (ball (0 : E) 1))⁻¹
  have hG : HarmonicAt (fun w : E ↦ c * (⟪(v : E), w⟫_ℝ * ‖w‖ ^ (-(n : ℝ)))) (x + -y) := by
    have h := (harmonicAt_inner_mul_norm_rpow_neg_finrank (v : E)
      (by rwa [← sub_eq_add_neg, sub_ne_zero] : x + -y ≠ 0)).const_smul (c := c)
    simpa only [finrank_euclideanSpace_fin, Pi.smul_def, smul_eq_mul] using h
  have heq : (fun z ↦ halfSpacePoissonKernel n v z y) =
      fun z ↦ c * (⟪(v : E), z + -y⟫_ℝ * ‖z + -y‖ ^ (-(n : ℝ))) := by
    funext z
    rw [halfSpacePoissonKernel_def, ← sub_eq_add_neg, norm_sub_rev, inner_sub_right, hy,
      sub_zero]
    ring
  rw [heq]
  exact harmonicAt_comp_add_right_iff.2 hG

/-- For a point `y` of the hyperplane, the Poisson kernel `x ↦ K(x, y)` is harmonic on the open
half-space `0 < ⟪v, x⟫`. -/
theorem harmonicOnNhd_halfSpacePoissonKernel_left (v : U) {y : E} (hy : ⟪(v : E), y⟫_ℝ = 0) :
    HarmonicOnNhd (fun z ↦ halfSpacePoissonKernel n v z y) {x | 0 < ⟪(v : E), x⟫_ℝ} :=
  fun _ hx ↦ harmonicAt_halfSpacePoissonKernel_left v hy fun h ↦ by
    rw [Set.mem_ofPred_eq, h, hy] at hx
    exact lt_irrefl 0 hx

/-- A point of the hyperplane is not a pole in the open half-space. -/
private theorem ne_of_inner_eq_zero (v : U) {x y : E} (hx : 0 < ⟪(v : E), x⟫_ℝ)
    (hy : ⟪(v : E), y⟫_ℝ = 0) : y ≠ x := by
  rintro rfl
  exact hx.ne' hy

/-- The Poisson kernel with a pole in the open half-space is positive on the hyperplane. -/
theorem halfSpacePoissonKernel_pos_on_hyperplane (v : U) {x : E} (hx : 0 < ⟪(v : E), x⟫_ℝ)
    (y : (ℝ ∙ (v : E))ᗮ) : 0 < halfSpacePoissonKernel n v x y :=
  halfSpacePoissonKernel_pos hx
    (ne_of_inner_eq_zero v hx (Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.property))

/-- **Comparison of Poisson kernels.** If `y` lies on the hyperplane and
`‖y - x₁‖ ≤ A ‖y - x‖`, then `K(x, y) ≤ (⟪v, x⟫ / ⟪v, x₁⟫) Aⁿ K(x₁, y)` for poles `x` in the
closed and `x₁` in the open half-space. -/
theorem halfSpacePoissonKernel_le_mul (v : U) {x x₁ y : E} {A : ℝ} (hy : ⟪(v : E), y⟫_ℝ = 0)
    (hx : 0 ≤ ⟪(v : E), x⟫_ℝ) (hx₁ : 0 < ⟪(v : E), x₁⟫_ℝ) (h : ‖y - x₁‖ ≤ A * ‖y - x‖) :
    halfSpacePoissonKernel n v x y ≤
      ⟪(v : E), x⟫_ℝ / ⟪(v : E), x₁⟫_ℝ * A ^ n * halfSpacePoissonKernel n v x₁ y := by
  have hyx₁ : 0 < ‖y - x₁‖ := norm_pos_iff.2 fun h ↦ by
    rw [sub_eq_zero] at h
    rw [h] at hy
    exact hx₁.ne' hy
  have hA : 0 < A * ‖y - x‖ := hyx₁.trans_le h
  have hA0 : 0 < A := pos_of_mul_pos_left hA (norm_nonneg _)
  have hyx : 0 < ‖y - x‖ := pos_of_mul_pos_right hA hA0.le
  have hpow : ‖y - x‖ ^ (-(n : ℝ)) ≤ A ^ n * ‖y - x₁‖ ^ (-(n : ℝ)) := by
    have := Real.rpow_le_rpow_of_nonpos hyx₁ h (neg_nonpos.2 n.cast_nonneg)
    rw [Real.mul_rpow hA0.le hyx.le, Real.rpow_neg hA0.le, Real.rpow_natCast] at this
    rwa [inv_mul_le_iff₀ (by positivity)] at this
  rw [halfSpacePoissonKernel_def, halfSpacePoissonKernel_def]
  calc 2 * ⟪(v : E), x⟫_ℝ * (((n : ℝ) * volume.real (ball (0 : E) 1))⁻¹ * ‖y - x‖ ^ (-(n : ℝ)))
      ≤ 2 * ⟪(v : E), x⟫_ℝ * (((n : ℝ) * volume.real (ball (0 : E) 1))⁻¹ *
          (A ^ n * ‖y - x₁‖ ^ (-(n : ℝ)))) := by gcongr
    _ = _ := by field_simp

/-- Near a pole `x₀` of height `t₀ > 0`, every pole `x` at distance at most `t₀ / 2` from it lies
in the open half-space, and on the hyperplane the Poisson kernel with pole `x` is dominated by
`3 / 2 * 2 ^ n` times the kernel with pole `x₀`. -/
theorem halfSpacePoissonKernel_le_of_norm_sub_le (v : U) {x x₀ y : E}
    (hx₀ : 0 < ⟪(v : E), x₀⟫_ℝ) (hx : ‖x - x₀‖ ≤ ⟪(v : E), x₀⟫_ℝ / 2) (hy : ⟪(v : E), y⟫_ℝ = 0) :
    0 < ⟪(v : E), x⟫_ℝ ∧
      halfSpacePoissonKernel n v x y ≤ 3 / 2 * 2 ^ n * halfSpacePoissonKernel n v x₀ y := by
  have hv : ‖(v : E)‖ = 1 := v.property
  have hinner : |⟪(v : E), x⟫_ℝ - ⟪(v : E), x₀⟫_ℝ| ≤ ⟪(v : E), x₀⟫_ℝ / 2 := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (by rwa [hv, one_mul])
  have ht : 0 < ⟪(v : E), x⟫_ℝ ∧ ⟪(v : E), x⟫_ℝ ≤ 3 / 2 * ⟪(v : E), x₀⟫_ℝ := by
    constructor <;> linarith [abs_le.1 hinner]
  -- The height of `x₀` bounds its distance to every point of the hyperplane from below.
  have hheight : ⟪(v : E), x₀⟫_ℝ ≤ ‖y - x₀‖ := by
    have h := abs_real_inner_le_norm (v : E) (y - x₀)
    rw [inner_sub_right, hy, zero_sub, abs_neg, abs_of_pos hx₀, hv, one_mul] at h
    exact h
  refine ⟨ht.1, ?_⟩
  have hcomp := halfSpacePoissonKernel_le_mul (n := n) v (A := 2) hy ht.1.le hx₀ (by
    linarith [norm_sub_le_norm_sub_add_norm_sub y x x₀])
  refine hcomp.trans (mul_le_mul_of_nonneg_right ?_
    (halfSpacePoissonKernel_pos (n := n) hx₀ (ne_of_inner_eq_zero v hx₀ hy)).le)
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hx₀).2 (by linarith [ht.2])) (by positivity)

/-- The Fréchet derivative of the half-space Green kernel away from its two poles. -/
theorem hasFDerivAt_halfSpaceGreenKernel (hn : n ≠ 2) {v : U} {x y : E}
    (hxy : y ≠ x) (hyref : y ≠ (ℝ ∙ (v : E))ᗮ.reflection x) :
    HasFDerivAt (halfSpaceGreenKernel n v x)
      ((-(((n : ℝ) * volume.real (ball (0 : E) 1))⁻¹) *
          ‖y - x‖ ^ (-(n : ℝ))) • innerSL ℝ (y - x) -
        (-(((n : ℝ) * volume.real (ball (0 : E) 1))⁻¹) *
          ‖y - (ℝ ∙ (v : E))ᗮ.reflection x‖ ^ (-(n : ℝ))) •
          innerSL ℝ (y - (ℝ ∙ (v : E))ᗮ.reflection x)) y := by
  have hfun : halfSpaceGreenKernel n v x =
      (fun z => newtonianKernel n (z - x)) -
        (fun z => newtonianKernel n (z - (ℝ ∙ (v : E))ᗮ.reflection x)) := by
    funext z
    exact halfSpaceGreenKernel_def v x z
  rw [hfun]
  exact (hasFDerivAt_newtonianKernel_sub n hn hxy).sub
    (hasFDerivAt_newtonianKernel_sub n hn hyref)

/-- On the boundary, the derivative in the negative normal direction of the Green kernel is
the negative Poisson kernel. -/
theorem fderiv_halfSpaceGreenKernel_normal (hn : n ≠ 2) {v : U} {x y : E}
    (hxy : y ≠ x) (hy : ⟪(v : E), y⟫_ℝ = 0) :
    fderiv ℝ (halfSpaceGreenKernel n v x) y (-(v : E)) =
      -halfSpacePoissonKernel n v x y := by
  have hyref : y ≠ (ℝ ∙ (v : E))ᗮ.reflection x := by
    by_cases hx : ⟪(v : E), x⟫_ℝ = 0
    · rw [reflection_orthogonal_singleton_eq_self_iff.2 hx]
      exact hxy
    · exact ne_reflection_orthogonal_singleton_of_inner_ne_neg (by
        rw [hy]
        exact Ne.symm (neg_ne_zero.mpr hx))
  have hnorm := norm_sub_reflection_orthogonal_singleton_eq_of_inner_eq_zero x hy
  rw [(hasFDerivAt_halfSpaceGreenKernel hn hxy hyref).fderiv, sub_apply]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  rw [hnorm, halfSpacePoissonKernel_def]
  have hinner₁ : ⟪y - x, -v⟫_ℝ = ⟪(v : E), x⟫_ℝ := by
    rw [inner_sub_left, inner_neg_right, inner_neg_right]
    linarith [real_inner_comm y v, real_inner_comm x v, hy]
  have hinner₂ : ⟪y - (ℝ ∙ (v : E))ᗮ.reflection x, -v⟫_ℝ =
      -⟪(v : E), x⟫_ℝ := by
    rw [inner_sub_left, inner_neg_right, inner_neg_right]
    linarith [real_inner_comm y v,
      real_inner_comm ((ℝ ∙ (v : E))ᗮ.reflection x) v, hy,
      inner_reflection_orthogonal_singleton (𝕜 := ℝ) (v := (v : E)) x]
  rw [hinner₁, hinner₂]
  ring

end TauCeti

end
