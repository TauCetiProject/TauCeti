/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Subspace
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.UnitInterval

/-!
# Circles on a sphere tangent to a direction

Let `p` and `u` be orthonormal vectors of a real inner product space `V`. For each unit vector `q`
orthogonal to `u` there is exactly one circle on the unit sphere `S_V` through `p` and `q` that is
tangent to `u` at `p`: the section of `S_V` by the affine plane through `p` spanned by `u` and
`q - p`. Run from `p` in the direction of `u`, proportionally to arc length, it reaches `q` at half
time:

`θ ↦ ((1 + cos θ) / 2) • p + ((1 - cos θ) / 2) • q + (‖q - p‖ / 2 * sin θ) • u`
(`TauCeti.tangentCircle`), a constant loop at `p` when `q = p`.

Every point of `S_V` other than `p` lies on exactly one of these circles, at an angle determined
up to `2π`: the component along `u` and the component orthogonal to `u` recover first `q`, on the
ray from `p`, and then the cosine and sine of the angle
(`TauCeti.eq_of_tangentCircle_eq`, `TauCeti.exists_tangentCircle_eq`).

These are the circles of the family `φ_{V,u}` of Barraud–Damian–Humilière–Oancea, Example 6.20;
the family itself, as a generalized loop of `S_V`, is in
`TauCeti.AlgebraicTopology.Sphere.TangentCircle`.

## Main declarations

* `TauCeti.tangentCircle p u q θ`: the circle through `p` tangent to `u` and through `q`.
* `TauCeti.norm_tangentCircle`: it runs on the unit sphere.
* `TauCeti.eq_of_tangentCircle_eq`: the circles are disjoint off `p`.
* `TauCeti.exists_tangentCircle_eq`: the circles sweep the sphere.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Example 6.20.
-/

public section

noncomputable section

open Real
open scoped RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The circle through `p` and `q` tangent to `u` at `p`, at the angle `θ`:
`((1 + cos θ) / 2) • p + ((1 - cos θ) / 2) • q + (‖q - p‖ / 2 * sin θ) • u`. When `p`, `q` are unit
vectors orthogonal to the unit vector `u`, it runs on the unit sphere
(`TauCeti.norm_tangentCircle`), from `p` at `θ = 0` to `q` at `θ = π`, proportionally to arc
length, and back to `p` at `θ = 2π`. -/
def tangentCircle (p u q : V) (θ : ℝ) : V :=
  ((1 + cos θ) / 2) • p + ((1 - cos θ) / 2) • q + (‖q - p‖ / 2 * sin θ) • u

/-- The defining formula of `TauCeti.tangentCircle`. -/
theorem tangentCircle_def (p u q : V) (θ : ℝ) :
    tangentCircle p u q θ =
      ((1 + cos θ) / 2) • p + ((1 - cos θ) / 2) • q + (‖q - p‖ / 2 * sin θ) • u :=
  (rfl)

/-- `TauCeti.tangentCircle` as `p` plus a component along `q - p` and a component along `u`. -/
theorem tangentCircle_eq_add (p u q : V) (θ : ℝ) :
    tangentCircle p u q θ = p + ((1 - cos θ) / 2) • (q - p) + (‖q - p‖ / 2 * sin θ) • u := by
  rw [tangentCircle]
  module

@[simp]
theorem tangentCircle_zero (p u q : V) : tangentCircle p u q 0 = p := by
  simp [tangentCircle]

@[simp]
theorem tangentCircle_pi (p u q : V) : tangentCircle p u q π = q := by
  simp [tangentCircle]

@[simp]
theorem tangentCircle_self (p u : V) (θ : ℝ) : tangentCircle p u p θ = p := by
  rw [tangentCircle, sub_self, norm_zero]
  module

theorem tangentCircle_add_two_pi (p u q : V) (θ : ℝ) :
    tangentCircle p u q (θ + 2 * π) = tangentCircle p u q θ := by
  simp [tangentCircle]

@[simp]
theorem tangentCircle_two_pi (p u q : V) : tangentCircle p u q (2 * π) = p := by
  simp [tangentCircle]

/-- The circle through `p` tangent to `u` and through `q` depends continuously on all of `p`,
`u`, `q` and the angle. -/
@[fun_prop]
theorem _root_.Continuous.tangentCircle {X : Type*} [TopologicalSpace X] {p u q : X → V}
    {θ : X → ℝ} (hp : Continuous p) (hu : Continuous u) (hq : Continuous q)
    (hθ : Continuous θ) : Continuous fun x ↦ tangentCircle (p x) (u x) (q x) (θ x) := by
  simp only [tangentCircle_def]
  fun_prop

theorem continuous_tangentCircle (p u : V) :
    Continuous fun x : V × ℝ ↦ tangentCircle p u x.1 x.2 := by
  fun_prop

/-- A linear isometry carries the circle through `p` tangent to `u` and through `q` to the circle
through the images. For the inclusion of a subspace, see `Submodule.coe_tangentCircle`. -/
@[simp]
theorem _root_.LinearIsometry.map_tangentCircle {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (f : V →ₗᵢ[ℝ] W) (p u q : V) (θ : ℝ) :
    f (tangentCircle p u q θ) = tangentCircle (f p) (f u) (f q) θ := by
  simp [tangentCircle_def, ← map_sub]

/-- The circles of a subspace are the circles of the ambient space through the same points. -/
@[simp, norm_cast]
theorem _root_.Submodule.coe_tangentCircle (K : Submodule ℝ V) (p u q : K) (θ : ℝ) :
    ((tangentCircle p u q θ : K) : V) = tangentCircle (p : V) u q θ :=
  K.subtypeₗᵢ.map_tangentCircle p u q θ

/-- A vector orthogonal to `p`, `q` and `u` is orthogonal to the whole circle. -/
theorem inner_tangentCircle_eq_zero {p u q w : V} (hp : ⟪p, w⟫ = 0) (hu : ⟪u, w⟫ = 0)
    (hq : ⟪q, w⟫ = 0) (θ : ℝ) : ⟪tangentCircle p u q θ, w⟫ = 0 := by
  simp [tangentCircle, inner_add_left, real_inner_smul_left, hp, hu, hq]

variable {p u q : V}

/-- The component of the circle along `u`. -/
theorem inner_tangentCircle (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫ = 0) (hqu : ⟪q, u⟫ = 0) (θ : ℝ) :
    ⟪tangentCircle p u q θ, u⟫ = ‖q - p‖ / 2 * sin θ := by
  simp [tangentCircle, inner_add_left, real_inner_smul_left, hpu, hqu, hu]

/-- The component of the circle orthogonal to `u` lies on the segment from `p` to `q`. -/
theorem tangentCircle_sub_inner_smul (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫ = 0) (hqu : ⟪q, u⟫ = 0)
    (θ : ℝ) :
    tangentCircle p u q θ - ⟪tangentCircle p u q θ, u⟫ • u = p + ((1 - cos θ) / 2) • (q - p) := by
  rw [inner_tangentCircle hu hpu hqu, tangentCircle_eq_add, add_sub_cancel_right]

/-- The circle lies on the unit sphere. -/
theorem norm_tangentCircle (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫ = 0) (hq : ‖q‖ = 1)
    (hqu : ⟪q, u⟫ = 0) (θ : ℝ) : ‖tangentCircle p u q θ‖ = 1 := by
  have hpq : ‖q - p‖ ^ 2 = 2 - 2 * ⟪p, q⟫ := by
    rw [norm_sub_sq_real, hp, hq, real_inner_comm]
    ring
  have h : ‖tangentCircle p u q θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [tangentCircle, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hpu, hqu, real_inner_comm p u, real_inner_comm q u,
      real_inner_comm p q]
    simp only [real_inner_self_eq_norm_sq, hp, hq, hu]
    linear_combination (1 / 4 * sin θ ^ 2) * hpq + (1 / 2 - ⟪p, q⟫ / 2) * sin_sq_add_cos_sq θ
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- When `q - p` is orthogonal to `u`, `tangentCircle p u q` takes the value `p` only at the angles
`2πk`, unless it is the constant loop `q = p`. -/
theorem tangentCircle_eq_self_iff (h : ⟪p, u⟫ = ⟪q, u⟫) (θ : ℝ) :
    tangentCircle p u q θ = p ↔ q = p ∨ cos θ = 1 := by
  refine ⟨fun h' ↦ ?_, ?_⟩
  · have hu : ⟪u, q - p⟫ = 0 := by rw [real_inner_comm, inner_sub_left, h, sub_self]
    rw [tangentCircle_eq_add, add_assoc, add_eq_left] at h'
    -- The inner product with `q - p` kills the component along `u`.
    have hc : cos θ = 1 ∨ q = p := by
      simpa [inner_add_left, real_inner_smul_left, hu, sub_eq_zero, eq_comm (a := (1 : ℝ))]
        using congrArg (⟪·, q - p⟫) h'
    exact hc.symm
  · rintro (rfl | h)
    · exact tangentCircle_self _ _ θ
    · simp [tangentCircle, h, sin_eq_zero_iff_cos_eq.2 (Or.inl h)]

/-- **The parametrized curves are disjoint off `p`.** Let `u ≠ 0`, and let `q` and `q'` have the
same component along `u` as `p`. If `tangentCircle p u q θ` and `tangentCircle p u q' θ'` agree and
differ from `p`, then `q = q'` and the angles have the same cosine and sine. -/
theorem eq_of_tangentCircle_eq (hu : u ≠ 0) (hq : ⟪p, u⟫ = ⟪q, u⟫) {q' : V}
    (hq' : ⟪p, u⟫ = ⟪q', u⟫) {θ θ' : ℝ}
    (h : tangentCircle p u q θ = tangentCircle p u q' θ') (hne : tangentCircle p u q θ ≠ p) :
    q = q' ∧ cos θ = cos θ' ∧ sin θ = sin θ' := by
  obtain ⟨hqp, hc⟩ := not_or.1 ((tangentCircle_eq_self_iff hq θ).not.1 hne)
  rw [tangentCircle_eq_add, tangentCircle_eq_add, add_assoc, add_assoc, add_right_inj] at h
  -- The components along `u` agree, hence so do the components orthogonal to `u`.
  have hs : ‖q - p‖ * sin θ = ‖q' - p‖ * sin θ' := by
    have := congrArg (⟪·, u⟫) h
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left, ← hq, ← hq', sub_self,
      mul_zero, zero_add, mul_eq_mul_right_iff, inner_self_eq_zero, hu, or_false] at this
    linarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hs, add_left_inj] at h
  have hn := congrArg norm h
  rw [norm_smul_of_nonneg (by linarith [cos_le_one θ]),
    norm_smul_of_nonneg (by linarith [cos_le_one θ'])] at hn
  have hn0 : (1 - cos θ) / 2 * ‖q - p‖ ≠ 0 :=
    mul_ne_zero (fun h0 ↦ hc (by linarith)) (norm_ne_zero_iff.2 (sub_ne_zero.2 hqp))
  -- On a circle of diameter `r` through the origin, the squared distance to the origin is `r` times
  -- the component along the diameter. So the two components determine `r`, and then the angle and
  -- the point.
  have key (r t : ℝ) :
      ((1 - cos t) / 2 * r) ^ 2 + (r * sin t / 2) ^ 2 = (1 - cos t) / 2 * r * r := by
    linear_combination r ^ 2 / 4 * sin_sq_add_cos_sq t
  have hr : ‖q - p‖ = ‖q' - p‖ :=
    mul_left_cancel₀ hn0 (by rw [← key, hs, hn, key])
  have hr0 : ‖q' - p‖ ≠ 0 := hr ▸ right_ne_zero_of_mul hn0
  rw [hr] at hs hn
  have hcc := mul_right_cancel₀ hr0 hn
  rw [← hcc] at h
  exact ⟨sub_left_injective (smul_right_injective V (left_ne_zero_of_mul hn0) h), by linarith,
    mul_left_cancel₀ hr0 hs⟩

/-- **The circles sweep the sphere.** Every point `y` of the unit sphere lies on the circle through
`p` tangent to `u` and through some unit vector `q` orthogonal to `u`. -/
theorem exists_tangentCircle_eq (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hpu : ⟪p, u⟫ = 0) {y : V}
    (hy : ‖y‖ = 1) : ∃ q, ‖q‖ = 1 ∧ ⟪q, u⟫ = 0 ∧ ∃ θ, tangentCircle p u q θ = y := by
  by_cases hyp : y = p
  · exact ⟨p, hp, hpu, 0, by rw [tangentCircle_zero, hyp]⟩
  set s := ⟪y, u⟫ with hs
  set d := y - s • u - p with hd
  have hdu : ⟪d, u⟫ = 0 := by
    simp [hd, inner_sub_left, real_inner_smul_left, hu, hpu, ← hs]
  have hd0 : d ≠ 0 := by
    intro h0
    -- A unit vector whose component orthogonal to `u` is `p` has inner product `‖p‖ ^ 2` with `p`.
    have hyp' := congrArg (⟪·, p⟫) h0
    simp only [hd, inner_sub_left, real_inner_smul_left, real_inner_comm p u, hpu, mul_zero,
      sub_zero, inner_zero_left, sub_eq_zero] at hyp'
    exact hyp (eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ) (by rw [hy, hp]) (by simpa using hyp'))
  have hyd : y = p + d + s • u := by rw [hd]; abel
  set D := ‖d‖ ^ 2 with hD
  have hDpos : 0 < D := by positivity
  -- The unit length of `y` determines the component of `d` along `p`.
  have hpd : -2 * ⟪p, d⟫ = D + s ^ 2 := by
    have h : ‖y‖ ^ 2 = 1 := by rw [hy, one_pow]
    rw [hyd, norm_add_sq_real, norm_add_sq_real, inner_add_left, real_inner_smul_right,
      real_inner_smul_right, hpu, hdu, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, hp] at h
    linarith
  set l := (D + s ^ 2) / D with hl
  have hlD : l * D = D + s ^ 2 := div_mul_cancel₀ _ hDpos.ne'
  have hl1 : 1 ≤ l := by rw [hl, le_div_iff₀ hDpos]; nlinarith
  have hl0 : 0 < l := by linarith
  set q := p + l • d with hq
  have hqn : ‖q‖ = 1 := by
    have : ‖q‖ ^ 2 = 1 := by
      rw [hq, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, hp, ← hD]
      nlinarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have hqu : ⟪q, u⟫ = 0 := by
    rw [hq, inner_add_left, real_inner_smul_left, hpu, hdu, mul_zero, add_zero]
  have hqp : ‖q - p‖ = l * ‖d‖ := by
    rw [hq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hl0]
  obtain ⟨t, hc, hsn⟩ := exists_cos_sin_two_pi_mul_eq (a := 1 - 2 / l) (b := 2 * s / (l * ‖d‖))
    (by
      field_simp
      rw [← hD]
      nlinarith)
  refine ⟨q, hqn, hqu, 2 * π * t, ?_⟩
  have hb : (1 - cos (2 * π * t)) / 2 * l = 1 := by rw [hc]; field_simp; ring
  have hsc : ‖q - p‖ / 2 * sin (2 * π * t) = s := by rw [hsn, hqp]; field_simp
  calc tangentCircle p u q (2 * π * t)
      = p + ((1 - cos (2 * π * t)) / 2 * l) • d + (‖q - p‖ / 2 * sin (2 * π * t)) • u := by
        rw [tangentCircle, hq, mul_smul]; module
    _ = y := by rw [hb, hsc, one_smul, hyd]

end TauCeti
