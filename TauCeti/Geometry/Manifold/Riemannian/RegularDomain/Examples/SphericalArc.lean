/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.SphericalCap
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Spherical caps of the circle

Let `E` be a real inner product space of dimension `2`, so that its unit sphere is the circle
`S¹` and the spherical caps `{⟪x, p⟫ ≥ cos R}` of
`TauCeti.boundarySecondFundamentalForm_sphericalCap` are the case `n = 0`. For a point `p` of the
circle, a unit vector `q` orthogonal to `p` and `0 ≤ R ≤ π`, the cap `{⟪x, p⟫ ≥ cos R}` is the arc
`{|θ| ≤ R}` in the arc-length coordinate `θ ↦ cos θ p + sin θ q` centred at `p`
(`TauCeti.setOf_sphereHeight_neg_le_eq_image_sphereGreatCircle`). Its boundary has
zero-dimensional tangent spaces, so its second fundamental form is the zero form
(`TauCeti.boundarySecondFundamentalForm_sphericalCap_eq_zero`).

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Example 3.1.4.
-/

public section

open Bundle Metric Module Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a two-dimensional inner product space, every point of the unit circle lies on the great
circle through orthogonal unit vectors `p` and `q`, at an angle in `(-π, π]`. -/
theorem exists_mem_Ioc_sphereGreatCircle_eq [Fact (finrank ℝ E = 0 + 1 + 1)]
    (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), (q : E)⟫ = 0) (x : sphere (0 : E) 1) :
    ∃ θ ∈ Ioc (-Real.pi) Real.pi, sphereGreatCircle p q hpq θ = x := by
  have hp : ‖(p : E)‖ = 1 := norm_eq_of_mem_sphere p
  have hq : ‖(q : E)‖ = 1 := norm_eq_of_mem_sphere q
  have hx : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
  have hon : Orthonormal ℝ ![(p : E), (q : E)] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hp, hq, hpq, real_inner_comm]
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ (0 + 1)
  have hspan : Submodule.span ℝ (Set.range ![(p : E), (q : E)]) = ⊤ :=
    hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_fin, (Fact.out : finrank ℝ E = 0 + 1 + 1)])
  have hexp : (x : E) = ⟪(p : E), x⟫ • (p : E) + ⟪(q : E), x⟫ • (q : E) := by
    have h := (OrthonormalBasis.mk hon hspan.ge).sum_repr' (x : E)
    simp only [OrthonormalBasis.coe_mk, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    exact h.symm
  set z : ℂ := ⟨⟪(p : E), x⟫, ⟪(q : E), x⟫⟩ with hz
  have hnz : ‖z‖ = 1 := by
    have h1 : ‖(x : E)‖ ^ 2 = ⟪(p : E), x⟫ ^ 2 + ⟪(q : E), x⟫ ^ 2 := by
      conv_lhs => rw [hexp]
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hpq, hp, hq, Real.norm_eq_abs, Real.norm_eq_abs]
      ring_nf
      rw [sq_abs, sq_abs]
    rw [Complex.norm_eq_sqrt_sq_add_sq, hz, ← h1, hx]
    simp
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnz
    exact zero_ne_one hnz
  refine ⟨z.arg, Complex.arg_mem_Ioc z, ?_⟩
  ext
  rw [coe_sphereGreatCircle, Complex.cos_arg hz0, Complex.sin_arg, hnz, div_one, div_one, hexp]

/-- The inner product of a point of a great circle with its first defining vector. -/
theorem inner_sphereGreatCircle_left (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), (q : E)⟫ = 0)
    (θ : ℝ) : ⟪(sphereGreatCircle p q hpq θ : E), (p : E)⟫ = Real.cos θ := by
  rw [coe_sphereGreatCircle, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, real_inner_comm, hpq]
  ring

/-- **Spherical caps of the circle are arcs.** On a two-dimensional inner product space, for a
point `p` of the unit circle, a unit vector `q` orthogonal to `p` and `0 ≤ R ≤ π`, the cap
`{⟪x, p⟫ ≥ cos R}` (read as `sphereHeight (-p) x ≤ -cos R`) is the arc `{|θ| ≤ R}` of the
arc-length parametrisation `θ ↦ cos θ p + sin θ q` centred at `p`. -/
theorem setOf_sphereHeight_neg_le_eq_image_sphereGreatCircle [Fact (finrank ℝ E = 0 + 1 + 1)]
    (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), (q : E)⟫ = 0) {R : ℝ} (hR₀ : 0 ≤ R)
    (hRπ : R ≤ Real.pi) :
    {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R} =
      sphereGreatCircle p q hpq '' Icc (-R) R := by
  have key (θ : ℝ) : sphereHeight (-p) (sphereGreatCircle p q hpq θ) = -Real.cos θ := by
    rw [sphereHeight_apply, coe_neg_sphere, inner_neg_right, inner_sphereGreatCircle_left]
  ext x
  simp only [mem_ofPred_eq, mem_image, mem_Icc]
  constructor
  · intro hx
    obtain ⟨θ, ⟨hθ₁, hθ₂⟩, rfl⟩ := exists_mem_Ioc_sphereGreatCircle_eq p q hpq x
    rw [key, neg_le_neg_iff, ← Real.cos_abs θ] at hx
    refine ⟨θ, abs_le.1 (not_lt.1 fun h ↦ ?_), rfl⟩
    exact (Real.cos_lt_cos_of_nonneg_of_le_pi hR₀ (abs_le.2 ⟨hθ₁.le, hθ₂⟩) h).not_ge hx
  · rintro ⟨θ, hθ, rfl⟩
    rw [key, neg_le_neg_iff, ← Real.cos_abs θ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hRπ (abs_le.2 hθ)

variable [Fact (finrank ℝ E = 0 + 1 + 1)] (p : sphere (0 : E) 1) {R : ℝ} (hR₀ : 0 < R)
  (hRπ : R < Real.pi)

/-- **The second fundamental form of an arc of the circle** is the zero form: the boundary of the
cap `{⟪x, p⟫ ≥ cos R}` of the circle has zero-dimensional tangent spaces. -/
theorem boundarySecondFundamentalForm_sphericalCap_eq_zero
    (q : letI := sphericalCapChartedSpace (n := 0) p hR₀ hRπ
      (𝓡∂ (0 + 1)).boundary {x : sphere (0 : E) 1 | sphereHeight (-p) x ≤ -Real.cos R}) :
    letI := sphericalCapChartedSpace (n := 0) p hR₀ hRπ
    haveI := isManifold_sphericalCap (n := 0) p hR₀ hRπ
    letI := sphericalCapRiemannianBundle (n := 0) p hR₀ hRπ
    haveI := isContMDiffRiemannianBundle_sphericalCap (n := 0) p hR₀ hRπ
    boundarySecondFundamentalForm q = 0 := by
  let := sphericalCapChartedSpace (n := 0) p hR₀ hRπ
  have := isManifold_sphericalCap (n := 0) p hR₀ hRπ
  let := sphericalCapRiemannianBundle (n := 0) p hR₀ hRπ
  have := isContMDiffRiemannianBundle_sphericalCap (n := 0) p hR₀ hRπ
  have : Subsingleton (TangentSpace (𝓡 0) q) :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  ext u w
  simp only [Subsingleton.elim u 0, map_zero, LinearMap.zero_apply]

end TauCeti
