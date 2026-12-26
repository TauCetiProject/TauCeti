/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Sphere.Trigonometric
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Extension
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Immersion

/-!
# Great-circle geodesics of the round sphere

For orthogonal unit vectors `p, q`, the curve `cos(t) p + sin(t) q` is a unit-speed
geodesic for the native round metric. Its ambient acceleration is minus its position,
so the Gauss formula makes its intrinsic acceleration zero. Uniqueness identifies these
curves with the Riemannian exponential map, without a completeness assumption or a change
from the sphere's native manifold structure. In dimension two every point of the unit circle
lies on the great circle through any orthonormal pair (`exists_mem_Ioc_sphereGreatCircle_eq`).

Consequently every maximal geodesic is defined on all of `ℝ` (`geodesicInterval_sphere`), the
exponential domain is the whole tangent space (`expDomain_sphere`), and for every tangent vector
`v`, `coe_riemannianExp_sphere` gives `exp_p(v) = cos(‖v‖) p + (sin(‖v‖) / ‖v‖) dι_p(v)`,
yielding `inner_coe_riemannianExp_sphere` and antipodal evaluation at norm `π`
(`riemannianExp_sphere_eq_neg_of_norm_eq_pi`). At norm `k π`,
`coe_riemannianExp_sphere_of_norm_eq_int_mul_pi` gives the sign `(-1)ᵏ`. The antipodal shift by
`π` is recorded as
`Function.Antiperiodic`, whose standard API also gives period `2π`.

A great circle is an isometric immersion of the line (`norm_mfderiv_sphereGreatCircle`,
`injective_mfderiv_sphereGreatCircle`), and the exponential image of a ball of radius `s ≤ π` cuts
out its arc `|t| < s` (`sphereGreatCircle_preimage_image_ball_inter_Ioc`).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 5,
  geodesics of the round sphere.
-/

public section

open Bundle CovariantDerivative Manifold Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold

noncomputable section

namespace TauCeti

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- The oriented great circle through two orthogonal unit vectors, parametrized by angle. -/
def sphereGreatCircle (p q : sphere (0 : E) 1) (hpq : inner ℝ (p : E) (q : E) = 0)
    (t : ℝ) : sphere (0 : E) 1 :=
  ⟨Real.cos t • (p : E) + Real.sin t • (q : E),
    mem_sphere_zero_iff_norm.mpr (norm_cos_smul_add_sin_smul p q hpq t)⟩

/-- The ambient coordinates of a great circle. -/
@[simp] theorem coe_sphereGreatCircle (p q : sphere (0 : E) 1)
    (hpq : inner ℝ (p : E) (q : E) = 0) (t : ℝ) :
    (sphereGreatCircle p q hpq t : E) = Real.cos t • (p : E) + Real.sin t • (q : E) :=
  (rfl)

/-- A great circle starts at its first defining unit vector. -/
@[simp] theorem sphereGreatCircle_zero (p q : sphere (0 : E) 1)
    (hpq : inner ℝ (p : E) (q : E) = 0) : sphereGreatCircle p q hpq 0 = p := by
  ext
  simp

/-- At angle `π / 2` a great circle reaches its second defining unit vector. -/
@[simp] theorem sphereGreatCircle_pi_div_two (p q : sphere (0 : E) 1)
    (hpq : inner ℝ (p : E) (q : E) = 0) :
    sphereGreatCircle p q hpq (Real.pi / 2) = q := by
  ext
  simp

/-- The inner product of a point of a great circle with its first defining vector. -/
theorem inner_sphereGreatCircle_left (p q : sphere (0 : E) 1)
    (hpq : inner ℝ (p : E) (q : E) = 0) (θ : ℝ) :
    inner ℝ (sphereGreatCircle p q hpq θ : E) (p : E) = Real.cos θ := by
  rw [real_inner_comm]
  simp [inner_add_right, real_inner_smul_right, hpq]

/-- A vector orthogonal to the two defining vectors of a great circle is orthogonal to every
point on the circle. -/
theorem inner_coe_sphereGreatCircle_eq_zero
    (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), q⟫_ℝ = 0)
    (a : E) (hap : ⟪a, p⟫_ℝ = 0) (haq : ⟪a, q⟫_ℝ = 0) (t : ℝ) :
    ⟪a, sphereGreatCircle p q hpq t⟫_ℝ = 0 := by
  simp [coe_sphereGreatCircle, inner_add_right, real_inner_smul_right, hap, haq]

/-- On a two-dimensional inner product space, every point of the unit circle lies on the great
circle through orthogonal unit vectors `p` and `q`, at an angle in `(-π, π]`. -/
theorem exists_mem_Ioc_sphereGreatCircle_eq (hE : finrank ℝ E = 2)
    (p q : sphere (0 : E) 1) (hpq : inner ℝ (p : E) (q : E) = 0) (x : sphere (0 : E) 1) :
    ∃ θ ∈ Ioc (-Real.pi) Real.pi, sphereGreatCircle p q hpq θ = x := by
  have hon : Orthonormal ℝ ![(p : E), (q : E)] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [norm_eq_of_mem_sphere, hpq, real_inner_comm]
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  -- The complex coordinate `z` of `x` in the orthonormal basis `(p, q)` has norm `1`.
  let b := OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hE])).ge
  let e := Complex.isometryOfOrthonormal b
  have hz : ‖e.symm x‖ = 1 := by rw [e.symm.norm_map, norm_eq_of_mem_sphere]
  refine ⟨(e.symm x).arg, Complex.arg_mem_Ioc _, ?_⟩
  ext
  conv_rhs => rw [← e.apply_symm_apply (x : E), Complex.isometryOfOrthonormal_apply,
    ← Complex.norm_mul_cos_arg, ← Complex.norm_mul_sin_arg, hz, one_mul, one_mul]
  simp [b]

/-- Great circles are analytic in their angle parameter. -/
theorem contMDiff_sphereGreatCircle (p q : sphere (0 : E) 1)
    (hpq : inner ℝ (p : E) (q : E) = 0) :
    ContMDiff 𝓘(ℝ) (𝓡 n) ω (sphereGreatCircle p q hpq) := by
  exact ((Real.contDiff_cos.smul contDiff_const).add
    (Real.contDiff_sin.smul contDiff_const)).contMDiff.codRestrict_sphere _

private theorem hasDerivAt_coe_sphereGreatCircle (p q : sphere (0 : E) 1)
    (hpq : inner ℝ (p : E) (q : E) = 0) (t : ℝ) :
    HasDerivAt (fun r ↦ (sphereGreatCircle p q hpq r : E))
      (-Real.sin t • (p : E) + Real.cos t • (q : E)) t :=
  ((Real.hasDerivAt_cos t).smul_const (p : E)).add
    ((Real.hasDerivAt_sin t).smul_const (q : E))

/-- The great-circle velocity in ambient coordinates. -/
theorem mvfderiv_coe_curveVelocity_sphereGreatCircle (p q : sphere (0 : E) 1)
    (hpq : inner ℝ (p : E) (q : E) = 0) (t : ℝ) :
    mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (sphereGreatCircle p q hpq t)
        (curveVelocity (𝓡 n) (sphereGreatCircle p q hpq) t) =
      -Real.sin t • (p : E) + Real.cos t • (q : E) := by
  have hγ := (contMDiff_sphereGreatCircle (n := n) p q hpq).mdifferentiable (by simp) t
  exact (hasDerivAt_comp_curve
    ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp))
    (hasMFDerivAt_curveVelocity hγ)).unique (hasDerivAt_coe_sphereGreatCircle p q hpq t)

/-- Great circles have unit speed for the installed round metric. -/
@[simp 1100] theorem norm_curveVelocity_sphereGreatCircle (p q : sphere (0 : E) 1)
    (hpq : inner ℝ (p : E) (q : E) = 0) (t : ℝ) :
    ‖curveVelocity (𝓡 n) (sphereGreatCircle p q hpq) t‖ = 1 := by
  rw [norm_tangentSpace_sphere, mvfderiv_coe_curveVelocity_sphereGreatCircle]
  have h := norm_cos_smul_add_sin_smul p q hpq (t + Real.pi / 2)
  simpa [Real.cos_add, Real.sin_add, neg_smul] using h

/-- The differential of a great circle multiplies lengths by `1`. -/
theorem norm_mfderiv_sphereGreatCircle (p q : sphere (0 : E) 1)
    (hpq : inner ℝ (p : E) (q : E) = 0) (t s : ℝ) :
    ‖mfderiv 𝓘(ℝ) (𝓡 n) (sphereGreatCircle p q hpq) t s‖ = |s| := by
  rw [mfderiv_apply_eq_smul_curveVelocity, norm_smul, norm_curveVelocity_sphereGreatCircle,
    mul_one, Real.norm_eq_abs]

/-- A great circle is an immersion of the line. -/
theorem injective_mfderiv_sphereGreatCircle (p q : sphere (0 : E) 1)
    (hpq : inner ℝ (p : E) (q : E) = 0) (t : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ) (𝓡 n) (sphereGreatCircle p q hpq) t) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs ↦ ?_
  have h := norm_mfderiv_sphereGreatCircle (n := n) p q hpq t s
  rw [hs, norm_zero] at h
  exact (abs_eq_zero (α := ℝ)).1 h.symm

/-- Every great circle is a geodesic for the native round metric, defined for all real time. -/
theorem isGeodesicCurve_sphereGreatCircle (p q : sphere (0 : E) 1)
    (hpq : inner ℝ (p : E) (q : E) = 0) :
    IsGeodesicCurve (𝓡 n) (sphereGreatCircle p q hpq) := by
  set γ := sphereGreatCircle p q hpq
  have hγ : ContMDiff 𝓘(ℝ) (𝓡 n) 2 γ :=
    (contMDiff_sphereGreatCircle p q hpq).of_le (by simp)
  have hlift : ContMDiff 𝓘(ℝ) (𝓡 n).tangent 1 (curveVelocityLift (𝓡 n) γ) := by
    simpa only [contMDiffOn_univ, curveVelocityLiftWithin_univ] using
      hγ.contMDiffOn.contMDiffOn_curveVelocityLiftWithin (m := 1) (by norm_num)
        uniqueMDiffOn_univ
  have hlift_eq : curveVelocityLift (𝓡 n) γ =
      fun r ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (γ r) (curveVelocity (𝓡 n) γ r) :=
    funext fun r ↦ curveVelocityLift_apply _ _
  rw [hlift_eq] at hlift
  rw [isGeodesicCurve_iff]
  refine ⟨hγ, fun t ↦ ?_⟩
  rw [acceleration_def]
  apply ext_inner_right ℝ
  intro w
  have hcoord := differentiableAt_sectionCoord γ (curveVelocity (𝓡 n) γ)
    (hlift.mdifferentiableAt (by simp) (x := t))
    (FiberBundle.mem_baseSet_trivializationAt _ _ (γ t))
  have hvel : (fun r ↦ mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (γ r)
      (curveVelocity (𝓡 n) γ r)) =
      fun r ↦ -Real.sin r • (p : E) + Real.cos r • (q : E) :=
    funext fun r ↦ by
      rw [mvfderiv_coe_curveVelocity_sphereGreatCircle]
  have ha : HasDerivAt (fun r ↦ mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (γ r)
      (curveVelocity (𝓡 n) γ r)) (-(γ t : E)) t := by
    rw [hvel]
    convert (((Real.hasDerivAt_sin t).neg.smul_const (p : E)).add
      ((Real.hasDerivAt_cos t).smul_const (q : E))) using 1
    simp [γ, neg_add_rev, neg_smul, add_comm]
  rw [(isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 n)).inner_alongCurve_eq_inner
    contMDiff_coe_sphere.contMDiffAt inner_tangentSpace_sphere
    (hγ.mdifferentiableAt (by simp)) hcoord ha,
    inner_neg_left, inner_coe_mvfderiv_subtypeVal_sphere, neg_zero, inner_zero_left]

/-- The initial velocity of a great circle is its second defining unit vector, read through
the differential of the sphere inclusion. -/
theorem isGeodesicCurveOnFrom_sphereGreatCircle (p q : sphere (0 : E) 1)
    (hpq : inner ℝ (p : E) (q : E) = 0) (v : TangentSpace (𝓡 n) p)
    (hv : mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p v = (q : E)) :
    IsGeodesicCurveOnFrom (𝓡 n) (sphereGreatCircle p q hpq) univ p v := by
  refine ⟨isGeodesicCurveOn_univ.mpr
    (isGeodesicCurve_sphereGreatCircle (n := n) p q hpq), mem_univ _, ?_⟩
  have h0 := sphereGreatCircle_zero p q hpq
  have htransport {x y : sphere (0 : E) 1} (h : x = y) (u : TangentSpace (𝓡 n) x) :
      mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) y
          (cast (congrArg (TangentSpace (𝓡 n)) h) u) =
        mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x u := by
    subst y
    rfl
  have hvel : cast (congrArg (TangentSpace (𝓡 n)) h0)
      (curveVelocityWithin (𝓡 n) (sphereGreatCircle p q hpq) univ 0) = v := by
    have h := mvfderiv_coe_curveVelocity_sphereGreatCircle (n := n) p q hpq 0
    have hcoord : mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E)
        (sphereGreatCircle p q hpq 0)
        (curveVelocityWithin (𝓡 n) (sphereGreatCircle p q hpq) univ 0) = (q : E) := by
      simpa only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul,
        zero_add, curveVelocityWithin_univ] using h
    apply injective_mvfderiv_subtypeVal_sphere p
    exact (htransport h0 _).trans (hcoord.trans hv.symm)
  exact TotalSpace.ext h0 ((cast_heq _ _).symm.trans (heq_of_eq hvel))

/-- The exponential map along a unit tangent direction is its great circle.
The parameter is arbitrary, including negative times and repeated traversals. -/
theorem riemannianExp_smul_eq_sphereGreatCircle (p q : sphere (0 : E) 1)
    (hpq : inner ℝ (p : E) (q : E) = 0) (v : TangentSpace (𝓡 n) p)
    (hv : mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p v = (q : E)) (t : ℝ) :
    riemannianExp (𝓡 n) (sphere (0 : E) 1) p (t • v) = sphereGreatCircle p q hpq t := by
  have h := (isGeodesicCurveOnFrom_sphereGreatCircle p q hpq v hv).comp_mul_left t
    uniqueDiffOn_univ (mapsTo_univ _ _) (mem_univ _)
  simpa only [riemannianExp_def, Function.comp_apply, mul_one] using
    h.eq_maximalGeodesic_of_univ 1

private theorem exists_sphereGreatCircle_isGeodesicCurveOnFrom {p : sphere (0 : E) 1}
    {v : TangentSpace (𝓡 n) p} (hv : v ≠ 0) :
    ∃ (q : sphere (0 : E) 1) (hpq : inner ℝ (p : E) (q : E) = 0),
      (q : E) = ‖v‖⁻¹ • mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p v ∧
      IsGeodesicCurveOnFrom (𝓡 n) (fun t ↦ sphereGreatCircle p q hpq (‖v‖ * t)) univ p v := by
  have ha : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let u : TangentSpace (𝓡 n) p := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ ha]
  let q : sphere (0 : E) 1 :=
    ⟨mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p u,
      mem_sphere_zero_iff_norm.mpr (by rw [← norm_tangentSpace_sphere, hu])⟩
  refine ⟨q, inner_coe_mvfderiv_subtypeVal_sphere p u, by simp [q, u], ?_⟩
  have hgeo := (isGeodesicCurveOnFrom_sphereGreatCircle p q
    (inner_coe_mvfderiv_subtypeVal_sphere p u) u rfl).comp_mul_left ‖v‖
    uniqueDiffOn_univ (mapsTo_univ _ _) (mem_univ 0)
  rwa [smul_inv_smul₀ ha v] at hgeo

/-- The round-sphere exponential in ambient coordinates. At the zero tangent vector the
totalized coefficient `sin ‖v‖ / ‖v‖` is zero, and the formula still gives the base point.
This includes the zero-dimensional sphere. -/
@[simp] theorem coe_riemannianExp_sphere (p : sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p) :
    (riemannianExp (𝓡 n) (sphere (0 : E) 1) p v : E) =
      Real.cos ‖v‖ • (p : E) + (Real.sin ‖v‖ / ‖v‖) •
        mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p v := by
  by_cases hv : v = 0
  · subst v
    simp only [riemannianExp_zero, norm_zero, Real.cos_zero, Real.sin_zero, div_zero,
      one_smul, zero_smul, add_zero]
  obtain ⟨q, hpq, hq, hgeo⟩ := exists_sphereGreatCircle_isGeodesicCurveOnFrom hv
  have h := congrArg Subtype.val (hgeo.eq_maximalGeodesic_of_univ 1)
  simpa only [riemannianExp_def, coe_sphereGreatCircle, mul_one, hq, smul_smul,
    div_eq_mul_inv] using h

/-- A great circle reaches the antipodal point after an additional angle `π`. -/
theorem antiperiodic_sphereGreatCircle (p q : sphere (0 : E) 1)
    (hpq : inner ℝ (p : E) (q : E) = 0) :
    Function.Antiperiodic (sphereGreatCircle p q hpq) Real.pi := by
  intro t
  ext
  simp [Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_add_rev, add_comm]

/-- Every maximal geodesic of the round unit sphere is defined on all of `ℝ`. -/
@[simp] theorem geodesicInterval_sphere (p : sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p) :
    geodesicInterval (𝓡 n) (sphere (0 : E) 1) p v = univ := by
  by_cases hv : v = 0
  · subst v; exact geodesicInterval_zero
  obtain ⟨_, _, _, hgeo⟩ := exists_sphereGreatCircle_isGeodesicCurveOnFrom hv
  exact eq_univ_of_univ_subset (hgeo.subset_geodesicInterval_of_isPreconnected isPreconnected_univ)

/-- The exponential map of the round unit sphere is defined on the whole tangent space at every
point. Stated without requiring callers to synthesize `FiniteDimensional ℝ E` or
`CompactSpace (sphere (0 : E) 1)` from `[Fact (finrank ℝ E = n + 1)]`. -/
@[simp] theorem expDomain_sphere (p : sphere (0 : E) 1) :
    expDomain (𝓡 n) (sphere (0 : E) 1) p = univ := by
  ext v; simp [mem_expDomain_iff, geodesicInterval_sphere (n := n)]

/-- Every radial curve `t ↦ exp_p (t • v)` on the round unit sphere is a global geodesic on
`univ`. -/
theorem isGeodesicCurveOn_riemannianExp_smul_sphere_univ (p : sphere (0 : E) 1)
    (v : TangentSpace (𝓡 n) p) :
    IsGeodesicCurveOn (𝓡 n)
      (fun t : ℝ ↦ riemannianExp (𝓡 n) (sphere (0 : E) 1) p (t • v)) univ :=
  (geodesicInterval_sphere (n := n) p v ▸
    isGeodesicCurveOnFrom_riemannianExp_smul (I := 𝓡 n) (M := sphere (0 : E) 1)
      p v).isGeodesicCurveOn

/-- Along any radial geodesic `t ↦ exp_p (t • v)` on `Sⁿ`, the Riemannian length on `[0, 1]` is
`‖v‖ₑ` (for every `v`, including `‖v‖ ≥ π`). -/
@[simp] theorem pathELength_riemannianExp_smul_sphere_zero_one (p : sphere (0 : E) 1)
    (v : TangentSpace (𝓡 n) p) :
    pathELength (𝓡 n) (fun t : ℝ ↦ riemannianExp (𝓡 n) (sphere (0 : E) 1) p (t • v)) 0 1 =
      ‖v‖ₑ := by
  rw [pathELength_riemannianExp_smul_of_mem_geodesicInterval (by simp) (by simp), sub_zero,
    ENNReal.ofReal_one, mul_one]

/-- The ambient inner product of `p` with `exp_p v` on the unit sphere is `cos ‖v‖`. -/
theorem inner_coe_riemannianExp_sphere (p : sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p) :
    ⟪(p : E), (riemannianExp (𝓡 n) (sphere (0 : E) 1) p v : E)⟫_ℝ = Real.cos ‖v‖ := by
  rw [coe_riemannianExp_sphere, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 p.property,
    inner_coe_mvfderiv_subtypeVal_sphere]
  simp

/-- For `s ≤ π`, the exponential image of the ball of radius `s` at `p` meets one turn of a great
circle starting at `p` in the arc `|t| < s`. -/
theorem sphereGreatCircle_preimage_image_ball_inter_Ioc (p q : sphere (0 : E) 1)
    (hpq : inner ℝ (p : E) (q : E) = 0) {s : ℝ} (hs : s ≤ Real.pi) :
    sphereGreatCircle p q hpq ⁻¹' (riemannianExp (𝓡 n) (sphere (0 : E) 1) p '' ball 0 s) ∩
      Ioc (-Real.pi) Real.pi = Ioo (-s) s := by
  have hv := mvfderiv_subtypeVal_sphereTangentProj_of_inner_eq_zero (n := n) hpq
  ext t
  rw [mem_inter_iff, mem_preimage, mem_Ioo, ← abs_lt]
  constructor
  · rintro ⟨⟨w, hw, hwt⟩, ht⟩
    rw [mem_ball_zero_iff] at hw
    have hcos : Real.cos |t| = Real.cos ‖w‖ := by
      rw [Real.cos_abs, ← inner_coe_riemannianExp_sphere p w, hwt, real_inner_comm,
        inner_sphereGreatCircle_left]
    rwa [Real.injOn_cos ⟨abs_nonneg t, abs_le.2 ⟨ht.1.le, ht.2⟩⟩
      ⟨norm_nonneg w, hw.le.trans hs⟩ hcos]
  · intro ht
    have ht' := abs_lt.1 (ht.trans_le hs)
    refine ⟨⟨_, ?_, riemannianExp_smul_eq_sphereGreatCircle p q hpq _ hv t⟩, ht'.1, ht'.2.le⟩
    rwa [mem_ball_zero_iff, norm_smul, norm_tangentSpace_sphere, hv, norm_eq_of_mem_sphere,
      mul_one]

/-- Every tangent vector of norm `π` at `p : Sⁿ` exponentiates to the antipodal point `-p`. -/
theorem riemannianExp_sphere_eq_neg_of_norm_eq_pi {p : sphere (0 : E) 1}
    {v : TangentSpace (𝓡 n) p} (hv : ‖v‖ = Real.pi) :
    riemannianExp (𝓡 n) (sphere (0 : E) 1) p v = -p := by
  rw [Subtype.ext_iff, coe_riemannianExp_sphere, coe_neg_sphere, hv]
  simp only [Real.cos_pi, Real.sin_pi, zero_div, zero_smul, add_zero, neg_one_smul]

/-- On the round sphere, a vector whose norm is an integer multiple `k π` is sent by `exp_p`
to `(-1)ᵏ p`. -/
theorem coe_riemannianExp_sphere_of_norm_eq_int_mul_pi (p : sphere (0 : E) 1)
    {v : TangentSpace (𝓡 n) p} {k : ℤ} (hk : ‖v‖ = k * Real.pi) :
    (riemannianExp (𝓡 n) (sphere (0 : E) 1) p v : E) = ((-1 : ℝ) ^ k) • (p : E) := by
  rw [coe_riemannianExp_sphere, hk, Real.cos_int_mul_pi, Real.sin_int_mul_pi, zero_div,
    zero_smul, add_zero]

end TauCeti
