/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projectivization
public import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.UnitaryAntiunitary
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.OfMapSMul
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Wigner's theorem

Let `H` and `K` be complex inner product spaces and `ℙ ℂ H`, `ℙ ℂ K` their spaces of rays, with
the transition probability `Projectivization.rayTransitionProbability`. **Wigner's theorem** states
that every surjection `Φ : ℙ ℂ H → ℙ ℂ K` preserving the transition probability is induced by a
unitary or an antiunitary operator `H → K`. For `K = H` this is an element of the
unitary–antiunitary group `TauCeti.unitaryAntiunitary H`. No completeness or separability is
needed.

Combined with the faithfulness of the ray action in complex dimension at least two
(`TauCeti.ProjectiveUnitaryAntiunitary.toPermHom_injective`), this identifies the projective
unitary–antiunitary group `PUA(H)` with the group `TauCeti.rayTransitionAut ℂ H` of
transition-probability-preserving bijections of the rays.

## Main definitions

* `TauCeti.ProjectiveUnitaryAntiunitary.mulEquivRayTransitionAut`: for `1 < Module.rank ℂ H`, the
  isomorphism `PUA(H) ≃* rayTransitionAut ℂ H` given by the action on rays.

## Main statements

* `TauCeti.wigner_reconstruction_map`: a transition-probability-preserving surjection
  `ℙ ℂ H → ℙ ℂ K` is the projectivization of a complex-linear or of a conjugate-linear isometric
  equivalence `H → K`.
* `TauCeti.wigner_reconstruction`: a transition-probability-preserving surjection of the rays of
  `H` is the action of an element of `UA(H)`.
* `TauCeti.ProjectiveUnitaryAntiunitary.range_toPermHom`: the image of `PUA(H)` in the
  permutations of the rays is exactly `rayTransitionAut ℂ H`.

## Implementation notes

The proof is basis-free. Choose for every vector `x` a vector `φ x` on the ray `Φ [x]` with
`‖φ x‖ = ‖x‖`, so that `‖⟪φ x, φ y⟫‖ = ‖⟪x, y⟫‖`. Surjectivity of `Φ` and orthogonality
preservation give `φ (x + y) ∈ span {φ x, φ y}`. Fix a unit vector `u` and, for `y ⊥ u`, fix the
phase of `φ (u + y)` so that it reads `φ u + g y` with `g y ⊥ φ u`. Then `g y` lies on the ray of
`φ y`, and comparing `‖1 + ⟪g y, g z⟫‖ = ‖1 + ⟪y, z⟫‖` with `‖⟪g y, g z⟫‖ = ‖⟪y, z⟫‖` shows that
`g` preserves the real parts of inner products, so it is an isometry of `(ℂ ∙ u)ᗮ` fixing `0`, hence
real linear by strict convexity (`Isometry.affineIsometryOfStrictConvexSpace`). Thus
`x ↦ g (x - ⟪u, x⟫ • u)` is real linear, and it sends `i • x` to `± i` times the image of `x`;
additivity forces one common sign, so the map is complex linear or conjugate linear. The operator
is `x ↦ σ ⟪u, x⟫ • φ u + g (x - ⟪u, x⟫ • u)` for the corresponding `σ ∈ {id, conj}`.

## References

* E. P. Wigner, *Gruppentheorie und ihre Anwendung auf die Quantenmechanik der Atomspektren*,
  Vieweg, 1931.
* V. Bargmann, *Note on Wigner's theorem on symmetry operations*, J. Math. Phys. 5 (1964),
  862–868.
* D. S. Freed, *On Wigner's theorem*, Geometry & Topology Monographs 18 (2012), 83–89.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexConjugate LinearAlgebra.Projectivization
open Projectivization Complex

namespace TauCeti

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K]

/-! ### Vector lifts of ray maps -/

section Lift

variable (Φ : (ℙ ℂ H) → ℙ ℂ K)

open Classical in
/-- A vector lift of a ray map: a nonzero `x` goes to the vector of norm `‖x‖` on the ray
`Φ [x]` in the direction of its chosen representative. -/
private def rayLift (x : H) : K :=
  if hx : x = 0 then 0 else ((‖x‖ / ‖(Φ (mk ℂ x hx)).rep‖ : ℝ) : ℂ) • (Φ (mk ℂ x hx)).rep

private theorem rayLift_zero : rayLift Φ 0 = 0 := by
  simp [rayLift]

private theorem rayLift_of_ne_zero {x : H} (hx : x ≠ 0) :
    rayLift Φ x = ((‖x‖ / ‖(Φ (mk ℂ x hx)).rep‖ : ℝ) : ℂ) • (Φ (mk ℂ x hx)).rep := by
  simp [rayLift, hx]

private theorem norm_rayLift (x : H) : ‖rayLift Φ x‖ = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [rayLift_zero]
  rw [rayLift_of_ne_zero Φ hx, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 (rep_ne_zero _))]

private theorem rayLift_ne_zero {x : H} (hx : x ≠ 0) : rayLift Φ x ≠ 0 :=
  norm_ne_zero_iff.1 ((norm_rayLift Φ x).trans_ne (norm_ne_zero_iff.2 hx))

private theorem mk_rayLift {x : H} (hx : x ≠ 0) :
    mk ℂ (rayLift Φ x) (rayLift_ne_zero Φ hx) = Φ (mk ℂ x hx) := by
  conv_rhs => rw [← mk_rep (Φ (mk ℂ x hx))]
  exact (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨_, (rayLift_of_ne_zero Φ hx).symm⟩

private theorem rayLift_smul (c : ℂ) (x : H) : rayLift Φ (c • x) = (‖c‖ : ℂ) • rayLift Φ x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [rayLift_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [rayLift_zero]
  have hcx : c • x ≠ 0 := smul_ne_zero hc hx
  have hmk : mk ℂ (c • x) hcx = mk ℂ x hx := (mk_eq_mk_iff' ℂ _ _ hcx hx).2 ⟨c, rfl⟩
  rw [rayLift_of_ne_zero Φ hcx, rayLift_of_ne_zero Φ hx, hmk, smul_smul, norm_smul]
  push_cast
  ring_nf

variable {Φ} (hΦ : ∀ p q, (Φ p).rayTransitionProbability (Φ q) = p.rayTransitionProbability q)
include hΦ

private theorem norm_inner_rayLift (x y : H) : ‖⟪rayLift Φ x, rayLift Φ y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [rayLift_zero]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [rayLift_zero]
  have h := hΦ (mk ℂ x hx) (mk ℂ y hy)
  rw [← mk_rayLift Φ hx, ← mk_rayLift Φ hy, rayTransitionProbability_mk,
    rayTransitionProbability_mk, norm_rayLift, norm_rayLift] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    ((div_left_inj₀ (by positivity)).1 h)

private theorem inner_rayLift_eq_zero_iff {x y : H} :
    ⟪rayLift Φ x, rayLift Φ y⟫_ℂ = 0 ↔ ⟪x, y⟫_ℂ = 0 := by
  rw [← norm_eq_zero, norm_inner_rayLift hΦ, norm_eq_zero]

variable (hsurj : Function.Surjective Φ)
include hsurj

/-- The lift of a sum lies in the span of the lifts: a vector orthogonal to `φ x` and `φ y` is,
up to a scalar, the lift of a vector orthogonal to `x` and `y`, hence orthogonal to `φ (x + y)`. -/
private theorem rayLift_add_mem_span (x y : H) :
    rayLift Φ (x + y) ∈ Submodule.span ℂ {rayLift Φ x, rayLift Φ y} := by
  set S := Submodule.span ℂ {rayLift Φ x, rayLift Φ y}
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  rw [← S.orthogonal_orthogonal, Submodule.mem_orthogonal']
  intro w hw
  rcases eq_or_ne w 0 with rfl | hw0
  · exact inner_zero_right _
  obtain ⟨p, hp⟩ := hsurj (mk ℂ w hw0)
  rw [← mk_rep p, ← mk_rayLift Φ p.rep_ne_zero, mk_eq_mk_iff'] at hp
  obtain ⟨a, ha⟩ := hp
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact rayLift_ne_zero Φ p.rep_ne_zero (by rw [← ha, zero_smul])
  have horth (z : H) (hz : z ∈ ({x, y} : Set H)) : ⟪z, p.rep⟫_ℂ = 0 := by
    refine (inner_rayLift_eq_zero_iff hΦ).1 ?_
    rw [← ha, inner_smul_right, S.inner_right_of_mem_orthogonal
      (Submodule.subset_span (by rcases hz with rfl | rfl <;> simp)) hw, mul_zero]
  have h := (inner_rayLift_eq_zero_iff hΦ (x := x + y) (y := p.rep)).2 <| by
    rw [inner_add_left, horth x (by simp), horth y (by simp), add_zero]
  rw [← ha, inner_smul_right] at h
  exact (mul_eq_zero.1 h).resolve_left ha0

end Lift

/-! ### Phase normalization on the hyperplane through a unit vector -/

section Gauge

variable (Φ : (ℙ ℂ H) → ℙ ℂ K) (u : H)

/-- For `y ⊥ u`, the lift of `u + y`, rescaled by a phase so that its component along `φ u` is
`φ u`, minus `φ u`. -/
private def gauge (y : H) : K :=
  (⟪rayLift Φ u, rayLift Φ (u + y)⟫_ℂ)⁻¹ • rayLift Φ (u + y) - rayLift Φ u

variable {Φ u} (hΦ : ∀ p q, (Φ p).rayTransitionProbability (Φ q) = p.rayTransitionProbability q)
  (hu : ‖u‖ = 1)
include hΦ hu

omit hΦ in
private theorem inner_self_rayLift : ⟪rayLift Φ u, rayLift Φ u⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_rayLift, hu]
  simp

private theorem norm_inner_rayLift_add {y : H} (hy : ⟪u, y⟫_ℂ = 0) :
    ‖⟪rayLift Φ u, rayLift Φ (u + y)⟫_ℂ‖ = 1 := by
  rw [norm_inner_rayLift hΦ, inner_add_right, hy, add_zero, inner_self_eq_norm_sq_to_K, hu]
  simp

private theorem inner_rayLift_add_ne_zero {y : H} (hy : ⟪u, y⟫_ℂ = 0) :
    ⟪rayLift Φ u, rayLift Φ (u + y)⟫_ℂ ≠ 0 :=
  norm_ne_zero_iff.1 ((norm_inner_rayLift_add hΦ hu hy).trans_ne one_ne_zero)

private theorem inner_gauge {y : H} (hy : ⟪u, y⟫_ℂ = 0) : ⟪rayLift Φ u, gauge Φ u y⟫_ℂ = 0 := by
  rw [gauge, inner_sub_right, inner_smul_right, inv_mul_cancel₀
    (inner_rayLift_add_ne_zero hΦ hu hy), inner_self_rayLift hu, sub_self]

omit hΦ hu in
private theorem rayLift_add_gauge (y : H) :
    rayLift Φ u + gauge Φ u y =
      (⟪rayLift Φ u, rayLift Φ (u + y)⟫_ℂ)⁻¹ • rayLift Φ (u + y) := by
  rw [gauge, add_sub_cancel]

private theorem norm_gauge {y : H} (hy : ⟪u, y⟫_ℂ = 0) : ‖gauge Φ u y‖ = ‖y‖ := by
  have h₁ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (inner_gauge hΦ hu hy)
  have h₂ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hy
  rw [rayLift_add_gauge, norm_smul, norm_inv, norm_inner_rayLift_add hΦ hu hy, inv_one, one_mul,
    norm_rayLift, norm_rayLift, hu] at h₁
  rw [hu] at h₂
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

private theorem gauge_zero : gauge Φ u 0 = 0 :=
  norm_eq_zero.1 ((norm_gauge hΦ hu (inner_zero_right u)).trans norm_zero)

private theorem norm_one_add_inner_gauge {y z : H} (hy : ⟪u, y⟫_ℂ = 0) (hz : ⟪u, z⟫_ℂ = 0) :
    ‖1 + ⟪gauge Φ u y, gauge Φ u z⟫_ℂ‖ = ‖1 + ⟪y, z⟫_ℂ‖ := by
  have h : ⟪rayLift Φ u + gauge Φ u y, rayLift Φ u + gauge Φ u z⟫_ℂ =
      1 + ⟪gauge Φ u y, gauge Φ u z⟫_ℂ := by
    rw [inner_add_left, inner_add_right, inner_add_right, inner_gauge hΦ hu hz,
      inner_eq_zero_symm.1 (inner_gauge hΦ hu hy), inner_self_rayLift hu]
    simp
  have h' : ⟪u + y, u + z⟫_ℂ = 1 + ⟪y, z⟫_ℂ := by
    rw [inner_add_left, inner_add_right, inner_add_right, hz, inner_eq_zero_symm.1 hy,
      inner_self_eq_norm_sq_to_K, hu]
    simp
  rw [← h, ← h', rayLift_add_gauge, rayLift_add_gauge, inner_smul_left,
    inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, norm_inv, norm_inv,
    norm_inner_rayLift_add hΦ hu hy, norm_inner_rayLift_add hΦ hu hz, norm_inner_rayLift hΦ]
  simp

variable (hsurj : Function.Surjective Φ)
include hsurj

/-- `g y` is a unimodular multiple of `φ y`. -/
private theorem exists_gauge_eq_smul {y : H} (hy : ⟪u, y⟫_ℂ = 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ gauge Φ u y = c • rayLift Φ y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨1, norm_one, by rw [gauge_zero hΦ hu, rayLift_zero, smul_zero]⟩
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (rayLift_add_mem_span hΦ hsurj u y)
  have hinner : ⟪rayLift Φ u, rayLift Φ (u + y)⟫_ℂ = a := by
    rw [← hab, inner_add_right, inner_smul_right, inner_smul_right, inner_self_rayLift hu,
      (inner_rayLift_eq_zero_iff hΦ).2 hy]
    simp
  have ha : a ≠ 0 := hinner ▸ inner_rayLift_add_ne_zero hΦ hu hy
  have hc : gauge Φ u y = (a⁻¹ * b) • rayLift Φ y := by
    rw [gauge, hinner, ← hab, smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul,
      add_sub_cancel_left, smul_smul]
  refine ⟨a⁻¹ * b, ?_, hc⟩
  have h := norm_gauge hΦ hu hy
  rw [hc, norm_smul, norm_rayLift] at h
  exact (mul_eq_right₀ (norm_ne_zero_iff.2 hy0)).1 h

private theorem norm_inner_gauge {y z : H} (hy : ⟪u, y⟫_ℂ = 0) (hz : ⟪u, z⟫_ℂ = 0) :
    ‖⟪gauge Φ u y, gauge Φ u z⟫_ℂ‖ = ‖⟪y, z⟫_ℂ‖ := by
  obtain ⟨c, hc1, hc⟩ := exists_gauge_eq_smul hΦ hu hsurj hy
  obtain ⟨d, hd1, hd⟩ := exists_gauge_eq_smul hΦ hu hsurj hz
  rw [hc, hd, inner_smul_left, inner_smul_right]
  simp [hc1, hd1, norm_inner_rayLift hΦ]

/-- `g` preserves the real parts of inner products on the orthogonal complement of `u`. -/
private theorem re_inner_gauge {y z : H} (hy : ⟪u, y⟫_ℂ = 0) (hz : ⟪u, z⟫_ℂ = 0) :
    (⟪gauge Φ u y, gauge Φ u z⟫_ℂ).re = (⟪y, z⟫_ℂ).re := by
  -- `‖1 + w‖² = 1 + 2 re w + ‖w‖²` for `w = ⟪g y, g z⟫` and for `w = ⟪y, z⟫`.
  have h₁ := congrArg (· ^ 2) (norm_one_add_inner_gauge hΦ hu hy hz)
  have h₂ := congrArg (· ^ 2) (norm_inner_gauge hΦ hu hsurj hy hz)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
    Complex.add_im, Complex.one_im] at h₁ h₂
  linear_combination (h₁ - h₂) / 2

/-- `g` sends `I • y` to `I` or `-I` times `g y`. -/
private theorem gauge_I_smul {y : H} (hy : ⟪u, y⟫_ℂ = 0) :
    gauge Φ u (I • y) = I • gauge Φ u y ∨ gauge Φ u (I • y) = -(I • gauge Φ u y) := by
  have hIy : ⟪u, I • y⟫_ℂ = 0 := by rw [inner_smul_right, hy, mul_zero]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [gauge_zero hΦ hu]
  obtain ⟨c, hc1, hc⟩ := exists_gauge_eq_smul hΦ hu hsurj hy
  obtain ⟨d, hd1, hd⟩ := exists_gauge_eq_smul hΦ hu hsurj hIy
  rw [rayLift_smul, Complex.norm_I, Complex.ofReal_one, one_smul] at hd
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (hc1.trans_ne one_ne_zero)
  have hl : gauge Φ u (I • y) = (d / c) • gauge Φ u y := by
    rw [hd, hc, smul_smul, div_mul_cancel₀ _ hc0]
  have hnorm : ‖d / c‖ = 1 := by rw [norm_div, hc1, hd1, div_one]
  have hre : (d / c).re = 0 := by
    have h := re_inner_gauge hΦ hu hsurj hIy hy
    rw [hl, inner_smul_left, inner_smul_left, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, norm_gauge hΦ hu hy, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.re_mul_ofReal, Complex.conj_re] at h
    simpa [hy0] using h
  -- A complex number of modulus one with vanishing real part is `I` or `-I`.
  have hI : d / c = I ∨ d / c = -I := by
    have him : (d / c).im * (d / c).im = 1 := by
      have h := congrArg (· ^ 2) hnorm
      simp only [Complex.sq_norm, Complex.normSq_apply, hre] at h
      linarith
    refine (mul_self_eq_one_iff.1 him).imp (fun h ↦ ?_) fun h ↦ ?_ <;>
      exact Complex.ext (by simp [hre]) (by simp [h])
  rcases hI with h | h
  · exact Or.inl (by rw [hl, h])
  · exact Or.inr (by rw [hl, h, neg_smul])

/-- `g` is an isometry of the orthogonal complement of `u`. -/
private theorem isometry_gauge : Isometry fun y : (ℂ ∙ u)ᗮ ↦ gauge Φ u y := by
  refine Isometry.of_dist_eq fun y z ↦ ?_
  have hy := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.property
  have hz := Submodule.mem_orthogonal_singleton_iff_inner_right.1 z.property
  rw [dist_eq_norm, dist_eq_norm, ← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), norm_gauge hΦ hu hy, norm_gauge hΦ hu hz,
    RCLike.re_to_complex, RCLike.re_to_complex, re_inner_gauge hΦ hu hsurj hy hz,
    Submodule.norm_coe, Submodule.norm_coe, Submodule.coe_inner]

end Gauge

/-! ### The inducing operator -/

section Operator

variable {Φ : (ℙ ℂ H) → ℙ ℂ K} {u : H}
  (hΦ : ∀ p q, (Φ p).rayTransitionProbability (Φ q) = p.rayTransitionProbability q)
  (hu : ‖u‖ = 1) (hsurj : Function.Surjective Φ)
include hΦ hu hsurj

/-- The real-linear map `x ↦ g (x - ⟪u, x⟫ • u)`: the isometry `g` of `(ℂ ∙ u)ᗮ` fixes `0`, so it
is real linear since `K` is strictly convex. -/
private def gaugeLinear : H →ₗ[ℝ] K :=
  have := InnerProductSpace.uniformConvexSpace ℂ (F := K)
  (isometry_gauge hΦ hu hsurj).affineIsometryOfStrictConvexSpace.linearIsometry.toLinearMap ∘ₗ
    ((ℂ ∙ u)ᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℝ)

private theorem gaugeLinear_apply (x : H) :
    gaugeLinear hΦ hu hsurj x = gauge Φ u ((ℂ ∙ u)ᗮ.starProjection x) := by
  have := InnerProductSpace.uniformConvexSpace ℂ (F := K)
  have h := (isometry_gauge hΦ hu hsurj).affineIsometryOfStrictConvexSpace.map_vsub
    ((ℂ ∙ u)ᗮ.orthogonalProjectionOnto x) 0
  rw [vsub_eq_sub, sub_zero, vsub_eq_sub, Isometry.affineIsometryOfStrictConvexSpace_apply,
    Isometry.affineIsometryOfStrictConvexSpace_apply, ZeroMemClass.coe_zero, gauge_zero hΦ hu,
    sub_zero] at h
  exact h

private theorem gaugeLinear_I_smul (x : H) :
    gaugeLinear hΦ hu hsurj (I • x) = I • gaugeLinear hΦ hu hsurj x ∨
      gaugeLinear hΦ hu hsurj (I • x) = -(I • gaugeLinear hΦ hu hsurj x) := by
  rw [gaugeLinear_apply, gaugeLinear_apply, map_smul]
  exact gauge_I_smul hΦ hu hsurj
    (Submodule.mem_orthogonal_singleton_iff_inner_right.1 ((ℂ ∙ u)ᗮ.starProjection_apply_mem x))

/-- The inducing operator `x ↦ σ ⟪u, x⟫ • φ u + g (x - ⟪u, x⟫ • u)`. -/
private def wignerOp (σ : ℂ →ₐ[ℝ] ℂ) : H →ₗ[ℝ] K :=
  (σ.toLinearMap.comp ((innerₛₗ ℂ u).restrictScalars ℝ)).smulRight (rayLift Φ u) +
    gaugeLinear hΦ hu hsurj

private theorem wignerOp_apply (σ : ℂ →ₐ[ℝ] ℂ) (x : H) :
    wignerOp hΦ hu hsurj σ x =
      σ ⟪u, x⟫_ℂ • rayLift Φ u + gauge Φ u ((ℂ ∙ u)ᗮ.starProjection x) := by
  simp [wignerOp, gaugeLinear_apply]

variable {σ : ℂ →ₐ[ℝ] ℂ}

private theorem wignerOp_smul
    (hσ : ∀ (c : ℂ) (x : H), gaugeLinear hΦ hu hsurj (c • x) = σ c • gaugeLinear hΦ hu hsurj x)
    (c : ℂ) (x : H) :
    wignerOp hΦ hu hsurj σ (c • x) = σ c • wignerOp hΦ hu hsurj σ x := by
  have h := hσ c x
  rw [gaugeLinear_apply, gaugeLinear_apply] at h
  rw [wignerOp_apply, wignerOp_apply, h, inner_smul_right, map_mul, mul_smul, smul_add]

private theorem norm_wignerOp (x : H) : ‖wignerOp hΦ hu hsurj σ x‖ = ‖x‖ := by
  have hP :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 ((ℂ ∙ u)ᗮ.starProjection_apply_mem x)
  have h₀ : ⟪σ ⟪u, x⟫_ℂ • rayLift Φ u, gauge Φ u ((ℂ ∙ u)ᗮ.starProjection x)⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_gauge hΦ hu hP, mul_zero]
  have h₁ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h₀
  have h₂ := Submodule.norm_sq_eq_add_norm_sq_starProjection x (ℂ ∙ u)
  have hσ (c : ℂ) : ‖σ c‖ = ‖c‖ := by
    rcases Complex.real_algHom_eq_id_or_conj σ with rfl | rfl <;> simp
  rw [norm_smul, hσ, norm_rayLift, hu, mul_one, norm_gauge hΦ hu hP] at h₁
  rw [Submodule.starProjection_unit_singleton ℂ hu, norm_smul, hu, mul_one] at h₂
  rw [wignerOp_apply]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by nlinarith)

/-- The operator sends every vector `x` into the line of `φ x`. -/
private theorem exists_smul_rayLift_eq_wignerOp
    (hσ : ∀ (c : ℂ) (x : H), gaugeLinear hΦ hu hsurj (c • x) = σ c • gaugeLinear hΦ hu hsurj x)
    (x : H) :
    ∃ a : ℂ, a • rayLift Φ x = wignerOp hΦ hu hsurj σ x := by
  set α := ⟪u, x⟫_ℂ with hα_def
  by_cases hα : α = 0
  · have hPx : (ℂ ∙ u)ᗮ.starProjection x = x := Submodule.starProjection_eq_self_iff.2
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hα)
    obtain ⟨c, -, hc⟩ := exists_gauge_eq_smul hΦ hu hsurj hα
    exact ⟨c, by rw [wignerOp_apply, ← hα_def, hα, map_zero, zero_smul, zero_add, hPx, hc]⟩
  set y := α⁻¹ • (ℂ ∙ u)ᗮ.starProjection x
  have hdecomp : α • u + (ℂ ∙ u)ᗮ.starProjection x = x := by
    rw [hα_def, ← Submodule.starProjection_unit_singleton ℂ hu]
    exact Submodule.starProjection_add_starProjection_orthogonal x
  have huy : u + y = α⁻¹ • x := by
    rw [← hdecomp, smul_add, smul_smul, inv_mul_cancel₀ hα, one_smul]
  have hgx : gauge Φ u ((ℂ ∙ u)ᗮ.starProjection x) = σ α • gauge Φ u y := by
    have h := hσ α (α⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ hα, one_smul, gaugeLinear_apply, gaugeLinear_apply,
      map_smul] at h
    exact h
  refine ⟨σ α * (⟪rayLift Φ u, rayLift Φ (u + y)⟫_ℂ)⁻¹ * ‖α⁻¹‖, ?_⟩
  rw [wignerOp_apply, ← hα_def, hgx, ← smul_add, rayLift_add_gauge, huy, rayLift_smul, smul_smul,
    smul_smul]

private theorem mk_wignerOp
    (hσ : ∀ (c : ℂ) (x : H), gaugeLinear hΦ hu hsurj (c • x) = σ c • gaugeLinear hΦ hu hsurj x)
    {x : H} (hx : x ≠ 0) :
    ∃ hU : wignerOp hΦ hu hsurj σ x ≠ 0, mk ℂ _ hU = Φ (mk ℂ x hx) := by
  refine ⟨norm_ne_zero_iff.1 ((norm_wignerOp hΦ hu hsurj x).trans_ne (norm_ne_zero_iff.2 hx)), ?_⟩
  rw [← mk_rayLift Φ hx, mk_eq_mk_iff']
  exact exists_smul_rayLift_eq_wignerOp hΦ hu hsurj hσ x

private theorem surjective_wignerOp
    (hσ : ∀ (c : ℂ) (x : H), gaugeLinear hΦ hu hsurj (c • x) = σ c • gaugeLinear hΦ hu hsurj x) :
    Function.Surjective (wignerOp hΦ hu hsurj σ) := by
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨0, map_zero _⟩
  obtain ⟨p, hp⟩ := hsurj (mk ℂ w hw)
  obtain ⟨hU, hUp⟩ := mk_wignerOp hΦ hu hsurj hσ p.rep_ne_zero
  rw [← mk_rep p, ← hUp, mk_eq_mk_iff'] at hp
  obtain ⟨a, ha⟩ := hp
  have ha0 : a ≠ 0 := left_ne_zero_of_smul (ha ▸ hU)
  refine ⟨σ a⁻¹ • p.rep, ?_⟩
  have hσσ : σ (σ a⁻¹) = a⁻¹ := by
    rcases Complex.real_algHom_eq_id_or_conj σ with rfl | rfl <;> simp
  rw [wignerOp_smul hΦ hu hsurj hσ, hσσ, ← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]

/-- Wigner's theorem, with the operator built from a fixed unit vector `u`. -/
private theorem exists_linearIsometryEquiv_map_eq :
    (∃ U : H ≃ₗᵢ[ℂ] K, ∀ p, Φ p = p.map U.toLinearEquiv.toLinearMap U.injective) ∨
      ∃ U : H ≃ₗᵢ⋆[ℂ] K, ∀ p, Φ p = p.map U.toLinearEquiv.toLinearMap U.injective := by
  obtain ⟨σ, hσ⟩ :=
    (gaugeLinear hΦ hu hsurj).exists_algHom_map_smul_of_map_I_smul (gaugeLinear_I_smul hΦ hu hsurj)
  let L : H →ₗᵢ[ℝ] K := { wignerOp hΦ hu hsurj σ with norm_map' := norm_wignerOp hΦ hu hsurj }
  let e := LinearIsometryEquiv.ofSurjective L (surjective_wignerOp hΦ hu hsurj hσ)
  have he (x : H) : e x = wignerOp hΦ hu hsurj σ x :=
    congrFun (LinearIsometryEquiv.coe_ofSurjective L _) x
  have hmk {x : H} (hx : x ≠ 0) : Φ (mk ℂ x hx) = mk ℂ (e x) (e.map_ne_zero_iff.2 hx) := by
    obtain ⟨hU, hUx⟩ := mk_wignerOp hΦ hu hsurj hσ hx
    rw [← hUx]
    exact (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, by rw [one_smul, he]⟩
  rcases Complex.real_algHom_eq_id_or_conj σ with rfl | rfl
  · refine Or.inl ⟨e.toSemilinearIsometryEquivOfMapSMul fun c x ↦ ?_, fun p ↦ ?_⟩
    · rw [he, he, wignerOp_smul hΦ hu hsurj hσ, AlgHom.id_apply, RingHom.id_apply]
    · induction p using ind with | h x hx =>
      simp only [map_mk, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
        LinearIsometryEquiv.coe_toSemilinearIsometryEquivOfMapSMul]
      exact hmk hx
  · refine Or.inr ⟨e.toSemilinearIsometryEquivOfMapSMul fun c x ↦ ?_, fun p ↦ ?_⟩
    · rw [he, he, wignerOp_smul hΦ hu hsurj hσ, AlgEquiv.coe_toAlgHom, Complex.conjAe_coe]
    · induction p using ind with | h x hx =>
      simp only [map_mk, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
        LinearIsometryEquiv.coe_toSemilinearIsometryEquivOfMapSMul]
      exact hmk hx

end Operator

/-! ### Wigner's theorem -/

/-- **Wigner's theorem**: a surjection between the rays of two complex inner product spaces
preserving the transition probability is the projectivization of a complex-linear or of a
conjugate-linear isometric equivalence. -/
theorem wigner_reconstruction_map {Φ : (ℙ ℂ H) → ℙ ℂ K} (hsurj : Function.Surjective Φ)
    (hΦ : ∀ p q, (Φ p).rayTransitionProbability (Φ q) = p.rayTransitionProbability q) :
    (∃ U : H ≃ₗᵢ[ℂ] K, ∀ p, Φ p = p.map U.toLinearEquiv.toLinearMap U.injective) ∨
      ∃ U : H ≃ₗᵢ⋆[ℂ] K, ∀ p, Φ p = p.map U.toLinearEquiv.toLinearMap U.injective := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · -- Then `H` has no rays, so neither has `K` and both are zero.
    have : Subsingleton K := (subsingleton_or_nontrivial K).resolve_right fun _ ↦ by
      obtain ⟨y, hy⟩ := exists_ne (0 : K)
      obtain ⟨p, -⟩ := hsurj (mk ℂ y hy)
      exact p.rep_ne_zero (Subsingleton.elim _ _)
    exact Or.inl ⟨{ LinearEquiv.ofSubsingleton H K with
      norm_map' := fun x ↦ by rw [Subsingleton.elim x 0, map_zero, norm_zero, norm_zero] },
      fun p ↦ absurd (Subsingleton.elim p.rep 0) p.rep_ne_zero⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact exists_linearIsometryEquiv_map_eq hΦ (norm_smul_inv_norm (𝕜 := ℂ) hx) hsurj

/-- **Wigner's theorem** for the rays of one complex inner product space: a surjection of the rays
preserving the transition probability is the action of a unitary or an antiunitary operator, that
is, of an element of `UA(H)`. -/
theorem wigner_reconstruction {Φ : (ℙ ℂ H) → ℙ ℂ H} (hsurj : Function.Surjective Φ)
    (hΦ : ∀ p q, (Φ p).rayTransitionProbability (Φ q) = p.rayTransitionProbability q) :
    ∃ g : unitaryAntiunitary H, ∀ p, Φ p = g • p := by
  rcases wigner_reconstruction_map hsurj hΦ with ⟨U, hU⟩ | ⟨U, hU⟩
  · exact ⟨unitaryAntiunitary.ofLinearIsometryEquiv H U,
      fun p ↦ (hU p).trans (unitaryAntiunitary.ofLinearIsometryEquiv_smul U p).symm⟩
  · exact ⟨unitaryAntiunitary.ofConjLinearIsometryEquiv H U,
      fun p ↦ (hU p).trans (unitaryAntiunitary.ofConjLinearIsometryEquiv_smul U p).symm⟩

/-- The unitary–antiunitary group preserves the transition probability between rays. -/
@[simp]
theorem unitaryAntiunitary.rayTransitionProbability_smul (g : unitaryAntiunitary H)
    (p q : ℙ ℂ H) : (g • p).rayTransitionProbability (g • q) = p.rayTransitionProbability q := by
  rcases eq_ofLinearIsometryEquiv_or_eq_ofConjLinearIsometryEquiv g with ⟨U, rfl⟩ | ⟨U, rfl⟩
  · rw [ofLinearIsometryEquiv_smul, ofLinearIsometryEquiv_smul]
    exact rayTransitionProbability_map_linearIsometry U.toLinearIsometry p q
  · rw [ofConjLinearIsometryEquiv_smul, ofConjLinearIsometryEquiv_smul]
    exact rayTransitionProbability_map_conjLinearIsometry U.toLinearIsometry p q

namespace ProjectiveUnitaryAntiunitary

/-- The projective unitary–antiunitary group preserves the transition probability between rays. -/
@[simp]
theorem rayTransitionProbability_smul (g : ProjectiveUnitaryAntiunitary H) (p q : ℙ ℂ H) :
    (g • p).rayTransitionProbability (g • q) = p.rayTransitionProbability q := by
  induction g using QuotientGroup.induction_on with | H g =>
  rw [mk_smul, mk_smul, unitaryAntiunitary.rayTransitionProbability_smul]

/-- The image of the projective unitary–antiunitary group in the permutations of the rays is the
group of transition-probability-preserving bijections; the inclusion `⊇` is Wigner's theorem. -/
theorem range_toPermHom : (toPermHom H).range = rayTransitionAut ℂ H := by
  ext Φ
  refine ⟨?_, fun hΦ ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    -- The action of `PUA(H)` is defined by `MulAction.compHom` through `toPermHom H`.
    exact mem_rayTransitionAut_iff.2 (rayTransitionProbability_smul g)
  · obtain ⟨g, hg⟩ := wigner_reconstruction Φ.surjective (mem_rayTransitionAut_iff.1 hΦ)
    exact ⟨g, Equiv.ext fun p ↦ by rw [toPermHom_mk_apply, hg]⟩

/-- In complex dimension at least two, the action on rays identifies the projective
unitary–antiunitary group `PUA(H)` with the group of transition-probability-preserving bijections
of the rays. -/
def mulEquivRayTransitionAut (h : 1 < Module.rank ℂ H) :
    ProjectiveUnitaryAntiunitary H ≃* rayTransitionAut ℂ H :=
  (MonoidHom.ofInjective (toPermHom_injective h)).trans (MulEquiv.subgroupCongr range_toPermHom)

@[simp]
theorem mulEquivRayTransitionAut_apply_apply (h : 1 < Module.rank ℂ H)
    (g : ProjectiveUnitaryAntiunitary H) (p : ℙ ℂ H) :
    (mulEquivRayTransitionAut h g : Equiv.Perm (ℙ ℂ H)) p = g • p := by
  induction g using QuotientGroup.induction_on with | H g =>
  rw [mulEquivRayTransitionAut, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MonoidHom.ofInjective_apply, toPermHom_mk_apply, mk_smul]

@[simp]
theorem mulEquivRayTransitionAut_symm_smul (h : 1 < Module.rank ℂ H) (Φ : rayTransitionAut ℂ H)
    (p : ℙ ℂ H) : (mulEquivRayTransitionAut h).symm Φ • p = (Φ : Equiv.Perm (ℙ ℂ H)) p := by
  rw [← mulEquivRayTransitionAut_apply_apply h, MulEquiv.apply_symm_apply]

end ProjectiveUnitaryAntiunitary

end TauCeti
