/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

/-!
# Parallel transport around a spherical triangle

Let `p, q` be orthogonal unit vectors and let `a` be an ambient vector orthogonal to both. Along
the great circle `t ↦ cos t p + sin t q`, the gradient of the height function `x ↦ ⟪a, x⟫` is the
tangent field whose ambient image is the constant `a`. Its covariant derivative vanishes by
the sphere height Hessian formula (`TauCeti.alongCurve_mgradient_inner_coe_sphere`).

This computes parallel transport around the spherical triangle with vertices three orthonormal
vectors `p, q, r` and three right angles
(`TauCeti.exists_parallel_sphereGreatCircle_of_orthonormal`). Along the edge from `p` to `q`
the vector `r` is transported to itself; along the edge from `q` to `r` the transported vector
is the velocity of the edge, which turns `r` into `-q`; along the edge from `r` back to `p` the
vector `-q` is transported to itself. The transport around the triangle takes the tangent
vector `r` at `p` to the orthogonal vector `-q`. This exhibits path dependence of parallel
transport and explains the choice of a radial geodesic when defining a frame by transport in
a normal neighbourhood.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 4, parallel
  transport on the round sphere.
-/

public section

open Bundle CovariantDerivative Metric Module Set
open scoped ContDiff InnerProductSpace Manifold Real

noncomputable section

namespace TauCeti

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- The height gradient defines a smooth tangent field along every smooth sphere curve. -/
theorem contMDiff_mgradient_inner_coe_sphere_comp (a : E) {γ : ℝ → sphere (0 : E) 1}
    (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ) :
    ContMDiff 𝓘(ℝ) (𝓡 n).tangent ∞
      (fun s ↦ (⟨γ s, mgradient (𝓡 n) (fun x : sphere (0 : E) 1 ↦ ⟪a, x⟫_ℝ) (γ s)⟩ :
        TangentBundle (𝓡 n) (sphere (0 : E) 1))) :=
  (Manifold.contMDiff_mgradient_infty ((contMDiff_inner_coe_sphere a).of_le le_top)).comp hγ

/-- Along a differentiable sphere curve, the covariant derivative of the height gradient is
its velocity multiplied by the negative height. -/
theorem alongCurve_mgradient_inner_coe_sphere (a : E) {γ : ℝ → sphere (0 : E) 1} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 n) γ t) :
    alongCurve (leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)) γ
      (fun s ↦ mgradient (𝓡 n) (fun x : sphere (0 : E) 1 ↦ ⟪a, x⟫_ℝ) (γ s)) t =
      (-⟪a, γ t⟫_ℝ) • curveVelocity (𝓡 n) γ t := by
  have hX := Manifold.mdifferentiableAt_mgradient (I := 𝓡 n) (x := γ t)
    ((contMDiff_inner_coe_sphere a).of_le le_top |>.contMDiffAt)
  rw [alongCurve_pullback _ _ _ (hasMFDerivAt_curveVelocity hγ) hX]
  exact Manifold.leviCivitaConnection_mgradient_of_hessian_eq_mul_inner
    (hessian_inner_coe_sphere a _) _

private theorem inner_coe_sphereGreatCircle_eq_zero
    (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), q⟫_ℝ = 0)
    (a : E) (hap : ⟪a, p⟫_ℝ = 0) (haq : ⟪a, q⟫_ℝ = 0) (t : ℝ) :
    ⟪a, sphereGreatCircle p q hpq t⟫_ℝ = 0 := by
  simp [coe_sphereGreatCircle, inner_add_right, real_inner_smul_right, hap, haq]

/-- The included height gradient of a vector perpendicular to a great circle has the constant
ambient value of that vector. -/
theorem mvfderiv_coe_mgradient_inner_coe_sphereGreatCircle
    (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), q⟫_ℝ = 0)
    (a : E) (hap : ⟪a, p⟫_ℝ = 0) (haq : ⟪a, q⟫_ℝ = 0) (t : ℝ) :
    mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (sphereGreatCircle p q hpq t)
      (mgradient (𝓡 n) (fun x : sphere (0 : E) 1 ↦ ⟪a, x⟫_ℝ) _) = a := by
  rw [mvfderiv_coe_mgradient_inner_coe_sphere,
    inner_coe_sphereGreatCircle_eq_zero p q hpq a hap haq t, zero_smul, sub_zero]

/-- The height gradient of a vector perpendicular to a great circle is parallel along it. -/
theorem alongCurve_mgradient_inner_coe_sphereGreatCircle_eq_zero
    (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), q⟫_ℝ = 0)
    (a : E) (hap : ⟪a, p⟫_ℝ = 0) (haq : ⟪a, q⟫_ℝ = 0) (t : ℝ) :
    alongCurve (leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)) (sphereGreatCircle p q hpq)
      (fun s ↦ mgradient (𝓡 n) (fun x : sphere (0 : E) 1 ↦ ⟪a, x⟫_ℝ)
        (sphereGreatCircle p q hpq s)) t = 0 := by
  rw [alongCurve_mgradient_inner_coe_sphere a
    ((contMDiff_sphereGreatCircle p q hpq).mdifferentiable (by simp) t),
    inner_coe_sphereGreatCircle_eq_zero p q hpq a hap haq t, neg_zero, zero_smul]

/-- **Parallel transport around a spherical triangle with three right angles.** For orthonormal
`p, q, r ∈ Sⁿ`, let `γ₁, γ₂, γ₃` be the great-circle edges from `p` to `q`, from `q` to `r` and
from `r` to `p`, each parametrized by `[0, π / 2]`. There are smooth parallel fields `P₁, P₂, P₃`
along them, read in the ambient space through the differential of the inclusion, with `P₁` going
from `r` to `r`, `P₂` from `r` to `-q`, and `P₃` from `-q` to `-q`. So the transport around the
triangle takes the tangent vector `r` at `p` to the orthogonal vector `-q`. -/
theorem exists_parallel_sphereGreatCircle_of_orthonormal
    (p q r : sphere (0 : E) 1) (hpq : ⟪(p : E), q⟫_ℝ = 0) (hqr : ⟪(q : E), r⟫_ℝ = 0)
    (hrp : ⟪(r : E), p⟫_ℝ = 0) :
    let γ₁ := sphereGreatCircle p q hpq
    let γ₂ := sphereGreatCircle q r hqr
    let γ₃ := sphereGreatCircle r p hrp
    let ι : sphere (0 : E) 1 → E := (↑)
    ∃ (P₁ : ∀ t, TangentSpace (𝓡 n) (γ₁ t)) (P₂ : ∀ t, TangentSpace (𝓡 n) (γ₂ t))
      (P₃ : ∀ t, TangentSpace (𝓡 n) (γ₃ t)),
      (∀ t, ContMDiffAt 𝓘(ℝ) (𝓡 n).tangent ∞ (fun s ↦ (⟨γ₁ s, P₁ s⟩ : TangentBundle (𝓡 n) _)) t ∧
        alongCurve (leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)) γ₁ P₁ t = 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) (𝓡 n).tangent ∞ (fun s ↦ (⟨γ₂ s, P₂ s⟩ : TangentBundle (𝓡 n) _)) t ∧
        alongCurve (leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)) γ₂ P₂ t = 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) (𝓡 n).tangent ∞ (fun s ↦ (⟨γ₃ s, P₃ s⟩ : TangentBundle (𝓡 n) _)) t ∧
        alongCurve (leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)) γ₃ P₃ t = 0) ∧
      mvfderiv (𝓡 n) ι (γ₁ 0) (P₁ 0) = r ∧ mvfderiv (𝓡 n) ι (γ₁ (π / 2)) (P₁ (π / 2)) = r ∧
      mvfderiv (𝓡 n) ι (γ₂ 0) (P₂ 0) = r ∧ mvfderiv (𝓡 n) ι (γ₂ (π / 2)) (P₂ (π / 2)) = -q ∧
      mvfderiv (𝓡 n) ι (γ₃ 0) (P₃ 0) = -q ∧
      mvfderiv (𝓡 n) ι (γ₃ (π / 2)) (P₃ (π / 2)) = -q := by
  intro γ₁ γ₂ γ₃ ι
  have hrq : ⟪(r : E), q⟫_ℝ = 0 := by rw [real_inner_comm]; exact hqr
  have hnegqr : ⟪-(q : E), r⟫_ℝ = 0 := by simp [hqr]
  have hnegqp : ⟪-(q : E), p⟫_ℝ = 0 := by
    rw [inner_neg_left, real_inner_comm, hpq, neg_zero]
  refine ⟨fun t ↦ mgradient (𝓡 n) (fun x : sphere (0 : E) 1 ↦ ⟪(r : E), x⟫_ℝ) (γ₁ t),
    curveVelocity (𝓡 n) γ₂,
    fun t ↦ mgradient (𝓡 n) (fun x : sphere (0 : E) 1 ↦ ⟪-(q : E), x⟫_ℝ) (γ₃ t),
    fun t ↦ ⟨contMDiff_mgradient_inner_coe_sphere_comp (r : E)
      ((contMDiff_sphereGreatCircle p q hpq).of_le le_top) t,
      alongCurve_mgradient_inner_coe_sphereGreatCircle_eq_zero p q hpq (r : E) hrp hrq t⟩,
    (isGeodesicCurve_sphereGreatCircle q r hqr).contMDiffAt_curveVelocity_and_alongCurve_eq_zero,
    fun t ↦ ⟨contMDiff_mgradient_inner_coe_sphere_comp (-(q : E))
      ((contMDiff_sphereGreatCircle r p hrp).of_le le_top) t,
      alongCurve_mgradient_inner_coe_sphereGreatCircle_eq_zero r p hrp (-(q : E)) hnegqr hnegqp t⟩,
    mvfderiv_coe_mgradient_inner_coe_sphereGreatCircle p q hpq r hrp hrq 0,
    mvfderiv_coe_mgradient_inner_coe_sphereGreatCircle p q hpq r hrp hrq _, ?_, ?_,
    mvfderiv_coe_mgradient_inner_coe_sphereGreatCircle r p hrp _ hnegqr hnegqp 0,
    mvfderiv_coe_mgradient_inner_coe_sphereGreatCircle r p hrp _ hnegqr hnegqp _⟩
  · simpa using mvfderiv_coe_curveVelocity_sphereGreatCircle q r hqr 0
  · simpa using mvfderiv_coe_curveVelocity_sphereGreatCircle q r hqr (π / 2)

end TauCeti
