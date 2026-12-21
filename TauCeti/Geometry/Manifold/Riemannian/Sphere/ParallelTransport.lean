/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Immersion

/-!
# Parallel transport around a spherical triangle

Let `p, q` be orthogonal unit vectors and let `a` be an ambient vector orthogonal to both. Along
the great circle `t ↦ cos t p + sin t q`, the gradient of the height function `x ↦ ⟪a, x⟫` is the
tangent field whose ambient image is the constant `a`, so by the Gauss formula it is parallel
(`TauCeti.alongCurve_mgradient_sphereGreatCircle_eq_zero`).

This computes parallel transport around the spherical triangle with vertices three orthonormal
vectors `p, q, r` and three right angles
(`TauCeti.sphereGreatCircle_rightTriangle_parallelTransport`). Along the edge from `p` to `q`
the vector `r` is transported to itself; along the edge from `q` to `r` the transported vector
is the velocity of the edge, which turns `r` into `-q`; along the edge from `r` back to `p` the
vector `-q` is transported to itself. So the transport around the triangle takes `r` to `-q`, a
rotation by `π / 2` of the tangent plane at `p`: parallel transport along a closed path need not
be the identity, unlike the transport along a single geodesic that defines radial frames.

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

/-- Height gradients give smooth tangent fields along great circles. -/
private theorem contMDiff_mgradient_sphereGreatCircle
    (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), q⟫_ℝ = 0) (a : E) :
    ContMDiff 𝓘(ℝ) (𝓡 n).tangent ∞
      (fun s ↦ (TotalSpace.mk' (EuclideanSpace ℝ (Fin n))
        (sphereGreatCircle p q hpq s)
        (mgradient (𝓡 n)
          (fun x : sphere (0 : E) 1 ↦ ⟪a, x⟫_ℝ)
          (sphereGreatCircle p q hpq s)) :
        TangentBundle (𝓡 n) (sphere (0 : E) 1))) := by
  have hheight : ContMDiff (𝓡 n) 𝓘(ℝ) ∞
      (fun x : sphere (0 : E) 1 ↦ ⟪a, x⟫_ℝ) :=
    (innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere
  exact (Manifold.contMDiff_mgradient hheight).comp
    ((contMDiff_sphereGreatCircle p q hpq).of_le le_top)

/-- An ambient vector perpendicular to a great circle restricts to a parallel tangent field. -/
theorem alongCurve_mgradient_sphereGreatCircle_eq_zero
    (p q : sphere (0 : E) 1) (hpq : ⟪(p : E), q⟫_ℝ = 0)
    (a : E) (hap : ⟪a, p⟫_ℝ = 0) (haq : ⟪a, q⟫_ℝ = 0)
    (t : ℝ) :
    alongCurve (leviCivitaConnection (𝓡 n) (sphere (0 : E) 1))
      (sphereGreatCircle p q hpq)
      (fun s ↦ mgradient (𝓡 n)
        (fun x : sphere (0 : E) 1 ↦ ⟪a, x⟫_ℝ)
        (sphereGreatCircle p q hpq s)) t = 0 := by
  let γ := sphereGreatCircle p q hpq
  let V : ∀ s, TangentSpace (𝓡 n) (γ s) :=
    fun s ↦ mgradient (𝓡 n)
      (fun x : sphere (0 : E) 1 ↦ ⟪a, x⟫_ℝ) (γ s)
  have hV : ContMDiff 𝓘(ℝ) (𝓡 n).tangent ∞
      (fun s ↦ (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (γ s) (V s) :
        TangentBundle (𝓡 n) (sphere (0 : E) 1))) :=
    contMDiff_mgradient_sphereGreatCircle p q hpq a
  have hcoord : DifferentiableAt ℝ (sectionCoord ℝ (F := EuclideanSpace ℝ (Fin n))
      γ V (γ t)) t :=
    differentiableAt_sectionCoord γ V (hV.mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt _ _ (γ t))
  have ha (s : ℝ) : ⟪a, γ s⟫_ℝ = 0 := by
    simp only [γ, coe_sphereGreatCircle, inner_add_right, real_inner_smul_right, hap,
      haq, mul_zero, add_zero]
  have hco (s : ℝ) :
      mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (γ s) (V s) = a := by
    rw [mvfderiv_coe_mgradient_inner_coe_sphere, ha, zero_smul, sub_zero]
  have hderiv : HasDerivAt
      (fun s ↦ mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (γ s) (V s))
      0 t := by
    simpa only [hco] using hasDerivAt_const t a
  apply ext_inner_right ℝ
  intro w
  rw [(isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 n)).inner_alongCurve_eq_inner
    contMDiff_coe_sphere.contMDiffAt inner_tangentSpace_sphere
    ((contMDiff_sphereGreatCircle p q hpq).mdifferentiable (by simp) t)
    hcoord hderiv, inner_zero_left, inner_zero_left]

/-- **Parallel transport around a spherical triangle with three right angles.** For orthonormal
`p, q, r ∈ Sⁿ`, let `γ₁, γ₂, γ₃` be the great-circle edges from `p` to `q`, from `q` to `r` and
from `r` to `p`, each parametrized by `[0, π / 2]`. There are smooth parallel fields `P₁, P₂, P₃`
along them, read in the ambient space through the differential of the inclusion, with `P₁` going
from `r` to `r`, `P₂` from `r` to `-q`, and `P₃` from `-q` to `-q`. So the transport around the
triangle takes the tangent vector `r` at `p` to the orthogonal vector `-q`. -/
theorem sphereGreatCircle_rightTriangle_parallelTransport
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
  have hco (p' q' : sphere (0 : E) 1) (h : ⟪(p' : E), q'⟫_ℝ = 0) (a : E)
      (hap : ⟪a, p'⟫_ℝ = 0) (haq : ⟪a, q'⟫_ℝ = 0) (t : ℝ) :
      mvfderiv (𝓡 n) ι (sphereGreatCircle p' q' h t)
        (mgradient (𝓡 n) (fun x : sphere (0 : E) 1 ↦ ⟪a, x⟫_ℝ) _) = a := by
    rw [mvfderiv_coe_mgradient_inner_coe_sphere]
    simp [coe_sphereGreatCircle, inner_add_right, real_inner_smul_right, hap, haq]
  refine ⟨fun t ↦ mgradient (𝓡 n) (fun x : sphere (0 : E) 1 ↦ ⟪(r : E), x⟫_ℝ) (γ₁ t),
    curveVelocity (𝓡 n) γ₂,
    fun t ↦ mgradient (𝓡 n) (fun x : sphere (0 : E) 1 ↦ ⟪-(q : E), x⟫_ℝ) (γ₃ t),
    fun t ↦ ⟨contMDiff_mgradient_sphereGreatCircle p q hpq (r : E) t,
      alongCurve_mgradient_sphereGreatCircle_eq_zero p q hpq (r : E) hrp hrq t⟩,
    (isGeodesicCurve_sphereGreatCircle q r hqr).contMDiffAt_curveVelocity_and_alongCurve_eq_zero,
    fun t ↦ ⟨contMDiff_mgradient_sphereGreatCircle r p hrp (-(q : E)) t,
      alongCurve_mgradient_sphereGreatCircle_eq_zero r p hrp (-(q : E)) hnegqr hnegqp t⟩,
    hco p q hpq r hrp hrq 0, hco p q hpq r hrp hrq _, ?_, ?_,
    hco r p hrp _ hnegqr hnegqp 0, hco r p hrp _ hnegqr hnegqp _⟩
  · simpa using mvfderiv_coe_curveVelocity_sphereGreatCircle q r hqr 0
  · simpa using mvfderiv_coe_curveVelocity_sphereGreatCircle q r hqr (π / 2)

end TauCeti
