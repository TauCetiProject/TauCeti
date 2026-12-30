/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Quaternion
public import TauCeti.Geometry.Lie.MaurerCartan.CartanForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
import TauCeti.Algebra.Quaternion.TripleProduct
import TauCeti.Analysis.InnerProductSpace.Euclidean.VolumeForm
import TauCeti.Geometry.Lie.MaurerCartan.CartanForm.Trace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Volume.Form

/-!
# The Cartan form on the three-sphere of unit quaternions

Let `j : ℍ → 𝔸` be a homomorphism from the real quaternions to a normed algebra, such as their
representation by complex `2 × 2` matrices, and let `τ` be a trace on `𝔸`. Let `ρ : G → 𝔸` be a
smooth homomorphism from a Lie group and `Φ : S³ → G` a smooth map with `ρ(Φ(x)) = j(x)`, where a
point `x` of the unit sphere of `ℝ⁴` is read as a quaternion
(`Quaternion.linearIsometryEquivTuple`). For the invariant polynomial
`f(X, Y) = τ(dρ₁ X * dρ₁ Y)`, this file computes the pullback of the Cartan form
(`TauCeti.Lie.cartanForm`),

`Φ^* ω_f = -2 τ(1) vol(x, ·, ·, ·)`,

a multiple of the volume form of the round sphere for the standard orientation of `ℝ⁴`
(`TauCeti.Lie.mpullback_cartanForm_eq_smul_sphereVolumeForm`). As `S³` has volume `2π²`, its
integral over `S³` is `-4 τ(1) π²`
(`TauCeti.Lie.integralTopForm_mpullback_cartanForm_sphere`).

At `x`, the form `Φ^* ω_f` is `τ(R(u) (R(v) R(w) - R(w) R(v)))` with `R = d(ρ ∘ Φ) (ρ ∘ Φ)⁻¹`. If
`q` is the quaternion of `x` and `a₀`, `a₁`, `a₂` are those of three tangent vectors, then `R` takes
the values `j(aᵢ * star q)`. A trace vanishes on commutators, so `τ(j p) = τ(1) Re p`, and the
computation is the identity `Quaternion.re_mul_star_mul_sub`.

## References

* S.-J. Oh, D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604 (the Cartan form `T_f(-θ_R)`).
-/

public section

noncomputable section

open Manifold Metric Module
open scoped ContDiff Quaternion

namespace TauCeti.Lie

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

open Quaternion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  {β : E →L[ℝ] E →L[ℝ] E} (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
  {ρ : G →* 𝔸} (hρ : ContMDiff I 𝓘(ℝ, 𝔸) 2 ρ) {τ : 𝔸 →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
  {j : ℍ[ℝ] →ₐ[ℝ] 𝔸}
  {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → G} (hΦ : ContMDiff (𝓡 3) I ∞ Φ)
  (hρΦ : ∀ x, ρ (Φ x) = j (linearIsometryEquivTuple.symm x))

omit [CompleteSpace 𝔸] in
include hτ in
/-- A trace on an algebra that represents the quaternions is `τ(1)` times the real part, since the
imaginary quaternions are commutators. -/
private theorem apply_algHom_eq_mul_re (p : ℍ[ℝ]) : τ (j p) = τ 1 * p.re := by
  -- `p` is its real part plus the commutators `[i, k] = -2j`, `[i, j] = 2k` and `[j, k] = 2i`.
  have hp : p = p.re • (1 : ℍ[ℝ]) +
      ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, p.imK / 2, -p.imJ / 2⟩ -
        ⟨0, 0, p.imK / 2, -p.imJ / 2⟩ * ⟨0, 1, 0, 0⟩) +
      ((⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 0, p.imI / 2⟩ -
        ⟨0, 0, 0, p.imI / 2⟩ * ⟨0, 0, 1, 0⟩) := by
    ext <;> simp
    ring
  rw [hp]
  simp only [map_add, map_sub, map_mul, map_smul, map_one]
  rw [hτ (j ⟨0, 1, 0, 0⟩), hτ (j ⟨0, 0, 1, 0⟩)]
  simp [mul_comm]

include hβ hρ hρΦ

/-- **The Cartan form on the sphere of unit quaternions**: if `Φ : S³ → G` represents the unit
quaternions, `ρ(Φ(x)) = j(x)`, then the pullback along `Φ` of the Cartan form of
`f(X, Y) = τ(dρ₁ X * dρ₁ Y)` is `-2 τ(1) vol(x, ·, ·, ·)`, for the volume form of the unit sphere of
`ℝ⁴` with its standard orientation. -/
theorem mpullback_cartanForm_eq_smul_sphereVolumeForm :
    SmoothForm.mpullback Φ hΦ
        (cartanForm (k := 1) β (traceInvariantPolynomial (I := I) ρ τ hτ 2)) =
      (-(2 * τ 1)) • (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.sphereVolumeForm := by
  refine SmoothBundleForm.ext fun x z ↦ ?_
  -- The quaternions of the point `x` and of the tangent vectors.
  let q : ℍ[ℝ] := linearIsometryEquivTuple.symm x
  let a (i : Fin 3) : ℍ[ℝ] := linearIsometryEquivTuple.symm
    (mvfderiv (𝓡 3) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x
      (z i))
  have hq : normSq q = 1 := by
    rw [normSq_eq_norm_mul_self, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere, one_mul]
  have hinv : ρ (Φ x)⁻¹ = j (star q) := by
    have h₁ : ρ (Φ x) * ρ (Φ x)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have h₂ : j (star q) * ρ (Φ x) = 1 := by
      rw [hρΦ, ← map_mul, star_mul_self, hq, coe_one, map_one]
    exact (left_inv_eq_right_inv h₂ h₁).symm
  -- The derivative of `ρ ∘ Φ`, the restriction to the sphere of a linear map.
  let T : EuclideanSpace ℝ (Fin 4) →L[ℝ] 𝔸 := LinearMap.toContinuousLinearMap
    (j.toLinearMap ∘ₗ linearIsometryEquivTuple.symm.toLinearEquiv.toLinearMap)
  have hT (v : EuclideanSpace ℝ (Fin 4)) : T v = j (linearIsometryEquivTuple.symm v) := by
    simp [T, -linearIsometryEquivTuple_symm_apply]
  have hR (i : Fin 3) : mvfderiv (𝓡 3) (ρ ∘ Φ) x (z i) * ρ (Φ x)⁻¹ = j (a i * star q) := by
    have hTΦ : ρ ∘ Φ = T ∘ ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) :=
      funext fun y ↦ (hρΦ y).trans (hT y).symm
    rw [hinv, map_mul, hTΦ, T.mvfderiv_comp_apply
      (contMDiff_coe_sphere.mdifferentiableAt two_ne_zero), hT]
  -- The volume form is the determinant of the coordinates of the four quaternions.
  have hvol : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.sphereVolumeForm.val x z =
      Matrix.det !![q.re, q.imI, q.imJ, q.imK;
        (a 0).re, (a 0).imI, (a 0).imJ, (a 0).imK; (a 1).re, (a 1).imI, (a 1).imJ, (a 1).imK;
        (a 2).re, (a 2).imI, (a 2).imJ, (a 2).imK] := by
    rw [Orientation.sphereVolumeForm_apply]
    refine (EuclideanSpace.volumeForm_basisFun_orientation _).trans (congrArg _ ?_)
    -- The components of `linearIsometryEquivTuple.symm v` are the coordinates of `v`.
    ext i j
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · fin_cases j <;> simp [q]
    · simp only [Matrix.of_apply, Fin.cons_succ]
      fin_cases i <;> fin_cases j <;> simp [a]
  have hz : z = ![z 0, z 1, z 2] := (FinVec.etaExpand_eq z).symm
  have h := mpullback_cartanForm_traceInvariantPolynomial_apply hβ hρ τ hτ hΦ x (z 0) (z 1) (z 2)
  rw [← hz] at h
  refine h.trans ?_
  rw [Submodule.coe_smul, Pi.smul_apply, _root_.smul_apply, hvol, hR, hR, hR, ← map_mul,
    ← map_mul, ← map_sub, ← map_mul, apply_algHom_eq_mul_re hτ, re_mul_star_mul_sub, hq,
    smul_eq_mul]
  ring

/-- **The integral of the Cartan form over the sphere of unit quaternions**: if `Φ : S³ → G`
represents the unit quaternions, `ρ(Φ(x)) = j(x)`, then the Cartan form of
`f(X, Y) = τ(dρ₁ X * dρ₁ Y)` has `∫_{S³} Φ^* ω_f = -4 τ(1) π²`, where `S³` carries the
outward-normal orientation of the standard orientation of `ℝ⁴`. -/
theorem integralTopForm_mpullback_cartanForm_sphere :
    integralTopForm (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.sphereOrientation
        (SmoothForm.mpullback Φ hΦ
          (cartanForm (k := 1) β (traceInvariantPolynomial (I := I) ρ τ hτ 2))).val =
      -(4 * τ 1 * Real.pi ^ 2) := by
  rw [mpullback_cartanForm_eq_smul_sphereVolumeForm hβ hρ hτ hΦ hρΦ, Submodule.coe_smul,
    integralTopForm_smul, Orientation.integralTopForm_sphereOrientation_sphereVolumeForm,
    roundSphereVolume_three]
  ring

end TauCeti.Lie
