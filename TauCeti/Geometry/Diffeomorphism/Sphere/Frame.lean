/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Diffeomorphism.Sphere
public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Manifold.Instances.Sphere.Frame
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Analysis.InnerProductSpace.Normalize
import TauCeti.Analysis.InnerProductSpace.Radial.Stretch
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The frame of a diffeomorphism of a sphere

The frame `TauCeti.sphereFrame p f` of a self-map `f` of the unit sphere `Sⁿ ⊆ ℝⁿ⁺¹` at a point `p`
is defined in `TauCeti.Geometry.Manifold.Instances.Sphere.Frame`. This file specializes its general
properties to the group `Diff(Sⁿ)` of `C^m` diffeomorphisms, `1 ≤ m`, with its weak Whitney
topology, and computes how the frame changes under the radial projections
`ContinuousLinearEquiv.unitSphereNormalizeDiffeomorph` of linear automorphisms of `ℝⁿ⁺¹`.

## Main results

* `TauCeti.linearIndependent_sphereFrame_diffeomorph`: the frame of a diffeomorphism is a basis.
* `TauCeti.continuous_sphereFrame_diffeomorph`: the frame depends continuously on the
  diffeomorphism.
* `TauCeti.sphereFrame_unitSphereNormalizeDiffeomorph_comp`: postcomposing a map `f` with the
  radial projection of a linear automorphism `e` applies `e` to its frame, when `e (f p)` is a unit
  vector orthogonal to the images under `e` of the derivative vectors of the frame.
-/

public section

open Metric
open scoped Manifold ContDiff EuclideanSpace InnerProductSpace TauCeti.ManifoldWeakWhitney
  TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

variable {n : ℕ} {m : ℕ∞ω} (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- The frame of a `C^m` diffeomorphism of the sphere, `1 ≤ m`, is linearly independent. -/
theorem linearIndependent_sphereFrame_diffeomorph (hm : 1 ≤ m)
    (f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m) :
    LinearIndependent ℝ (sphereFrame p f) :=
  linearIndependent_sphereFrame p (f.isInvertible_mfderiv (zero_lt_one.trans_le hm).ne').injective

/-- The frame at `p` of a `C^m` diffeomorphism of the sphere, `1 ≤ m`, depends continuously on the
diffeomorphism for the weak Whitney topology. -/
theorem continuous_sphereFrame_diffeomorph (hm : 1 ≤ m) :
    Continuous fun f : Diff (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) m ↦
      sphereFrame p f :=
  (continuous_sphereFrame p hm).comp Diffeomorph.continuous_toContMDiffMap

/-- Postcomposing a self-map `f` of the sphere `Sⁿ ⊆ ℝⁿ⁺¹`, differentiable at `p`, with the radial
projection of a continuous linear automorphism `e` of `ℝⁿ⁺¹` applies `e` to every vector of the
frame of `f`, provided `e` keeps `f p` a unit vector and keeps the images of the derivative vectors
of the frame orthogonal to it. This generalizes `TauCeti.sphereFrame_unitSphereEquiv_comp`, the
case of a linear isometry. -/
theorem sphereFrame_unitSphereNormalizeDiffeomorph_comp
    (e : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hf : MDifferentiableAt (𝓡 n) (𝓡 n) f p) (hnorm : ‖e (f p)‖ = 1)
    (horth : ∀ k : Fin n, ⟪e (f p), e (sphereFrame p f k.succ)⟫_ℝ = 0) :
    sphereFrame p (e.unitSphereNormalizeDiffeomorph (n := n) (k := n) m ∘ f) =
      e ∘ sphereFrame p f := by
  set ψ := e.unitSphereNormalizeDiffeomorph (n := n) (k := n) m
  have hψp : (ψ (f p) : EuclideanSpace ℝ (Fin (n + 1))) = e (f p) := by
    rw [ContinuousLinearEquiv.coe_unitSphereNormalizeDiffeomorph_apply,
      NormedSpace.normalize_eq_self_of_norm_eq_one hnorm]
  refine funext fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j
  · rw [sphereFrame_zero, Function.comp_apply, hψp, Function.comp_apply, sphereFrame_zero]
  -- The frame vector of `ψ ∘ f` is the derivative of the normalisation at the unit vector
  -- `e (f p)` applied to `e` of the frame vector of `f`, which is orthogonal to `e (f p)`.
  have hg : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (fun x ↦ (f x : EuclideanSpace ℝ (Fin (n + 1)))) p :=
    (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero).comp p hf
  have hne : e (f p) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hN : DifferentiableAt ℝ NormedSpace.normalize (e (f p)) :=
    (NormedSpace.contDiffAt_normalize (n := 1) hne).differentiableAt one_ne_zero
  have hfun : (fun x ↦ ((ψ ∘ f) x : EuclideanSpace ℝ (Fin (n + 1)))) =
      (NormedSpace.normalize ∘ e) ∘ fun x ↦ (f x : EuclideanSpace ℝ (Fin (n + 1))) :=
    funext fun x ↦ e.coe_unitSphereNormalizeDiffeomorph_apply (n := n) (k := n) (m := m) (f x)
  have hchain : sphereFrame p (ψ ∘ f) k.succ =
      fderiv ℝ (NormedSpace.normalize ∘ e) (f p : _) (sphereFrame p f k.succ) := by
    rw [sphereFrame_succ, hfun, sphereFrame_succ]
    exact mvfderiv_comp_apply_of_differentiableAt
      (g := fun x ↦ (f x : EuclideanSpace ℝ (Fin (n + 1)))) (hN.comp _ e.differentiableAt) hg _
  -- The derivative of the normalisation at the unit vector `e (f p)` fixes the vectors orthogonal
  -- to it, since normalisation is the radial stretch with exponent `-1`.
  have hfix (w : EuclideanSpace ℝ (Fin (n + 1))) (hw : ⟪e (f p), w⟫_ℝ = 0) :
      fderiv ℝ NormedSpace.normalize (e (f p)) w = w := by
    have hstretch : (NormedSpace.normalize : EuclideanSpace ℝ (Fin (n + 1)) → _) =
        fun y ↦ ‖y‖ ^ ((0 : ℝ) - 1) • y :=
      funext fun y ↦ by rw [zero_sub, Real.rpow_neg_one, NormedSpace.normalize]
    rw [hstretch, fderiv_norm_rpow_smul_self_apply_of_inner_eq_zero 0 hne hw, hnorm,
      Real.one_rpow, one_smul]
  rw [hchain, fderiv_comp _ hN e.differentiableAt]
  simpa [e.fderiv] using hfix _ (horth k)

end TauCeti
