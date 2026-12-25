/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path.Convergence

/-!
# Line integrals along integral curves

Let `R` be a vector field on a manifold `M` and `φ` a real `1`-form with `φ(R) = 1` along an
integral curve `γ` of `R`. Then the line integral of `φ` along `γ` is the elapsed time. More
generally, the reparametrized curve `t ↦ γ (T t)` has velocity `T R`, so its line integral over
`a..b` is `T (b - a)` (`TauCeti.pathIntegral_comp_const_mul_of_isMIntegralCurve`). By continuity of
line integrals under `C¹` convergence, the line integrals along curves converging in `C¹` to
`t ↦ γ (T t)` tend to `T (b - a)`
(`TauCeti.IsSmoothForm.tendsto_pathIntegral_of_isMIntegralCurve`).

The main example is a contact form, or the one-form of a stable Hamiltonian structure, with its Reeb
or characteristic vector field. There the line integral is the action, and the second result
computes the limit of the actions of loops converging to a closed orbit of period `T`.
-/

public section

open Filter Set
open scoped Manifold Topology Interval

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {φ : RoughForm I M ℝ 1} {γ : ℝ → M} {R : (x : M) → TangentSpace I x}

/-- If `γ` is an integral curve of a vector field `R` with `φ(R) = 1` along `γ`, then the line
integral of `φ` along `t ↦ γ (T t)` over `a..b` is `T (b - a)`. -/
theorem pathIntegral_comp_const_mul_of_isMIntegralCurve (hγ : IsMIntegralCurve γ R)
    (hR : ∀ t, φ (γ t) ![R (γ t)] = 1) (T a b : ℝ) :
    pathIntegral φ (fun t ↦ γ (T * t)) a b = T * (b - a) := by
  have hγT : IsMIntegralCurve (fun t ↦ γ (T * t)) (T • R) := by
    simpa only [Function.comp_def, mul_comm _ T] using hγ.comp_mul T
  have hvel (t : ℝ) : Manifold.curveVelocity I (fun t ↦ γ (T * t)) t = T • R (γ (T * t)) :=
    (Manifold.isMIntegralCurve_iff_curveVelocity_eq.1 hγT t).2
  have hint (t : ℝ) : φ (γ (T * t)) (fun _ ↦
      Manifold.curveVelocity I (fun t ↦ γ (T * t)) t) = T := by
    have h := (φ (γ (T * t))).map_smul_univ (fun _ ↦ T) ![R (γ (T * t))]
    rw [hR] at h
    simpa [hvel, Matrix.vec_single_eq_const] using h
  rw [pathIntegral_def]
  simp_rw [hint]
  simp [mul_comm]

/-- **Line integrals along curves converging to an integral curve.** Let `φ` be a continuous
`1`-form and `γ` an integral curve of a vector field `R` with `φ(R) = 1` along `γ`. If the curves
`c i` are eventually `C¹` and converge in `C¹` on `[a, b]` to `t ↦ γ (T t)`, in the sense that their
points and velocities converge in the tangent bundle, then the line integrals of `φ` along `c i`
over `a..b` tend to `T (b - a)`. -/
theorem IsSmoothForm.tendsto_pathIntegral_of_isMIntegralCurve [IsManifold I 1 M]
    (hφ : IsSmoothForm I 0 φ) (hγ : IsMIntegralCurve γ R) (hR : ∀ t, φ (γ t) ![R (γ t)] = 1)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {c : ι → ℝ → M} {T a b : ℝ}
    (hc : ∀ᶠ i in l, ContMDiff 𝓘(ℝ, ℝ) I 1 (c i))
    (hlim : ∀ t ∈ [[a, b]], Tendsto (fun p : ι × ℝ ↦
      (⟨c p.1 p.2, Manifold.curveVelocity I (c p.1) p.2⟩ : TangentBundle I M))
      (l ×ˢ 𝓝[[[a, b]]] t)
      (𝓝 ⟨γ (T * t), Manifold.curveVelocity I (fun τ ↦ γ (T * τ)) t⟩)) :
    Tendsto (fun i ↦ pathIntegral φ (c i) a b) l (𝓝 (T * (b - a))) := by
  rw [← pathIntegral_comp_const_mul_of_isMIntegralCurve hγ hR T a b]
  exact hφ.tendsto_pathIntegral hc hlim

end TauCeti
