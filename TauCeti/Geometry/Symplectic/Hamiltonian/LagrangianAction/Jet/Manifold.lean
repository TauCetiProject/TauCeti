/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction.Jet.Covariance
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction.LocalLagrangian
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction.FirstVariation
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Reading the Euler covector in a smooth chart

For a smooth curve germ `γ` with `γ t` in the source of a smooth chart `φ`, pull the
Lagrangian back by the tangent map of the inverse chart. Assuming joint `C²` regularity
at the velocity lift, `TauCeti.Manifold.eulerCovector_localLagrangian_comp_mfderiv`
identifies the second-jet covector pulled back by `dφ` with the intrinsic Euler–Lagrange
covector. `TauCeti.Manifold.eulerCovector_localLagrangian_mfderiv_apply` evaluates
this identity on a vector.

The definition `TauCeti.Manifold.eulerLagrangeCovector` uses the preferred tangent
bundle chart. The coordinate law `TauCeti.JetAt.eulerCovector_comp_fderiv` compares
it with the coordinates of any smooth partial diffeomorphism into a normed space.
The comparison uses the sign convention of the intrinsic first variation and
requires no Legendre inversion.
-/

public section

open Filter Function
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I 1 Q]
  {L : ℝ → TangentBundle I Q → ℝ} {γ : ℝ → Q}

/-- Pulling the jet covector back along the chart differential gives the intrinsic
Euler–Lagrange covector. -/
theorem eulerCovector_localLagrangian_comp_mfderiv
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, curveVelocityLift I γ t))
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t)
    (φ : PartialDiffeomorph I 𝓘(ℝ, F) Q F ∞) (hφ : γ t ∈ φ.source) :
    ((JetAt.mk (r := 2) (φ ∘ γ)
      ((φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hφ)).comp t hγ).contDiffAt
    ).eulerCovector (φ.localLagrangian L)).comp (mfderiv I 𝓘(ℝ, F) φ (γ t)) =
      eulerLagrangeCovector I L γ t := by
  let B := φ.localLagrangian L
  have hy : ContDiffAt ℝ ∞ (φ ∘ γ) t :=
    ((φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hφ)).comp t hγ).contDiffAt
  -- The chart into a vector space already forces this point to be interior.
  have hInt := φ.isInteriorPoint_of_mem_source (by simp) hφ
  have htr := φ.eventually_localLagrangian_comp_extChartAt_symm (by simp) L hφ
  let c := extChartAt I (γ t)
  let x := c ∘ γ
  let y := φ ∘ γ
  let f := φ ∘ c.symm
  let w : TangentBundle I Q := ⟨γ t, 0⟩
  let A : ℝ → E × E → ℝ := fun r z ↦ L r ((extChartAt I.tangent w).symm z)
  have hx : ContDiffAt ℝ 1 x t :=
    (contMDiffAt_iff_target.mp hγ).2.contDiffAt.of_le (by simp)
  have hφm := φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hφ)
  have hf : ContDiffAt ℝ 2 f (x t) :=
    (hφm.of_le (by simp)).contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hInt
  have he : y =ᶠ[𝓝 t] f ∘ x := by
    have hc : ∀ᶠ s in 𝓝 t, γ s ∈ c.source :=
      hγ.continuousAt (extChartAt_source_mem_nhds (I := I) (γ t))
    filter_upwards [hc] with s hs
    exact congrArg φ (c.left_inv hs).symm
  have hAB : ∀ᶠ s in 𝓝 t, A s =ᶠ[𝓝 (x s, deriv x s)]
      fun w ↦ B s (f w.1, fderiv ℝ f w.1 w.2) := by
    filter_upwards [hx.continuousAt.eventually htr.eventually_nhds] with s hs
    filter_upwards [continuousAt_fst.eventually hs] with w hw
    exact hw s w.2
  have hB : ContDiffAt ℝ 2 (uncurry B) (t, y t, deriv y t) := by
    unfold y
    rw [← curveVelocity_eq_deriv, curveVelocity_map (φ.mdifferentiableAt (by simp) hφ)
      (hγ.mdifferentiableAt (by simp))]
    rw [curveVelocityLift_apply] at hL
    exact φ.contDiffAt_localLagrangian (by simp) hL hφ
  have hmf : mfderiv I 𝓘(ℝ, F) φ (γ t) = fderiv ℝ f (x t) := by
    rw [(hφm.mdifferentiableAt (by simp)).mfderiv_eq_mfderivWithin_comp_extChartAt_symm,
      mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hInt)]
    apply ContinuousLinearMap.ext
    intro v
    -- The model representative is f = φ ∘ c.symm at x t = c (γ t).
    have hv := mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply (I := 𝓘(ℝ, E)) f (x t) v
    rw [TauCeti.mvfderiv_eq_fderiv_apply (𝕜 := ℝ) f (x t) v,
      NormedSpace.fromTangentSpace_symm_apply] at hv
    exact hv
  have h := JetAt.eulerCovector_comp_fderiv A B x y f
    (hx.eventually_differentiableAt le_rfl) hy hf he hAB hB
  rw [hmf, eulerLagrangeCovector_def]
  exact h

/-- The jet expression in any smooth chart evaluates to the intrinsic Euler–Lagrange covector. -/
theorem eulerCovector_localLagrangian_mfderiv_apply
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, curveVelocityLift I γ t))
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t)
    (φ : PartialDiffeomorph I 𝓘(ℝ, F) Q F ∞) (hφ : γ t ∈ φ.source)
    (v : TangentSpace I (γ t)) :
    (JetAt.mk (r := 2) (φ ∘ γ)
      ((φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hφ)).comp t hγ).contDiffAt
    ).eulerCovector (φ.localLagrangian L) (mfderiv I 𝓘(ℝ, F) φ (γ t) v) =
      eulerLagrangeCovector I L γ t v := by
  exact congrArg (fun k : TangentSpace I (γ t) →L[ℝ] ℝ ↦ k v)
    (eulerCovector_localLagrangian_comp_mfderiv hL hγ φ hφ)

end TauCeti.Manifold
