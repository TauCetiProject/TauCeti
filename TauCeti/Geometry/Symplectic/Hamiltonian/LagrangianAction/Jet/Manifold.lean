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

/-!
# Reading the Euler covector in a smooth chart

For a `C²` curve germ `γ` with `γ t` in the source of a smooth chart `φ`, pull the
Lagrangian back by the tangent map of the inverse chart. Assuming joint `C²` regularity
at the velocity lift, `TauCeti.Manifold.eulerCovector_localLagrangian_comp_mfderiv`
identifies the second-jet covector pulled back by `dφ` with the intrinsic Euler–Lagrange
covector. It suffices that the coordinates match the derivatives of `φ ∘ γ` through
order two, even when this curve has no smooth germ.
`TauCeti.Manifold.eulerCovector_localLagrangian_mfderiv_apply` evaluates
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
  {L : ℝ → TangentBundle I Q → ℝ} {γ : ℝ → Q} {j : JetAt ℝ F 2 t}

/-- Pulling the jet covector back along the chart differential gives the intrinsic
Euler–Lagrange covector when the jet matches a `C²` curve in the smooth chart. -/
theorem eulerCovector_localLagrangian_comp_mfderiv
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, curveVelocityLift I γ t))
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (φ : PartialDiffeomorph I 𝓘(ℝ, F) Q F ∞) (hφ : γ t ∈ φ.source)
    (hj : ∀ i : Fin 3, j.coordinates i = iteratedFDeriv ℝ i.val (φ ∘ γ) t) :
    (j.eulerCovector (φ.localLagrangian L)).comp (mfderiv I 𝓘(ℝ, F) φ (γ t)) =
      eulerLagrangeCovector I L γ t := by
  let B := φ.localLagrangian L
  have hy := φ.contDiffAt_comp (by simp) hφ hγ
  have hv : ContDiffAt ℝ 1 (deriv (φ ∘ γ)) t := hy.derivWithin le_rfl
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
  have he : y =ᶠ[𝓝 t] f ∘ x :=
    ((TauCeti.comp_extChartAt_symm_comp_extChartAt_eventuallyEq (I := I) φ (γ t)).comp_tendsto
      hγ.continuousAt).symm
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
    rw [TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (mem_extChartAt_source (γ t))
      (hf.differentiableAt two_ne_zero), TauCeti.mfderiv_extChartAt_eq_id]
    exact ContinuousLinearMap.comp_id (fderiv ℝ f (x t))
  have h := JetAt.eulerCovector_comp_fderiv A B x y f
    (hx.eventually_differentiableAt le_rfl) (hv.differentiableAt one_ne_zero) hf he hAB hB hj
  rw [hmf, eulerLagrangeCovector_def]
  exact h

/-- In any smooth chart, the coordinate Euler covector of a `C²` curve evaluated on
`dφ(v)` equals the intrinsic Euler–Lagrange covector evaluated on `v`. -/
theorem eulerCovector_localLagrangian_mfderiv_apply
    (hL : ContMDiffAt (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) 2 (uncurry L)
      (t, curveVelocityLift I γ t))
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (φ : PartialDiffeomorph I 𝓘(ℝ, F) Q F ∞) (hφ : γ t ∈ φ.source)
    (hj : ∀ i : Fin 3, j.coordinates i = iteratedFDeriv ℝ i.val (φ ∘ γ) t)
    (v : TangentSpace I (γ t)) :
    j.eulerCovector (φ.localLagrangian L) (mfderiv I 𝓘(ℝ, F) φ (γ t) v) =
      eulerLagrangeCovector I L γ t v := by
  exact DFunLike.congr_fun (eulerCovector_localLagrangian_comp_mfderiv hL hγ φ hφ hj) v

end TauCeti.Manifold
