/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Sectional
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Extension
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.MaximumPrinciple
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Curvature diffusion at a minimizing plane

At a local minimum of the sectional curvature, the negative rough Laplacian of
the lowered curvature tensor is nonnegative on the minimizing orthonormal pair.
The derivatives of the two test fields cancel against those of their Gram determinant.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 4.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Filter TauCeti
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

local notation "∇" => leviCivitaConnection I M
local notation "Δ" => laplaceBeltrami I
local notation "L" => roughLaplacian ∇ ∇
local notation "R" => curvatureFourTensor ∇

private theorem laplaceBeltrami_gram_of_parallel_orthonormal
    {U V : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    {x : M} (hU₀ : ∇ U x = 0) (hV₀ : ∇ V x = 0) (huv : Orthonormal ℝ ![U x, V x]) :
    Δ (fun y ↦ FourTensor.constantCurvature (TangentSpace I y) ![U y, V y, U y, V y]) x =
      -2 * (⟪L U x, U x⟫ + ⟪L V x, V x⟫) := by
  let A (y : M) := ⟪U y, U y⟫
  let B (y : M) := ⟪V y, V y⟫
  let C (y : M) := ⟪U y, V y⟫
  have hA : ContMDiff I 𝓘(ℝ) 2 A := (hU.inner_tangent hU).of_le (by simp)
  have hB : ContMDiff I 𝓘(ℝ) 2 B := (hV.inner_tangent hV).of_le (by simp)
  have hC : ContMDiff I 𝓘(ℝ) 2 C := (hU.inner_tangent hV).of_le (by simp)
  have ha : A x = 1 := by
    simp only [A, real_inner_self_eq_norm_sq, show ‖U x‖ = 1 from huv.1 0, one_pow]
  have hb : B x = 1 := by
    simp only [B, real_inner_self_eq_norm_sq, show ‖V x‖ = 1 from huv.1 1, one_pow]
  have hc : C x = 0 := huv.2 (by decide : (0 : Fin 2) ≠ 1)
  have hgrad {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X))
      (hY : CMDiff ∞ (T% Y)) (hX₀ : ∇ X x = 0) (hY₀ : ∇ Y x = 0) :
      mgradient I (fun y ↦ ⟪X y, Y y⟫) x = 0 := by
    exact mgradient_eq_zero_iff.mpr
      ((isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq_zero_of_cov_eq_zero
        (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp)) hX₀ hY₀)
  have hG : (fun y ↦ FourTensor.constantCurvature (TangentSpace I y) ![U y, V y, U y, V y]) =
      A * B - fun y ↦ C y ^ 2 := by
    funext y
    simp only [A, B, C, FourTensor.constantCurvature_apply_self, real_inner_self_eq_norm_sq,
      Pi.mul_apply, Pi.sub_apply]
  rw [hG, laplaceBeltrami_sub I (hA.mul hB) (hC.pow 2), laplaceBeltrami_mul I hA hB,
    I.laplaceBeltrami_sq hC, ha, hb, hc, hgrad hU hU hU₀ hU₀, hgrad hU hV hU₀ hV₀]
  dsimp only [A, B]
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  rw [hcov.laplaceBeltrami_inner_of_cov_right_eq_zero hU hU hU₀,
    hcov.laplaceBeltrami_inner_of_cov_right_eq_zero hV hV hV₀]
  simp only [inner_zero_left, norm_zero, zero_pow (by decide : 2 ≠ 0),
    real_inner_comm (U x) (L U x), real_inner_comm (V x) (L V x)]
  ring

private theorem laplaceBeltrami_curvature_of_parallel
    {U V : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    {x : M} (hU₀ : ∇ U x = 0) (hV₀ : ∇ V x = 0) :
    Δ (fun y ↦ R y ![U y, V y, U y, V y]) x =
      -⟪(∇.hom (∇.hom (∇.hom ∇))).roughLaplacian ∇ ∇.curvatureTensorCLM x
        (U x) (V x) (V x), U x⟫ - R x ![L U x, V x, U x, V x] -
      R x ![U x, L V x, U x, V x] - R x ![U x, V x, L U x, V x] -
      R x ![U x, V x, U x, L V x] := by
  -- The first `clm_bundle_apply` must infer the target model of the partially applied tensor.
  -- Synthesize its two normed instances at the concrete type to avoid a typeclass timeout.
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hR := ∇.contMDiff_curvatureTensorCLM
  have hRU := hR.clm_bundle_apply hU
  have hRUV := hRU.clm_bundle_apply hV
  have hRUVV := hRUV.clm_bundle_apply hV
  simp only [curvatureFourTensor_apply, ← curvatureTensorCLM_apply]
  rw [(isMetricCompatible_leviCivitaConnection I).laplaceBeltrami_inner_of_cov_right_eq_zero
      hRUVV hU hU₀,
    roughLaplacian_clm_apply ∇ ∇ ∇ hRUV hV x e,
    roughLaplacian_clm_apply ∇ (∇.hom ∇) ∇ hRU hV x e,
    roughLaplacian_clm_apply ∇ (∇.hom (∇.hom ∇)) ∇ hR hU x e, hU₀, hV₀]
  simp only [zero_apply, map_zero, Finset.sum_const_zero, smul_zero, sub_zero,
    add_apply, inner_add_left]
  ring

variable [I.Boundaryless]

/-- The negative rough Laplacian of curvature is nonnegative on an orthonormal plane
that attains a lower bound for sectional curvature in a neighbourhood of its base point. -/
theorem _root_.Orthonormal.neg_inner_roughLaplacian_curvatureTensorCLM_nonneg_of_eventually_le
    {x : M} {u v : TangentSpace I x} (huv : Orthonormal ℝ ![u, v]) {k : ℝ}
    (hmin : ∀ᶠ y in 𝓝 x, ∀ p q : TangentSpace I y,
      k * FourTensor.constantCurvature (TangentSpace I y) ![p, q, p, q] ≤ R y ![p, q, p, q])
    (hk : R x ![u, v, u, v] = k) :
    0 ≤ -⟪(∇.hom (∇.hom (∇.hom ∇))).roughLaplacian ∇ ∇.curvatureTensorCLM x u v v, u⟫ := by
  obtain ⟨U, hU, hUx, hU₀⟩ := exists_contMDiff_apply_eq_and_leviCivitaConnection_eq_zero x u
  obtain ⟨V, hV, hVx, hV₀⟩ := exists_contMDiff_apply_eq_and_leviCivitaConnection_eq_zero x v
  let G (y : M) := FourTensor.constantCurvature (TangentSpace I y) ![U y, V y, U y, V y]
  let N (y : M) := R y ![U y, V y, U y, V y]
  have hGx : G x = 1 := by
    simpa only [G, hUx, hVx] using huv.constantCurvature_apply_self_eq_one
  have hNx : N x = k := by simpa only [N, hUx, hVx] using hk
  have hG : ContMDiff I 𝓘(ℝ) 2 G := by
    simp only [G, FourTensor.constantCurvature_apply]
    exact (((hU.inner_tangent hU).mul (hV.inner_tangent hV)).sub
      ((hU.inner_tangent hV).mul (hV.inner_tangent hU))).of_le (by simp)
  have hN : ContMDiff I 𝓘(ℝ) 2 N :=
    (∇.contMDiff_curvatureFourTensor_apply le_rfl hU hV hU hV).of_le (by simp)
  have hKG : ContMDiff I 𝓘(ℝ) 2 (k • G) := (contMDiff_const (c := k)).mul hG
  have hle : k • G ≤ᶠ[𝓝 x] N := hmin.mono (fun y hy ↦ hy (U y) (V y))
  have hΔ := laplaceBeltrami_le_laplaceBeltrami_of_eventuallyLE
    hKG.contMDiffAt hN.contMDiffAt BoundarylessManifold.isInteriorPoint hle (by simp [hNx, hGx])
  rw [laplaceBeltrami_smul I k hG x,
    show Δ G x = -2 * (⟪L U x, U x⟫ + ⟪L V x, V x⟫) from
      laplaceBeltrami_gram_of_parallel_orthonormal hU hV hU₀ hV₀ (by rw [hUx, hVx]; exact huv),
    show Δ N x = _ from laplaceBeltrami_curvature_of_parallel hU hV hU₀ hV₀, hUx, hVx] at hΔ
  let A := (innerSL ℝ u).smulRight (L U x) + (innerSL ℝ v).smulRight (L V x)
  have huv₀ : ⟪u, v⟫ = 0 := huv.2 (by decide : (0 : Fin 2) ≠ 1)
  have hvu₀ : ⟪v, u⟫ = 0 := huv.2 (by decide : (1 : Fin 2) ≠ 0)
  have hAu : A u = L U x := by simp [A, show ‖u‖ = 1 from huv.1 0, hvu₀]
  have hAv : A v = L V x := by simp [A, huv₀, show ‖v‖ = 1 from huv.1 1]
  have hslot := huv.endomorphismSlotSum_apply_sectional_of_lower_bound hmin.self_of_nhds hk A
  rw [FourTensor.endomorphismSlotSum_apply_vec, hAu, hAv] at hslot
  linarith only [hslot, hΔ]

end TauCeti.Manifold
