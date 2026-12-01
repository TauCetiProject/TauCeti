/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger.Rayleigh
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Lowest smooth Schrödinger eigenfunction

On a nonempty closed smooth Riemannian manifold a smooth real potential has a smooth eigenfunction
at the bottom of its Rayleigh quotient. The weak minimum is attained by compact embedding, and
elliptic regularity applies with the eigenvalue absorbed into the potential.
-/

public section

open Bundle MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace TauCeti.Manifold

open SobolevH1

attribute [local instance] SobolevH1.instIsContinuousRiemannianBundleOfContMDiffInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem exists_ofSmooth_of_weakSchrodingerEigenfunction {V : M → ℝ}
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (pV : Lp ℝ ∞ (riemannianVolume I M))
    (hrepV : pV =ᵐ[riemannianVolume I M] V)
    {lam : ℝ} {w : SobolevH1 I M}
    (hw : ∀ v, dirichletForm w v + potentialForm pV w v = lam * ⟪toLp w, toLp v⟫_ℝ) :
    ∃ u : C^∞⟮I, M; ℝ⟯, w = ofSmooth u ∧
      ∀ x, -laplaceBeltrami I u x + V x * u x = lam * u x := by
  have heq (φ : C^∞⟮I, M; ℝ⟯) :
      dirichletForm w (ofSmooth φ) + ∫ x, (V x - lam) * toLp w x * φ x ∂riemannianVolume I M =
        ∫ x, (0 : ℝ) * φ x ∂riemannianVolume I M := by
    have h := hw (ofSmooth φ)
    rw [potentialForm_ofSmooth_right, inner_toLp_ofSmooth_right] at h
    have hrep : ∫ x, pV x * toLp w x * φ x ∂riemannianVolume I M =
        ∫ x, V x * toLp w x * φ x ∂riemannianVolume I M :=
      integral_congr_ae (hrepV.mono fun x hx ↦ by
        dsimp only
        rw [hx])
    rw [hrep] at h
    have hL2 (f : M → ℝ) (hf : Continuous f) :
        Integrable (fun x ↦ toLp w x * f x) (riemannianVolume I M) :=
      (Lp.memLp (toLp w)).integrable_mul
        (hf.memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace f))
    have hVint : Integrable (fun x ↦ V x * toLp w x * φ x) (riemannianVolume I M) := by
      simpa only [Pi.mul_apply, mul_assoc, mul_left_comm] using
        hL2 (V * φ) (hV.continuous.mul (map_continuous φ))
    have hφint : Integrable (fun x ↦ lam * toLp w x * φ x) (riemannianVolume I M) := by
      simpa only [mul_assoc] using (hL2 φ (map_continuous φ)).const_mul lam
    simp only [sub_mul, zero_mul, integral_zero]
    rw [integral_sub hVint hφint]
    simp only [mul_assoc lam, integral_const_mul]
    linarith
  obtain ⟨u, hu, hΔ⟩ :=
    exists_eq_ofSmooth_and_neg_laplaceBeltrami_add_mul_eq_of_dirichletForm_add_eq
      (hV.sub contMDiff_const) contMDiff_const heq
  refine ⟨u, hu, fun x ↦ ?_⟩
  have h := hΔ x
  simp only [sub_mul] at h
  linarith

/-- A smooth real potential has a nonzero smooth eigenfunction attaining the lowest Rayleigh
bound on a nonempty closed manifold. -/
theorem exists_lowest_smoothSchrodingerEigenpair [Nonempty M]
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) ∞ V) :
    ∃ (lam : ℝ) (u : C^∞⟮I, M; ℝ⟯), u ≠ 0 ∧
      (∀ x, -laplaceBeltrami I u x + V x * u x = lam * u x) ∧
      (lam * (∫ x, u x ^ 2 ∂riemannianVolume I M) =
        ∫ x, ‖mgradient I u x‖ ^ 2 + V x * u x ^ 2 ∂riemannianVolume I M) ∧
      ∀ v : C^∞⟮I, M; ℝ⟯,
        lam * (∫ x, v x ^ 2 ∂riemannianVolume I M) ≤
          ∫ x, ‖mgradient I v x‖ ^ 2 + V x * v x ^ 2 ∂riemannianVolume I M := by
  have hmem := hV.continuous.memLp_top_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace V) (riemannianVolume I M)
  let pV := hmem.toLp V
  have hrep : pV =ᵐ[riemannianVolume I M] V := hmem.coeFn_toLp
  obtain ⟨lam, w, hw₀, hw, hbound⟩ := exists_lowest_weakSchrodingerEigenpair pV
  obtain ⟨u, hu, hΔ⟩ := exists_ofSmooth_of_weakSchrodingerEigenfunction hV pV hrep hw
  have hmass (v : C^∞⟮I, M; ℝ⟯) :
      (∫ x, v x ^ 2 ∂riemannianVolume I M) = ‖toLp (ofSmooth v)‖ ^ 2 :=
    (integral_congr_ae ((toLp_ofSmooth_ae_eq v).mono fun _ hx ↦ by rw [hx])).symm.trans
      (integral_toLp_sq_eq_norm_sq _)
  have hform (v : C^∞⟮I, M; ℝ⟯) :
      dirichletForm (ofSmooth v) (ofSmooth v) + potentialForm pV (ofSmooth v) (ofSmooth v) =
        ∫ x, ‖mgradient I v x‖ ^ 2 + V x * v x ^ 2 ∂riemannianVolume I M := by
    rw [dirichletForm_ofSmooth, potentialForm_ofSmooth, integral_add]
    · simp only [real_inner_self_eq_norm_sq]
      congr 1
      exact integral_congr_ae (hrep.mono fun x hx ↦ by
        dsimp only
        rw [hx, pow_two, mul_assoc])
    · have hgrad := (continuous_norm_mgradient (v.contMDiff.of_le (by simp))).pow 2
      exact hgrad.integrable_of_compactSpace
    · exact (hV.continuous.mul ((map_continuous v).pow 2)).integrable_of_compactSpace
  refine ⟨lam, u, fun hu₀ ↦ hw₀ (by rw [hu, hu₀, map_zero]), hΔ, ?_, fun v ↦ ?_⟩
  · have h := hw w
    rw [hu, real_inner_self_eq_norm_sq, hform u, ← hmass u] at h
    exact h.symm
  · rw [hmass, ← hform]
    exact hbound (ofSmooth v)

end TauCeti.Manifold
