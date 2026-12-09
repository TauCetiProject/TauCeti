/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.ContMDiffOne
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Schrödinger lower bounds for once differentiable tests

For an essentially bounded potential, a lower bound for the classical scalar Schrödinger energy
on smooth tests extends to once differentiable functions on a closed smooth Riemannian manifold.
The Sobolev
representative preserves the potential term and has at most the classical Dirichlet energy.
-/

public section

open Bundle MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace TauCeti.Manifold

open SobolevH1

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "ν" => riemannianVolume I M

/-- A Rayleigh lower bound for smooth test functions also holds for `C¹` test functions. -/
theorem schrodinger_rayleigh_bound_of_forall_smooth [I.Boundaryless] [T2Space M]
    {V : M → ℝ} (hV : MemLp V ∞ ν) (c : ℝ)
    (hbound : ∀ v : C^∞⟮I, M; ℝ⟯,
      c * (∫ x, v x ^ 2 ∂ν) ≤ ∫ x, ‖mgradient I v x‖ ^ 2 + V x * v x ^ 2 ∂ν)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) :
    c * (∫ x, u x ^ 2 ∂ν) ≤ ∫ x, ‖mgradient I u x‖ ^ 2 + V x * u x ^ 2 ∂ν := by
  let pV := hV.toLp V
  have hrep : pV =ᵐ[ν] V := hV.coeFn_toLp
  have hform (w : SobolevH1 I M) {f : M → ℝ} (hf : toLp w =ᵐ[ν] f) :
      ‖toLp w‖ ^ 2 = (∫ x, f x ^ 2 ∂ν) ∧ potentialForm pV w w = ∫ x, V x * f x ^ 2 ∂ν := by
    constructor
    · rw [← integral_toLp_sq_eq_norm_sq]
      exact integral_congr_ae (hf.mono fun _ hx ↦ by
        dsimp only
        rw [hx])
    · rw [potentialForm_apply]
      exact integral_congr_ae ((hrep.and hf).mono fun x hx ↦ by
        dsimp only
        rw [hx.1, hx.2, pow_two, mul_assoc])
  have hpot (f : M → ℝ) (hf : Continuous f) : Integrable (fun x ↦ V x * f x ^ 2) ν := by
    refine (((hf.pow 2).integrable_of_compactSpace (μ := ν)).mul_of_top_left hV).congr
      (.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply, Pi.pow_apply, mul_comm]
  have hweak (w : SobolevH1 I M) :
      c * ‖toLp w‖ ^ 2 ≤ dirichletForm w w + potentialForm pV w w := by
    induction w using SobolevH1.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | h v =>
      obtain ⟨hm, hp⟩ := hform (ofSmooth v) (toLp_ofSmooth_ae_eq v)
      rw [hm, hp, dirichletForm_ofSmooth]
      simp only [real_inner_self_eq_norm_sq]
      have hvc := continuous_norm_sq_mgradient (v.contMDiff.of_le (by simp))
      have hgrad := hvc.integrable_of_compactSpace (μ := ν)
      exact (hbound v).trans_eq (integral_add hgrad (hpot v (map_continuous v)))
  obtain ⟨w, hwu, hD⟩ := exists_toLp_ae_eq_and_dirichletForm_le_of_contMDiffOne hu
  obtain ⟨hm, hp⟩ := hform w hwu
  have hw := hweak w
  rw [hm, hp] at hw
  have hgrad := (continuous_norm_sq_mgradient hu).integrable_of_compactSpace (μ := ν)
  exact (hw.trans (add_le_add hD le_rfl)).trans_eq
    (integral_add hgrad (hpot u hu.continuous)).symm

end TauCeti.Manifold
