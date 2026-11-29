/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The infinitesimal generator of a real flow

The generator is the velocity at zero of an orbit. Differentiating the flow law shows
that orbits are integral curves of the generator. Its tangent section has one fewer
derivative than the joint flow, and a differentiable semiconjugacy transports generators.

See J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 9.
-/

public section

open Bundle Function
open scoped Manifold ContDiff

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The generator of a real flow is its orbit velocity at time zero. -/
noncomputable def generator (ϕ : Flow ℝ M) (x : M) : TangentSpace I x :=
  mfderiv 𝓘(ℝ) I (fun t : ℝ ↦ ϕ t x) 0 (1 : ℝ)

/-- The generator is obtained by applying the orbit derivative at zero to the unit time vector. -/
theorem generator_def (ϕ : Flow ℝ M) (x : M) :
    ϕ.generator I x = mfderiv 𝓘(ℝ) I (fun t : ℝ ↦ ϕ t x) 0 (1 : ℝ) := (rfl)

variable {I}

/-- A differentiable joint flow has differentiable time orbits. -/
theorem mdifferentiable_orbit {ϕ : Flow ℝ M}
    (hϕ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ϕ.toFun)) (x : M) :
    MDifferentiable 𝓘(ℝ) I (fun t : ℝ ↦ ϕ t x) :=
  hϕ.comp (mdifferentiable_id.prodMk mdifferentiable_const)

/-- The derivative of an orbit at time `t` equals the generator at the orbit point. -/
theorem mfderiv_orbit_apply_one {ϕ : Flow ℝ M}
    (hϕ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ϕ.toFun)) (x : M) (t : ℝ) :
    mfderiv 𝓘(ℝ) I (fun s : ℝ ↦ ϕ s x) t (1 : ℝ) = ϕ.generator I (ϕ t x) := by
  let shift : ℝ → ℝ := fun s ↦ s + t
  have hshift : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) shift 0 (ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0 : ℝ)).add_const t)
  have h := mfderiv_comp_apply_of_eq (0 : ℝ) ((mdifferentiable_orbit hϕ x) t)
    hshift.mdifferentiableAt (zero_add t) (1 : ℝ)
  rw [hshift.mfderiv] at h
  have hOrbit : ((fun u : ℝ ↦ ϕ u x) ∘ shift) = fun u : ℝ ↦ ϕ u (ϕ t x) :=
    funext fun u ↦ ϕ.map_add u t x
  rw [hOrbit] at h
  exact h.symm

/-- Every orbit of a differentiable joint flow is an integral curve of its generator. -/
theorem isMIntegralCurve_orbit {ϕ : Flow ℝ M}
    (hϕ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ϕ.toFun)) (x : M) :
    IsMIntegralCurve (fun t ↦ ϕ t x) (ϕ.generator I) := by
  intro t
  apply ((mdifferentiable_orbit hϕ x) t).hasMFDerivAt.congr_mfderiv
  apply ContinuousLinearMap.ext_ring
  exact (mfderiv_orbit_apply_one hϕ x t).trans (one_smul ℝ _).symm

/-- The tangent map of the joint flow sends the unit time vector to the generator. -/
theorem generator_eq_mfderiv_uncurry {ϕ : Flow ℝ M}
    (hϕ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ϕ.toFun)) (x : M) :
    ϕ.generator I x = mfderiv (𝓘(ℝ).prod I) I (uncurry ϕ.toFun) (0, x) (1, 0) := by
  have hline : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod I) (fun s : ℝ ↦ (s, x)) 0
      (ContinuousLinearMap.inl ℝ ℝ E) :=
    (hasMFDerivAt_id 0).prodMk (hasMFDerivAt_const x 0)
  have hv := mfderiv_comp_apply_of_eq (0 : ℝ) (hϕ (0, x)) hline.mdifferentiableAt rfl (1 : ℝ)
  rw [hline.mfderiv] at hv
  exact hv

/-- The generator of a `C^n` flow is a `C^m` tangent section when `m + 1 ≤ n`. -/
theorem contMDiff_generator [IsManifold I 1 M] {ϕ : Flow ℝ M} {m n : ℕ∞ω}
    (hϕ : ContMDiff (𝓘(ℝ).prod I) I n (uncurry ϕ.toFun)) (hmn : m + 1 ≤ n) :
    ContMDiff I I.tangent m (fun x ↦ (⟨x, ϕ.generator I x⟩ : TangentBundle I M)) := by
  let σ : M → TangentBundle (𝓘(ℝ).prod I) (ℝ × M) :=
    fun x ↦ (equivTangentBundleProd 𝓘(ℝ) ℝ I M).symm (⟨0, (1 : ℝ)⟩, ⟨x, 0⟩)
  have hσ : ContMDiff I (𝓘(ℝ).prod I).tangent m σ :=
    contMDiff_equivTangentBundleProd_symm.comp
      (contMDiff_const.prodMk (contMDiff_zeroSection ℝ (TangentSpace I)))
  have hn : 1 ≤ n := (le_add_self (a := 1) (b := m)).trans hmn
  refine ((hϕ.contMDiff_tangentMap hmn).comp hσ).congr fun x ↦ ?_
  simp only [Function.comp_apply, σ, tangentMap, equivTangentBundleProd_symm_apply_snd]
  rw [equivTangentBundleProd_symm_apply_proj]
  dsimp only
  have hg := generator_eq_mfderiv_uncurry
    (hϕ.mdifferentiable (ne_of_gt (zero_lt_one.trans_le hn))) x
  exact TotalSpace.ext (ϕ.map_zero_apply x).symm (heq_of_eq hg)

/-- The generator of a `C¹` flow is a continuous tangent section. -/
theorem continuous_generator [IsManifold I 1 M] {ϕ : Flow ℝ M}
    (hϕ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry ϕ.toFun)) :
    Continuous (fun x ↦ (⟨x, ϕ.generator I x⟩ : TangentBundle I M)) :=
  (contMDiff_generator hϕ (m := 0) (by simp)).continuous

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A differentiable map intertwining time maps sends the first generator to the second. -/
theorem mfderiv_generator_of_semiconj {ϕ : Flow ℝ M} {ψ : Flow ℝ N} {f : M → N} {x : M}
    (hϕ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ϕ.toFun))
    (hf : MDifferentiableAt I J f x) (h : ∀ t, Semiconj f (ϕ t) (ψ t)) :
    mfderiv I J f x (ϕ.generator I x) = ψ.generator J (f x) := by
  have hc := mfderiv_comp_apply_of_eq (0 : ℝ) hf ((mdifferentiable_orbit hϕ x) 0)
    (ϕ.map_zero_apply x) (1 : ℝ)
  have horbit : (f ∘ fun t : ℝ ↦ ϕ t x) = fun t : ℝ ↦ ψ t (f x) :=
    funext fun t ↦ h t x
  rw [horbit] at hc
  exact hc.symm

/-- Every time map of a differentiable flow preserves the generator. -/
theorem mfderiv_time_generator {ϕ : Flow ℝ M}
    (hϕ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ϕ.toFun)) (t : ℝ) (x : M) :
    mfderiv I I (ϕ t) x (ϕ.generator I x) = ϕ.generator I (ϕ t x) :=
  mfderiv_generator_of_semiconj hϕ
    ((hϕ.comp (mdifferentiable_const.prodMk mdifferentiable_id)) x)
    (fun s y ↦ by rw [← ϕ.map_add, ← ϕ.map_add, add_comm t s])

end Flow
