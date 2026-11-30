/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Euclidean homotheties of immersions

A positive homothety after a Euclidean immersion scales the induced metric by the square of
its ratio. The associated relative density has the corresponding dimensional scaling.
-/

public noncomputable section

open Manifold Filter
open scoped ContDiff InnerProductSpace Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : ℕ∞ω} {f : M → F}

local notation "gF" => (ofIsContMDiffRiemannianBundle (IB := 𝓘(ℝ, F)) (F := F)
  (n := n) (V := fun y : F ↦ TangentSpace 𝓘(ℝ, F) y))

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- Multiplication by a nonzero scalar preserves injectivity of the manifold derivative
of a differentiable map into a real normed space. -/
theorem _root_.MDifferentiableAt.injective_mfderiv_const_smul {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    (hinj : Function.Injective (mfderiv I 𝓘(ℝ, F) f x)) {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (mfderiv I 𝓘(ℝ, F) (c • f) x) := by
  rw [const_smul_mfderiv hf c]
  exact (smul_right_injective F hc).comp hinj

/-- Postcomposing a Euclidean immersion by a nonzero homothety rescales its induced
metric by the square of the ratio. -/
theorem pullback_euclideanHomothety
    (hf : ContMDiff I 𝓘(ℝ, F) (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) f x)) {c : ℝ} (hc : c ≠ 0) :
    (gF).pullback (c • f) ((contDiff_const_smul c).contMDiff.comp hf)
      (fun y ↦ (hf.mdifferentiable (by simp) y).injective_mfderiv_const_smul (hinj y) hc) =
      ((gF).pullback f hf hinj).rescale (fun _ ↦ c ^ 2) contMDiff_const
        (fun _ ↦ sq_pos_of_ne_zero hc) := by
  apply ContMDiffRiemannianMetric.ext
  intro x v w
  rw [rescale_inner]
  simp only [pullback_inner, ofIsContMDiffRiemannianBundle_inner,
    const_smul_mfderiv (hf.mdifferentiable (by simp) x) c]
  change ⟪c • mfderiv I 𝓘(ℝ, F) f x v, c • mfderiv I 𝓘(ℝ, F) f x w⟫_ℝ =
    c ^ 2 * ⟪mfderiv I 𝓘(ℝ, F) f x v, mfderiv I 𝓘(ℝ, F) f x w⟫_ℝ
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two]

/-- The relative density of a Euclidean homothety of an immersion is the ratio raised to
the dimension of the source. -/
theorem relativeVolumeDensity_pullback_euclideanHomothety
    (hf : ContMDiff I 𝓘(ℝ, F) (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) f x)) {c : ℝ} (hc : 0 < c) (x : M) :
    relativeVolumeDensity ((gF).pullback f hf hinj)
      ((gF).pullback (c • f) ((contDiff_const_smul c).contMDiff.comp hf)
        (fun y ↦ (hf.mdifferentiable (by simp) y).injective_mfderiv_const_smul (hinj y) hc.ne')) x =
      c ^ Module.finrank ℝ E := by
  rw [pullback_euclideanHomothety hf hinj hc.ne']
  exact relativeVolumeDensity_homothety _ hc x

/- The density of the actual family of homothetic immersions through its first two derivatives.
The choice of metric at nonpositive ratios is immaterial near the identity. -/
example (hf : ContMDiff I 𝓘(ℝ, F) (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) f x)) (x : M) :
    let g := (gF).pullback f hf hinj
    let G : ℝ → ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x) := fun t ↦
      if ht : 0 < 1 + t then
        (gF).pullback ((1 + t) • f) ((contDiff_const_smul (1 + t)).contMDiff.comp hf)
          (fun y ↦ (hf.mdifferentiable (by simp) y).injective_mfderiv_const_smul (hinj y) ht.ne')
      else g
    let J : ℝ → ℝ := fun t ↦ relativeVolumeDensity g (G t) x
    (∀ t ∈ Set.Ioo (-1 : ℝ) 1, J t = (1 + t) ^ Module.finrank ℝ E) ∧
      deriv J 0 = Module.finrank ℝ E ∧
      deriv (deriv J) 0 = Module.finrank ℝ E * (Module.finrank ℝ E - 1 : ℝ) := by
  intro g G J
  set m := Module.finrank ℝ E
  have hJ (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : J t = (1 + t) ^ m := by
    have hp : 0 < 1 + t := by linarith [ht.1]
    dsimp only [J, G]
    rw [dite_eq_left hp]
    exact relativeVolumeDensity_pullback_euclideanHomothety hf hinj hp x
  have hnhds : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 0 := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hev : J =ᶠ[𝓝 0] fun t ↦ (1 + t) ^ m := eventually_of_mem hnhds hJ
  have hpow (k : ℕ) :
      deriv (fun t : ℝ ↦ (1 + t) ^ k) = fun t ↦ (k : ℝ) * (1 + t) ^ (k - 1) := by
    funext t
    simpa using (((hasDerivAt_id' t).const_add 1).fun_pow k).deriv
  refine ⟨hJ, ?_, ?_⟩
  · rw [hev.deriv_eq, hpow]
    simp
  · rw [hev.deriv.deriv_eq, hpow, deriv_const_mul_field', hpow]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm]
    · simp [Nat.cast_sub hm]

end Bundle.ContMDiffRiemannianMetric
