/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex.Basic
import TauCeti.Topology.VectorBundle.RestrictScalars

/-!
# Smooth complex linear splittings of short exact sequences of complex vector bundles

A short exact sequence `0 → V → W → X → 0` of complex vector bundles of finite rank over a real
manifold, smooth as real vector bundles, with smooth maps that are complex linear in every fibre
(`TauCeti.ComplexBundleShortExact`), has a smooth complex linear splitting
(`TauCeti.ComplexBundleShortExact.exists_complexSplitting`).

A smooth real linear splitting exists by `TauCeti.BundleShortExact.exists_splitting`. The complex
linear part `w ↦ ½ (r w - i • r (i • w))` of a smooth family of real linear maps `r`
(`ContinuousLinearMap.complexLinearPart`) is smooth (`ContMDiff.clm_bundle_complexLinearPart`), and
the complex linear parts of the two maps of a real splitting are again a splitting, because taking
complex linear parts commutes with composition by the complex linear maps of the sequence.
-/

public noncomputable section

open Bundle Module
open scoped Manifold ContDiff

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold I ∞ B]
  [T2Space B] [SigmaCompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [FiniteDimensional ℝ G]
  {W : B → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W]

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]
  [IsScalarTower ℝ ℂ H] [FiniteDimensional ℝ H]
  {X : B → Type*} [TopologicalSpace (TotalSpace H X)] [∀ x, AddCommGroup (X x)]
  [∀ x, Module ℝ (X x)] [∀ x, Module ℂ (X x)] [∀ x, IsScalarTower ℝ ℂ (X x)]
  [∀ x, TopologicalSpace (X x)] [∀ x, IsTopologicalAddGroup (X x)] [∀ x, ContinuousSMul ℝ (X x)]
  [FiberBundle H X] [VectorBundle ℝ H X] [VectorBundle ℂ H X]

variable (I F G H) in
/-- **Short exact sequences of complex vector bundles.** The fibrewise complex linear maps
`i : V → W` and `p : W → X` between complex vector bundles over a real manifold form a `C^n` short
exact sequence of the underlying real vector bundles: they are `C^n`, and
`0 → V x → W x → X x → 0` is exact in every fibre. -/
structure ComplexBundleShortExact (n : WithTop ℕ∞) (i : ∀ x, V x →L[ℂ] W x)
    (p : ∀ x, W x →L[ℂ] X x) : Prop
    extends BundleShortExact I F G H n (fun x ↦ (i x).restrictScalars ℝ)
      (fun x ↦ (p x).restrictScalars ℝ)

/-- **Smooth complex linear splittings of short exact sequences.** A short exact sequence
`0 → V → W → X → 0` of smooth complex vector bundles of finite rank over a real manifold, with
smooth fibrewise complex linear maps `i` and `p`, splits smoothly: there are smooth fibrewise
complex linear maps `r : W → V` and `s : X → W` with `r i = 1`, `p s = 1` and `i r + s p = 1`. -/
theorem ComplexBundleShortExact.exists_complexSplitting {n : ℕ∞}
    [ContMDiffVectorBundle n F V I] [ContMDiffVectorBundle n G W I] [ContMDiffVectorBundle n H X I]
    {i : ∀ x, V x →L[ℂ] W x} {p : ∀ x, W x →L[ℂ] X x}
    (hS : ComplexBundleShortExact I F G H n i p) :
    ∃ (r : ∀ x, W x →L[ℂ] V x) (s : ∀ x, X x →L[ℂ] W x),
      ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (G →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] V x) x
          ((r x).restrictScalars ℝ)) ∧
      ContMDiff I (I.prod 𝓘(ℝ, H →L[ℝ] G)) n
        (fun x ↦ TotalSpace.mk' (H →L[ℝ] G) (E := fun x ↦ X x →L[ℝ] W x) x
          ((s x).restrictScalars ℝ)) ∧
      (∀ x v, r x (i x v) = v) ∧ (∀ x v, p x (s x v) = v) ∧
      ∀ x w, i x (r x w) + s x (p x w) = w := by
  have (x : B) : ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V x
  have (x : B) : ContinuousSMul ℂ (W x) := VectorBundle.continuousSMul ℂ G W x
  have (x : B) : ContinuousSMul ℂ (X x) := VectorBundle.continuousSMul ℂ H X x
  obtain ⟨r, s, hr, hs, hri, hps, hrs⟩ := hS.exists_splitting
  -- The complex linear part of each identity of the real splitting is the corresponding identity.
  have hri' (x : B) : (r x).complexLinearPart.comp (i x) = ContinuousLinearMap.id ℂ (V x) := by
    rw [← ContinuousLinearMap.complexLinearPart_comp_restrictScalars, hri]
    exact ContinuousLinearMap.complexLinearPart_restrictScalars (.id ℂ (V x))
  have hps' (x : B) : (p x).comp (s x).complexLinearPart = ContinuousLinearMap.id ℂ (X x) := by
    rw [← ContinuousLinearMap.complexLinearPart_restrictScalars_comp, hps]
    exact ContinuousLinearMap.complexLinearPart_restrictScalars (.id ℂ (X x))
  have hrs' (x : B) : (i x).comp (r x).complexLinearPart + (s x).complexLinearPart.comp (p x) =
      ContinuousLinearMap.id ℂ (W x) := by
    rw [← ContinuousLinearMap.complexLinearPart_restrictScalars_comp,
      ← ContinuousLinearMap.complexLinearPart_comp_restrictScalars,
      ← ContinuousLinearMap.complexLinearPart_add, hrs]
    exact ContinuousLinearMap.complexLinearPart_restrictScalars (.id ℂ (W x))
  exact ⟨fun x ↦ (r x).complexLinearPart, fun x ↦ (s x).complexLinearPart,
    hr.clm_bundle_complexLinearPart, hs.clm_bundle_complexLinearPart,
    fun x ↦ DFunLike.congr_fun (hri' x), fun x ↦ DFunLike.congr_fun (hps' x),
    fun x ↦ DFunLike.congr_fun (hrs' x)⟩

end TauCeti
