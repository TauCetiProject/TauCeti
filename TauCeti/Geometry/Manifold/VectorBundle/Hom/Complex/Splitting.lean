/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex.Basic
import TauCeti.Topology.VectorBundle.RestrictScalars

/-!
# Smooth complex linear inverses of complex vector bundle maps

Let `V` and `W` be complex vector bundles of finite rank over a real manifold, smooth as real
vector bundles, and let `Φ` be a smooth bundle map `V → W` that is complex linear in every fibre.
If `Φ` is fibrewise surjective, it has a smooth complex linear right inverse
(`ContMDiff.exists_contMDiff_clm_bundle_complexRightInverse`), and if it is fibrewise injective, it
has a smooth complex linear left inverse
(`ContMDiff.exists_contMDiff_clm_bundle_complexLeftInverse`). So a short exact sequence of smooth
complex vector bundles (`TauCeti.ComplexBundleShortExact`) has a smooth complex linear splitting
(`TauCeti.ComplexBundleShortExact.exists_complexSplitting`).

A smooth real linear inverse `r` exists by `ContMDiff.exists_contMDiff_clm_bundle_rightInverse` and
`ContMDiff.exists_contMDiff_clm_bundle_leftInverse`, and a smooth real linear splitting by
`TauCeti.BundleShortExact.exists_splitting`. The complex linear part `w ↦ ½ (r w - i • r (i • w))`
of `r` (`ContinuousLinearMap.complexLinearPart`) is smooth
(`ContMDiff.clm_bundle_complexLinearPart`), and it is still an inverse because taking complex linear
parts commutes with composition by the complex linear map `Φ`. The same holds for the two maps of a
splitting.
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

omit [FiniteDimensional ℝ F] in
/-- **Smooth complex linear right inverses.** A smooth bundle map between complex vector bundles
of finite rank over a real manifold that is complex linear and surjective in every fibre has a
smooth right inverse that is complex linear in every fibre. -/
theorem ContMDiff.exists_contMDiff_clm_bundle_complexRightInverse {n : ℕ∞}
    [ContMDiffVectorBundle n F V I] [ContMDiffVectorBundle n G W I] {p : ∀ x, V x →L[ℂ] W x}
    (hp : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x
        ((p x).restrictScalars ℝ)))
    (h : ∀ x, Function.Surjective (p x)) :
    ∃ s : ∀ x, W x →L[ℂ] V x,
      ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (G →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] V x) x
          ((s x).restrictScalars ℝ)) ∧
      ∀ x v, p x (s x v) = v := by
  have (x : B) : ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V x
  have (x : B) : ContinuousSMul ℂ (W x) := VectorBundle.continuousSMul ℂ G W x
  have (x : B) : FiniteDimensional ℝ (W x) := VectorBundle.finiteDimensional ℝ G W x
  have (x : B) : T2Space (W x) := FiberBundle.t2Space G W x
  obtain ⟨s, hs, hps⟩ := hp.exists_contMDiff_clm_bundle_rightInverse fun x ↦
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional
      (f := (p x).restrictScalars ℝ) (h x)
  have hps' (x : B) : (p x).comp (s x).complexLinearPart = ContinuousLinearMap.id ℂ (W x) := by
    rw [← ContinuousLinearMap.complexLinearPart_restrictScalars_comp, hps,
      ContinuousLinearMap.complexLinearPart_id]
  exact ⟨fun x ↦ (s x).complexLinearPart, hs.clm_bundle_complexLinearPart,
    fun x ↦ DFunLike.congr_fun (hps' x)⟩

/-- **Smooth complex linear left inverses.** A smooth bundle map between complex vector bundles
of finite rank over a real manifold that is complex linear and injective in every fibre has a
smooth left inverse that is complex linear in every fibre. -/
theorem ContMDiff.exists_contMDiff_clm_bundle_complexLeftInverse {n : ℕ∞}
    [ContMDiffVectorBundle n F V I] [ContMDiffVectorBundle n G W I] {i : ∀ x, V x →L[ℂ] W x}
    (hi : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x
        ((i x).restrictScalars ℝ)))
    (h : ∀ x, Function.Injective (i x)) :
    ∃ r : ∀ x, W x →L[ℂ] V x,
      ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (G →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] V x) x
          ((r x).restrictScalars ℝ)) ∧
      ∀ x v, r x (i x v) = v := by
  have (x : B) : ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V x
  have (x : B) : ContinuousSMul ℂ (W x) := VectorBundle.continuousSMul ℂ G W x
  have (x : B) : FiniteDimensional ℝ (W x) := VectorBundle.finiteDimensional ℝ G W x
  have (x : B) : T2Space (W x) := FiberBundle.t2Space G W x
  obtain ⟨r, hr, hri⟩ := hi.exists_contMDiff_clm_bundle_leftInverse fun x ↦
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
      (f := (i x).restrictScalars ℝ) (h x)
  have hri' (x : B) : (r x).complexLinearPart.comp (i x) = ContinuousLinearMap.id ℂ (V x) := by
    rw [← ContinuousLinearMap.complexLinearPart_comp_restrictScalars, hri,
      ContinuousLinearMap.complexLinearPart_id]
  exact ⟨fun x ↦ (r x).complexLinearPart, hr.clm_bundle_complexLinearPart,
    fun x ↦ DFunLike.congr_fun (hri' x)⟩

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
complex linear maps `r : W → V` and `s : X → W` with `r i = 1`, `p s = 1` and `i r + s p = 1`.
They are the complex linear parts of the maps of a real splitting
(`TauCeti.BundleShortExact.exists_splitting`). -/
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
    rw [← ContinuousLinearMap.complexLinearPart_comp_restrictScalars, hri,
      ContinuousLinearMap.complexLinearPart_id]
  have hps' (x : B) : (p x).comp (s x).complexLinearPart = ContinuousLinearMap.id ℂ (X x) := by
    rw [← ContinuousLinearMap.complexLinearPart_restrictScalars_comp, hps,
      ContinuousLinearMap.complexLinearPart_id]
  have hrs' (x : B) : (i x).comp (r x).complexLinearPart + (s x).complexLinearPart.comp (p x) =
      ContinuousLinearMap.id ℂ (W x) := by
    rw [← ContinuousLinearMap.complexLinearPart_restrictScalars_comp,
      ← ContinuousLinearMap.complexLinearPart_comp_restrictScalars,
      ← ContinuousLinearMap.complexLinearPart_add, hrs, ContinuousLinearMap.complexLinearPart_id]
  exact ⟨fun x ↦ (r x).complexLinearPart, fun x ↦ (s x).complexLinearPart,
    hr.clm_bundle_complexLinearPart, hs.clm_bundle_complexLinearPart,
    fun x ↦ DFunLike.congr_fun (hri' x), fun x ↦ DFunLike.congr_fun (hps' x),
    fun x ↦ DFunLike.congr_fun (hrs' x)⟩

end TauCeti
