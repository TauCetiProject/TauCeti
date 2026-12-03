/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A map read in a chart of the maximal atlas

Let `ψ` be a chart of the maximal `C^n` atlas of a manifold `M'` modelled on `E'`, and `P` a
continuous linear map out of `E'`, for instance the projection onto a complement of the model
subspace of a slice chart, so that `P ∘ ψ` are normal coordinates of a submanifold. Composed with
a `C^n` map `F : N → M'`, the map `P ∘ ψ ∘ F` is `C^n` on the preimage of the source of `ψ`, with
derivative `P ∘ dψ ∘ dF`.

## Main results

* `TauCeti.contMDiffOn_and_hasMFDerivAt_chart_comp`: `P ∘ ψ ∘ F` is `C^n` on `F⁻¹ (source ψ)`,
  with derivative `P ∘ dψ ∘ dF`.
* `OpenPartialHomeomorph.hasMFDerivAt_extend_symm_comp_add`: composing the inverse chart
  with an affine map of derivative `dψ ∘ P` through the chart of `x` recovers derivative `P`.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M']
  {C : Type*} [NormedAddCommGroup C] [NormedSpace 𝕜 C] {n : ℕ∞ω}

/-- **Normal coordinates along a map.** For a chart `ψ` of the maximal `C^n` atlas of `M'`, a
continuous linear map `P` and a `C^n` map `F : N → M'` with `n ≥ 1`, the map `P ∘ ψ ∘ F` is `C^n`
on the preimage of the source of `ψ`, with derivative `P ∘ dψ ∘ dF` at any point `z` of it. -/
theorem contMDiffOn_and_hasMFDerivAt_chart_comp {EN : Type*} [NormedAddCommGroup EN]
    [NormedSpace 𝕜 EN] {HN : Type*} [TopologicalSpace HN] {I : ModelWithCorners 𝕜 EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] (hn : 1 ≤ n) {F : N → M'}
    (hF : ContMDiff I 𝓘(𝕜, E') n F) {ψ : OpenPartialHomeomorph M' E'}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E') n M') {z : N} (hzψ : F z ∈ ψ.source)
    (P : E' →L[𝕜] C) :
    ContMDiffOn I 𝓘(𝕜, C) n (fun w ↦ P (ψ (F w))) (F ⁻¹' ψ.source) ∧
      HasMFDerivAt I 𝓘(𝕜, C) (fun w ↦ P (ψ (F w))) z
        (P.comp ((mfderiv 𝓘(𝕜, E') 𝓘(𝕜, E') ψ (F z)).comp (mfderiv I 𝓘(𝕜, E') F z))) :=
  ⟨P.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hψ).comp hF.contMDiffOn
      fun _ hw ↦ hw),
    P.hasMFDerivAt.comp z ((mdifferentiableAt_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_of_le hn hψ) hzψ).hasMFDerivAt.comp z
      (hF.mdifferentiableAt (by positivity)).hasMFDerivAt)⟩

end TauCeti

/-- In a boundaryless model, the inverse of an extended chart cancels its derivative in
an affine parametrization centered at the chart of `x`. -/
theorem OpenPartialHomeomorph.hasMFDerivAt_extend_symm_comp_add
    {𝕜 E H M C : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup C] [NormedSpace 𝕜 C]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] (e : OpenPartialHomeomorph M H)
    (he : e ∈ IsManifold.maximalAtlas I 1 M) {x : M} (hx : x ∈ e.source) (P : C →L[𝕜] E) :
    HasMFDerivAt 𝓘(𝕜, C) I
      ((e.extend I).symm ∘ fun v ↦
        -- Addition is in the model space, not in the tangent-space type alias.
        e.extend I x + (show E from mfderiv I 𝓘(𝕜, E) (e.extend I) x (P v)))
      0 P := by
  let A : E →L[𝕜] E := mfderiv I 𝓘(𝕜, E) (e.extend I) x
  let a := A.comp P
  let g : C → E := fun v ↦ e.extend I x + a v
  have hg0 : g 0 = e.extend I x := by simp [g]
  have hg : HasMFDerivAt 𝓘(𝕜, C) 𝓘(𝕜, E) g 0 a :=
    (a.hasFDerivAt.const_add (e.extend I x) : HasFDerivAt g a 0).hasMFDerivAt
  have ht : e.extend I x ∈ (e.extend I).target := (e.extend I).map_source (by simpa using hx)
  have hd : MDifferentiableAt 𝓘(𝕜, E) I (e.extend I).symm (g 0) := by
    simpa only [hg0, I.range_eq_univ, mdifferentiableWithinAt_univ] using
      mdifferentiableWithinAt_extend_symm he ht
  -- The tangent spaces in the inverse-chart identity are the model spaces.
  let D (z : E) : E →L[𝕜] E := mfderiv 𝓘(𝕜, E) I (e.extend I).symm z
  have hcomp : (D (e.extend I x)).comp A = ContinuousLinearMap.id 𝕜 E := by
    have h := mfderivWithin_extend_symm_comp_mfderiv_extend' he hx
    rw [I.range_eq_univ, mfderivWithin_univ] at h
    convert h using 1
    rfl
  have hda : (D (g 0)).comp a = P := by
    simp only [hg0, a, ← ContinuousLinearMap.comp_assoc, hcomp, ContinuousLinearMap.id_comp]
  have hderiv : HasMFDerivAt 𝓘(𝕜, C) I ((e.extend I).symm ∘ g) 0 ((D (g 0)).comp a) :=
    hd.hasMFDerivAt.comp 0 hg
  have hP : HasMFDerivAt 𝓘(𝕜, C) I ((e.extend I).symm ∘ g) 0 P := hda ▸ hderiv
  exact hP
