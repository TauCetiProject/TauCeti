/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Analysis.Calculus.DifferentialForm.AlmostComplexType
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace

/-!
# The holomorphic Poincaré lemma

On a complex manifold `M` with coefficients in a complex Banach space `F`, every `d`-closed smooth
form `α` of type `(k+1,0)` is locally `d` of a holomorphic `k`-form
(`TauCeti.holomorphicPoincare`): near every point `x : M` there are an open neighbourhood `U` of `x`
and a smooth form `η` on `U` of type `(k,0)` such that `∂bar η = 0` and `d η = α|_U`.

Because `α` has type `(k+1,0)` and `d α = 0`, its Dolbeault differential vanishes
automatically (`∂bar α = (d α)^(k+1,1) = 0`), so no separate `∂bar α = 0` hypothesis is required;
similarly any `(k,0)`-form `η` with `d η = α|_U` satisfies `∂bar η = (α|_U)^(k,1) = 0`. On an open
star-convex subset of the complex model space `E`, the Poincaré homotopy operator supplies `η`
directly (`TauCeti.holomorphicPoincare_of_starConvex`): it preserves `C^∞` regularity, is a
`d`-primitive on star-convex open domains, and lowers pure `(k+1,0)` type to `(k,0)`
(`TauCeti.isOfType_poincareHomotopy_zero_right`). On a general complex manifold `M` modelled on `E`,
the local result follows by pulling back along a holomorphic chart onto a ball in `E` and pulling
the resulting primitive back to the manifold. Neither finite dimensionality of `E` nor a Hausdorff
hypothesis on `M` is needed.

## Main declarations

* `TauCeti.holomorphicPoincare_of_starConvex`: the holomorphic Poincaré lemma on an open
  star-convex subset of a complex normed space.
* `TauCeti.holomorphicPoincare`: the holomorphic Poincaré lemma on a complex manifold.

## References

* P. Deligne, *Équations différentielles à points singuliers réguliers*, Lecture Notes in
  Mathematics 163, Springer, 1970, Chapter I, 2.19 and 2.23 (printed pp. 13–17).
* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 2.6.
-/

public section

noncomputable section

open Complex Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

/-- **The holomorphic Poincaré lemma on star-convex open domains.** On a star-convex open subset
`U` of a complex normed space `E`, every `d`-closed smooth form `α` of type `(k+1,0)` with
coefficients in a complex Banach space `F` is `d η` for a smooth `k`-form `η` on `U` of type
`(k,0)` satisfying `∂bar η = 0`. -/
theorem holomorphicPoincare_of_starConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {c : E} (hc : StarConvex ℝ c (U : Set E)) {k : ℕ}
    {α : SmoothForm 𝓘(ℝ, E) U F (k + 1)} (hα : α.IsOfType (ofComplexManifold E U) (k + 1) 0)
    (hα_closed : mextDerivₗ 𝓘(ℝ, E) (k + 1) α = 0) :
    ∃ η : SmoothForm 𝓘(ℝ, E) U F k,
      η.IsOfType (ofComplexManifold E U) k 0 ∧
      (ofComplexManifold E U).delBar η = 0 ∧
      mextDerivₗ 𝓘(ℝ, E) k η = α := by
  obtain ⟨α₀, hα₀c, hα₀⟩ := α.isSmoothForm.exists_contDiffOn_opens
  set η₀ : E → E [⋀^Fin k]→L[ℝ] F := poincareHomotopy c α₀
  have hη₀c : ContDiffOn ℝ ∞ η₀ U := hc.contDiffOn_poincareHomotopy U.isOpen hα₀c
  let η : SmoothForm 𝓘(ℝ, E) U F k :=
    ⟨fun z ↦ η₀ z,
      ((isSmoothForm_opens_iff fun _ ↦ rfl).mpr hη₀c).mem_smoothBundleForms⟩
  let Jm : E →L[ℝ] E := I • ContinuousLinearMap.id ℝ E
  have hJm (v : E) : Jm (Jm v) = -v := by simp [Jm, smul_smul]
  have hη : η.IsOfType (ofComplexManifold E U) k 0 := by
    refine SmoothForm.isOfType_iff_forall.2 ⟨add_zero k, fun z ↦ ?_⟩
    rw [toEndomorphism_ofComplexManifold]
    exact isOfType_poincareHomotopy_zero_right hJm c fun y hy ↦ by
      have h := hα.apply ⟨y, hc.segment_subset z.property hy⟩
      rwa [toEndomorphism_ofComplexManifold, hα₀] at h
  have hclosed : ∀ y ∈ (U : Set E), extDeriv α₀ y = 0 :=
    (mextDeriv_opens_eq_zero_iff hα₀).mp
      (by simpa [mextDerivₗ_apply] using congrArg Subtype.val hα_closed)
  have hη_prim : mextDerivₗ 𝓘(ℝ, E) k η = α := Subtype.ext <| funext fun z ↦ by
    rw [mextDerivₗ_apply, mextDeriv_opens_eq_extDeriv (fun _ ↦ rfl) z,
      hc.extDeriv_poincareHomotopy U.isOpen (hα₀c.of_le (by simp)) hclosed z.property,
      ← hα₀ z]
  have hη_hol : (ofComplexManifold E U).delBar η = 0 := by
    rw [hη.delBar_eq, hη_prim]
    exact hα.typeProjection_of_ne (by simp)
  exact ⟨η, hη, hη_hol, hη_prim⟩

/-- **The holomorphic Poincaré lemma.** On a complex manifold `M` with coefficients in a complex
Banach space `F`, every `d`-closed smooth form `α` of type `(k+1,0)` is locally `d` of a
holomorphic `k`-form: near each `x : M` there exist an open neighbourhood `U` of `x` and a smooth
form `η` on `U` of type `(k,0)` such that `∂bar η = 0` and `d η = α|_U`. -/
theorem holomorphicPoincare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (k : ℕ) (α : SmoothForm 𝓘(ℝ, E) M F (k + 1))
    (hα : α.IsOfType (ofComplexManifold E M) (k + 1) 0)
    (hα_closed : mextDerivₗ 𝓘(ℝ, E) (k + 1) α = 0) (x : M) :
    ∃ U : Opens M, x ∈ U ∧ ∃ η : SmoothForm 𝓘(ℝ, E) U F k,
      η.IsOfType (ofComplexManifold E U) k 0 ∧
      (ofComplexManifold E U).delBar η = 0 ∧
      mextDerivₗ 𝓘(ℝ, E) k η =
        SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal α := by
  let e := extChartAt 𝓘(ℂ, E) x
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x).mem_nhds
      (mem_extChartAt_target (I := 𝓘(ℂ, E)) x))
  let B : Opens E := ⟨ball (e x) ε, isOpen_ball⟩
  let U : Opens M :=
    ⟨(chartAt E x).source ∩ e ⁻¹' B, isOpen_extChartAt_preimage x isOpen_ball⟩
  have hxU : x ∈ U := ⟨mem_chart_source E x, mem_ball_self hε⟩
  let f : U → B := fun p ↦ ⟨e p, p.property.2⟩
  let u : B → M := fun z ↦ e.symm z
  have hf_hol : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f :=
    (ContMDiff.subtypeVal_comp_iff B f).mp <|
      (contMDiffOn_extChartAt (x := x)).comp_contMDiff contMDiff_subtypeVal fun p ↦ p.property.1
  have hu_hol : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ u :=
    (contMDiffOn_extChartAt_symm x).comp_contMDiff contMDiff_subtypeVal fun z ↦ hsub z.property
  have hf_real : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f := by
    simpa only [modelWithCornersSelf_restrictScalars] using hf_hol.restrictScalars ℝ
  have hu_real : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ u := by
    simpa only [modelWithCornersSelf_restrictScalars] using hu_hol.restrictScalars ℝ
  have hf_ph : IsPseudoholomorphic (ofComplexManifold E U) (ofComplexManifold E B) f :=
    isPseudoholomorphic_ofComplexManifold_iff.2 (hf_hol.mdifferentiable (by simp))
  have hu_ph : IsPseudoholomorphic (ofComplexManifold E B) (ofComplexManifold E M) u :=
    isPseudoholomorphic_ofComplexManifold_iff.2 (hu_hol.mdifferentiable (by simp))
  let αB := SmoothForm.mpullback u hu_real α
  have hαB : αB.IsOfType (ofComplexManifold E B) (k + 1) 0 := hα.mpullback hu_real hu_ph
  have hαB_closed : mextDerivₗ 𝓘(ℝ, E) (k + 1) αB = 0 := by
    dsimp only [αB]
    rw [SmoothForm.mextDerivₗ_mpullback, hα_closed, map_zero]
  obtain ⟨ηB, hηB, hηB_hol, hηB_prim⟩ := holomorphicPoincare_of_starConvex
    ((convex_ball (e x) ε).starConvex (mem_ball_self hε)) hαB hαB_closed
  refine ⟨U, hxU, SmoothForm.mpullback f hf_real ηB, hηB.mpullback hf_real hf_ph, ?_, ?_⟩
  · rw [← mpullback_delBar _ hf_real hf_ph, hηB_hol, map_zero]
  · rw [SmoothForm.mextDerivₗ_mpullback, hηB_prim, SmoothForm.mpullback_mpullback]
    exact SmoothForm.mpullback_congr (hu_real.comp hf_real) contMDiff_subtypeVal
      (funext fun p ↦ e.left_inv (by simpa [e, extChartAt_source] using p.property.1)) α

end TauCeti
