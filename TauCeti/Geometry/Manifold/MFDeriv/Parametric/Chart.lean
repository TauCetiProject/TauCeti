/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Families of maps read in a chart of the maximal atlas

Let `ψ` be a chart of the maximal `C^n` atlas of a manifold `M'` modelled on `E'`, and `P` a
continuous linear map out of `E'`, for instance the projection onto a complement of the model
subspace of a slice chart, so that `P ∘ ψ` are normal coordinates of a submanifold. Composed with
a `C^n` map `F : N → M'`, the map `P ∘ ψ ∘ F` is `C^n` on the preimage of the source of `ψ`, with
derivative `P ∘ dψ ∘ dF` (`TauCeti.contMDiffOn_and_hasMFDerivAt_chart_comp`).

For a one-parameter family `Φ : 𝕜 → M → M'` of maps of a boundaryless manifold `M` modelled on
`E`, jointly `C^n` with `n ≥ 1`, reading the point in the extended chart `χ` at `y₀` makes
`(λ, u) ↦ P (ψ (Φ λ (χ⁻¹ u)))` a map on an open subset of `𝕜 × E`. It is `C^n` there, with
Fréchet derivative `P ∘ dψ ∘ dΦ` at `(s₀, χ y₀)`
(`TauCeti.isOpen_and_contDiffOn_and_hasFDerivAt_chart_comp_extChartAt_symm`). This is the form in
which the implicit function theorem of normed spaces applies to the equation `P (ψ (Φ λ y)) = 0`.

## Main results

* `TauCeti.contMDiffOn_and_hasMFDerivAt_chart_comp`: `P ∘ ψ ∘ F` is `C^n` on `F⁻¹ (source ψ)`,
  with derivative `P ∘ dψ ∘ dF`.
* `TauCeti.isOpen_and_contDiffOn_and_hasFDerivAt_chart_comp_extChartAt_symm`: the same map along a
  one-parameter family, read in the extended chart of the source, is `C^n` on an open subset of
  `𝕜 × E` with derivative `P ∘ dψ ∘ dΦ`.
-/

public section

open Function Set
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(𝕜, E) n M]

/-- **Normal coordinates along a family, read in a chart.** For `(λ, y) ↦ Φ λ y` jointly `C^n`
with `n ≥ 1`, a chart `ψ` of the maximal `C^n` atlas of `M'` at `Φ s₀ y₀` and a continuous linear
map `P`, the map `H (λ, u) = P (ψ (Φ λ (χ⁻¹ u)))`, for `χ` the extended chart at `y₀`, is `C^n` on
the open set where it is defined, with derivative `P ∘ dψ ∘ dΦ` at `(s₀, χ y₀)`. -/
theorem isOpen_and_contDiffOn_and_hasFDerivAt_chart_comp_extChartAt_symm (hn : 1 ≤ n)
    {Φ : 𝕜 → M → M'} (hΦ : ContMDiff (𝓘(𝕜).prod 𝓘(𝕜, E)) 𝓘(𝕜, E') n (uncurry Φ))
    {ψ : OpenPartialHomeomorph M' E'} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E') n M')
    {s₀ : 𝕜} {y₀ : M} (hyψ : Φ s₀ y₀ ∈ ψ.source) (P : E' →L[𝕜] C) :
    IsOpen {w : 𝕜 × E | w.2 ∈ (extChartAt 𝓘(𝕜, E) y₀).target ∧
        Φ w.1 ((extChartAt 𝓘(𝕜, E) y₀).symm w.2) ∈ ψ.source} ∧
      ContDiffOn 𝕜 n (fun w : 𝕜 × E ↦ P (ψ (Φ w.1 ((extChartAt 𝓘(𝕜, E) y₀).symm w.2))))
        {w : 𝕜 × E | w.2 ∈ (extChartAt 𝓘(𝕜, E) y₀).target ∧
          Φ w.1 ((extChartAt 𝓘(𝕜, E) y₀).symm w.2) ∈ ψ.source} ∧
      HasFDerivAt (fun w : 𝕜 × E ↦ P (ψ (Φ w.1 ((extChartAt 𝓘(𝕜, E) y₀).symm w.2))))
        (P.comp ((mfderiv 𝓘(𝕜, E') 𝓘(𝕜, E') ψ (Φ s₀ y₀)).comp
          (mfderiv (𝓘(𝕜).prod 𝓘(𝕜, E)) 𝓘(𝕜, E') (uncurry Φ) (s₀, y₀))))
        (s₀, extChartAt 𝓘(𝕜, E) y₀ y₀) := by
  set χ := extChartAt 𝓘(𝕜, E) y₀
  set O := {w : 𝕜 × E | w.2 ∈ χ.target ∧ Φ w.1 (χ.symm w.2) ∈ ψ.source}
  -- `w ↦ (w.1, χ⁻¹ w.2)` is `C^n` on `𝕜 × χ.target`.
  have hκ : ContMDiffOn 𝓘(𝕜, 𝕜 × E) (𝓘(𝕜).prod 𝓘(𝕜, E)) n
      (fun w : 𝕜 × E ↦ (w.1, χ.symm w.2)) {w | w.2 ∈ χ.target} :=
    (contDiff_fst.contMDiff (n := n)).contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm y₀).comp
      (contDiff_snd.contMDiff (n := n)).contMDiffOn fun _ hw ↦ hw)
  have hO : IsOpen O :=
    hκ.continuousOn.isOpen_inter_preimage ((isOpen_extChartAt_target y₀).preimage continuous_snd)
      (ψ.open_source.preimage hΦ.continuous)
  obtain ⟨hg, hmf⟩ := contMDiffOn_and_hasMFDerivAt_chart_comp (z := (s₀, y₀)) hn hΦ hψ hyψ P
  have hH : ContDiffOn 𝕜 n (fun w : 𝕜 × E ↦ P (ψ (Φ w.1 (χ.symm w.2)))) O :=
    (hg.comp (hκ.mono fun (w : 𝕜 × E) (hw : w ∈ O) ↦ hw.1) fun (w : 𝕜 × E) (hw : w ∈ O) ↦
      hw.2).contDiffOn
  refine ⟨hO, hH, ?_⟩
  have hz : (s₀, χ y₀) ∈ O := ⟨mem_extChartAt_target y₀, by simpa [χ] using hyψ⟩
  have hd := (hH.contDiffAt (hO.mem_nhds hz)).differentiableAt (by positivity)
  -- The coordinate expression of `w ↦ P (ψ (Φ w))` in the product chart at `(s₀, y₀)`.
  have hfd := mvfderiv_eq_fderiv_comp_extChartAt_symm (I := 𝓘(𝕜).prod 𝓘(𝕜, E))
    (f := fun w ↦ P (ψ (uncurry Φ w))) (x := (s₀, y₀))
  have hpt : extChartAt (𝓘(𝕜).prod 𝓘(𝕜, E)) (s₀, y₀) (s₀, y₀) = (s₀, χ y₀) := by simp [χ]
  rw [hpt] at hfd
  -- In the product chart the first coordinate is the parameter itself.
  have hHe : (fun w : 𝕜 × E ↦ P (ψ (Φ w.1 (χ.symm w.2)))) =
      (fun w ↦ P (ψ (uncurry Φ w))) ∘ (extChartAt (𝓘(𝕜).prod 𝓘(𝕜, E)) (s₀, y₀)).symm := by
    funext w
    simp [χ, PartialEquiv.prod]
  refine hd.hasFDerivAt.congr_fderiv ?_
  rw [hHe, ← hfd]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [mvfderiv_apply_eq_mfderiv_apply, hmf.mfderiv]
  -- The two sides differ only by the identification of `TangentSpace` with the model space.
  rfl

end TauCeti
