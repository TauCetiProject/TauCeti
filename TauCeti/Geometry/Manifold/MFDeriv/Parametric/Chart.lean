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
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Comp
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Families of maps read in a chart of the maximal atlas

Let `ψ` be a chart of the maximal `C^n` atlas of a manifold `M'` modelled on `E'`, and `P` a
continuous linear map out of `E'`, for instance the projection onto a complement of the model
subspace of a slice chart. For a one-parameter family `Φ : 𝕜 → M → M'` of maps of a boundaryless
manifold `M` modelled on `E`, jointly `C^n` with `n ≥ 1`, reading the point in the extended chart
`χ` at `y₀` makes `(λ, u) ↦ P (ψ (Φ λ (χ⁻¹ u)))` a map on an open subset of `𝕜 × E`. It is `C^n`
there, with Fréchet derivative `P ∘ dψ ∘ dΦ` at `(s₀, χ y₀)`
(`TauCeti.isOpen_and_contDiffOn_and_hasFDerivAt_chart_comp_extChartAt_symm`). This is the form in
which the implicit function theorem of normed spaces applies to the equation `P (ψ (Φ λ y)) = 0`.
It reduces to the unparametrized statement `TauCeti.contMDiffOn_and_hasMFDerivAt_chart_comp`
for the map `P ∘ ψ ∘ uncurry Φ`.

Reading a family in the extended chart at a fixed point also compares its derivatives at nearby
points. For a function `G` on `P × M`, `C¹` at `z₀`, and linear maps `Lₙ` into the tangent spaces
of `M` at points `zₙ.2`, the derivatives `dG_{zₙ} ∘ (id × Lₙ)` converge to `dG_{z₀} ∘ (id × L₀)`
as soon as `zₙ → z₀` and the maps `Lₙ`, read in the extended chart of `M` at `z₀.2`, converge to
`L₀` (`TauCeti.tendsto_mvfderiv_comp_prodMap_of_tendsto`). The composites are maps between fixed
spaces, so this convergence does not depend on charts at the moving points; it is how frames
converging along a sequence, as in the λ-lemma, are tested against a family of functions.

## Main results

* `TauCeti.isOpen_and_contDiffOn_and_hasFDerivAt_chart_comp_extChartAt_symm`: `P ∘ ψ ∘ Φ`, read
  in the extended chart of the source, is `C^n` on an open subset of `𝕜 × E` with derivative
  `P ∘ dψ ∘ dΦ`.
* `TauCeti.tendsto_mvfderiv_comp_prodMap_of_tendsto`: the derivatives of a family along linear
  maps converging in a chart converge.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M']
  {C : Type*} [NormedAddCommGroup C] [NormedSpace 𝕜 C] {n : ℕ∞ω}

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
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hmf.mfderiv]
  -- The two sides differ only by the identification of `TangentSpace` with the model space.
  rfl

section Tendsto

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(𝕜, E) 1 M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Derivatives of a family along converging linear maps.** Let `G` be a function on `P × M`
which is `C¹` at `z₀`, and let `zₙ → z₀`. Let `Lₙ` be linear maps from a fixed space `V` into the
tangent spaces of `M` at the points `zₙ.2` which, read in the extended chart of `M` at `z₀.2`,
converge to `L₀` read in the same chart. Then the derivatives of `G` at `zₙ` on parameter
velocities and on the vectors of `Lₙ`, `dG_{zₙ} ∘ (id × Lₙ)`, converge to `dG_{z₀} ∘ (id × L₀)`.
The convergence of the maps `Lₙ` is stated through the derivative of the extended chart, the form
in which the λ-lemmas of Morse theory produce it. -/
theorem tendsto_mvfderiv_comp_prodMap_of_tendsto {G : P × M → F} {z₀ : P × M}
    (hG : ContMDiffAt (𝓘(𝕜, P).prod 𝓘(𝕜, E)) 𝓘(𝕜, F) 1 G z₀) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] {ι : Type*} {l : Filter ι} {z : ι → P × M}
    (hz : Tendsto z l (𝓝 z₀)) {L : (n : ι) → V →L[𝕜] TangentSpace 𝓘(𝕜, E) (z n).2}
    {L₀ : V →L[𝕜] TangentSpace 𝓘(𝕜, E) z₀.2}
    (hL : Tendsto (fun n ↦ (mvfderiv 𝓘(𝕜, E) (extChartAt 𝓘(𝕜, E) z₀.2) (z n).2).comp (L n)) l
      (𝓝 ((mvfderiv 𝓘(𝕜, E) (extChartAt 𝓘(𝕜, E) z₀.2) z₀.2).comp L₀))) :
    Tendsto (fun n ↦ (mvfderiv (𝓘(𝕜, P).prod 𝓘(𝕜, E)) G (z n)).comp
        ((ContinuousLinearMap.id 𝕜 P).prodMap (L n))) l
      (𝓝 ((mvfderiv (𝓘(𝕜, P).prod 𝓘(𝕜, E)) G z₀).comp
        ((ContinuousLinearMap.id 𝕜 P).prodMap L₀))) := by
  -- Read `G` in the extended chart `χ` of `P × M` at `z₀`, the product of the identity of `P` and
  -- the extended chart of `M` at `z₀.2`: there `H = G ∘ χ⁻¹` is `C¹` at `χ z₀`, and
  -- `dG_{zₙ} = dH_{χ zₙ} ∘ dχ_{zₙ}` with `dχ_{zₙ} (μ, v) = (μ, d(extChartAt z₀.2) v)`.
  have hH : ContDiffAt 𝕜 1 (G ∘ (extChartAt (𝓘(𝕜, P).prod 𝓘(𝕜, E)) z₀).symm)
      (extChartAt (𝓘(𝕜, P).prod 𝓘(𝕜, E)) z₀ z₀) :=
    hG.contDiffAt_comp_extChartAt_symm
  have hχ : Tendsto (fun n ↦ extChartAt (𝓘(𝕜, P).prod 𝓘(𝕜, E)) z₀ (z n)) l
      (𝓝 (extChartAt (𝓘(𝕜, P).prod 𝓘(𝕜, E)) z₀ z₀)) :=
    (continuousAt_extChartAt z₀).tendsto.comp hz
  -- The extended chart has the identity as derivative at its centre.
  have hL₀ : (mvfderiv 𝓘(𝕜, E) (extChartAt 𝓘(𝕜, E) z₀.2) z₀.2).comp L₀ = L₀ := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply, mfderiv_extChartAt_eq_id]
    rfl
  rw [hL₀] at hL
  have hprod := (ContinuousLinearMap.prodMapL 𝕜 P P V E).continuous.tendsto
    (ContinuousLinearMap.id 𝕜 P, L₀) |>.comp (tendsto_const_nhds.prodMk_nhds hL)
  have hK := (isBoundedBilinearMap_comp.continuous.tendsto _).comp
    (((hH.continuousAt_fderiv one_ne_zero).tendsto.comp hχ).prodMk_nhds hprod)
  rw [mvfderiv_eq_fderiv_comp_extChartAt_symm]
  refine hK.congr' ?_
  filter_upwards [hz.eventually (extChartAt_source_mem_nhds (I := 𝓘(𝕜, P).prod 𝓘(𝕜, E)) z₀),
    hχ.eventually ((hH.eventually (by simp)).mono fun _ hw ↦ hw.differentiableAt one_ne_zero)]
    with n hn hdn
  have h₁ : (mfderiv (𝓘(𝕜, P).prod 𝓘(𝕜, E)) 𝓘(𝕜, P × E)
      (extChartAt (𝓘(𝕜, P).prod 𝓘(𝕜, E)) z₀) (z n)).comp
        ((ContinuousLinearMap.id 𝕜 P).prodMap (L n)) =
      (ContinuousLinearMap.id 𝕜 P).prodMap
        ((mvfderiv 𝓘(𝕜, E) (extChartAt 𝓘(𝕜, E) z₀.2) (z n).2).comp (L n)) := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have h := mfderiv_extChartAt_prod_apply (I := 𝓘(𝕜, P)) (J := 𝓘(𝕜, E)) hn
      ((w.1, L n w.2) : TangentSpace (𝓘(𝕜, P).prod 𝓘(𝕜, E)) (z n))
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_id] at h
    -- Both sides act componentwise, by the definition of `ContinuousLinearMap.prodMap`.
    exact h
  dsimp only [Function.comp_apply]
  rw [ContinuousLinearMap.prodMapL_apply, ← h₁]
  -- `mvfderiv` is `mfderiv` on a normed-space target, and composition is associative, both by
  -- definition.
  exact (congrArg (fun A ↦ A.comp ((ContinuousLinearMap.id 𝕜 P).prodMap (L n)))
    (mfderiv_eq_fderiv_comp_mfderiv_extChartAt hn hdn)).symm

end Tendsto

end TauCeti
