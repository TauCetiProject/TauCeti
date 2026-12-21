/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Multiplication
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Family

/-!
# Smooth families of multiplications and bundle maps on the Sobolev scale of a vector bundle

Let `M` be a manifold modelled on `ℝⁿ` and `E` a smooth complex vector bundle over `M` with
finite-dimensional model fibre `V`, with the Sobolev spaces `H^s(M; E)` of chart and frame data
(`TauCeti.sectionChartSobolevSpace`): chart cutoffs `ψᵢ` in charts `eᵢ` whose readings `ψᵢ ∘ eᵢ` on
`M` add up to `1`, and frame cutoffs `ρᵢ` equal to `1` on `eᵢ⁻¹(supp ψᵢ)`. Multiplication of
sections by a complex-valued smooth function `g` is a classical pseudodifferential operator of
order `0` (`TauCeti.smul_mem_sectionClassicalPseudodifferentialOperators`), so it extends to a
bounded operator `H^s(M; E) → H^q(M; E)` for `q ≤ s` (`TauCeti.sectionChartSobolevExtension`),
from the Sobolev spaces of such source data to those of any target data. This file shows that the
extension depends continuously on `g` in the operator norm, along families `g p` jointly smooth in
a parameter `p` of a real normed space and the point of `M`
(`TauCeti.continuous_sectionChartSobolevExtension_smul_id`). This is the bundle form of
`TauCeti.continuous_chartSobolevExtension_mulLeft`.

Such multiplications arise when the reference density of the `L²` pairing changes: for a nowhere
vanishing `g`, multiplication by `g` is a unitary from `L²(E, |g|² μ)` to `L²(E, μ)`, and its
continuity on the Sobolev scale along a family `g p` is what transports statements for a fixed
density to a family of densities.

More generally, an operator `G : Γ(E) → Γ(F)` into the sections of a second smooth complex vector
bundle `F` with finite-dimensional model fibre `W` which is linear over the complex-valued smooth
functions, that is, a smooth bundle map from `E` to `F`, is a classical pseudodifferential operator
of order `0` (`TauCeti.mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul`). Along a
family `G p` that is smooth jointly in a parameter `p` of a real normed space and the point of `M`,
the extensions `H^s(M; E) → H^q(M; F)`, `q ≤ s`, again depend continuously on `p` in the operator
norm (`TauCeti.continuous_sectionChartSobolevExtension_of_map_smul`). Such families arise as the
bundle automorphisms `G p` relating a family of Hermitian metrics `h(G p ·, G p ·)` on `E` to a
fixed one, or as the zeroth-order coefficients of a family of differential operators.

## The argument

Write `Ψᵢ = ψᵢ ∘ eᵢ` for the chart cutoffs read on `M`, which add up to `1`, and let `ρᵢ` be the
frame cutoffs, equal to `1` where `Ψᵢ ≠ 0`. In the cut-off frames `ρᵢ tᵢ⁻¹ b_k`, with coefficients
`ρᵢ b_k*(tᵢ u)`, a section `u` satisfies `Ψᵢ u = ∑ₖ Ψᵢ ρᵢ b_k*(tᵢ u) · ρᵢ tᵢ⁻¹ b_k`
(`Bundle.Trivialization.smul_eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection`), so

`g u = ∑ᵢ ∑ₖ (g Ψᵢ) ρᵢ b_k*(tᵢ u) · ρᵢ tᵢ⁻¹ b_k`.

Each term is the scalar multiplication by `g Ψᵢ` tensored with a cut-off frame. The functions
`g_p Ψᵢ` are again jointly smooth in `p` and the point of `M`, so the scalar multiplications are
continuous in `p` on the Sobolev scale of `M`, and tensoring with cut-off frames keeps them
continuous
(`TauCeti.continuous_sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff`).

For a bundle map `G`, linearity over smooth functions gives in the same way
`G u = ∑ᵢ ∑ₖ Ψᵢ ρᵢ b_k*(tᵢ u) · G(ρᵢ tᵢ⁻¹ b_k)`. Expanding each section `G(ρᵢ tᵢ⁻¹ b_k)` of `F`
in the cut-off frames `χⱼ t'ⱼ⁻¹ b'ₗ` of target chart and frame data,

`G u = ∑ᵢₖⱼₗ (Φⱼ χⱼ b'ₗ*(t'ⱼ G(ρᵢ tᵢ⁻¹ b_k)) Ψᵢ) ρᵢ b_k*(tᵢ u) · χⱼ t'ⱼ⁻¹ b'ₗ`,

again a finite sum of scalar multiplications tensored with cut-off frames. The multipliers are
jointly smooth in `p` and the point of `M` when `G p` is
(`Bundle.Trivialization.contMDiff_cutoffFrameCoeff_of_contMDiff`), and the scalar argument applies.

## Main results

* `TauCeti.continuous_sectionChartSobolevExtension_smul_id`: for a family `g p` of complex-valued
  smooth functions jointly smooth in `p` and the point of `M`, the extensions
  `H^s(M; E) → H^q(M; E)`, `q ≤ s`, of the multiplications by `g p` depend continuously on `p` in
  the operator norm.
* `TauCeti.continuous_sectionChartSobolevExtension_of_map_smul`: for a family `G p` of smooth bundle
  maps from `E` to `F`, jointly smooth in `p` and the point of `M`, the extensions
  `H^s(M; E) → H^q(M; F)`, `q ≤ s`, depend continuously on `p` in the operator norm.
* `TauCeti.sectionChartSobolevExtension_smul_comp_smul_id`: the extension of `s ↦ f P (g s)` is
  the extension of `P` between the extensions of the multiplications by `g` and `f`.
-/

public section

noncomputable section

open Bundle Set OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {κ ι ν μ : Type*} [Fintype κ] [Fintype ι] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization V (π V E)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ V}

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- A smooth section `u` of a complex vector bundle `F` is the sum over the charts `e'ⱼ` and the
basis vectors `b'ₗ` of the cut-off frame sections `χⱼ t'ⱼ⁻¹ b'ₗ` with the coefficients
`Φⱼ χⱼ b'ₗ*(t'ⱼ u)`, where `Φⱼ = φⱼ ∘ e'ⱼ` add up to `1` and `χⱼ = 1` on `e'ⱼ⁻¹(supp φⱼ)`. -/
private theorem eq_sum_mulLeft_cutoffFrameCoeff_smul_cutoffFrameSection {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {F : M → Type*}
    [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F]
    [VectorBundle ℂ W F]
    [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] {ν₁ μ₁ : Type*} [Fintype ν₁]
    {e₁ : ν₁ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₁ : ∀ j, e₁ j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {φ₁ : ∀ j, 𝓓(⟨(e₁ j).target, (e₁ j).open_target⟩, ℝ)} (t₁ : ν₁ → Trivialization W (π W F))
    [∀ j, MemTrivializationAtlas (t₁ j)] {χ₁ : ν₁ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hχ₁ : ∀ j, tsupport (χ₁ j) ⊆ (t₁ j).baseSet) [Fintype μ₁] (b₁ : Module.Basis μ₁ ℂ W)
    (hφ₁ : ∀ x, ∑ j, (e₁ j).cutoffPullback (he₁ j) (φ₁ j) 1 x = 1)
    (hχφ₁ : ∀ j, ∀ y ∈ tsupport (φ₁ j), χ₁ j ((e₁ j).symm y) = 1)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    u = ∑ j, ∑ l, LinearMap.mulLeft ℂ
      (ContMDiffMap.ofReal ((e₁ j).cutoffPullback (he₁ j) (φ₁ j) 1))
        ((t₁ j).cutoffFrameCoeff (χ₁ j) (hχ₁ j) (b₁.coord l).toContinuousLinearMap u) •
          (t₁ j).cutoffFrameSection (χ₁ j) (hχ₁ j) (b₁ l) := by
  -- `χⱼ = 1` wherever `Φⱼ = φⱼ ∘ e'ⱼ` does not vanish.
  have hΦχ (j : ν₁) (x : M) (hx : (e₁ j).cutoffPullback (he₁ j) (φ₁ j) 1 x ≠ 0) : χ₁ j x = 1 := by
    obtain ⟨y, hy, rfl⟩ :=
      (e₁ j).tsupport_cutoffPullback_subset (he₁ j) (φ₁ j) 1 (subset_tsupport _ hx)
    exact hχφ₁ j y hy
  calc u = ∑ j, ContMDiffMap.ofReal ((e₁ j).cutoffPullback (he₁ j) (φ₁ j) 1) • u := by
        rw [← Finset.sum_smul]
        ext y
        rw [ContMDiffSection.smul_apply_of_normedAlgebra]
        simp [← Complex.ofReal_sum, hφ₁ y]
    _ = _ := Finset.sum_congr rfl fun j _ ↦
        (t₁ j).smul_eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection (χ₁ j) (hχ₁ j) _ (hΦχ j) b₁ u

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- Multiplication of sections by `g` is the sum over the charts `eᵢ` and the basis vectors `b_k` of
the multiplications of the frame coefficients `ρᵢ b_k*(tᵢ u)` by `g Ψᵢ`, tensored with the cut-off
frame sections `ρᵢ tᵢ⁻¹ b_k`, where `Ψᵢ = ψᵢ ∘ eᵢ` add up to `1` and `ρᵢ = 1` on `eᵢ⁻¹(supp ψᵢ)`. -/
private theorem smul_id_eq_sum (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    g • (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] _) =
      ∑ i, ∑ k, (LinearMap.toSpanSingleton _ _
          ((t i).cutoffFrameSection (ρ i) (hρ i) (b k))).restrictScalars ℂ ∘ₗ
        LinearMap.mulLeft ℂ (g * ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1)) ∘ₗ
          (t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap := by
  ext1 u
  conv_lhs => rw [LinearMap.smul_apply, LinearMap.id_apply,
    eq_sum_mulLeft_cutoffFrameCoeff_smul_cutoffFrameSection t hρ b hψ hρψ u]
  simp only [Finset.smul_sum, smul_smul, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply, LinearMap.mulLeft_apply,
    mul_assoc]

/-- **Multiplication by a smooth family of functions is continuous on the Sobolev scale of a
bundle.** Let `g p` be complex-valued smooth functions on `M`, depending on a parameter `p` of a
real normed space, jointly smooth in `p` and the point of `M`. For source chart and frame data for
`E` whose chart cutoffs `ψᵢ ∘ eᵢ` add up to `1` and whose frame cutoffs `ρᵢ` equal `1` on
`eᵢ⁻¹(supp ψᵢ)`, and for any target chart and frame data, the extensions
`H^s(M; E) → H^q(M; E)`, `q ≤ s`, of the multiplications of sections by `g p` depend continuously
on `p` in the operator norm. -/
theorem continuous_sectionChartSobolevExtension_smul_id {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {g : P → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hg : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun q : P × M ↦ g q.1 q.2)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s q : ℝ} (hq : q ≤ s) :
    Continuous fun p ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
      (g p • LinearMap.id) s q := by
  have hq' : q ≤ s - 0 := by rwa [sub_zero]
  have hmem (p : P) (i : κ) (k : ι) :=
    toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
    (mulLeft_mem_classicalPseudodifferentialOperators
      (g p * ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1))) (t i) (ρ i) (hρ i)
    (b.coord k).toContinuousLinearMap ((t i).cutoffFrameSection (ρ i) (hρ i) (b k))
  simp_rw [smul_id_eq_sum (t := t) (hρ := hρ) (b := b) hψ hρψ]
  simp_rw [sectionChartSobolevExtension_sum_of_mem _
    (fun i _ ↦ Submodule.sum_mem _ fun k _ ↦ hmem _ i k) hψ hρψ hq',
    sectionChartSobolevExtension_sum_of_mem _ (fun k _ ↦ hmem _ _ k) hψ hρψ hq']
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦ ?_
  -- The family `g_p Ψᵢ` is jointly smooth, so its scalar multiplications are continuous.
  have hgΨ : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun q : P × M ↦ (g q.1 * ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1)) q.2 :=
    hg.mul ((ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1)).contMDiff.comp
      contMDiff_snd)
  exact continuous_sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff
    (hc := he) (φ₀ := ψ) (hc' := he) (φ₁ := ψ) hψ hρψ hψ hψ
    (fun p ↦ mulLeft_mem_classicalPseudodifferentialOperators _) hq'
    (continuous_chartSobolevExtension_mulLeft hgΨ hψ hq) (t i) (ρ i) (hρ i)
    (b.coord k).toContinuousLinearMap ((t i).cutoffFrameSection (ρ i) (hρ i) (b k))

/-- **Multiplications on both sides of an operator on the Sobolev scale.** For a classical
pseudodifferential operator `P` of order `m` on sections of `E` and complex-valued smooth functions
`f` and `g`, the extension of `s ↦ f P (g s)` to `H^r(M; E) → H^{r - m}(M; E)` is the extension of
`P` between the extensions of the multiplications by `g` on `H^r(M; E)` and by `f` on
`H^{r - m}(M; E)`. Here both the source and the target chart and frame data have chart cutoffs
`ψᵢ ∘ eᵢ` adding up to `1` and frame cutoffs `ρᵢ` equal to `1` on `eᵢ⁻¹(supp ψᵢ)`. -/
theorem sectionChartSobolevExtension_smul_comp_smul_id
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (r : ℝ) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
        (f • (P ∘ₗ (g • LinearMap.id))) r (r - m) =
      sectionChartSobolevExtension he' φ t' χ hχ b' he' φ t' χ hχ b' (f • LinearMap.id)
          (r - m) (r - m) ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P r (r - m) ∘L
          sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (g • LinearMap.id) r r := by
  have hid := id_mem_sectionClassicalPseudodifferentialOperators (V := V) (E := E) (n := n)
    (M := M)
  rw [sectionChartSobolevExtension_comp_of_mem
      (smul_mem_sectionClassicalPseudodifferentialOperators hid _) hP hψ hρψ hψ hρψ
      (by rw [sub_zero]) le_rfl,
    sectionChartSobolevExtension_comp_of_mem
      (comp_smul_mem_sectionClassicalPseudodifferentialOperators hP _)
      (smul_mem_sectionClassicalPseudodifferentialOperators hid _) hψ hρψ hφ hχφ le_rfl
      (by rw [sub_zero]),
    LinearMap.smul_comp, LinearMap.id_comp]

/-! ### Smooth families of bundle maps -/

section BundleMap

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ν₁ μ₁ : Type*} [Fintype ν₁] [Fintype μ₁]
  {e₁ : ν₁ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he₁ : ∀ j, e₁ j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ₁ : ∀ j, 𝓓(⟨(e₁ j).target, (e₁ j).open_target⟩, ℝ)} {t₁ : ν₁ → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t₁ j)] {χ₁ : ν₁ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ₁ : ∀ j, tsupport (χ₁ j) ⊆ (t₁ j).baseSet} {b₁ : Module.Basis μ₁ ℂ W}

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
variable (t hρ b t₁ hχ₁ b₁) in
/-- An operator `G : Γ(E) → Γ(F)` linear over the complex-valued smooth functions is a sum of
scalar multiplications tensored with cut-off frames: with `σᵢₖ = ρᵢ tᵢ⁻¹ b_k` the cut-off frame
sections of `E` and `σ'ⱼₗ = χⱼ t'ⱼ⁻¹ b'ₗ` those of `F`,

`G u = ∑ᵢₖⱼₗ (Φⱼ χⱼ b'ₗ*(t'ⱼ (G σᵢₖ)) Ψᵢ) ρᵢ b_k*(tᵢ u) · σ'ⱼₗ`,

where `Ψᵢ = ψᵢ ∘ eᵢ` and `Φⱼ = φⱼ ∘ e'ⱼ` add up to `1`, `ρᵢ = 1` on `eᵢ⁻¹(supp ψᵢ)` and
`χⱼ = 1` on `e'ⱼ⁻¹(supp φⱼ)`. -/
private theorem eq_sum_toSpanSingleton_comp_mulLeft_comp_cutoffFrameCoeff
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ₁ : ∀ x, ∑ j, (e₁ j).cutoffPullback (he₁ j) (φ₁ j) 1 x = 1)
    (hχφ₁ : ∀ j, ∀ y ∈ tsupport (φ₁ j), χ₁ j ((e₁ j).symm y) = 1)
    {G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hG : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) s, G (f • s) = f • G s) :
    G = ∑ a : (κ × ι) × (ν₁ × μ₁), (LinearMap.toSpanSingleton _ _
          ((t₁ a.2.1).cutoffFrameSection (χ₁ a.2.1) (hχ₁ a.2.1) (b₁ a.2.2))).restrictScalars ℂ ∘ₗ
        LinearMap.mulLeft ℂ
          (ContMDiffMap.ofReal ((e₁ a.2.1).cutoffPullback (he₁ a.2.1) (φ₁ a.2.1) 1) *
            (t₁ a.2.1).cutoffFrameCoeff (χ₁ a.2.1) (hχ₁ a.2.1)
              (b₁.coord a.2.2).toContinuousLinearMap
                (G ((t a.1.1).cutoffFrameSection (ρ a.1.1) (hρ a.1.1) (b a.1.2))) *
            ContMDiffMap.ofReal ((e a.1.1).cutoffPullback (he a.1.1) (ψ a.1.1) 1)) ∘ₗ
          (t a.1.1).cutoffFrameCoeff (ρ a.1.1) (hρ a.1.1)
            (b.coord a.1.2).toContinuousLinearMap := by
  ext1 u
  conv_lhs => rw [eq_sum_mulLeft_cutoffFrameCoeff_smul_cutoffFrameSection t hρ b hψ hρψ u]
  simp only [map_sum, hG, LinearMap.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  -- Expand the image `G σᵢₖ` of each cut-off frame section of `E` in the cut-off frames of `F`.
  conv_lhs => rw [eq_sum_mulLeft_cutoffFrameCoeff_smul_cutoffFrameSection t₁ hχ₁ b₁ hφ₁ hχφ₁ (G _)]
  simp only [Finset.smul_sum, smul_smul, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply, LinearMap.mulLeft_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  ring

/-- **Smooth families of bundle maps are continuous on the Sobolev scale.** Let `G p : Γ(E) → Γ(F)`
be operators linear over the complex-valued smooth functions, that is, smooth bundle maps from `E`
to `F`, depending on a parameter `p` of a real normed space and smooth jointly in `p` and the point
of `M`: for every smooth section `s` of `E`, the map `(p, x) ↦ (x, G p s x)` is smooth into the
total space of `F`. For source and target chart and frame data whose chart cutoffs add up to `1`
and whose frame cutoffs equal `1` over the chart cutoffs, the extensions
`H^s(M; E) → H^q(M; F)`, `q ≤ s`, of the `G p` depend continuously on `p` in the operator norm.
This is the bundle-map form of `TauCeti.continuous_sectionChartSobolevExtension_smul_id`. -/
theorem continuous_sectionChartSobolevExtension_of_map_smul {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P]
    {G : P → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hG : ∀ p (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) s, G p (f • s) = f • G p s)
    (hGs : ∀ s, ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, CoordinateSpace n))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W)) ∞ fun q : P × M ↦ TotalSpace.mk' W q.2 (G q.1 s q.2))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ₁ : ∀ x, ∑ j, (e₁ j).cutoffPullback (he₁ j) (φ₁ j) 1 x = 1)
    (hχφ₁ : ∀ j, ∀ y ∈ tsupport (φ₁ j), χ₁ j ((e₁ j).symm y) = 1) {s q : ℝ} (hq : q ≤ s) :
    Continuous fun p ↦
      sectionChartSobolevExtension he ψ t ρ hρ b he₁ φ₁ t₁ χ₁ hχ₁ b₁ (G p) s q := by
  have hq' : q ≤ s - 0 := by rwa [sub_zero]
  have hmem (p : P) (a : (κ × ι) × (ν₁ × μ₁)) :=
    toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
    (mulLeft_mem_classicalPseudodifferentialOperators
      (ContMDiffMap.ofReal ((e₁ a.2.1).cutoffPullback (he₁ a.2.1) (φ₁ a.2.1) 1) *
        (t₁ a.2.1).cutoffFrameCoeff (χ₁ a.2.1) (hχ₁ a.2.1) (b₁.coord a.2.2).toContinuousLinearMap
          (G p ((t a.1.1).cutoffFrameSection (ρ a.1.1) (hρ a.1.1) (b a.1.2))) *
        ContMDiffMap.ofReal ((e a.1.1).cutoffPullback (he a.1.1) (ψ a.1.1) 1)))
    (t a.1.1) (ρ a.1.1) (hρ a.1.1) (b.coord a.1.2).toContinuousLinearMap
    ((t₁ a.2.1).cutoffFrameSection (χ₁ a.2.1) (hχ₁ a.2.1) (b₁ a.2.2))
  -- Each `G p` is a finite sum of scalar multiplications tensored with cut-off frames.
  refine (continuous_congr fun p ↦ congrArg
    (fun T ↦ sectionChartSobolevExtension he ψ t ρ hρ b he₁ φ₁ t₁ χ₁ hχ₁ b₁ T s q)
    (eq_sum_toSpanSingleton_comp_mulLeft_comp_cutoffFrameCoeff t hρ b t₁ hχ₁ b₁ hψ hρψ hφ₁ hχφ₁
      (hG p))).2 ?_
  simp_rw [sectionChartSobolevExtension_sum_of_mem _ (fun a _ ↦ hmem _ a) hψ hρψ hq']
  refine continuous_finsetSum _ fun a _ ↦ ?_
  -- The multipliers `Φⱼ χⱼ b'ₗ*(t'ⱼ (G_p σᵢₖ)) Ψᵢ` are jointly smooth in `p` and the point of `M`.
  have hc : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun q : P × M ↦ (ContMDiffMap.ofReal ((e₁ a.2.1).cutoffPullback (he₁ a.2.1) (φ₁ a.2.1) 1) *
        (t₁ a.2.1).cutoffFrameCoeff (χ₁ a.2.1) (hχ₁ a.2.1) (b₁.coord a.2.2).toContinuousLinearMap
          (G q.1 ((t a.1.1).cutoffFrameSection (ρ a.1.1) (hρ a.1.1) (b a.1.2))) *
        ContMDiffMap.ofReal ((e a.1.1).cutoffPullback (he a.1.1) (ψ a.1.1) 1)) q.2 :=
    ((((ContMDiffMap.ofReal ((e₁ a.2.1).cutoffPullback (he₁ a.2.1) (φ₁ a.2.1) 1)).contMDiff.comp
      contMDiff_snd).mul ((t₁ a.2.1).contMDiff_cutoffFrameCoeff_of_contMDiff (χ₁ a.2.1) (hχ₁ a.2.1)
        (b₁.coord a.2.2).toContinuousLinearMap (σ := fun p ↦ G p
          ((t a.1.1).cutoffFrameSection (ρ a.1.1) (hρ a.1.1) (b a.1.2))) (hGs _))).mul
      ((ContMDiffMap.ofReal ((e a.1.1).cutoffPullback (he a.1.1) (ψ a.1.1) 1)).contMDiff.comp
        contMDiff_snd)).congr fun q ↦ by
      simp only [ContMDiffMap.coe_mul, Pi.mul_apply, Function.comp_apply]
  exact continuous_sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff
    (hc := he) (φ₀ := ψ) (hc' := he) (φ₁ := ψ) hψ hρψ hψ hψ
    (fun p ↦ mulLeft_mem_classicalPseudodifferentialOperators _) hq'
    (continuous_chartSobolevExtension_mulLeft hc hψ hq) (t a.1.1) (ρ a.1.1) (hρ a.1.1)
    (b.coord a.1.2).toContinuousLinearMap
    ((t₁ a.2.1).cutoffFrameSection (χ₁ a.2.1) (hχ₁ a.2.1) (b₁ a.2.2))

end BundleMap

end TauCeti
