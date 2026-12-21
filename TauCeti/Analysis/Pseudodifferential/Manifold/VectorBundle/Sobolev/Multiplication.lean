/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Multiplication

/-!
# Smooth families of functions and bundle maps on the Sobolev scale of a vector bundle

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

More generally, a bundle map `A : Γ(E) → Γ(F)` into a second such bundle, that is, an operator
linear over the complex-valued smooth functions, is a classical pseudodifferential operator of
order `0` (`TauCeti.mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul`). Along a
family `A p` such that `(p, x) ↦ A p s x` is smooth into the total space of `F` for every smooth
section `s`, the extensions `H^s(M; E) → H^q(M; F)` depend continuously on `p` in the operator
norm, when the target data of `F` also have chart cutoffs adding up to `1`
(`TauCeti.continuous_sectionChartSobolevExtension_of_map_smul`).

Such multiplications arise when the reference density of the `L²` pairing changes: for a nowhere
vanishing `g`, multiplication by `g` is a unitary from `L²(E, |g|² μ)` to `L²(E, μ)`, and its
continuity on the Sobolev scale along a family `g p` is what transports statements for a fixed
density to a family of densities. Bundle automorphisms `G p` play the same role for a family of
Hermitian metrics `h(G p ·, G p ·)` on `E`.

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

A bundle map `A` is linear over the smooth functions, so expanding `u` in the frames of `E` and
each `A (ρᵢ tᵢ⁻¹ b_k)` in the cut-off frames `χⱼ t'ⱼ⁻¹ b'_l` of `F` gives

`A u = ∑ᵢ ∑ₖ ∑ⱼ ∑ₗ (Φⱼ · χⱼ b'_l*(t'ⱼ (A (ρᵢ tᵢ⁻¹ b_k))) · Ψᵢ) ρᵢ b_k*(tᵢ u) · χⱼ t'ⱼ⁻¹ b'_l`,

with `Φⱼ` the chart cutoffs of `F` read on `M`. For a family `A p`, the scalar coefficients are
jointly smooth in `p` and the point of `M`
(`Bundle.Trivialization.contMDiff_cutoffFrameCoeff_of_contMDiff`), and the same argument applies.

## Main results

* `TauCeti.continuous_sectionChartSobolevExtension_smul_id`: for a family `g p` of complex-valued
  smooth functions jointly smooth in `p` and the point of `M`, the extensions
  `H^s(M; E) → H^q(M; E)`, `q ≤ s`, of the multiplications by `g p` depend continuously on `p` in
  the operator norm.
* `TauCeti.continuous_sectionChartSobolevExtension_of_map_smul`: for a family `A p` of bundle maps
  from `E` to `F` that is jointly smooth in `p` and the point of `M`, the extensions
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

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- A section `u` is the sum over the charts `eᵢ` and the basis vectors `b_k` of the cut-off frame
sections `ρᵢ tᵢ⁻¹ b_k` multiplied by the coefficients `Ψᵢ · ρᵢ b_k*(tᵢ u)`, where `Ψᵢ = ψᵢ ∘ eᵢ` add
up to `1` and `ρᵢ = 1` on `eᵢ⁻¹(supp ψᵢ)`. -/
private theorem eq_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    u = ∑ i, ∑ k, (ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1) *
      (t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u) •
        (t i).cutoffFrameSection (ρ i) (hρ i) (b k) := by
  -- `ρᵢ = 1` wherever `Ψᵢ = ψᵢ ∘ eᵢ` does not vanish.
  have hΨρ (i : κ) (x : M) (hx : (e i).cutoffPullback (he i) (ψ i) 1 x ≠ 0) : ρ i x = 1 := by
    obtain ⟨y, hy, rfl⟩ :=
      (e i).tsupport_cutoffPullback_subset (he i) (ψ i) 1 (subset_tsupport _ hx)
    exact hρψ i y hy
  -- `u = ∑ᵢ Ψᵢ u`, and each `Ψᵢ u` is expanded in the cut-off frames of `tᵢ`.
  have h1 : ∑ i, ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1) = 1 := by
    ext x
    simp [← Complex.ofReal_sum, hψ x]
  have hu : u = ∑ i, ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1) • u := by
    rw [← Finset.sum_smul, h1, one_smul]
  conv_lhs => rw [hu]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(t i).smul_eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection (ρ i) (hρ i) _ (hΨρ i) b u]
  simp only [LinearMap.mulLeft_apply]

section SameBundle

variable {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization V (π V E)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ V}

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
  ext u : 1
  conv_lhs => rw [LinearMap.smul_apply, LinearMap.id_apply,
    eq_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection (t := t) (hρ := hρ) (b := b) hψ hρψ u]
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

end SameBundle

section BundleMap

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W}

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- A bundle map `A : Γ(E) → Γ(F)` is the sum over the charts `eᵢ`, `e'ⱼ` and the basis vectors
`b_k`, `b'_l` of the multiplications of the frame coefficients `ρᵢ b_k*(tᵢ u)` by
`Φⱼ · χⱼ b'_l*(t'ⱼ (A (ρᵢ tᵢ⁻¹ b_k))) · Ψᵢ`, tensored with the cut-off frame sections
`χⱼ t'ⱼ⁻¹ b'_l`. Here `Ψᵢ = ψᵢ ∘ eᵢ` and `Φⱼ = φⱼ ∘ e'ⱼ` add up to `1`, `ρᵢ = 1` on
`eᵢ⁻¹(supp ψᵢ)` and `χⱼ = 1` on `e'ⱼ⁻¹(supp φⱼ)`. -/
private theorem eq_sum_of_map_smul
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hA : ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) s, A (f • s) = f • A s)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) :
    A = ∑ i, ∑ k, ∑ j, ∑ l, (LinearMap.toSpanSingleton _ _
          ((t' j).cutoffFrameSection (χ j) (hχ j) (b' l))).restrictScalars ℂ ∘ₗ
        LinearMap.mulLeft ℂ (ContMDiffMap.ofReal ((e' j).cutoffPullback (he' j) (φ j) 1) *
            (t' j).cutoffFrameCoeff (χ j) (hχ j) (b'.coord l).toContinuousLinearMap
              (A ((t i).cutoffFrameSection (ρ i) (hρ i) (b k))) *
          ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1)) ∘ₗ
          (t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap := by
  ext u : 1
  -- Expand `u` in the frames of `E`, then each `A (ρᵢ tᵢ⁻¹ b_k)` in the frames of `F`.
  conv_lhs => rw [eq_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection (t := t) (hρ := hρ) (b := b)
    hψ hρψ u]
  simp only [map_sum, hA, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [eq_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection (t := t') (hρ := hχ)
    (b := b') hφ hχφ (A ((t i).cutoffFrameSection (ρ i) (hρ i) (b k)))]
  simp only [Finset.smul_sum, smul_smul, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply, LinearMap.mulLeft_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  ring

/-- **Smooth families of bundle maps are continuous on the Sobolev scale.** Let `A p : Γ(E) → Γ(F)`
be bundle maps, that is, operators linear over the complex-valued smooth functions on `M`,
depending on a parameter `p` of a real normed space, such that for every smooth section `s` of `E`
the map `(p, x) ↦ A p s x` into the total space of `F` is smooth jointly in `p` and `x`. For source
chart and frame data for `E` and target chart and frame data for `F` whose chart cutoffs
`ψᵢ ∘ eᵢ` add up to `1` and whose frame cutoffs `ρᵢ` equal `1` on `eᵢ⁻¹(supp ψᵢ)`, the extensions
`H^s(M; E) → H^q(M; F)`, `q ≤ s`, of the `A p` depend continuously on `p` in the operator norm.

Each `A p` is a classical pseudodifferential operator of order `0`
(`TauCeti.mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul`). For instance, this
applies to a smooth family of bundle automorphisms `G p` of `E` and to the family of their
inverses. -/
theorem continuous_sectionChartSobolevExtension_of_map_smul {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P]
    {A : P → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hA : ∀ p (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) s, A p (f • s) = f • A p s)
    (hAs : ∀ s, ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, CoordinateSpace n))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W)) ∞
        fun z : P × M ↦ TotalSpace.mk' W z.2 (A z.1 s z.2))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {s q : ℝ} (hq : q ≤ s) :
    Continuous fun p ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (A p) s q := by
  have hq' : q ≤ s - 0 := by rwa [sub_zero]
  have hmem (p : P) (i : κ) (k : ι) (j : ν) (l : μ) :=
    toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
    (mulLeft_mem_classicalPseudodifferentialOperators
      (ContMDiffMap.ofReal ((e' j).cutoffPullback (he' j) (φ j) 1) *
        (t' j).cutoffFrameCoeff (χ j) (hχ j) (b'.coord l).toContinuousLinearMap
          (A p ((t i).cutoffFrameSection (ρ i) (hρ i) (b k))) *
        ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1))) (t i) (ρ i) (hρ i)
    (b.coord k).toContinuousLinearMap ((t' j).cutoffFrameSection (χ j) (hχ j) (b' l))
  -- Split each `A p` into scalar multiplications tensored with cut-off frames.
  have hdec (p : P) := congrArg (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' · s q)
    (eq_sum_of_map_smul (t := t) (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') (hA p) hψ
      hρψ hφ hχφ)
  simp only [sectionChartSobolevExtension_sum_of_mem _
    (fun i _ ↦ Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.sum_mem _ fun l _ ↦ hmem _ i k j l) hψ hρψ hq',
    sectionChartSobolevExtension_sum_of_mem _ (fun k _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.sum_mem _ fun l _ ↦ hmem _ _ k j l) hψ hρψ hq',
    sectionChartSobolevExtension_sum_of_mem _ (fun j _ ↦ Submodule.sum_mem _ fun l _ ↦
      hmem _ _ _ j l) hψ hρψ hq',
    sectionChartSobolevExtension_sum_of_mem _ (fun l _ ↦ hmem _ _ _ _ l) hψ hρψ hq'] at hdec
  refine Continuous.congr ?_ fun p ↦ (hdec p).symm
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦ ?_
  -- The coefficients `Φⱼ · χⱼ b'_l*(t'ⱼ (A p (ρᵢ tᵢ⁻¹ b_k))) · Ψᵢ` are jointly smooth in `p` and
  -- the point of `M`, so their scalar multiplications are continuous in `p`.
  have hg : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun z : P × M ↦ (ContMDiffMap.ofReal ((e' j).cutoffPullback (he' j) (φ j) 1) *
        (t' j).cutoffFrameCoeff (χ j) (hχ j) (b'.coord l).toContinuousLinearMap
          (A z.1 ((t i).cutoffFrameSection (ρ i) (hρ i) (b k))) *
        ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1)) z.2 :=
    ((((ContMDiffMap.ofReal ((e' j).cutoffPullback (he' j) (φ j) 1)).contMDiff.comp
      contMDiff_snd).mul ((t' j).contMDiff_cutoffFrameCoeff_of_contMDiff (χ j) (hχ j)
        (b'.coord l).toContinuousLinearMap
        (h := fun p ↦ A p ((t i).cutoffFrameSection (ρ i) (hρ i) (b k))) (hAs _))).mul
      ((ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1)).contMDiff.comp
        contMDiff_snd)).congr fun z ↦ by
      simp only [ContMDiffMap.coe_mul, Pi.mul_apply, Function.comp_apply]
  exact continuous_sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff
    (hc := he) (φ₀ := ψ) (hc' := he) (φ₁ := ψ) hψ hρψ hψ hψ
    (fun p ↦ mulLeft_mem_classicalPseudodifferentialOperators _) hq'
    (continuous_chartSobolevExtension_mulLeft hg hψ hq) (t i) (ρ i) (hρ i)
    (b.coord k).toContinuousLinearMap ((t' j).cutoffFrameSection (χ j) (hχ j) (b' l))

end BundleMap

end TauCeti
