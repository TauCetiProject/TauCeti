/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex.SobolevScale
public import TauCeti.Geometry.Manifold.VectorBundle.Section.IsometricAction.Representation
public import TauCeti.MeasureTheory.Function.LpSection.Action.ContMDiff
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.OrderReduction.Equivariant
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame

/-!
# The equivariant index of an elliptic operator of any real order

Let a compact Lie group `G` act smoothly on a compact manifold `M`, and smoothly by fibrewise linear
isometries `Φ` and `Ψ` on Hermitian bundles `E` and `F` over `M`. Let `P : Γ(E) → Γ(F)` be an
elliptic classical pseudodifferential operator of real order `m`, possibly negative, that commutes
with the representations of `G` on smooth sections
(`TauCeti.IsometricBundleAction.IsContMDiff.sectionRepresentation`). This file defines its
equivariant index

`ind_G P = [ker P] - [coker P]`

in the representation ring of `G` (`TauCeti.sectionEquivariantIndex`), as a function of `P`, `m` and
the two actions alone.

The extensions `H^s(M; E) → H^{s - m}(M; F)` of `P` have equivariant indices
(`TauCeti.sectionChartSobolevScaleEquivariantIndex`) whose construction uses charts, frames and
cutoffs, and which depend neither on these nor on `s`. The index of this file is their common value,
so statements about it carry no auxiliary data. It is also the equivariant index of the realization
of `P` in `L²(M, μ)` for an invariant measure `μ` when `m ≥ 0`
(`TauCeti.sectionChartSobolevEquivariantIndex`).

## Main definitions

* `TauCeti.sectionEquivariantIndex`: the equivariant index of an equivariant elliptic operator of
  real order.

## Main results

* `TauCeti.sectionChartSobolevScaleEquivariantIndex_eq_sectionEquivariantIndex`: it is the
  equivariant index of `P : H^s(M; E) → H^{s - m}(M; F)` for every `s` and all chart and frame data.
* `TauCeti.sectionChartSobolevEquivariantIndex_eq_sectionEquivariantIndex`: for `m ≥ 0` it is the
  equivariant index in `L²`.
* `TauCeti.repRingFinrank_sectionEquivariantIndex`: its virtual dimension is the index of `P`.
* `TauCeti.sectionEquivariantIndex_comp_of_bijective`: it does not change under composition on the
  right with an equivariant elliptic operator that is bijective on smooth sections.
* `TauCeti.IsSectionClassicalElliptic.exists_symbol_eq_smul_and_sectionEquivariantIndex_eq`:
  an equivariant elliptic operator can be brought to any real order without changing its equivariant
  index, multiplying its principal symbol by a positive function.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (the index of a `G`-invariant elliptic operator with values in `R(G)`, its
  independence of the Sobolev order, and the change of order).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup IG ∞ G] [IsTopologicalGroup G] [MulAction G M]
  [ContMDiffSMul IG 𝓘(ℝ, CoordinateSpace n) ∞ G M]
  {Φ : IsometricBundleAction ℂ V E G} {Ψ : IsometricBundleAction ℂ W F G}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

section Definition

variable [WeaklyLocallyCompactSpace G]
  (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
  (hΨ : Ψ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
  (hPG : hΦ.sectionRepresentation.IsIntertwiningMap hΨ.sectionRepresentation P)

/-- The index on the Sobolev scale formed with some chart and frame data. -/
private theorem exists_eq_sectionChartSobolevScaleEquivariantIndex :
    ∃ (x : contRepRing ℂ G) (N : ℕ) (e : Fin N → OpenPartialHomeomorph M (CoordinateSpace n))
      (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
      (t : Fin N → Trivialization V (π V E)) (_ : ∀ i, MemTrivializationAtlas (t i))
      (ρ : Fin N → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
      (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
      (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
      (N' : ℕ) (e' : Fin N' → OpenPartialHomeomorph M (CoordinateSpace n))
      (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
      (t' : Fin N' → Trivialization W (π W F)) (_ : ∀ j, MemTrivializationAtlas (t' j))
      (χ : Fin N' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
      (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
      (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
      (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1),
      x = sectionChartSobolevScaleEquivariantIndex he ψ t ρ hρ (Module.finBasis ℂ V) hψ hρψ he' φ t'
        χ hχ (Module.finBasis ℂ W) hφ hχφ hΦ.sectionRepresentation_smul
        hΦ.contMDiff_sectionRepresentation_apply hΨ.sectionRepresentation_smul
        hΨ.contMDiff_sectionRepresentation_apply hP hPe hPG.isIntertwining 0 := by
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  obtain ⟨N', c', φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  exact ⟨_, N, _, _, ψ, _, fun _ ↦ inferInstance, ρ, hρ, hψ, hρψ, N', _, _, φ, _,
    fun _ ↦ inferInstance, χ, hχ, hφ, hχφ, rfl⟩

open Classical in
/-- **The equivariant index of an elliptic operator of real order.** Let a Lie group `G` act
smoothly on a compact manifold `M`, and smoothly by fibrewise linear isometries `Φ` and `Ψ` on
Hermitian bundles `E` and `F` over `M`. For an elliptic classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of real order `m` that intertwines the representations of `G` on the smooth
sections, this is the virtual representation `[ker P] - [coker P]` in the representation ring of
`G`: the common value of the equivariant indices of the extensions `H^s(M; E) → H^{s - m}(M; F)` of
`P`, for all real `s` and all chart and frame data
(`TauCeti.sectionChartSobolevScaleEquivariantIndex_eq_sectionEquivariantIndex`). For other maps `P`
it is `0` by convention. -/
def sectionEquivariantIndex (m : ℝ)
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    contRepRing ℂ G :=
  if h : P ∈ sectionClassicalPseudodifferentialOperators m ∧ IsSectionClassicalElliptic m P ∧
      hΦ.sectionRepresentation.IsIntertwiningMap hΨ.sectionRepresentation P then
    (exists_eq_sectionChartSobolevScaleEquivariantIndex hΦ hΨ h.1 h.2.1 h.2.2).choose
  else 0

/-- The equivariant index of a map that is not an equivariant elliptic classical pseudodifferential
operator of order `m` is `0`. -/
theorem sectionEquivariantIndex_eq_zero_of_not
    (h : ¬(P ∈ sectionClassicalPseudodifferentialOperators m ∧ IsSectionClassicalElliptic m P ∧
      hΦ.sectionRepresentation.IsIntertwiningMap hΨ.sectionRepresentation P)) :
    sectionEquivariantIndex hΦ hΨ m P = 0 :=
  dite_eq_right h

/-- **The equivariant index is that on every Sobolev space.** For all chart and frame data and every
real `s`, the equivariant index of the extension `H^s(M; E) → H^{s - m}(M; F)` of `P` is the
equivariant index of `P`. -/
theorem sectionChartSobolevScaleEquivariantIndex_eq_sectionEquivariantIndex
    {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (b : Module.Basis κ ℂ V)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
    (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
    (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
    (b' : Module.Basis κ' ℂ W)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    sectionChartSobolevScaleEquivariantIndex he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        hΦ.sectionRepresentation_smul hΦ.contMDiff_sectionRepresentation_apply
        hΨ.sectionRepresentation_smul hΨ.contMDiff_sectionRepresentation_apply hP hPe
        hPG.isIntertwining s = sectionEquivariantIndex hΦ hΨ m P := by
  obtain ⟨N, e₂, he₂, ψ₂, t₂, _, ρ₂, hρ₂, hψ₂, hρψ₂, N', e₂', he₂', φ₂, t₂', _, χ₂, hχ₂, hφ₂, hχφ₂,
    h⟩ := (exists_eq_sectionChartSobolevScaleEquivariantIndex hΦ hΨ hP hPe hPG).choose_spec
  rw [sectionEquivariantIndex, dite_eq_left ⟨hP, hPe, hPG⟩, h]
  exact (sectionChartSobolevScaleEquivariantIndex_eq he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ _
    _ _ _ hP hPe hPG.isIntertwining 0 s).trans <|
      (sectionChartSobolevScaleEquivariantIndex_congr he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ _
        _ _ _ hP hPe hPG.isIntertwining he₂ ψ₂ t₂ ρ₂ hρ₂ _ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ _ hφ₂ hχφ₂
        0).symm

include hP hPe hPG in
/-- **The equivariant index refines the index**: its virtual dimension is the index
`dim ker P - dim (Γ(F) ⧸ P Γ(E))` of `P` on smooth sections. -/
theorem repRingFinrank_sectionEquivariantIndex :
    repRingFinrank ℂ G (contRepRingToRepRing ℂ G (sectionEquivariantIndex hΦ hΨ m P)) =
      P.index := by
  obtain ⟨N, e, he, ψ, t, _, ρ, hρ, hψ, hρψ, N', e', he', φ, t', _, χ, hχ, hφ, hχφ, h⟩ :=
    (exists_eq_sectionChartSobolevScaleEquivariantIndex hΦ hΨ hP hPe hPG).choose_spec
  rw [sectionEquivariantIndex, dite_eq_left ⟨hP, hPe, hPG⟩, h,
    repRingFinrank_sectionChartSobolevScaleEquivariantIndex]

include hP hPe hPG in
/-- **Composing with an invertible equivariant operator keeps the equivariant index.** Let `B` be
an equivariant elliptic classical pseudodifferential operator of real order `m'` from the smooth
sections of a bundle `D` to those of `E` that is bijective on smooth sections. Then `P ∘ B`, of
order `m + m'`, has the equivariant index of `P`. -/
theorem sectionEquivariantIndex_comp_of_bijective
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    {D : M → Type*} [TopologicalSpace (TotalSpace U D)] [∀ x, NormedAddCommGroup (D x)]
    [∀ x, InnerProductSpace ℂ (D x)] [FiberBundle U D] [VectorBundle ℝ U D] [VectorBundle ℂ U D]
    [ContMDiffVectorBundle ∞ U D 𝓘(ℝ, CoordinateSpace n)]
    {Θ : IsometricBundleAction ℂ U D G} (hΘ : Θ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    {B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, D⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m' : ℝ}
    (hB : B ∈ sectionClassicalPseudodifferentialOperators m')
    (hBe : IsSectionClassicalElliptic m' B)
    (hBG : hΘ.sectionRepresentation.IsIntertwiningMap hΦ.sectionRepresentation B)
    (hBb : Function.Bijective B) :
    sectionEquivariantIndex hΘ hΨ (m + m') (P ∘ₗ B) = sectionEquivariantIndex hΦ hΨ m P := by
  obtain ⟨N, e, he, ψ, t, _, ρ, hρ, hψ, hρψ, N', e', he', φ, t', _, χ, hχ, hφ, hχφ, h⟩ :=
    (exists_eq_sectionChartSobolevScaleEquivariantIndex hΦ hΨ hP hPe hPG).choose_spec
  obtain ⟨N₀, c₀, ψ₀, ρ₀, hψ₀, hρ₀, hρψ₀⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := U) (V := D)
  rw [← sectionChartSobolevScaleEquivariantIndex_eq_sectionEquivariantIndex hΘ hΨ
    (comp_mem_sectionClassicalPseudodifferentialOperators hP hB) (hPe.comp hP hB hBe)
    ⟨fun g u ↦ by
      simp only [LinearMap.comp_apply, hBG.isIntertwining, hPG.isIntertwining]⟩
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (c₀ i)) ψ₀ _ ρ₀ hρ₀ (Module.finBasis ℂ U) hψ₀ hρψ₀
    he' φ t' χ hχ (Module.finBasis ℂ W) hφ hχφ 0,
    sectionEquivariantIndex, dite_eq_left ⟨hP, hPe, hPG⟩, h]
  exact sectionChartSobolevScaleEquivariantIndex_comp_of_bijective he ψ t ρ hρ _ hψ hρψ he' φ t'
    χ hχ _ hφ hχφ _ _ _ _ hP hPe hPG.isIntertwining _ ψ₀ _ ρ₀ hρ₀ _ hψ₀ hρψ₀ _ _ hB hBe
    hBG.isIntertwining hBb 0 0

end Definition

section L2

variable [WeaklyLocallyCompactSpace G]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  [ContinuousFiberNorm V E] [ContinuousFiberNorm W F]

/-- **The equivariant index is that of the realization in `L²`.** If `G` preserves a finite measure
`μ` on `M` with a smooth positive density and `P` has order `m ≥ 0`, then the equivariant index of
`P` is the equivariant index `TauCeti.sectionChartSobolevEquivariantIndex` of the realization of `P`
in `L²`, for all chart and frame data. -/
theorem sectionChartSobolevEquivariantIndex_eq_sectionEquivariantIndex
    {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (b : Module.Basis κ ℂ V)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
    (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
    (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
    (b' : Module.Basis κ' ℂ W)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (hm : 0 ≤ m)
    (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ)
    (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hΨ : Ψ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y))) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG
        hP hPe hΦ.exists_contMDiffSection_apply_eq hPG
        (hΦ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
        (hΨ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top) =
      sectionEquivariantIndex hΦ hΨ m P := by
  rw [← sectionChartSobolevScaleEquivariantIndex_eq_sectionEquivariantIndex hΦ hΨ hP hPe
    ((hΦ.isIntertwiningMap_sectionRepresentation_iff hΨ).2 hPG) he ψ t ρ
    hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ 0]
  exact (sectionChartSobolevScaleEquivariantIndex_eq_sectionChartSobolevEquivariantIndex hμ he ψ t ρ
    hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ _ _ _ _ hP hPe Φ Ψ hμG hm
    hΦ.sectionRepresentation_apply_apply hΨ.sectionRepresentation_apply_apply hPG 0).symm

end L2

/-- **An equivariant elliptic operator can be brought to any real order without changing its
equivariant index.** Let a compact Lie group `G` act smoothly on a compact manifold `M`, and
smoothly by fibrewise linear isometries on Hermitian bundles `E` and `F` over `M`, and let the
metric of `E` be smooth. Let `P : Γ(E) → Γ(F)` be an equivariant elliptic classical
pseudodifferential operator of real order `m`. For every real `k` there is an equivariant elliptic
classical operator `N : Γ(E) → Γ(F)` of order `k` with the equivariant index of `P`, whose principal
symbol is that of `P` multiplied by a positive function `w` of the nonzero covectors. Both orders
may be negative. -/
theorem IsSectionClassicalElliptic.exists_symbol_eq_smul_and_sectionEquivariantIndex_eq
    [IG.Boundaryless] [CompactSpace G]
    (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hΨ : Ψ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hPG : hΦ.sectionRepresentation.IsIntertwiningMap hΨ.sectionRepresentation P) (k : ℝ) :
    ∃ N ∈ (sectionClassicalPseudodifferentialOperators k :
        Submodule ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)),
      IsSectionClassicalElliptic k N ∧
      hΦ.sectionRepresentation.IsIntertwiningMap hΨ.sectionRepresentation N ∧
      (∃ w : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ,
        (∀ x ξ, ξ ≠ 0 → 0 < w x ξ) ∧ ∀ x ξ, ξ ≠ 0 →
          sectionClassicalPrincipalSymbol k N x ξ =
            (w x ξ : ℂ) • sectionClassicalPrincipalSymbol m P x ξ) ∧
      sectionEquivariantIndex hΦ hΨ k N = sectionEquivariantIndex hΦ hΨ m P := by
  -- `N = P ∘ B` for an invertible equivariant operator `B` of order `k - m`.
  obtain ⟨B, hB, hBe, hBb, ⟨w, hw, hBσ⟩, hBG⟩ :=
    exists_bijective_sectionClassicalPrincipalSymbol_eq_smul_id_and_apply_eq hΦ hE (k - m)
  rw [← hΦ.isIntertwiningMap_sectionRepresentation_iff hΦ] at hBG
  obtain ⟨k', rfl⟩ : ∃ k', k = m + k' := ⟨k - m, by ring⟩
  rw [add_sub_cancel_left] at hB hBe hBσ
  refine ⟨P ∘ₗ B, comp_mem_sectionClassicalPseudodifferentialOperators hP hB, hPe.comp hP hB hBe,
    ⟨fun g u ↦ by simp only [LinearMap.comp_apply, hBG.isIntertwining, hPG.isIntertwining]⟩,
    ⟨w, hw, fun x ξ hξ ↦ ?_⟩,
    sectionEquivariantIndex_comp_of_bijective hΦ hΨ hP hPe hPG hΦ hB hBe hBG hBb⟩
  rw [sectionClassicalPrincipalSymbol_comp hP hB, hBσ x ξ hξ, LinearMap.comp_smul,
    LinearMap.comp_id]

end TauCeti
