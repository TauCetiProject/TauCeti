/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Compression
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.Compression
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PatchedQuantization
import TauCeti.Algebra.GroupWithZero.Indicator
import TauCeti.Topology.Algebra.Support

/-!
# Full symbols of operators between bundles and compatible families of local symbols

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres `V` and `W`. The full symbol of a classical pseudodifferential
operator `P : Γ(E) → Γ(F)` is only defined chart by chart, in frames, and modulo smoothing
symbols. Let `e` be a chart whose source lies in the base sets of trivializations `t` of `E` and
`t'` of `F`. A classical symbol `a` on `ℝⁿ` with values in `V →L[ℂ] W` is a **full symbol of `P` in
the chart `e` and the frames `t`, `t'`** (`TauCeti.HasSectionChartFullSymbol`) when for all cutoffs
`φ`, `ψ` with compact supports in the chart target, the compression `s ↦ φ · P (ψ s)` and the chart
quantization `s ↦ t'⁻¹ (φ · Op(a) (ψ · t(s ∘ e⁻¹))) ∘ e`
(`OpenPartialHomeomorph.sectionChartQuantization`) differ by an operator of order `-∞`
(`TauCeti.sectionSmoothingPseudodifferentialOperators`); here `φ` and `ψ` are read on `M` through
the chart. Only the values of `a` over the chart target matter.

The full symbols of one operator in two charts and two pairs of frames are related on the overlap:
the two chart quantizations, localized by the cutoffs of both charts, agree modulo order `-∞`
(`TauCeti.HasSectionChartFullSymbol.isSectionChartSymbolCompatible`). This is the relation
`TauCeti.IsSectionChartSymbolCompatible`. It compares the operators, not the symbols: it only asks
the localized chart quantizations of the two symbols to agree modulo order `-∞`. Read in the second
chart and frames, a quantization in the first chart and frames is the quantization of a symbol
with the complete expansion of the change of coordinates followed by the change of frames
(`OpenPartialHomeomorph.exists_isAsymptoticSum_sectionChartQuantization_chartCutoffSection_eq`).
So compatibility says exactly that on the overlap the full symbols are related by these
expansions, modulo smoothing symbols, and not only through their principal symbols
(`TauCeti.isSectionChartSymbolCompatible_iff_forall_isAsymptoticSum_frameChange_kuranishiTerm`):
for the transition map `κ = e ∘ e'⁻¹` and overlap cutoffs `Φ`, `Ψ`, the compression `Φ (a' # Ψ)`
of the symbol `a'` in `e'` is an asymptotic sum `∑ₖ G' (Tₖ(a) # G)`, where `Tₖ(a)` are the terms
of the change of coordinates of the symbol `a` in `e` (`TauCeti.kuranishiTerm`) and `G'`, `G` the
transitions between the frames cut off by `Φ` and `Ψ` (`TauCeti.Symbol.frameChange`).

Conversely, a compatible family of full local symbols determines a classical pseudodifferential
operator between the bundles modulo order `-∞`, independently of the atlas, the frames, the
partition of unity and the cutoffs used to patch it:

* `TauCeti.sub_mem_sectionSmoothingPseudodifferentialOperators_iff_hasSectionChartFullSymbol`: an
  operator is determined modulo order `-∞` by its full symbols in the charts of a covering family.
  This rests on the locality of the order `-∞`,
  `TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_smul_comp_smul_mem`.
* `TauCeti.hasSectionChartFullSymbol_sectionPatchedQuantization`: the patched quantization
  `∑ᵢ Op_{eᵢ}(aᵢ)` (`TauCeti.sectionPatchedQuantization`) of a family `aᵢ`, for chart cutoffs `φᵢ`
  adding up to `1` and cutoffs `ψᵢ` equal to `1` near the supports of the `φᵢ`, has the full symbol
  `b` in every chart and pair of frames in which `b` is compatible with all the `aᵢ`. In
  particular, for a compatible family, the patched quantization has the full symbol `aⱼ` in every
  chart `eⱼ` of the family.
* `TauCeti.sectionPatchedQuantization_sub_mem_sectionSmoothingPseudodifferentialOperators`:
  the patched quantizations of two compatible families, mutually compatible, differ by an operator
  of order `-∞`. Taking the same family twice, the patched quantization of a compatible family does
  not depend on the partition of unity and the cutoffs modulo order `-∞`.

These are the bundle versions of `TauCeti.HasChartFullSymbol`, `TauCeti.IsChartSymbolCompatible`
and their properties (`Manifold/FullSymbol.lean`), and the proofs follow theirs.

## Main definitions

* `TauCeti.HasSectionChartFullSymbol P he t hE t' hF a`: `a` is a full symbol of `P` in the chart
  `e` and the frames `t`, `t'`, modulo order `-∞`.
* `TauCeti.IsSectionChartSymbolCompatible`: two symbols, each in a chart and a pair of frames, agree
  on the chart overlap modulo order `-∞`.

## Main results

* `TauCeti.HasSectionChartFullSymbol.isSectionChartSymbolCompatible`: the full symbols of one
  operator in two charts and pairs of frames are compatible.
* `TauCeti.isSectionChartSymbolCompatible_iff_forall_isAsymptoticSum_frameChange_kuranishiTerm`:
  compatibility is the complete change of coordinates and frames of the full symbols, modulo
  smoothing symbols.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem
  18.1.17 and Definition 18.1.20 (pseudodifferential operators between sections of vector bundles).
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Propositions 5.1 and 5.2.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Distributions Manifold SchwartzMap Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m m' : ℝ}
  {P P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {e e' : OpenPartialHomeomorph M (CoordinateSpace n)}

/-! ### Full symbols in a chart and frames -/

/-- **A full symbol in a chart and frames.** Let `e` be a chart whose source lies in the base sets
of trivializations `t` of `E` and `t'` of `F`. The classical symbol `a` with values in `V →L[ℂ] W`
is a full symbol of the operator `P : Γ(E) → Γ(F)` in the chart `e` and the frames `t`, `t'`,
modulo order `-∞`, when for all cutoffs `φ`, `ψ` with compact supports in the chart target the
compression `s ↦ φ · P (ψ s)` differs from the chart quantization
`s ↦ t'⁻¹ (φ · Op(a) (ψ · t(s ∘ e⁻¹))) ∘ e` by an operator of order `-∞`. The cutoffs are read on
`M` through the chart and extended by `0`. -/
def HasSectionChartFullSymbol
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t] (hE : e.source ⊆ t.baseSet)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (hF : e.source ⊆ t'.baseSet)
    (a : ClassicalSymbol n V W m) : Prop :=
  ∀ φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ),
    e.complexCutoffPullback he φ 1 • (P ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id)) -
        e.sectionChartQuantization he t t' φ ψ ((e.symm_image_tsupport_subset_source φ).trans hF)
          ((e.symm_image_tsupport_subset_source ψ).trans hE) a ∈
      sectionSmoothingPseudodifferentialOperators

/-- **Compatible symbols in two charts and frames.** Let `e` be a chart whose source lies in the
base sets of trivializations `t` of `E` and `t'` of `F`, and `e'` a chart whose source lies in the
base sets of trivializations `t₂` of `E` and `t₂'` of `F`. The classical symbol `a` in `e`, `t`,
`t'` and the classical symbol `a'` in `e'`, `t₂`, `t₂'` are compatible when their chart
quantizations agree on the chart overlap modulo order `-∞`: for cutoffs `φ`, `ψ` in `e` and `ρ`,
`τ` in `e'`, all read on `M`, the operators `ρ Op_e(a) τ` and `φ Op_{e'}(a') ψ`, where `Op_e(a)`
is localized by `φ` and `ψ` and `Op_{e'}(a')` by `ρ` and `τ`, differ by an operator of order `-∞`.
Both are the localization of the same operator to `φ ρ` on the left and `ψ τ` on the right. The
full symbols of one operator in two charts are compatible
(`TauCeti.HasSectionChartFullSymbol.isSectionChartSymbolCompatible`). -/
def IsSectionChartSymbolCompatible
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t] (hE : e.source ⊆ t.baseSet)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (hF : e.source ⊆ t'.baseSet)
    (a : ClassicalSymbol n V W m)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t₂ : Trivialization V (π V E)) [MemTrivializationAtlas t₂] (hE₂ : e'.source ⊆ t₂.baseSet)
    (t₂' : Trivialization W (π W F)) [MemTrivializationAtlas t₂'] (hF₂ : e'.source ⊆ t₂'.baseSet)
    (a' : ClassicalSymbol n V W m') : Prop :=
  ∀ (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ρ τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)),
    e'.complexCutoffPullback he' ρ 1 •
        (e.sectionChartQuantization he t t' φ ψ ((e.symm_image_tsupport_subset_source φ).trans hF)
            ((e.symm_image_tsupport_subset_source ψ).trans hE) a ∘ₗ
          (e'.complexCutoffPullback he' τ 1 • LinearMap.id)) -
      e.complexCutoffPullback he φ 1 •
        (e'.sectionChartQuantization he' t₂ t₂' ρ τ
            ((e'.symm_image_tsupport_subset_source ρ).trans hF₂)
            ((e'.symm_image_tsupport_subset_source τ).trans hE₂) a' ∘ₗ
          (e.complexCutoffPullback he ψ 1 • LinearMap.id)) ∈
      sectionSmoothingPseudodifferentialOperators

variable {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {t t₂ : Trivialization V (π V E)} [MemTrivializationAtlas t] [MemTrivializationAtlas t₂]
  {t' t₂' : Trivialization W (π W F)} [MemTrivializationAtlas t'] [MemTrivializationAtlas t₂']
  {hE : e.source ⊆ t.baseSet} {hF : e.source ⊆ t'.baseSet}
  {hE₂ : e'.source ⊆ t₂.baseSet} {hF₂ : e'.source ⊆ t₂'.baseSet}
  {a : ClassicalSymbol n V W m} {a' : ClassicalSymbol n V W m'}

theorem hasSectionChartFullSymbol_iff :
    HasSectionChartFullSymbol P he t hE t' hF a ↔ ∀ φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ),
      e.complexCutoffPullback he φ 1 • (P ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id)) -
          e.sectionChartQuantization he t t' φ ψ ((e.symm_image_tsupport_subset_source φ).trans hF)
            ((e.symm_image_tsupport_subset_source ψ).trans hE) a ∈
        sectionSmoothingPseudodifferentialOperators :=
  Iff.rfl

theorem isSectionChartSymbolCompatible_iff :
    IsSectionChartSymbolCompatible he t hE t' hF a he' t₂ hE₂ t₂' hF₂ a' ↔
      ∀ (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ρ τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)),
        e'.complexCutoffPullback he' ρ 1 •
            (e.sectionChartQuantization he t t' φ ψ
                ((e.symm_image_tsupport_subset_source φ).trans hF)
                ((e.symm_image_tsupport_subset_source ψ).trans hE) a ∘ₗ
              (e'.complexCutoffPullback he' τ 1 • LinearMap.id)) -
          e.complexCutoffPullback he φ 1 •
            (e'.sectionChartQuantization he' t₂ t₂' ρ τ
                ((e'.symm_image_tsupport_subset_source ρ).trans hF₂)
                ((e'.symm_image_tsupport_subset_source τ).trans hE₂) a' ∘ₗ
              (e.complexCutoffPullback he ψ 1 • LinearMap.id)) ∈
          sectionSmoothingPseudodifferentialOperators :=
  Iff.rfl

/-- A full symbol of `P` is a full symbol of every operator differing from `P` by an operator of
order `-∞`. -/
theorem HasSectionChartFullSymbol.of_sub_mem (ha : HasSectionChartFullSymbol P he t hE t' hF a)
    (hPP' : P - P' ∈ sectionSmoothingPseudodifferentialOperators) :
    HasSectionChartFullSymbol P' he t hE t' hF a := fun φ ψ ↦ by
  set Φ := e.complexCutoffPullback he φ 1
  set Ψ := e.complexCutoffPullback he ψ 1
  set C := e.sectionChartQuantization he t t' φ ψ
    ((e.symm_image_tsupport_subset_source φ).trans hF)
    ((e.symm_image_tsupport_subset_source ψ).trans hE) a
  have key : Φ • (P' ∘ₗ (Ψ • LinearMap.id)) - C =
      (Φ • (P ∘ₗ (Ψ • LinearMap.id)) - C) - Φ • ((P - P') ∘ₗ (Ψ • LinearMap.id)) := by
    rw [LinearMap.sub_comp, smul_sub]
    abel
  rw [key]
  exact sub_mem (ha φ ψ) (smul_mem_sectionSmoothingPseudodifferentialOperators
    (comp_smul_mem_sectionSmoothingPseudodifferentialOperators hPP' Ψ) Φ)

/-- Compatibility of symbols in two charts and frames is symmetric. -/
theorem IsSectionChartSymbolCompatible.symm
    (h : IsSectionChartSymbolCompatible he t hE t' hF a he' t₂ hE₂ t₂' hF₂ a') :
    IsSectionChartSymbolCompatible he' t₂ hE₂ t₂' hF₂ a' he t hE t' hF a := fun ρ τ φ ψ ↦ by
  rw [← neg_sub]
  exact neg_mem (h φ ψ ρ τ)

/-- **A symbol is compatible with itself.** In a single chart and pair of frames, the operators
`ρ Op(a) τ` localized by `φ` and `ψ` and `φ Op(a) ψ` localized by `ρ` and `τ` are equal: both are
`s ↦ t'⁻¹ (φ ρ · Op(a) (ψ τ · t(s ∘ e⁻¹))) ∘ e`. -/
theorem isSectionChartSymbolCompatible_self :
    IsSectionChartSymbolCompatible he t hE t' hF a he t hE t' hF a := fun φ ψ ρ τ ↦ by
  convert zero_mem (sectionSmoothingPseudodifferentialOperators (n := n) (M := M) (V := V)
    (E := E) (W := W) (F := F)) using 1
  rw [sub_eq_zero]
  ext s x
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra]
  by_cases hx : x ∈ e.source
  · rw [OpenPartialHomeomorph.sectionChartQuantization_apply_of_mem he t t' _ _ _ _ a _ hx,
      OpenPartialHomeomorph.sectionChartQuantization_apply_of_mem he t t' _ _ _ _ a _ hx,
      OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_smul_comm he t ψ τ _
        ((e.symm_image_tsupport_subset_source τ).trans hE),
      OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hx,
      OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hx]
    simp only [ContMDiffMap.coe_one, Pi.one_apply, Complex.real_smul, mul_one]
    rw [← Complex.coe_smul (φ (e x)), ← Complex.coe_smul (ρ (e x)), map_smul (t'.symmL ℂ x),
      map_smul (t'.symmL ℂ x), smul_smul, smul_smul, mul_comm]
  · rw [OpenPartialHomeomorph.sectionChartQuantization_apply_of_notMem he t t' _ _ _ _ a _ hx,
      OpenPartialHomeomorph.sectionChartQuantization_apply_of_notMem he t t' _ _ _ _ a _ hx,
      smul_zero, smul_zero]

/-- **The full symbols of one operator in two charts are compatible.** If `a` is a full symbol of
`P` in the chart `e` and frames `t`, `t'`, and `a'` a full symbol of `P` in the chart `e'` and
frames `t₂`, `t₂'`, then `a` and `a'` agree on the chart overlap modulo order `-∞`: both
localizations are `φ ρ P ψ τ` modulo order `-∞`. -/
theorem HasSectionChartFullSymbol.isSectionChartSymbolCompatible
    (ha : HasSectionChartFullSymbol P he t hE t' hF a)
    (ha' : HasSectionChartFullSymbol P he' t₂ hE₂ t₂' hF₂ a') :
    IsSectionChartSymbolCompatible he t hE t' hF a he' t₂ hE₂ t₂' hF₂ a' := fun φ ψ ρ τ ↦ by
  set Φ := e.complexCutoffPullback he φ 1
  set Ψ := e.complexCutoffPullback he ψ 1
  set R := e'.complexCutoffPullback he' ρ 1
  set T := e'.complexCutoffPullback he' τ 1
  set C := e.sectionChartQuantization he t t' φ ψ
    ((e.symm_image_tsupport_subset_source φ).trans hF)
    ((e.symm_image_tsupport_subset_source ψ).trans hE) a
  set C' := e'.sectionChartQuantization he' t₂ t₂' ρ τ
    ((e'.symm_image_tsupport_subset_source ρ).trans hF₂)
    ((e'.symm_image_tsupport_subset_source τ).trans hE₂) a'
  -- Insert `Φ R P Ψ T = R Φ P T Ψ` and regroup.
  have key : R • (C ∘ₗ (T • LinearMap.id)) - Φ • (C' ∘ₗ (Ψ • LinearMap.id)) =
      Φ • ((R • (P ∘ₗ (T • LinearMap.id)) - C') ∘ₗ (Ψ • LinearMap.id)) -
        R • ((Φ • (P ∘ₗ (Ψ • LinearMap.id)) - C) ∘ₗ (T • LinearMap.id)) := by
    ext s x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
      ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply_of_normedAlgebra,
      smul_sub, smul_smul, mul_comm T Ψ, mul_comm R Φ]
    abel
  rw [key]
  exact sub_mem
    (smul_mem_sectionSmoothingPseudodifferentialOperators
      (comp_smul_mem_sectionSmoothingPseudodifferentialOperators (ha' ρ τ) Ψ) Φ)
    (smul_mem_sectionSmoothingPseudodifferentialOperators
      (comp_smul_mem_sectionSmoothingPseudodifferentialOperators (ha φ ψ) T) R)

/-- **An operator between bundles is determined by its full symbols modulo order `-∞`.** Let `e`
be a family of charts of the maximal atlas whose sources cover `M`, each source lying in the base
sets of trivializations `tᵢ` of `E` and `t'ᵢ` of `F`, and let `P` be a classical pseudodifferential
operator with full symbol `aᵢ` in each chart `eᵢ` and frames `tᵢ`, `t'ᵢ`. A classical
pseudodifferential operator `P'` of the same order differs from `P` by an operator of order `-∞`
exactly when it has the same full symbols. -/
theorem sub_mem_sectionSmoothingPseudodifferentialOperators_iff_hasSectionChartFullSymbol
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m')
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m')
    {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    {t' : ι → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (t' i)]
    {hE : ∀ i, (e i).source ⊆ (t i).baseSet} {hF : ∀ i, (e i).source ⊆ (t' i).baseSet}
    (hcover : ∀ x, ∃ i, x ∈ (e i).source) {a : ι → ClassicalSymbol n V W m}
    (ha : ∀ i, HasSectionChartFullSymbol P (he i) (t i) (hE i) (t' i) (hF i) (a i)) :
    P - P' ∈ sectionSmoothingPseudodifferentialOperators ↔
      ∀ i, HasSectionChartFullSymbol P' (he i) (t i) (hE i) (t' i) (hF i) (a i) := by
  refine ⟨fun hPP' i ↦ (ha i).of_sub_mem hPP', fun ha' ↦ ?_⟩
  refine mem_sectionSmoothingPseudodifferentialOperators_of_forall_smul_comp_smul_mem
    (sub_mem hP hP') he hcover fun i φ ψ ↦ ?_
  rw [LinearMap.sub_comp, smul_sub,
    ← sub_sub_sub_cancel_right _ _ ((e i).sectionChartQuantization (he i) (t i) (t' i) φ ψ
      (((e i).symm_image_tsupport_subset_source φ).trans (hF i))
      (((e i).symm_image_tsupport_subset_source ψ).trans (hE i)) (a i))]
  exact sub_mem (ha i φ ψ) (ha' i φ ψ)

/-! ### Compatibility through the changes of coordinates and frames -/

section ChangeOfChart

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- Multiplying by cutoffs `ρ` and `τ` in the chart `e'` before compressing to `e'` and frames
`t₂`, `t₂'` by cutoffs `ρ₀`, `τ₀` equal to `1` on their supports is compressing by `ρ` and `τ`. -/
private theorem apply_smul_comp_smul_chartCutoffSection
    {ρ τ ρ₀ τ₀ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hρ₀ : ∀ y ∈ tsupport ρ, ρ₀ y = 1) (hτ₀ : ∀ y ∈ tsupport τ, τ₀ y = 1)
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n) :
    ρ₀ y • t₂'.continuousLinearMapAt ℂ (e'.symm y)
        ((e'.complexCutoffPullback he' ρ 1 •
            (Q ∘ₗ (e'.complexCutoffPullback he' τ 1 • LinearMap.id)))
          (t₂.chartCutoffSection he' hE₂ τ₀ u) (e'.symm y)) =
      ρ y • t₂'.continuousLinearMapAt ℂ (e'.symm y)
        (Q (t₂.chartCutoffSection he' hE₂ τ u) (e'.symm y)) := by
  have hsec : e'.complexCutoffPullback he' τ 1 • t₂.chartCutoffSection he' hE₂ τ₀ u =
      t₂.chartCutoffSection he' hE₂ τ u := by
    ext x
    rw [ContMDiffSection.smul_apply_of_normedAlgebra]
    by_cases hx : x ∈ e'.source
    · rw [t₂.chartCutoffSection_apply_of_mem he' hE₂ _ _ hx,
        t₂.chartCutoffSection_apply_of_mem he' hE₂ _ _ hx,
        e'.complexCutoffPullback_apply_of_mem he' _ _ hx, ← t₂.symm_apply_smul (R := ℂ) (hE₂ hx)]
      congr 1
      by_cases hτx : τ (e' x) = 0
      · simp [hτx]
      · simp [hτ₀ _ (subset_tsupport _ hτx), Complex.coe_smul]
    · simp [t₂.chartCutoffSection_apply_of_notMem he' hE₂ _ _ hx]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply, hsec,
    ContMDiffSection.smul_apply_of_normedAlgebra]
  by_cases hy : y ∈ e'.target
  · rw [e'.complexCutoffPullback_apply_of_mem he' _ _ (e'.map_target hy), e'.right_inv hy, map_smul]
    simp only [ContMDiffMap.coe_one, Pi.one_apply, Complex.real_smul, mul_one, Complex.coe_smul,
      smul_smul]
    rw [mul_eq_right_of_ne_zero_imp_eq_one fun h ↦ hρ₀ y (subset_tsupport _ h)]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (ρ₀.tsupport_subset h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (ρ.tsupport_subset h), zero_smul, zero_smul]

/-- The compression `Φ (a' # Ψ)` of `a'` by the overlap cutoffs `Φ = ρ · (φ ∘ κ)` and
`Ψ = τ · (ψ ∘ κ)`, where `κ = e ∘ e'⁻¹`, quantizes to the compression to the chart `e'` and frames
`t₂`, `t₂'`, by cutoffs `ρ₀` and `τ₀` equal to `1` on the supports of `ρ` and `τ`, of the
localization `φ Op_{e'}(a') ψ` compared by `TauCeti.IsSectionChartSymbolCompatible`. -/
private theorem quantizeSchwartzValue_compress_overlapCutoff
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {ρ τ ρ₀ τ₀ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hρ₀ : ∀ y ∈ tsupport ρ, ρ₀ y = 1) (hτ₀ : ∀ y ∈ tsupport τ, τ₀ y = 1)
    (a' : ClassicalSymbol n V W m') (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n) :
    quantizeSchwartzValue (a'.toSymbol.compress (OpenPartialHomeomorph.overlapCutoff he he' ρ φ)
        (OpenPartialHomeomorph.overlapCutoff he he' τ ψ)
        (OpenPartialHomeomorph.overlapCutoff_spec he he' ρ φ).1
        (OpenPartialHomeomorph.overlapCutoff_spec he he' τ ψ).1
        (OpenPartialHomeomorph.overlapCutoff_spec he he' τ ψ).2.1).coefficient u y =
      ρ₀ y • t₂'.continuousLinearMapAt ℂ (e'.symm y)
        ((e.complexCutoffPullback he φ 1 •
            (e'.sectionChartQuantization he' t₂ t₂' ρ τ
                ((e'.symm_image_tsupport_subset_source ρ).trans hF₂)
                ((e'.symm_image_tsupport_subset_source τ).trans hE₂) a' ∘ₗ
              (e.complexCutoffPullback he ψ 1 • LinearMap.id)))
          (t₂.chartCutoffSection he' hE₂ τ₀ u) (e'.symm y)) := by
  obtain ⟨hΨ, hΨc, -⟩ := OpenPartialHomeomorph.overlapCutoff_spec he he' τ ψ
  -- The input `Ψ u` of `Op(a')` is the reading in `e'` and `t₂`, by `τ`, of `ψ · τ₀ u` on `M`.
  have hv : e'.sectionCutoffPushforwardSchwartz he' t₂ τ
      ((e'.symm_image_tsupport_subset_source τ).trans hE₂)
      (e.complexCutoffPullback he ψ 1 • t₂.chartCutoffSection he' hE₂ τ₀ u) =
        SchwartzMap.smulLeftCLM V (OpenPartialHomeomorph.overlapCutoff he he' τ ψ) u := by
    ext z
    rw [OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hΨc.hasTemperateGrowth hΨ),
      OpenPartialHomeomorph.overlapCutoff_apply, ContMDiffSection.smul_apply_of_normedAlgebra]
    by_cases hz : z ∈ e'.target
    · have hx := e'.map_target hz
      rw [t₂.chartCutoffSection_apply_of_mem he' hE₂ _ _ hx, e'.right_inv hz,
        OpenPartialHomeomorph.complexCutoffPullback_one_apply,
        ← t₂.symm_apply_smul (R := ℂ) (hE₂ hx), ← t₂.symmL_apply (R := ℂ) (hE₂ hx),
        t₂.continuousLinearMapAt_symmL (hE₂ hx)]
      by_cases hτz : τ z = 0
      · simp [hτz]
      · simp [hτ₀ z (subset_tsupport _ hτz), Complex.coe_smul, smul_smul]
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hz (τ.tsupport_subset h)]
  rw [Symbol.quantizeSchwartzValue_compress, LinearMap.smul_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  by_cases hy : y ∈ e'.target
  · have hx := e'.map_target hy
    have hρρ₀ : ρ₀ y * ρ y = ρ y :=
      mul_eq_right_of_ne_zero_imp_eq_one fun h ↦ hρ₀ y (subset_tsupport _ h)
    rw [OpenPartialHomeomorph.sectionChartQuantization_apply_of_mem he' t₂ t₂' _ _ _ _ a' _ hx, hv,
      e'.right_inv hy, map_smul, t₂'.continuousLinearMapAt_symmL (hF₂ hx),
      OpenPartialHomeomorph.overlapCutoff_apply,
      OpenPartialHomeomorph.complexCutoffPullback_one_apply, Complex.coe_smul, smul_smul, smul_smul]
    congr 1
    linear_combination -(e.cutoffPullback he φ 1 (e'.symm y)) * hρρ₀
  · rw [OpenPartialHomeomorph.overlapCutoff_apply,
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (ρ₀.tsupport_subset h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (ρ.tsupport_subset h), zero_mul, zero_smul,
      zero_smul]

/-- The localizations compared by `TauCeti.IsSectionChartSymbolCompatible` are unchanged by cutoffs
`ρ₀` and `τ₀` in the chart `e'` equal to `1` on the supports of `ρ` and `τ`. -/
private theorem smul_comp_sub_comp_smul_eq (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {ρ τ ρ₀ τ₀ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hρ₀ : ∀ y ∈ tsupport ρ, ρ₀ y = 1)
    (hτ₀ : ∀ y ∈ tsupport τ, τ₀ y = 1)
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (a' : ClassicalSymbol n V W m') :
    e'.complexCutoffPullback he' ρ₀ 1 •
        ((e'.complexCutoffPullback he' ρ 1 •
            (Q ∘ₗ (e'.complexCutoffPullback he' τ 1 • LinearMap.id)) -
          e.complexCutoffPullback he φ 1 •
            (e'.sectionChartQuantization he' t₂ t₂' ρ τ
                ((e'.symm_image_tsupport_subset_source ρ).trans hF₂)
                ((e'.symm_image_tsupport_subset_source τ).trans hE₂) a' ∘ₗ
              (e.complexCutoffPullback he ψ 1 • LinearMap.id))) ∘ₗ
          (e'.complexCutoffPullback he' τ₀ 1 • LinearMap.id)) =
      e'.complexCutoffPullback he' ρ 1 •
          (Q ∘ₗ (e'.complexCutoffPullback he' τ 1 • LinearMap.id)) -
        e.complexCutoffPullback he φ 1 •
          (e'.sectionChartQuantization he' t₂ t₂' ρ τ
              ((e'.symm_image_tsupport_subset_source ρ).trans hF₂)
              ((e'.symm_image_tsupport_subset_source τ).trans hE₂) a' ∘ₗ
            (e.complexCutoffPullback he ψ 1 • LinearMap.id)) := by
  set R₀ := e'.complexCutoffPullback he' ρ₀ 1
  set T₀ := e'.complexCutoffPullback he' τ₀ 1
  set C' := e'.sectionChartQuantization he' t₂ t₂' ρ τ
    ((e'.symm_image_tsupport_subset_source ρ).trans hF₂)
    ((e'.symm_image_tsupport_subset_source τ).trans hE₂) a'
  have hρρ₀ := e'.complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he'
    (ψ := ρ) (χ := ρ₀) hρ₀
  have hττ₀ := e'.complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he'
    (ψ := τ) (χ := τ₀) hτ₀
  -- The chart quantization in `e'` only reads its input on `e'⁻¹(supp τ)`, where `τ₀ = 1`, and
  -- its output lies in `e'⁻¹(supp ρ)`, where `ρ₀ = 1`.
  have hin (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) : C' (T₀ • w) = C' w := by
    have hread : e'.sectionCutoffPushforwardSchwartz he' t₂ τ
        ((e'.symm_image_tsupport_subset_source τ).trans hE₂) (T₀ • w) =
          e'.sectionCutoffPushforwardSchwartz he' t₂ τ
            ((e'.symm_image_tsupport_subset_source τ).trans hE₂) w := by
      ext z
      rw [OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply,
        OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply,
        ContMDiffSection.smul_apply_of_normedAlgebra]
      by_cases hτz : τ z = 0
      · simp [hτz]
      have hz := τ.tsupport_subset (subset_tsupport _ hτz)
      rw [e'.complexCutoffPullback_apply_of_mem he' _ _ (e'.map_target hz), e'.right_inv hz,
        hτ₀ z (subset_tsupport _ hτz)]
      simp
    ext x
    rw [OpenPartialHomeomorph.sectionChartQuantization_apply,
      OpenPartialHomeomorph.sectionChartQuantization_apply, hread]
  have hout (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) : R₀ • C' w = C' w := by
    ext x
    rw [ContMDiffSection.smul_apply_of_normedAlgebra]
    by_cases hx : x ∈ e'.source
    · rw [OpenPartialHomeomorph.sectionChartQuantization_apply_of_mem he' t₂ t₂' _ _ _ _ a' _ hx,
        e'.complexCutoffPullback_apply_of_mem he' _ _ hx, ← map_smul]
      congr 1
      by_cases hρx : ρ (e' x) = 0
      · simp [hρx]
      · simp [hρ₀ _ (subset_tsupport _ hρx)]
    · rw [OpenPartialHomeomorph.sectionChartQuantization_apply_of_notMem he' t₂ t₂' _ _ _ _ a' _ hx,
        smul_zero]
  refine LinearMap.ext fun s ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    smul_sub]
  rw [smul_comm R₀ (e.complexCutoffPullback he φ 1), smul_comm (e.complexCutoffPullback he ψ 1) T₀,
    hin, hout, smul_smul (e'.complexCutoffPullback he' τ 1) T₀, hττ₀, smul_smul R₀, mul_comm R₀,
    hρρ₀]

/-- The compression to the chart `e'` and frames `t₂`, `t₂'`, by cutoffs `ρ₀` and `τ₀` equal to `1`
on the supports of `ρ` and `τ`, of the difference of the localizations compared by
`TauCeti.IsSectionChartSymbolCompatible` is `Op(b - Φ (a' # Ψ))`, for any symbol `b` whose
quantization is the compression by `ρ` and `τ` of the chart quantization of `a`. -/
private theorem quantizeSchwartzValue_sub_compress_eq (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {ρ τ ρ₀ τ₀ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hρ₀ : ∀ y ∈ tsupport ρ, ρ₀ y = 1)
    (hτ₀ : ∀ y ∈ tsupport τ, τ₀ y = 1) (a : ClassicalSymbol n V W m)
    (a' : ClassicalSymbol n V W m') (hm' : m' ≤ m) {b : Symbol n V W m}
    (hop : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue b.coefficient u y =
        ρ y • t₂'.continuousLinearMapAt ℂ (e'.symm y)
          (e.sectionChartQuantization he t t' φ ψ ((e.symm_image_tsupport_subset_source φ).trans hF)
            ((e.symm_image_tsupport_subset_source ψ).trans hE) a
            (t₂.chartCutoffSection he' hE₂ τ u) (e'.symm y)))
    (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n) :
    quantizeSchwartzValue (b - Symbol.inclusion hm' (a'.toSymbol.compress
        (OpenPartialHomeomorph.overlapCutoff he he' ρ φ)
        (OpenPartialHomeomorph.overlapCutoff he he' τ ψ)
        (OpenPartialHomeomorph.overlapCutoff_spec he he' ρ φ).1
        (OpenPartialHomeomorph.overlapCutoff_spec he he' τ ψ).1
        (OpenPartialHomeomorph.overlapCutoff_spec he he' τ ψ).2.1)).coefficient u y =
      ρ₀ y • t₂'.continuousLinearMapAt ℂ (e'.symm y)
        ((e'.complexCutoffPullback he' ρ 1 •
            (e.sectionChartQuantization he t t' φ ψ
                ((e.symm_image_tsupport_subset_source φ).trans hF)
                ((e.symm_image_tsupport_subset_source ψ).trans hE) a ∘ₗ
              (e'.complexCutoffPullback he' τ 1 • LinearMap.id)) -
          e.complexCutoffPullback he φ 1 •
            (e'.sectionChartQuantization he' t₂ t₂' ρ τ
                ((e'.symm_image_tsupport_subset_source ρ).trans hF₂)
                ((e'.symm_image_tsupport_subset_source τ).trans hE₂) a' ∘ₗ
              (e.complexCutoffPullback he ψ 1 • LinearMap.id)) :
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
          (t₂.chartCutoffSection he' hE₂ τ₀ u) (e'.symm y)) := by
  rw [Symbol.coefficient_sub, Symbol.coefficient_inclusion,
    Symbol.quantizeSchwartzValue_coefficient_sub, hop,
    quantizeSchwartzValue_compress_overlapCutoff (t₂ := t₂) (t₂' := t₂') (hE₂ := hE₂) (hF₂ := hF₂)
      φ ψ hρ₀ hτ₀ a' u y,
    LinearMap.sub_apply, ContMDiffSection.coe_sub, Pi.sub_apply, map_sub, smul_sub,
    apply_smul_comp_smul_chartCutoffSection (hE₂ := hE₂) hρ₀ hτ₀]

/-- **Compatibility of symbols between bundles is the complete change of coordinates and frames.**
Let `a` and `a'` be classical symbols of orders `m` and `m' ≤ m` in a chart `e` and frames `t`,
`t'` and in a chart `e'` and frames `t₂`, `t₂'`, and let `κ = e ∘ e'⁻¹` be the transition map.
Then `a` and `a'` are compatible (`TauCeti.IsSectionChartSymbolCompatible`) exactly when, for all
cutoffs `φ`, `ψ` in `e` and `ρ`, `τ` in `e'`, with the overlap cutoffs `Φ = ρ · (φ ∘ κ)` and
`Ψ = τ · (ψ ∘ κ)` (`OpenPartialHomeomorph.overlapCutoff`), the compression `Φ (a' # Ψ)` of `a'`
(`TauCeti.Symbol.compress`) has the asymptotic expansion

`Φ (a' # Ψ) ∼ ∑ₖ G' (Tₖ(a) # G)` (`TauCeti.Symbol.frameChange`).

Here `Tₖ(a) = χ · TauCeti.kuranishiTerm κ χ a k` is the term of order `m - k` of the change of
coordinates of `a`, for any smooth function `χ` with compact support in the chart overlap equal to
`1` on the supports of `Φ` and `Ψ`, and `G' = Φ t₂' t'⁻¹`, `G = Ψ t t₂⁻¹` are the transitions
between the frames read in `e'` and cut off by `Φ` and `Ψ`
(`OpenPartialHomeomorph.cutoffCoordChange`). So on the chart overlap the two full symbols are
related by the complete coordinate and frame transformation expansions, modulo smoothing symbols.
The terms are those of the full symbol of `Op_e(a)` read in `e'`, `t₂` and `t₂'`
(`OpenPartialHomeomorph.exists_isAsymptoticSum_sectionChartQuantization_chartCutoffSection_eq`).
When `m < m'`, compatibility is symmetric (`TauCeti.IsSectionChartSymbolCompatible.symm`), so the
roles of the two charts may be exchanged. -/
theorem isSectionChartSymbolCompatible_iff_forall_isAsymptoticSum_frameChange_kuranishiTerm
    (a : ClassicalSymbol n V W m) (a' : ClassicalSymbol n V W m') (hm' : m' ≤ m) :
    IsSectionChartSymbolCompatible he t hE t' hF a he' t₂ hE₂ t₂' hF₂ a' ↔
      ∀ (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ρ τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
        (χ : CoordinateSpace n → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
        tsupport χ ⊆ (e'.symm.trans e).source →
        (∀ y ∈ tsupport (OpenPartialHomeomorph.overlapCutoff he he' ρ φ), χ y = 1) →
        (∀ y ∈ tsupport (OpenPartialHomeomorph.overlapCutoff he he' τ ψ), χ y = 1) →
        ∃ s : ∀ k : ℕ, Symbol n V W (m - k),
          (∀ k x ξ, (s k).coefficient (x, ξ) =
            χ x • kuranishiTerm (e'.symm.trans e) χ a.toSymbol.coefficient k (x, ξ)) ∧
          Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m - k)
            (Symbol.inclusion (by simpa using hm') (a'.toSymbol.compress
              (OpenPartialHomeomorph.overlapCutoff he he' ρ φ)
              (OpenPartialHomeomorph.overlapCutoff he he' τ ψ)
              (OpenPartialHomeomorph.overlapCutoff_spec he he' ρ φ).1
              (OpenPartialHomeomorph.overlapCutoff_spec he he' τ ψ).1
              (OpenPartialHomeomorph.overlapCutoff_spec he he' τ ψ).2.1))
            (fun k ↦ (s k).frameChange
              (e'.cutoffCoordChange t' t₂' (OpenPartialHomeomorph.overlapTestFunction he he' ρ φ))
              (e'.cutoffCoordChange t₂ t (OpenPartialHomeomorph.overlapTestFunction he he' τ ψ))
              (e'.contDiff_cutoffCoordChange he'
                ((OpenPartialHomeomorph.symm_image_tsupport_overlapTestFunction_subset he he' ρ
                  φ).trans ((e.symm_image_tsupport_subset_source φ).trans hF))
                ((e'.symm_image_tsupport_subset_source _).trans hF₂))
              (e'.contDiff_cutoffCoordChange he'
                ((e'.symm_image_tsupport_subset_source _).trans hE₂)
                ((OpenPartialHomeomorph.symm_image_tsupport_overlapTestFunction_subset he he' τ
                  ψ).trans ((e.symm_image_tsupport_subset_source ψ).trans hE)))
              (e'.hasCompactSupport_cutoffCoordChange _)) := by
  rw [isSectionChartSymbolCompatible_iff]
  refine forall₄_congr fun φ ψ ρ τ ↦ ?_
  -- Cutoffs `ρ₀`, `τ₀` in `e'` equal to `1` near the supports of `ρ` and `τ`.
  obtain ⟨ρ₀, hρ₀, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    ρ.hasCompactSupport.isCompact ρ.tsupport_subset
  obtain ⟨τ₀, hτ₀, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    τ.hasCompactSupport.isCompact τ.tsupport_subset
  have hρ₀' : ∀ y ∈ tsupport ρ, ρ₀ y = 1 := fun y hy ↦ hρ₀.self_of_nhdsSet y hy
  have hτ₀' : ∀ y ∈ tsupport τ, τ₀ y = 1 := fun y hy ↦ hτ₀.self_of_nhdsSet y hy
  have hmk : Tendsto (fun k : ℕ ↦ m - k) atTop atBot :=
    tendsto_atBot_add_const_left atTop m <|
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hφ := (e.symm_image_tsupport_subset_source φ).trans hF
  have hψ := (e.symm_image_tsupport_subset_source ψ).trans hE
  -- For every admissible `χ`, the full symbol `b` of `Op_e(a)` read in `e'`, `t₂`, `t₂'` has the
  -- expansion `∑ₖ G' (Tₖ(a) # G)`, and the compression of the difference of the two
  -- localizations is `Op(b - Φ (a' # Ψ))`.
  refine ⟨fun hD χ hχ hχc hχs hχΦ hχΨ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨b, s, hs, hbs, hop⟩ :=
      e.exists_isAsymptoticSum_sectionChartQuantization_chartCutoffSection_eq he he' hφ hψ a hE₂
        hF₂ ρ τ hχ hχc hχs hχΦ hχΨ
    exact ⟨s, hs, (hbs.isAsymptoticSum_inclusion_iff_isSmoothing_sub hmk (by simp)
      (by simpa using hm') hm').2 (isSmoothing_of_eq_apply_chartCutoffSection hD he' hF₂
        (quantizeSchwartzValue_sub_compress_eq (hE := hE) (hF := hF) (hF₂ := hF₂) φ ψ hρ₀' hτ₀' a a'
          hm' hop))⟩
  -- A cutoff `χ` on the chart overlap equal to `1` near the supports of `Φ` and `Ψ`.
  obtain ⟨-, hΦc, hΦs⟩ := OpenPartialHomeomorph.overlapCutoff_spec he he' ρ φ
  obtain ⟨-, hΨc, hΨs⟩ := OpenPartialHomeomorph.overlapCutoff_spec he he' τ ψ
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one
    (Ω := ⟨(e'.symm.trans e).source, (e'.symm.trans e).open_source⟩) (n := ⊤)
    (hΦc.isCompact.union hΨc.isCompact) (union_subset hΦs hΨs)
  have hχΦ : ∀ y ∈ tsupport (OpenPartialHomeomorph.overlapCutoff he he' ρ φ), χ y = 1 :=
    fun y hy ↦ hχ.self_of_nhdsSet y (Or.inl hy)
  have hχΨ : ∀ y ∈ tsupport (OpenPartialHomeomorph.overlapCutoff he he' τ ψ), χ y = 1 :=
    fun y hy ↦ hχ.self_of_nhdsSet y (Or.inr hy)
  obtain ⟨s, hs, h'⟩ := h χ χ.contDiff χ.hasCompactSupport χ.tsupport_subset hχΦ hχΨ
  obtain ⟨b, s', hs', hbs, hop⟩ :=
    e.exists_isAsymptoticSum_sectionChartQuantization_chartCutoffSection_eq he he' hφ hψ a hE₂ hF₂
      ρ τ χ.contDiff χ.hasCompactSupport χ.tsupport_subset hχΦ hχΨ
  -- The terms `s` are the terms `s'`, so `b - Φ (a' # Ψ)` is smoothing, and so is the difference.
  obtain rfl : s = s' := funext fun k ↦ Symbol.ext <| funext fun p ↦ by rw [hs, hs']
  exact mem_sectionSmoothingPseudodifferentialOperators_of_eq_apply_chartCutoffSection he' hE₂ hF₂
    (smul_comp_sub_comp_smul_eq (t₂ := t₂) (t₂' := t₂') (hE₂ := hE₂) (hF₂ := hF₂) φ ψ hρ₀' hτ₀' _
      a')
    ((hbs.isAsymptoticSum_inclusion_iff_isSmoothing_sub hmk (by simp)
      (by simpa using hm') hm').1 h')
    (quantizeSchwartzValue_sub_compress_eq (hE := hE) (hF := hF) (hF₂ := hF₂) φ ψ hρ₀' hτ₀' a a' hm'
      hop)

end ChangeOfChart

/-! ### Patched quantization of compatible families -/

section Patching

variable {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (t' : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t' i)]
  (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (hF : ∀ i, (e i).source ⊆ (t' i).baseSet)
  (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n V W m)
  (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)))

/-- The outputs of `ρ (φᵢ Op_{eᵢ}(aᵢ) ψᵢ) τ - φᵢ C` are supported in
`eᵢ⁻¹(supp φᵢ ∪ supp ψᵢ)`, for any operator `C`. -/
private theorem tsupport_smul_sectionChartQuantization_comp_smul_sub_subset (i : ι)
    (C : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (R T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ((R • ((e i).sectionChartQuantization (he i) (t i) (t' i) (φ i) (ψ i)
        (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
        (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (a i) ∘ₗ
          (T • LinearMap.id)) - (e i).complexCutoffPullback (he i) (φ i) 1 • C :
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) s).tsupport ⊆
      (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)) := by
  refine (ContMDiffSection.tsupport_subset_iff (image_union (e i).symm _ _ ▸
    ((e i).isCompact_symm_image_tsupport (φ i)).union
      ((e i).isCompact_symm_image_tsupport (ψ i))).isClosed).2 fun x hx ↦ ?_
  -- Off `eᵢ⁻¹(supp φᵢ)`, both the chart quantization and `φᵢ` vanish.
  have hxφ : x ∉ (e i).symm '' tsupport (φ i) := fun h ↦ hx (image_mono subset_union_left h)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply_of_normedAlgebra,
    image_eq_zero_of_notMem_tsupport fun h ↦
      hxφ ((e i).tsupport_complexCutoffPullback_subset (he i) _ _ h),
    ContMDiffSection.eq_zero_of_notMem_tsupport _ fun h ↦
      hx (tsupport_sectionChartQuantization_subset_union he t t' hE hF φ ψ a i _ h),
    smul_zero, zero_smul, sub_zero]

/-- At a point, `ρ Q τ - C` is the locally finite sum of the operators
`ρ (φᵢ Op_{eᵢ}(aᵢ) ψᵢ) τ - φᵢ C`, for any operator `C`, since the `φᵢ` add up to `1`. -/
private theorem smul_sectionPatchedQuantization_comp_smul_sub_apply
    (hφ : ∀ x, ∑ᶠ i, (e i).complexCutoffPullback (he i) (φ i) 1 x = 1)
    (C : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (R T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
    (R • (sectionPatchedQuantization he t t' hE hF φ ψ a hS ∘ₗ (T • LinearMap.id)) - C :
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) s x =
      ∑ᶠ i, (R • ((e i).sectionChartQuantization (he i) (t i) (t' i) (φ i) (ψ i)
        (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
        (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (a i) ∘ₗ
          (T • LinearMap.id)) - (e i).complexCutoffPullback (he i) (φ i) 1 • C :
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) s x := by
  set Φ := fun i ↦ (e i).complexCutoffPullback (he i) (φ i) 1
  set O := fun i ↦ (e i).sectionChartQuantization (he i) (t i) (t' i) (φ i) (ψ i)
    (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
    (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (a i)
  -- Only the indices `i` with `x ∈ eᵢ⁻¹(supp φᵢ ∪ supp ψᵢ)` contribute.
  have hfin : {i | x ∈ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i))}.Finite :=
    hS.point_finite x
  have h₀ : (Function.support fun i ↦ O i (T • s) x).Finite :=
    finite_support_sectionChartQuantization_apply he t t' hE hF φ ψ a hS (T • s) x
  have h₁ : (Function.support fun i ↦ R x • O i (T • s) x).Finite :=
    h₀.subset fun i hi h ↦ hi (by simp [h])
  have hΦ : (Function.support fun i ↦ Φ i x).Finite :=
    hfin.subset fun i hi ↦ ((e i).tsupport_complexCutoffPullback_subset (he i) _ _).trans
      (image_mono subset_union_left) (subset_tsupport _ hi)
  have h₂ : (Function.support fun i ↦ Φ i x • C s x).Finite :=
    hΦ.subset fun i hi h ↦ hi (by simp [h])
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
    ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply_of_normedAlgebra,
    sectionPatchedQuantization_apply]
  rw [finsum_sub_distrib h₁ h₂, ← finsum_smul' hΦ, hφ x, one_smul, smul_finsum' _ h₀]

/-- **The patched quantization has the compatible full symbols.** Let `φᵢ` be cutoffs in charts
`eᵢ`, whose sources lie in the base sets of trivializations `tᵢ` of `E` and `t'ᵢ` of `F`, with
pullbacks to `M` adding up to `1`, `ψᵢ` cutoffs equal to `1` near the supports of the `φᵢ`, with
locally finite chart preimages, and `aᵢ` classical symbols of order `m`. If a symbol `b` in a chart
`e₀` and frames `t₀`, `t₀'` is compatible with every `aᵢ`, then `b` is a full symbol of the patched
quantization `Q = ∑ᵢ Op_{eᵢ}(aᵢ)` in `e₀`, `t₀`, `t₀'`. In particular, if the `aᵢ` form a
compatible family, then `Q` has the full symbol `aⱼ` in every chart `eⱼ` and frames `tⱼ`, `t'ⱼ`
of the family. -/
theorem hasSectionChartFullSymbol_sectionPatchedQuantization
    (hφ : ∀ x, ∑ᶠ i, (e i).complexCutoffPullback (he i) (φ i) 1 x = 1)
    (hψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    {e₀ : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : Trivialization V (π V E)} [MemTrivializationAtlas t₀] (hE₀ : e₀.source ⊆ t₀.baseSet)
    {t₀' : Trivialization W (π W F)} [MemTrivializationAtlas t₀'] (hF₀ : e₀.source ⊆ t₀'.baseSet)
    {b : ClassicalSymbol n V W m'}
    (hb : ∀ i, IsSectionChartSymbolCompatible (he i) (t i) (hE i) (t' i) (hF i) (a i) he₀ t₀ hE₀
      t₀' hF₀ b) :
    HasSectionChartFullSymbol (sectionPatchedQuantization he t t' hE hF φ ψ a hS) he₀ t₀ hE₀ t₀'
      hF₀ b := fun ρ τ ↦ by
  set Q := sectionPatchedQuantization he t t' hE hF φ ψ a hS
  set C := e₀.sectionChartQuantization he₀ t₀ t₀' ρ τ
    ((e₀.symm_image_tsupport_subset_source ρ).trans hF₀)
    ((e₀.symm_image_tsupport_subset_source τ).trans hE₀) b
  set R := e₀.complexCutoffPullback he₀ ρ 1
  set T := e₀.complexCutoffPullback he₀ τ 1
  set Φ := fun i ↦ (e i).complexCutoffPullback (he i) (φ i) 1
  set Ψ := fun i ↦ (e i).complexCutoffPullback (he i) (ψ i) 1
  set O := fun i ↦ (e i).sectionChartQuantization (he i) (t i) (t' i) (φ i) (ψ i)
    (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
    (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (a i)
  have hC : C ∈ sectionClassicalPseudodifferentialOperators m' :=
    e₀.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators he₀ _ _ _ _ _ _ b
  -- The pieces `Dᵢ = R Oᵢ T - Φᵢ C`, of order `-∞`, with outputs supported in
  -- `eᵢ⁻¹(supp φᵢ ∪ supp ψᵢ)`.
  set D := fun i ↦ R • (O i ∘ₗ (T • LinearMap.id)) - Φ i • C
  have hD (i : ι) : D i ∈ sectionSmoothingPseudodifferentialOperators := by
    have hΨ : ∀ᶠ x in 𝓝ˢ (tsupport (Φ i)), Ψ i x = 1 :=
      (disjoint_tsupport_iff_eventuallyEq.1
        ((e i).disjoint_tsupport_complexCutoffPullback_one_sub (he i) (hψ i))).mono
        fun x hx ↦ (sub_eq_zero.1 hx).symm
    have h := sub_mem (hb i (φ i) (ψ i) ρ τ)
      (smul_sub_smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hC hΨ)
    rwa [sub_sub_sub_cancel_right] at h
  have hDS (i : ι) (s) :=
    tsupport_smul_sectionChartQuantization_comp_smul_sub_subset he t t' hE hF φ ψ a i C R T s
  have hDf (s) : LocallyFinite fun i ↦ {x | D i s x ≠ 0} :=
    hS.subset fun i _ hx ↦ hDS i s (ContMDiffSection.mem_tsupport_of_ne_zero _ hx)
  -- Since `∑ᵢ Φᵢ = 1`, the sum of the `Dᵢ` is `R Q T - C`.
  have key : R • (Q ∘ₗ (T • LinearMap.id)) - C = ContMDiffSection.locallyFiniteSum D hDf := by
    ext s x
    rw [smul_sectionPatchedQuantization_comp_smul_sub_apply he t t' hE hF φ ψ a hS hφ,
      ContMDiffSection.locallyFiniteSum_apply]
  have hRQT : R • (Q ∘ₗ (T • LinearMap.id)) ∈ sectionClassicalPseudodifferentialOperators m :=
    smul_mem_sectionClassicalPseudodifferentialOperators
      (comp_smul_mem_sectionClassicalPseudodifferentialOperators
        (sectionPatchedQuantization_mem_sectionClassicalPseudodifferentialOperators he t t' hE hF φ
          ψ a hS) T) R
  have hprop : IsSectionProperlySupported (ContMDiffSection.locallyFiniteSum D hDf) := by
    rw [← key, sub_eq_add_neg, ← neg_one_smul ℂ C]
    exact (mem_sectionClassicalPseudodifferentialOperators_iff.1 hRQT).1.add
      ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hC).1.smul (-1))
  rw [key]
  exact mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun m'' ↦
    locallyFiniteSum_mem_sectionClassicalPseudodifferentialOperators_of_isSectionProperlySupported
      hS (fun i ↦
        sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
          m'' (hD i)) hDS hprop

/-- **Independence of the atlas, the frames, the partition and the cutoffs.** Let
`Q = ∑ᵢ Op_{eᵢ}(aᵢ)` and `Q' = ∑ₖ Op_{e'ₖ}(a'ₖ)` be the patched quantizations between the bundles
of two families of classical symbols of order `m`, each for chart cutoffs `φᵢ`, `φ'ₖ` adding up to
`1`, cutoffs `ψᵢ`, `ψ'ₖ` equal to `1` near their supports, and frames over the chart sources. If
the first family is compatible and each `a'ₖ` is compatible with each `aᵢ`, then `Q - Q'` has
order `-∞`. Both operators have the full symbol `aᵢ` in every chart `eᵢ` and frames `tᵢ`, `t'ᵢ`
(`TauCeti.hasSectionChartFullSymbol_sectionPatchedQuantization`), and these charts cover `M`.
Taking the same compatible family twice, its patched quantization does not depend on the partition
of unity and the cutoffs, modulo order `-∞`. -/
theorem sectionPatchedQuantization_sub_mem_sectionSmoothingPseudodifferentialOperators
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (hφ : ∀ x, ∑ᶠ i, (e i).complexCutoffPullback (he i) (φ i) 1 x = 1)
    (hψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (ha : ∀ i j, IsSectionChartSymbolCompatible (he i) (t i) (hE i) (t' i) (hF i) (a i) (he j)
      (t j) (hE j) (t' j) (hF j) (a j))
    {κ : Type*} {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ k, e' k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t₂ : κ → Trivialization V (π V E)) [∀ k, MemTrivializationAtlas (t₂ k)]
    (t₂' : κ → Trivialization W (π W F)) [∀ k, MemTrivializationAtlas (t₂' k)]
    (hE₂ : ∀ k, (e' k).source ⊆ (t₂ k).baseSet) (hF₂ : ∀ k, (e' k).source ⊆ (t₂' k).baseSet)
    (φ' ψ' : ∀ k, 𝓓(⟨(e' k).target, (e' k).open_target⟩, ℝ))
    (a' : κ → ClassicalSymbol n V W m)
    (hS' : LocallyFinite fun k ↦ (e' k).symm '' (tsupport (φ' k) ∪ tsupport (ψ' k)))
    (hφ' : ∀ x, ∑ᶠ k, (e' k).complexCutoffPullback (he' k) (φ' k) 1 x = 1)
    (hψ' : ∀ k, ∀ᶠ y in 𝓝ˢ (tsupport (φ' k)), ψ' k y = 1)
    (ha' : ∀ k i, IsSectionChartSymbolCompatible (he' k) (t₂ k) (hE₂ k) (t₂' k) (hF₂ k) (a' k)
      (he i) (t i) (hE i) (t' i) (hF i) (a i)) :
    sectionPatchedQuantization he t t' hE hF φ ψ a hS -
        sectionPatchedQuantization he' t₂ t₂' hE₂ hF₂ φ' ψ' a' hS' ∈
      sectionSmoothingPseudodifferentialOperators :=
  (sub_mem_sectionSmoothingPseudodifferentialOperators_iff_hasSectionChartFullSymbol
    (sectionPatchedQuantization_mem_sectionClassicalPseudodifferentialOperators he t t' hE hF φ ψ
      a hS)
    (sectionPatchedQuantization_mem_sectionClassicalPseudodifferentialOperators he' t₂ t₂' hE₂ hF₂
      φ' ψ' a' hS')
    (TauCeti.exists_mem_source_of_finsum_complexCutoffPullback_eq_one he φ hφ)
    fun i ↦ hasSectionChartFullSymbol_sectionPatchedQuantization he t t' hE hF φ ψ a hS hφ hψ
      (he i) (hE i) (hF i) fun j ↦ ha j i).2
    fun i ↦ hasSectionChartFullSymbol_sectionPatchedQuantization he' t₂ t₂' hE₂ hF₂ φ' ψ' a' hS'
      hφ' hψ' (he i) (hE i) (hF i) fun k ↦ ha' k i

end Patching

end TauCeti
