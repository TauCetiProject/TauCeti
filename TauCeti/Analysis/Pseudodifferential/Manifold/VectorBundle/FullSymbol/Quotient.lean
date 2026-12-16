/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FullSymbol.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FullSymbol.Composition

/-!
# Operators between bundles modulo order `-∞` as compatible families of full symbols

Let `M` be a manifold modelled on `ℝⁿ`, `E` and `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres `V` and `W`, and `eᵢ` a family of charts of the maximal atlas whose
sources lie in the base sets of trivializations `tᵢ` of `E` and `t'ᵢ` of `F`. A family `aᵢ` of
classical symbols of order `m` with values in `V →L[ℂ] W` is **compatible**
(`TauCeti.compatibleSectionChartSymbols`) when `aᵢ` in `eᵢ`, `tᵢ`, `t'ᵢ` and `aⱼ` in `eⱼ`, `tⱼ`,
`t'ⱼ` agree on every chart overlap modulo order `-∞` (`TauCeti.IsSectionChartSymbolCompatible`).
The compatible families form a complex vector space, and they contain the **smoothing families**
(`TauCeti.smoothingSectionChartSymbols`), whose chart quantizations all have order `-∞`. The full
symbols of one operator `P : Γ(E) → Γ(F)` in the charts `eᵢ` and frames `tᵢ`, `t'ᵢ` form a
compatible family.

Fix cutoffs `φᵢ` in the charts whose pullbacks add up to `1` and cutoffs `ψᵢ` equal to `1` near
the supports of the `φᵢ`, with locally finite chart preimages. The patched quantization
`Q(a) = ∑ᵢ Op_{eᵢ}(aᵢ)` (`TauCeti.sectionPatchedQuantization`) is linear in the family
(`TauCeti.sectionPatchedQuantizationLinearMap`), and this file shows that it identifies compatible
families modulo smoothing families with classical pseudodifferential operators `Γ(E) → Γ(F)` of
order `m` modulo operators of order `-∞`, the composition of operators corresponding to the
composition `#` of symbols chart by chart:

* `TauCeti.forall_hasSectionChartFullSymbol_iff_sub_sectionPatchedQuantization_mem`: a compatible
  family is the family of full symbols of an operator `P` exactly when `P - Q(a)` has order `-∞`;
* `TauCeti.sectionPatchedQuantization_mem_sectionSmoothingPseudodifferentialOperators_iff`: for a
  compatible family `a`, the operator `Q(a)` has order `-∞` exactly when `a` is a smoothing family;
* `TauCeti.sectionPatchedQuantizationQuotientEquiv`: if every operator of order `m` has a full
  symbol in each chart `eᵢ` and frames `tᵢ`, `t'ᵢ`, as it does in charts relatively compact in
  larger charts (`TauCeti.exists_hasSectionChartFullSymbol`), then `Q` induces a linear equivalence
  from the compatible families modulo the smoothing families onto the classes modulo order `-∞` of
  the operators of order `m`, whose inverse sends the class of an operator to the class of its full
  symbols (`TauCeti.sectionPatchedQuantizationQuotientEquiv_symm_mk`). On a σ-compact manifold,
  such charts, frames and cutoffs exist
  (`exists_locallyFinite_finsum_complexCutoffPullback_eq_one_forall_hasSectionChartFullSymbol`,
  in the namespace `TauCeti`, in
  `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FullSymbol.Existence`);
* `sectionPatchedQuantization_comp_sub_mem_sectionSmoothingPseudodifferentialOperators`, in the
  namespace `TauCeti`: for a third bundle `G`, frames of `G` over the same charts and compatible
  families `a` (from `F` to `G`) and `b` (from `E` to `F`), every family
  `cᵢ ∼ ∑ₖ sharpTerm aᵢ bᵢ k` is compatible
  (`TauCeti.mem_compatibleSectionChartSymbols_of_forall_isAsymptoticSum_sharpTerm`) and
  `Q(a) ∘ Q(b) - Q(c)` has order `-∞`. So the composition of operators modulo order `-∞` is the
  chartwise composition `#` of full symbols.

Formal adjoints correspond to the chartwise **weighted adjoints** of full symbols. Let the fibres
of `E` and `F` carry smooth real inner products invariant under multiplication by `i`, the real
parts of Hermitian metrics, let `μ` be a measure on `M` with a smooth positive density, reading in
`eᵢ` as `ρᵢ(y) dy`, and let `gᵢ` on `V` and `kᵢ` on `W` be smooth weights on `ℝⁿ`, with `gᵢ(y)`
invertible, reading the density and the fibre metrics in the frames `tᵢ` and `t'ᵢ` over the chart
targets, as in `TauCeti.HasSectionChartFullSymbol.of_isFormalAdjoint`. Let `cᵢ` be an asymptotic
sum of the weighted adjoint expansion of `aᵢ` for these weights,
`cᵢ ∼ ∑ⱼ weightedAdjointTerm aᵢ j` (`TauCeti.Symbol.weightedAdjointTerm`), in each chart:

* `sub_sectionPatchedQuantization_mem_of_isFormalAdjoint`,
  in the namespace `TauCeti`: if `P : Γ(E) → Γ(F)` has the full symbols `aᵢ` and
  `Q : Γ(F) → Γ(E)` is a formal adjoint of `P` of order `m`, then `Q - Q(c)` has order `-∞`;
* `TauCeti.sectionPatchedQuantizationQuotientEquiv_symm_mk`, applied to the full symbols
  `TauCeti.HasSectionChartFullSymbol.of_isFormalAdjoint` of `Q`: in `Ψ^m(F, E) / Ψ^{-∞}(F, E)`,
  the class of `Q` corresponds to the class of the family `c`;
* `exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint_and_sub_mem` and
  `mem_compatibleSectionChartSymbols_of_forall_isAsymptoticSum_weightedAdjointTerm`, in the
  namespace `TauCeti`: on a σ-compact manifold of positive dimension, for every compatible family
  `a`, `Q(a)` has a formal adjoint `Q` of order `m` with `Q - Q(c)` of order `-∞`, and `c` is
  compatible. So `Q(c)` is a formal adjoint of `Q(a)` modulo order `-∞`.

These rest on the full symbol of a formal adjoint in one chart and frames
(`TauCeti.HasSectionChartFullSymbol.of_isFormalAdjoint`) and on the existence of formal adjoints
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint`).

The proofs rest on the patching of compatible families
(`TauCeti.hasSectionChartFullSymbol_sectionPatchedQuantization`) and the composition of full
symbols (`TauCeti.HasSectionChartFullSymbol.comp`).

## Main definitions

* `TauCeti.compatibleSectionChartSymbols`, `TauCeti.smoothingSectionChartSymbols`: the compatible
  and the smoothing families of symbols.
* `TauCeti.sectionPatchedQuantizationLinearMap`: the patched quantization, linear in the family.
* `TauCeti.sectionPatchedQuantizationQuotientEquiv`: compatible families modulo smoothing families
  are operators of order `m` modulo order `-∞`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem
  18.1.17 and Definition 18.1.20 (pseudodifferential operators between sections of vector bundles).
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Propositions 5.1 and 5.2.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (2.3) and §8
  (the adjoint expansion and its invariance).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology RealInnerProductSpace

namespace TauCeti

universe u

section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m m' : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-! ### Compatible and smoothing families -/

section Families

variable {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (t' : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t' i)]
  (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (hF : ∀ i, (e i).source ⊆ (t' i).baseSet)

/-- The **compatible families** of classical symbols of order `m` in the charts `eᵢ` and frames
`tᵢ`, `t'ᵢ`: the families `aᵢ` such that `aᵢ` in `eᵢ`, `tᵢ`, `t'ᵢ` and `aⱼ` in `eⱼ`, `tⱼ`, `t'ⱼ`
are compatible (`TauCeti.IsSectionChartSymbolCompatible`) for all `i` and `j`. -/
def compatibleSectionChartSymbols (m : ℝ) : Submodule ℂ (ι → ClassicalSymbol n V W m) where
  carrier := {a | ∀ i j, IsSectionChartSymbolCompatible (he i) (t i) (hE i) (t' i) (hF i) (a i)
    (he j) (t j) (hE j) (t' j) (hF j) (a j)}
  zero_mem' i j := HasSectionChartFullSymbol.isSectionChartSymbolCompatible
    (hasSectionChartFullSymbol_zero (he i) (hE i) (hF i))
    (hasSectionChartFullSymbol_zero (he j) (hE j) (hF j))
  add_mem' ha hb i j := (ha i j).add (hb i j)
  smul_mem' c _ ha i j := (ha i j).smul c

theorem mem_compatibleSectionChartSymbols_iff {a : ι → ClassicalSymbol n V W m} :
    a ∈ compatibleSectionChartSymbols he t t' hE hF m ↔
      ∀ i j, IsSectionChartSymbolCompatible (he i) (t i) (hE i) (t' i) (hF i) (a i) (he j) (t j)
        (hE j) (t' j) (hF j) (a j) :=
  Iff.rfl

/-- The full symbols of one operator in the charts `eᵢ` and frames `tᵢ`, `t'ᵢ` form a compatible
family. -/
theorem mem_compatibleSectionChartSymbols_of_forall_hasSectionChartFullSymbol
    {a : ι → ClassicalSymbol n V W m}
    (ha : ∀ i, HasSectionChartFullSymbol P (he i) (t i) (hE i) (t' i) (hF i) (a i)) :
    a ∈ compatibleSectionChartSymbols he t t' hE hF m :=
  fun i j ↦ (ha i).isSectionChartSymbolCompatible (ha j)

/-- The **smoothing families** of classical symbols of order `m` in the charts `eᵢ` and frames
`tᵢ`, `t'ᵢ`: the families `aᵢ` all of whose chart quantizations `Op_{eᵢ}(aᵢ)`, for all cutoffs,
have order `-∞`, that is, the families of full symbols of the zero operator
(`TauCeti.mem_smoothingSectionChartSymbols_iff_forall_hasSectionChartFullSymbol`). -/
def smoothingSectionChartSymbols (m : ℝ) : Submodule ℂ (ι → ClassicalSymbol n V W m) where
  carrier := {a | ∀ i, ∀ φ ψ : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ),
    (e i).sectionChartQuantization (he i) (t i) (t' i) φ ψ
      (((e i).symm_image_tsupport_subset_source φ).trans (hF i))
      (((e i).symm_image_tsupport_subset_source ψ).trans (hE i)) (a i) ∈
      sectionSmoothingPseudodifferentialOperators}
  zero_mem' i := (hasSectionChartFullSymbol_zero_iff (hE := hE i) (hF := hF i)).1
    (hasSectionChartFullSymbol_zero (he i) (hE i) (hF i))
  add_mem' {a b} ha hb i := (hasSectionChartFullSymbol_zero_iff (hE := hE i) (hF := hF i)).1 (by
    simpa only [add_zero, Pi.add_apply] using
      ((hasSectionChartFullSymbol_zero_iff (hE := hE i) (hF := hF i)).2 (ha i)).add
        ((hasSectionChartFullSymbol_zero_iff (hE := hE i) (hF := hF i)).2 (hb i)))
  smul_mem' c a ha i := (hasSectionChartFullSymbol_zero_iff (hE := hE i) (hF := hF i)).1 (by
    simpa only [smul_zero, Pi.smul_apply] using
      ((hasSectionChartFullSymbol_zero_iff (hE := hE i) (hF := hF i)).2 (ha i)).smul c)

theorem mem_smoothingSectionChartSymbols_iff {a : ι → ClassicalSymbol n V W m} :
    a ∈ smoothingSectionChartSymbols he t t' hE hF m ↔ ∀ i,
      ∀ φ ψ : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ),
        (e i).sectionChartQuantization (he i) (t i) (t' i) φ ψ
          (((e i).symm_image_tsupport_subset_source φ).trans (hF i))
          (((e i).symm_image_tsupport_subset_source ψ).trans (hE i)) (a i) ∈
        sectionSmoothingPseudodifferentialOperators :=
  Iff.rfl

/-- A family is smoothing exactly when it is the family of full symbols of the zero operator. -/
theorem mem_smoothingSectionChartSymbols_iff_forall_hasSectionChartFullSymbol
    {a : ι → ClassicalSymbol n V W m} :
    a ∈ smoothingSectionChartSymbols he t t' hE hF m ↔
      ∀ i, HasSectionChartFullSymbol (0 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (he i) (t i) (hE i) (t' i) (hF i) (a i) :=
  forall_congr' fun _ ↦ hasSectionChartFullSymbol_zero_iff.symm

/-- Smoothing families are compatible. -/
theorem smoothingSectionChartSymbols_le_compatibleSectionChartSymbols :
    smoothingSectionChartSymbols he t t' hE hF m ≤ compatibleSectionChartSymbols he t t' hE hF m :=
  fun _ ha ↦ mem_compatibleSectionChartSymbols_of_forall_hasSectionChartFullSymbol he t t' hE hF
    ((mem_smoothingSectionChartSymbols_iff_forall_hasSectionChartFullSymbol he t t' hE hF).1 ha)

/-! ### The patched quantization of compatible families -/

variable (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)))

/-- The patched quantization `a ↦ ∑ᵢ Op_{eᵢ}(aᵢ)` (`TauCeti.sectionPatchedQuantization`) of
families of classical symbols of order `m`, as a complex-linear map. -/
def sectionPatchedQuantizationLinearMap (m : ℝ) :
    (ι → ClassicalSymbol n V W m) →ₗ[ℂ]
      (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) where
  toFun a := sectionPatchedQuantization he t t' hE hF φ ψ a hS
  map_add' a b := sectionPatchedQuantization_eq_add he t t' hE hF φ ψ (a + b) hS fun i ↦ by
    rw [Pi.add_apply, ClassicalSymbol.toSymbol_add, Symbol.coefficient_add]
  map_smul' c a := sectionPatchedQuantization_eq_smul he t t' hE hF φ ψ (c • a) c hS fun i ↦ by
    rw [Pi.smul_apply, ClassicalSymbol.toSymbol_smul, Symbol.coefficient_smul]

@[simp]
theorem sectionPatchedQuantizationLinearMap_apply (a : ι → ClassicalSymbol n V W m) :
    sectionPatchedQuantizationLinearMap he t t' hE hF φ ψ hS m a =
      sectionPatchedQuantization he t t' hE hF φ ψ a hS :=
  (rfl)

variable {φ ψ} [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  (hφ : ∀ x, ∑ᶠ i, (e i).complexCutoffPullback (he i) (φ i) 1 x = 1)
  (hψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
include hφ hψ

/-- **The operators with given full symbols.** Let `φᵢ` be cutoffs in charts `eᵢ`, whose sources
lie in the base sets of trivializations `tᵢ` of `E` and `t'ᵢ` of `F`, with pullbacks adding up to
`1`, and `ψᵢ` cutoffs equal to `1` near their supports, with locally finite chart preimages. A
compatible family `aᵢ` of classical symbols of order `m` is the family of full symbols in the
charts `eᵢ` and frames `tᵢ`, `t'ᵢ` of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of
order `m` exactly when `P` differs from the patched quantization `∑ᵢ Op_{eᵢ}(aᵢ)` by an operator
of order `-∞`. -/
theorem forall_hasSectionChartFullSymbol_iff_sub_sectionPatchedQuantization_mem
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {a : ι → ClassicalSymbol n V W m}
    (ha : a ∈ compatibleSectionChartSymbols he t t' hE hF m) :
    (∀ i, HasSectionChartFullSymbol P (he i) (t i) (hE i) (t' i) (hF i) (a i)) ↔
      P - sectionPatchedQuantization he t t' hE hF φ ψ a hS ∈
        sectionSmoothingPseudodifferentialOperators := by
  have hQ (i : ι) : HasSectionChartFullSymbol (sectionPatchedQuantization he t t' hE hF φ ψ a hS)
      (he i) (t i) (hE i) (t' i) (hF i) (a i) :=
    hasSectionChartFullSymbol_sectionPatchedQuantization he t t' hE hF φ ψ a hS hφ hψ (he i) (hE i)
      (hF i) fun j ↦ ha j i
  refine ⟨fun hPa ↦ ?_, fun h i ↦ (hQ i).of_sub_mem ?_⟩
  · exact (sub_mem_sectionSmoothingPseudodifferentialOperators_iff_hasSectionChartFullSymbol hP
      (sectionPatchedQuantization_mem_sectionClassicalPseudodifferentialOperators he t t' hE hF φ ψ
        a hS) (TauCeti.exists_mem_source_of_finsum_complexCutoffPullback_eq_one he φ hφ) hPa).2 hQ
  · rw [← neg_sub]
    exact neg_mem h

/-- An operator `P : Γ(E) → Γ(F)` of order `m` with the full symbols `aᵢ` in every chart `eᵢ` and
frames `tᵢ`, `t'ᵢ` differs from the patched quantization `∑ᵢ Op_{eᵢ}(aᵢ)` by an operator of order
`-∞`. -/
theorem sub_sectionPatchedQuantization_mem_of_forall_hasSectionChartFullSymbol
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {a : ι → ClassicalSymbol n V W m}
    (ha : ∀ i, HasSectionChartFullSymbol P (he i) (t i) (hE i) (t' i) (hF i) (a i)) :
    P - sectionPatchedQuantization he t t' hE hF φ ψ a hS ∈
      sectionSmoothingPseudodifferentialOperators :=
  (forall_hasSectionChartFullSymbol_iff_sub_sectionPatchedQuantization_mem he t t' hE hF hS hφ hψ hP
    (mem_compatibleSectionChartSymbols_of_forall_hasSectionChartFullSymbol he t t' hE hF ha)).1 ha

/-- **The kernel of the patched quantization.** For a compatible family `a`, the patched
quantization `∑ᵢ Op_{eᵢ}(aᵢ)` has order `-∞` exactly when `a` is a smoothing family. -/
theorem sectionPatchedQuantization_mem_sectionSmoothingPseudodifferentialOperators_iff
    {a : ι → ClassicalSymbol n V W m} (ha : a ∈ compatibleSectionChartSymbols he t t' hE hF m) :
    sectionPatchedQuantization he t t' hE hF φ ψ a hS ∈
        sectionSmoothingPseudodifferentialOperators ↔
      a ∈ smoothingSectionChartSymbols he t t' hE hF m := by
  rw [mem_smoothingSectionChartSymbols_iff_forall_hasSectionChartFullSymbol,
    forall_hasSectionChartFullSymbol_iff_sub_sectionPatchedQuantization_mem he t t' hE hF hS hφ hψ
      (zero_mem _) ha, zero_sub, neg_mem_iff]

/-! ### Operators modulo order `-∞` -/

omit hφ hψ in
/-- The patched quantization of compatible families, followed by the projection to operators
modulo order `-∞`, as a linear map to the classes of the operators of order `m`. -/
private def sectionPatchedQuantizationMkQ :
    compatibleSectionChartSymbols he t t' hE hF m →ₗ[ℂ]
      (sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
        (F := F) m).map sectionSmoothingPseudodifferentialOperators.mkQ :=
  (sectionSmoothingPseudodifferentialOperators.mkQ ∘ₗ
    sectionPatchedQuantizationLinearMap he t t' hE hF φ ψ hS m ∘ₗ
      (compatibleSectionChartSymbols he t t' hE hF m).subtype).codRestrict _ fun a ↦ by
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply,
      sectionPatchedQuantizationLinearMap_apply] using Submodule.mem_map_of_mem
        (sectionPatchedQuantization_mem_sectionClassicalPseudodifferentialOperators he t t' hE hF φ
          ψ (a : ι → ClassicalSymbol n V W m) hS)

private theorem ker_sectionPatchedQuantizationMkQ :
    LinearMap.ker (sectionPatchedQuantizationMkQ he t t' hE hF hS (m := m)) =
      (smoothingSectionChartSymbols he t t' hE hF m).comap
        (compatibleSectionChartSymbols he t t' hE hF m).subtype := by
  refine Submodule.ext fun a ↦ ?_
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply,
    ← sectionPatchedQuantization_mem_sectionSmoothingPseudodifferentialOperators_iff he t t' hE hF
      hS hφ hψ a.property, ← Submodule.Quotient.mk_eq_zero, ← Subtype.coe_inj]
  simp only [sectionPatchedQuantizationMkQ, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, sectionPatchedQuantizationLinearMap_apply, Submodule.mkQ_apply,
    Submodule.coe_zero]

private theorem surjective_sectionPatchedQuantizationMkQ
    (hfull : ∀ i, ∀ P ∈ sectionClassicalPseudodifferentialOperators m,
      ∃ a : ClassicalSymbol n V W m,
        HasSectionChartFullSymbol P (he i) (t i) (hE i) (t' i) (hF i) a) :
    Function.Surjective (sectionPatchedQuantizationMkQ he t t' hE hF hS (m := m)) := by
  rintro ⟨_, P, hP, rfl⟩
  choose a ha using fun i ↦ hfull i P hP
  have hac := mem_compatibleSectionChartSymbols_of_forall_hasSectionChartFullSymbol he t t' hE hF ha
  refine ⟨⟨a, hac⟩, Subtype.ext ((Submodule.Quotient.eq _).2 ?_)⟩
  rw [← neg_mem_iff, neg_sub]
  exact sub_sectionPatchedQuantization_mem_of_forall_hasSectionChartFullSymbol he t t' hE hF hS hφ
    hψ hP ha

/-- **Operators between bundles modulo order `-∞` are compatible families of full symbols modulo
smoothing families.** Let `eᵢ` be charts, whose sources lie in the base sets of trivializations
`tᵢ` of `E` and `t'ᵢ` of `F`, in which every classical pseudodifferential operator `Γ(E) → Γ(F)` of
order `m` has a full symbol, as relatively compact charts do
(`TauCeti.exists_hasSectionChartFullSymbol`), with cutoffs `φᵢ` whose pullbacks add up to `1` and
cutoffs `ψᵢ` equal to `1` near their supports, with locally finite chart preimages. The patched
quantization `a ↦ ∑ᵢ Op_{eᵢ}(aᵢ)` induces a linear equivalence from the compatible families of
classical symbols of order `m` modulo the smoothing families onto the classes modulo order `-∞` of
the classical pseudodifferential operators of order `m`. Its inverse sends the class of an operator
to the class of the family of its full symbols
(`TauCeti.sectionPatchedQuantizationQuotientEquiv_symm_mk`). -/
def sectionPatchedQuantizationQuotientEquiv
    (hfull : ∀ i, ∀ P ∈ sectionClassicalPseudodifferentialOperators m,
      ∃ a : ClassicalSymbol n V W m,
        HasSectionChartFullSymbol P (he i) (t i) (hE i) (t' i) (hF i) a) :
    (compatibleSectionChartSymbols he t t' hE hF m ⧸
        (smoothingSectionChartSymbols he t t' hE hF m).comap
          (compatibleSectionChartSymbols he t t' hE hF m).subtype) ≃ₗ[ℂ]
      (sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
        (F := F) m).map sectionSmoothingPseudodifferentialOperators.mkQ :=
  (Submodule.quotEquivOfEq _ _
    (ker_sectionPatchedQuantizationMkQ he t t' hE hF hS hφ hψ).symm).trans
    ((sectionPatchedQuantizationMkQ he t t' hE hF hS).quotKerEquivOfSurjective
      (surjective_sectionPatchedQuantizationMkQ he t t' hE hF hS hφ hψ hfull))

variable (hfull : ∀ i, ∀ P ∈ sectionClassicalPseudodifferentialOperators m,
  ∃ a : ClassicalSymbol n V W m, HasSectionChartFullSymbol P (he i) (t i) (hE i) (t' i) (hF i) a)

/-- The class of a compatible family goes to the class of its patched quantization. -/
@[simp]
theorem coe_sectionPatchedQuantizationQuotientEquiv_mk
    (a : compatibleSectionChartSymbols he t t' hE hF m) :
    (sectionPatchedQuantizationQuotientEquiv he t t' hE hF hS hφ hψ hfull
        (Submodule.Quotient.mk a) :
        (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ⧸
          sectionSmoothingPseudodifferentialOperators) =
      Submodule.Quotient.mk
        (sectionPatchedQuantization he t t' hE hF φ ψ (a : ι → ClassicalSymbol n V W m) hS) := by
  rw [sectionPatchedQuantizationQuotientEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  simp only [sectionPatchedQuantizationMkQ, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, sectionPatchedQuantizationLinearMap_apply, Submodule.mkQ_apply]

/-- The class of an operator goes to the class of the family of its full symbols. -/
theorem sectionPatchedQuantizationQuotientEquiv_symm_mk
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {a : ι → ClassicalSymbol n V W m}
    (ha : ∀ i, HasSectionChartFullSymbol P (he i) (t i) (hE i) (t' i) (hF i) (a i)) :
    (sectionPatchedQuantizationQuotientEquiv he t t' hE hF hS hφ hψ hfull).symm
        ⟨Submodule.Quotient.mk P, Submodule.mem_map_of_mem hP⟩ =
      Submodule.Quotient.mk
        ⟨a, mem_compatibleSectionChartSymbols_of_forall_hasSectionChartFullSymbol he t t' hE hF
          ha⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [coe_sectionPatchedQuantizationQuotientEquiv_mk, Submodule.Quotient.eq]
  exact sub_sectionPatchedQuantization_mem_of_forall_hasSectionChartFullSymbol he t t' hE hF hS hφ
    hψ hP ha

end Families

/-! ### Composition -/

section Composition

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
  [VectorBundle ℝ U G] [VectorBundle ℂ U G] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (tE : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (tE i)]
  (tF : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (tF i)]
  (tG : ι → Trivialization U (π U G)) [∀ i, MemTrivializationAtlas (tG i)]
  (hE : ∀ i, (e i).source ⊆ (tE i).baseSet) (hF : ∀ i, (e i).source ⊆ (tF i).baseSet)
  (hG : ∀ i, (e i).source ⊆ (tG i).baseSet)
  {φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)))
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  (hφ : ∀ x, ∑ᶠ i, (e i).complexCutoffPullback (he i) (φ i) 1 x = 1)
  (hψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
  {a : ι → ClassicalSymbol n W U m'} {b : ι → ClassicalSymbol n V W m}
  {c : ι → ClassicalSymbol n V U (m' + m)}
include hφ hψ

/-- **The composition of compatible families.** Let `b` be a compatible family of classical
symbols of order `m` from `E` to `F` in the charts `eᵢ` and frames `tEᵢ`, `tFᵢ`, `a` one of order
`m'` from `F` to `G` in the frames `tFᵢ`, `tGᵢ`, and `cᵢ ∼ ∑ₖ sharpTerm aᵢ bᵢ k` an asymptotic sum
of the terms of the composition expansion in each chart. Then `cᵢ` is a full symbol in `eᵢ` and
the frames `tEᵢ`, `tGᵢ` of the composition of the patched quantizations of `a` and `b`. -/
theorem hasSectionChartFullSymbol_sectionPatchedQuantization_comp_sectionPatchedQuantization
    (ha : a ∈ compatibleSectionChartSymbols he tF tG hF hG m')
    (hb : b ∈ compatibleSectionChartSymbols he tE tF hE hF m)
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) (c i).toSymbol) ((a i).toSymbol.sharpTerm (b i).toSymbol))
    (i : ι) :
    HasSectionChartFullSymbol (sectionPatchedQuantization he tF tG hF hG φ ψ a hS ∘ₗ
        sectionPatchedQuantization he tE tF hE hF φ ψ b hS) (he i) (tE i) (hE i) (tG i) (hG i)
      (c i) :=
  (hasSectionChartFullSymbol_sectionPatchedQuantization he tF tG hF hG φ ψ a hS hφ hψ (he i) (hF i)
      (hG i) fun j ↦ ha j i).comp
    (sectionPatchedQuantization_mem_sectionClassicalPseudodifferentialOperators he tF tG hF hG φ ψ
      a hS)
    (sectionPatchedQuantization_mem_sectionClassicalPseudodifferentialOperators he tE tF hE hF φ ψ
      b hS)
    (hasSectionChartFullSymbol_sectionPatchedQuantization he tE tF hE hF φ ψ b hS hφ hψ (he i)
      (hE i) (hF i) fun j ↦ hb j i) (hc i)

include hS in
/-- The chartwise composition `#` of two compatible families is compatible: if `b` (from `E` to
`F`) and `a` (from `F` to `G`) are compatible families of classical symbols of orders `m` and `m'`,
then so is every family `c` with `cᵢ ∼ ∑ₖ sharpTerm aᵢ bᵢ k` in each chart, for charts `eᵢ`
carrying cutoffs as above. -/
theorem mem_compatibleSectionChartSymbols_of_forall_isAsymptoticSum_sharpTerm
    (ha : a ∈ compatibleSectionChartSymbols he tF tG hF hG m')
    (hb : b ∈ compatibleSectionChartSymbols he tE tF hE hF m)
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) (c i).toSymbol) ((a i).toSymbol.sharpTerm (b i).toSymbol)) :
    c ∈ compatibleSectionChartSymbols he tE tG hE hG (m' + m) :=
  mem_compatibleSectionChartSymbols_of_forall_hasSectionChartFullSymbol he tE tG hE hG
    (hasSectionChartFullSymbol_sectionPatchedQuantization_comp_sectionPatchedQuantization he tE tF
      tG hE hF hG hS hφ hψ ha hb hc)

/-- **Composition is the chartwise composition of full symbols.** Let `b` (from `E` to `F`) and
`a` (from `F` to `G`) be compatible families of classical symbols of orders `m` and `m'`, and
`cᵢ ∼ ∑ₖ sharpTerm aᵢ bᵢ k` in each chart. Then the composition of the patched quantizations of
`a` and `b` differs from the patched quantization of `c` by an operator of order `-∞`. -/
theorem sectionPatchedQuantization_comp_sub_mem_sectionSmoothingPseudodifferentialOperators
    (ha : a ∈ compatibleSectionChartSymbols he tF tG hF hG m')
    (hb : b ∈ compatibleSectionChartSymbols he tE tF hE hF m)
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) (c i).toSymbol) ((a i).toSymbol.sharpTerm (b i).toSymbol)) :
    sectionPatchedQuantization he tF tG hF hG φ ψ a hS ∘ₗ
        sectionPatchedQuantization he tE tF hE hF φ ψ b hS -
      sectionPatchedQuantization he tE tG hE hG φ ψ c hS ∈
        sectionSmoothingPseudodifferentialOperators :=
  (forall_hasSectionChartFullSymbol_iff_sub_sectionPatchedQuantization_mem he tE tG hE hG hS hφ hψ
    (comp_mem_sectionClassicalPseudodifferentialOperators
      (sectionPatchedQuantization_mem_sectionClassicalPseudodifferentialOperators he tF tG hF hG φ
        ψ a hS)
      (sectionPatchedQuantization_mem_sectionClassicalPseudodifferentialOperators he tE tF hE hF φ
        ψ b hS))
    (mem_compatibleSectionChartSymbols_of_forall_isAsymptoticSum_sharpTerm he tE tF tG hE hF hG hS
      hφ hψ ha hb hc)).1
    (hasSectionChartFullSymbol_sectionPatchedQuantization_comp_sectionPatchedQuantization he tE tF
      tG hE hF hG hS hφ hψ ha hb hc)

end Composition

end

/-! ### Formal adjoints -/

section FormalAdjoint

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F] {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (t' : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t' i)]
  (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (hF : ∀ i, (e i).source ⊆ (t' i).baseSet)
  {φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)))
  (hφ : ∀ x, ∑ᶠ i, (e i).complexCutoffPullback (he i) (φ i) 1 x = 1)
  (hψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hEI : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  (hFI : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  {ρ : ι → CoordinateSpace n → ℝ} (hρ : ∀ i, AEMeasurable (ρ i) (volume.restrict (e i).target))
  (hρ0 : ∀ i, ∀ y ∈ (e i).target, 0 ≤ ρ i y)
  (hμe : ∀ i, (μ.restrict (e i).source).map (e i) =
    (volume.restrict (e i).target).withDensity fun y ↦ ENNReal.ofReal (ρ i y))
  {g : ι → CoordinateSpace n → V →L[ℂ] V} {k : ι → CoordinateSpace n → W →L[ℂ] W}
  (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hgi : ∀ i y, (g i y).IsInvertible) (hk : ∀ i, ContDiff ℝ ∞ (k i))
  (hgρ : ∀ i, ∀ y ∈ (e i).target, ∀ v w : V, RCLike.re (inner ℂ v (g i y w)) =
    ρ i y * ⟪(t i).symmL ℂ ((e i).symm y) v, (t i).symmL ℂ ((e i).symm y) w⟫)
  (hkρ : ∀ i, ∀ y ∈ (e i).target, ∀ v w : W, RCLike.re (inner ℂ v (k i y w)) =
    ρ i y * ⟪(t' i).symmL ℂ ((e i).symm y) v, (t' i).symmL ℂ ((e i).symm y) w⟫)
  {a : ι → ClassicalSymbol n V W m} {c : ι → ClassicalSymbol n W V m}
include hφ hψ hμ hEI hFI hρ hρ0 hμe hgρ hkρ

omit hφ hψ in
/-- A formal adjoint `Q` of an operator with the full symbols `aᵢ` has the full symbols `cᵢ` in
every chart and frames, by the one-chart lemma
`TauCeti.HasSectionChartFullSymbol.of_isFormalAdjoint`. -/
private theorem forall_hasSectionChartFullSymbol_of_isFormalAdjoint
    (ha : ∀ i, HasSectionChartFullSymbol P (he i) (t i) (hE i) (t' i) (hF i) (a i))
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun j : ℕ ↦ m - j)
      (Symbol.inclusion (by simp) (c i).toSymbol)
      (Symbol.weightedAdjointTerm (a i).toSymbol (hg i) (hgi i) (hk i))) (i : ι) :
    HasSectionChartFullSymbol Q (he i) (t' i) (hF i) (t i) (hE i) (c i) :=
  HasSectionChartFullSymbol.of_isFormalAdjoint hμ hEI hFI hPQ (hρ i) (hρ0 i) (hμe i) (hg i)
    (hgi i) (hk i) (hgρ i) (hkρ i) (ha i) (hc i)

/-- **Formal adjoints between bundles are the patched quantizations of the weighted adjoint
symbols.** Let the fibres of `E` and `F` carry smooth real inner products invariant under
multiplication by `i`, let `μ` be a measure on `M`, finite on compact sets, with a smooth positive
density, reading in each chart `eᵢ` as `ρᵢ(y) dy`, and let `gᵢ` on `V` and `kᵢ` on `W` be smooth
weights, with `gᵢ(y)` invertible, reading the density and the fibre metrics in the frames `tᵢ` of
`E` and `t'ᵢ` of `F` over the chart targets. Let `P : Γ(E) → Γ(F)` have the full symbols `aᵢ` in
the charts `eᵢ` and frames `tᵢ`, `t'ᵢ`, and let `Q : Γ(F) → Γ(E)` be a classical
pseudodifferential operator of order `m` which is a formal adjoint of `P` for `μ`. If
`cᵢ ∼ ∑ⱼ weightedAdjointTerm aᵢ j` is an asymptotic sum of the weighted adjoint expansion of `aᵢ`
for the weights `gᵢ`, `kᵢ` in each chart, then `Q` differs from the patched quantization
`∑ᵢ Op_{eᵢ}(cᵢ)` in the frames `t'ᵢ`, `tᵢ` by an operator of order `-∞`. -/
theorem sub_sectionPatchedQuantization_mem_of_isFormalAdjoint
    (ha : ∀ i, HasSectionChartFullSymbol P (he i) (t i) (hE i) (t' i) (hF i) (a i))
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun j : ℕ ↦ m - j)
      (Symbol.inclusion (by simp) (c i).toSymbol)
      (Symbol.weightedAdjointTerm (a i).toSymbol (hg i) (hgi i) (hk i))) :
    Q - sectionPatchedQuantization he t' t hF hE φ ψ c hS ∈
      sectionSmoothingPseudodifferentialOperators :=
  sub_sectionPatchedQuantization_mem_of_forall_hasSectionChartFullSymbol he t' t hF hE hS hφ hψ hQ
    (forall_hasSectionChartFullSymbol_of_isFormalAdjoint he t t' hE hF hμ hEI hFI hρ hρ0 hμe hg hgi
      hk hgρ hkρ ha hPQ hc)

/-- On a σ-compact manifold of positive dimension, the patched quantization `Q(a)` of a compatible
family between bundles has a formal adjoint `Q` of order `m` with the full symbols `cᵢ` in every
chart and frames. -/
private theorem exists_isFormalAdjoint_forall_hasSectionChartFullSymbol
    [SigmaCompactSpace M] [NeZero n] (ha : a ∈ compatibleSectionChartSymbols he t t' hE hF m)
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun j : ℕ ↦ m - j)
      (Symbol.inclusion (by simp) (c i).toSymbol)
      (Symbol.weightedAdjointTerm (a i).toSymbol (hg i) (hgi i) (hk i))) :
    ∃ Q ∈ sectionClassicalPseudodifferentialOperators m,
      ((sectionPatchedQuantization he t t' hE hF φ ψ a hS).restrictScalars ℝ).IsFormalAdjoint
        (Q.restrictScalars ℝ) μ ∧
      ∀ i, HasSectionChartFullSymbol Q (he i) (t' i) (hF i) (t i) (hE i) (c i) := by
  obtain ⟨Q, hQ, hPQ⟩ := exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint hμ
    hEI hFI
      (sectionPatchedQuantization_mem_sectionClassicalPseudodifferentialOperators he t t' hE hF φ ψ
        a hS)
  exact ⟨Q, hQ, hPQ, forall_hasSectionChartFullSymbol_of_isFormalAdjoint he t t' hE hF hμ hEI hFI
    hρ hρ0 hμe hg hgi hk hgρ hkρ
    (fun i ↦ hasSectionChartFullSymbol_sectionPatchedQuantization he t t' hE hF φ ψ a hS hφ hψ
      (he i) (hE i) (hF i) fun j ↦ ha j i) hPQ hc⟩

/-- **Patched quantizations between bundles have formal adjoints modulo order `-∞` given by the
weighted adjoint symbols.** On a σ-compact manifold modelled on `ℝⁿ` with `n ≠ 0`, let the
metrics, `μ` and the weights `gᵢ`, `kᵢ` be as in
`sub_sectionPatchedQuantization_mem_of_isFormalAdjoint`.
For a compatible family `a` of classical symbols of order `m` from `E` to `F` and asymptotic sums
`cᵢ ∼ ∑ⱼ weightedAdjointTerm aᵢ j` of the weighted adjoint expansions, the patched quantization
`Q(a) = ∑ᵢ Op_{eᵢ}(aᵢ)` has a formal adjoint `Q : Γ(F) → Γ(E)` for `μ` which is a classical
pseudodifferential operator of order `m` and differs from `Q(c)` by an operator of order `-∞`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint_and_sub_mem
    [SigmaCompactSpace M] [NeZero n] (ha : a ∈ compatibleSectionChartSymbols he t t' hE hF m)
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun j : ℕ ↦ m - j)
      (Symbol.inclusion (by simp) (c i).toSymbol)
      (Symbol.weightedAdjointTerm (a i).toSymbol (hg i) (hgi i) (hk i))) :
    ∃ Q ∈ sectionClassicalPseudodifferentialOperators m,
      ((sectionPatchedQuantization he t t' hE hF φ ψ a hS).restrictScalars ℝ).IsFormalAdjoint
        (Q.restrictScalars ℝ) μ ∧
      Q - sectionPatchedQuantization he t' t hF hE φ ψ c hS ∈
        sectionSmoothingPseudodifferentialOperators := by
  obtain ⟨Q, hQ, hPQ, hQc⟩ := exists_isFormalAdjoint_forall_hasSectionChartFullSymbol he t t' hE hF
    hS hφ hψ hμ hEI hFI hρ hρ0 hμe hg hgi hk hgρ hkρ ha hc
  exact ⟨Q, hQ, hPQ, sub_sectionPatchedQuantization_mem_of_forall_hasSectionChartFullSymbol he t' t
    hF hE hS hφ hψ hQ hQc⟩

include hS in
/-- **The chartwise weighted adjoint of a compatible family between bundles is compatible.** On a
σ-compact manifold modelled on `ℝⁿ` with `n ≠ 0`, let the metrics, `μ` and the weights `gᵢ`, `kᵢ`
be as in
`sub_sectionPatchedQuantization_mem_of_isFormalAdjoint`,
for charts `eᵢ` carrying cutoffs as above. If `a` is a compatible family of classical symbols of
order `m` from `E` to `F`, then every family `c` with `cᵢ ∼ ∑ⱼ weightedAdjointTerm aᵢ j` in each
chart is a compatible family from `F` to `E`: it is the family of full symbols of a formal adjoint
of `Q(a)`. -/
theorem mem_compatibleSectionChartSymbols_of_forall_isAsymptoticSum_weightedAdjointTerm
    [SigmaCompactSpace M] [NeZero n] (ha : a ∈ compatibleSectionChartSymbols he t t' hE hF m)
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun j : ℕ ↦ m - j)
      (Symbol.inclusion (by simp) (c i).toSymbol)
      (Symbol.weightedAdjointTerm (a i).toSymbol (hg i) (hgi i) (hk i))) :
    c ∈ compatibleSectionChartSymbols he t' t hF hE m := by
  obtain ⟨Q, -, -, hQc⟩ := exists_isFormalAdjoint_forall_hasSectionChartFullSymbol he t t' hE hF
    hS hφ hψ hμ hEI hFI hρ hρ0 hμe hg hgi hk hgρ hkρ ha hc
  exact mem_compatibleSectionChartSymbols_of_forall_hasSectionChartFullSymbol he t' t hF hE hQc

end FormalAdjoint

end TauCeti
