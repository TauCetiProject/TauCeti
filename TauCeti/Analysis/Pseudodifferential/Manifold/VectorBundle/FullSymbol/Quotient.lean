/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FullSymbol.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FullSymbol.Existence
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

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
  symbols (`TauCeti.sectionPatchedQuantizationQuotientEquiv_symm_mk`);
* `exists_locallyFinite_finsum_complexCutoffPullback_eq_one_forall_hasSectionChartFullSymbol`,
  in the namespace `TauCeti`: on a σ-compact manifold, such charts, frames and cutoffs exist;
* `sectionPatchedQuantization_comp_sub_mem_sectionSmoothingPseudodifferentialOperators`, in the
  namespace `TauCeti`: for a third bundle `G`, frames of `G` over the same charts and compatible
  families `a` (from `F` to `G`) and `b` (from `E` to `F`), every family
  `cᵢ ∼ ∑ₖ sharpTerm aᵢ bᵢ k` is compatible
  (`TauCeti.mem_compatibleSectionChartSymbols_of_forall_isAsymptoticSum_sharpTerm`) and
  `Q(a) ∘ Q(b) - Q(c)` has order `-∞`. So the composition of operators modulo order `-∞` is the
  chartwise composition `#` of full symbols.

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
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Distributions Manifold Topology

namespace TauCeti

universe u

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
  rfl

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
  exact (forall_hasSectionChartFullSymbol_iff_sub_sectionPatchedQuantization_mem he t t' hE hF hS hφ
    hψ hP hac).1 ha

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
        (sectionPatchedQuantization he t t' hE hF φ ψ (a : ι → ClassicalSymbol n V W m) hS) :=
  (rfl)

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
  exact (forall_hasSectionChartFullSymbol_iff_sub_sectionPatchedQuantization_mem he t t' hE hF hS hφ
    hψ hP (mem_compatibleSectionChartSymbols_of_forall_hasSectionChartFullSymbol he t t' hE hF
      ha)).1 ha

end Families

/-! ### Charts in which every operator has full symbols -/

/-- On a σ-compact manifold there are charts `eᵢ`, each source lying in the base sets of the
trivializations of `E` and `F` at a point `cᵢ`, with cutoffs as in
`TauCeti.sectionPatchedQuantizationQuotientEquiv`, in which every classical pseudodifferential
operator `Γ(E) → Γ(F)` of every order has a full symbol. -/
theorem exists_locallyFinite_finsum_complexCutoffPullback_eq_one_forall_hasSectionChartFullSymbol
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SigmaCompactSpace M] :
    ∃ (κ : Type u) (c : κ → M) (e : κ → OpenPartialHomeomorph M (CoordinateSpace n))
      (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (hE : ∀ i, (e i).source ⊆ (trivializationAt V E (c i)).baseSet)
      (hF : ∀ i, (e i).source ⊆ (trivializationAt W F (c i)).baseSet)
      (φ ψ : (i : κ) → 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
      (LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i))) ∧
        (∀ x, ∑ᶠ i, (e i).complexCutoffPullback (he i) (φ i) 1 x = 1) ∧
        (∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1) ∧
        ∀ (m : ℝ) (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
          P ∈ sectionClassicalPseudodifferentialOperators m → ∀ i,
            ∃ a : ClassicalSymbol n V W m, HasSectionChartFullSymbol P (he i)
              (trivializationAt V E (c i)) (hE i) (trivializationAt W F (c i)) (hF i) a := by
  obtain ⟨e₀, he₀, hE₀, hF₀, hx, hfull⟩ := exists_forall_hasSectionChartFullSymbol (n := n)
    (M := M) (V := V) (E := E) (W := W) (F := F)
  obtain ⟨κ, c, ρ, O, hO, hOf, hρ⟩ :=
    exists_locallyFinite_finsum_cutoffPullback_eq_one_of_mem_source e₀ he₀ hx
  -- Cutoffs `χᵢ` equal to `1` near the supports of the `ρᵢ`, supported in the `Oᵢ`.
  choose χ _ hχ hχO using fun i ↦ TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨(e₀ (c i)).target, (e₀ (c i)).open_target⟩) (ρ i).hasCompactSupport.isCompact
    (hO i).1 (hO i).2.1 (hO i).2.2
  refine ⟨κ, c, fun i ↦ e₀ (c i), fun i ↦ he₀ (c i), fun i ↦ hE₀ (c i), fun i ↦ hF₀ (c i), ρ, χ,
    hOf.subset fun i ↦ image_mono (union_subset (hO i).2.1 (hχO i)), fun x ↦ ?_, hχ,
    fun m P hP i ↦ hfull m P hP (c i)⟩
  rw [finsum_complexCutoffPullback_one_apply (fun i ↦ he₀ (c i)), hρ x, Complex.ofReal_one]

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

end TauCeti
