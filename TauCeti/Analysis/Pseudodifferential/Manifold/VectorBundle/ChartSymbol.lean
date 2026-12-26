/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Complete
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Matrix-valued chart symbols of pseudodifferential operators between bundles

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres `V` and `W`. Let `e` be a chart of the maximal atlas whose source
lies in the base sets of trivializations `t` of `E` and `t'` of `F`, and `φ`, `ψ` cutoffs with
compact supports in the chart target. The compression

`u ↦ φ · t' (P (t⁻¹ ((ψ u) ∘ e))) ∘ e⁻¹`

of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` is the quantization of a
classical symbol of order `m` with values in `V →L[ℂ] W`
(`TauCeti.exists_quantizeSchwartzValue_eq_apply_chartCutoffSection`). A symbol is determined by its
quantization, so this symbol is unique and depends linearly on `P`. This file names it,
`OpenPartialHomeomorph.sectionChartCompressionSymbol`, and shows that it is compatible with the
topologies of the operators
(`TauCeti.sectionClassicalPseudodifferentialOperators.instTopologicalSpace`) and of the classical
symbols (`TauCeti.ClassicalSymbol.instTopologicalSpace`):

* the symbol of the compression is a continuous function of the operator, since it is assembled from
  the scalar symbols of finitely many matrix entries of `P`;
* conversely, `(φ ∘ e) P (ψ ∘ e)` is the chart quantization of the symbol, so it is a continuous
  family of operators whenever the symbols are a continuous family.

The second item uses that an operator localized to the base sets of one pair of trivializations is
a finite sum of its matrix entries in these trivializations, tensored with cut-off frames. So the
matrix entries in one pair of trivializations control the localized operator, and with it its
matrix entries in all others.

## Main definitions

* `OpenPartialHomeomorph.sectionChartCompressionSymbol`: the `V →L[ℂ] W`-valued symbol of a chart
  compression, as a linear function of the operator.

## Main results

Names without a prefix are in `TauCeti.sectionClassicalPseudodifferentialOperators`.

* `OpenPartialHomeomorph.sectionChartCompressionSymbol_eq_iff`: the symbol is the only classical
  symbol whose quantization is the chart compression.
* `continuous_sectionChartCompressionSymbol`: it depends continuously on the operator.
* `continuous_smul_comp_smul_of_continuous_entry`: the localizations `f P(y) g` of a family of
  operators to the base sets of one pair of trivializations are continuous if the matrix entries in
  these trivializations are.
* `continuous_sectionChartQuantization`: the quantization in a chart and frames is continuous in the
  symbol.
* `continuous_smul_comp_smul_complexCutoffPullback`: the localizations of a family of operators to a
  chart are continuous if their chart symbols are.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle Filter Module OpenPartialHomeomorph Set TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}

/-! ### The symbol of a chart compression -/

namespace OpenPartialHomeomorph

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t] (hE : e.source ⊆ t.baseSet)
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (hF : e.source ⊆ t'.baseSet)
  (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))

/-- The **matrix-valued symbol of a chart compression**: the classical symbol of order `m` with
values in `V →L[ℂ] W` whose quantization is the compression
`u ↦ φ · t' (P (t⁻¹ ((ψ u) ∘ e))) ∘ e⁻¹` of a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` to the chart `e` and the frames `t`, `t'`, by cutoffs `φ` and `ψ`
with compact supports in the chart target. It is unique and depends linearly on `P`. This is
`OpenPartialHomeomorph.chartCompressionSymbol` for operators between bundles. -/
def sectionChartCompressionSymbol :
    sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m →ₗ[ℂ]
      ClassicalSymbol n V W m where
  toFun P := (exists_quantizeSchwartzValue_eq_apply_chartCutoffSection he t hE P.property t' hF φ
    ψ).choose
  map_add' P Q := ClassicalSymbol.ext <| Symbol.ext <|
    Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦ funext fun x ↦ by
      have h (R : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
          (F := F) m) := (exists_quantizeSchwartzValue_eq_apply_chartCutoffSection he t hE
        R.property t' hF φ ψ).choose_spec u x
      rw [ClassicalSymbol.quantizeSchwartzValue_toSymbol_add, h, h, h]
      simp
  map_smul' c P := ClassicalSymbol.ext <| Symbol.ext <|
    Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦ funext fun x ↦ by
      have h (R : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
          (F := F) m) := (exists_quantizeSchwartzValue_eq_apply_chartCutoffSection he t hE
        R.property t' hF φ ψ).choose_spec u x
      rw [RingHom.id_apply, ClassicalSymbol.quantizeSchwartzValue_toSymbol_smul, h, h]
      simp [smul_comm (φ x) c]

/-- The quantization of the symbol of a chart compression of `P` is the chart compression of
`P`. -/
@[simp]
theorem quantizeSchwartzValue_sectionChartCompressionSymbol
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m)
    (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n) :
    quantizeSchwartzValue
        (e.sectionChartCompressionSymbol he t hE t' hF φ ψ P).toSymbol.coefficient u y =
      φ y • t'.continuousLinearMapAt ℂ (e.symm y)
        (P.val (t.chartCutoffSection he hE ψ u) (e.symm y)) :=
  (exists_quantizeSchwartzValue_eq_apply_chartCutoffSection he t hE P.property t' hF φ
    ψ).choose_spec u y

/-- The symbol of the chart compression of `P` is the only classical symbol whose quantization is
this compression. -/
theorem sectionChartCompressionSymbol_eq_iff
    {P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m}
    {a : ClassicalSymbol n V W m} :
    e.sectionChartCompressionSymbol he t hE t' hF φ ψ P = a ↔
      ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
        quantizeSchwartzValue a.toSymbol.coefficient u y =
          φ y • t'.continuousLinearMapAt ℂ (e.symm y)
            (P.val (t.chartCutoffSection he hE ψ u) (e.symm y)) := by
  refine ⟨?_, fun h ↦ ClassicalSymbol.ext <| Symbol.ext <|
    Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦ funext fun y ↦ ?_⟩
  · rintro rfl u y
    exact quantizeSchwartzValue_sectionChartCompressionSymbol he t hE t' hF φ ψ P u y
  · rw [quantizeSchwartzValue_sectionChartCompressionSymbol, h]

/-- **The matrix symbol from the symbols of the entries.** Let `ρ` be a cutoff supported in the
base sets of `t` and `t'` and equal to `1` on `e⁻¹(supp φ ∪ supp ψ)`, and `(bᵢ)`, `(cⱼ)` bases of
`V` and `W`. The symbol of the compression of `P` is the matrix of the scalar symbols of the
compressions of the entries `f ↦ ρ cⱼ*(t' (P (f ρ t⁻¹ bᵢ)))`. -/
theorem sectionChartCompressionSymbol_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (bV : Basis ι ℂ V) (bW : Basis κ ℂ W) {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hρ : tsupport ρ ⊆ t.baseSet) (hρ' : tsupport ρ ⊆ t'.baseSet)
    (hρ1 : ∀ y ∈ tsupport φ ∪ tsupport ψ, ρ (e.symm y) = 1)
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m) :
    e.sectionChartCompressionSymbol he t hE t' hF φ ψ P = ∑ i, ∑ j,
      (e.chartCompressionSymbol he φ ψ (sectionClassicalPseudodifferentialOperators.entry t ρ hρ
        (bV i) t' ρ hρ' (bW.coord j).toContinuousLinearMap P)).map
          (Symbol.singleEntryMap (bV.coord i).toContinuousLinearMap (bW j)) := by
  refine (sectionChartCompressionSymbol_eq_iff he t hE t' hF φ ψ).2 fun u y ↦ ?_
  simp only [ClassicalSymbol.toSymbol_sum, Symbol.quantizeSchwartzValue_sum_left,
    ClassicalSymbol.toSymbol_map, Symbol.quantizeSchwartzValue_map_singleEntryMap,
    quantizeSchwartzValue_chartCompressionSymbol, complexChartCompression_apply,
    sectionClassicalPseudodifferentialOperators.coe_entry_apply, sectionEntry_apply]
  by_cases hφ : φ y = 0
  · simp [hφ]
  have hρy : ρ (e.symm y) = 1 := hρ1 y (Or.inl (subset_tsupport _ hφ))
  rw [t.chartCutoffSection_eq_sum he hE ψ u ρ hρ (fun y hy ↦ hρ1 y (Or.inr hy)) bV, map_sum,
    ContMDiffSection.coe_sum, Finset.sum_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [← bW.sum_repr (t'.continuousLinearMapAt ℂ (e.symm y) _), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [hρy, ← smul_assoc, Complex.real_smul]

end OpenPartialHomeomorph

namespace TauCeti

namespace sectionClassicalPseudodifferentialOperators

variable {X : Type*} [TopologicalSpace X]

/-! ### Continuity in the operator -/

/-- Applying a complex-linear map to the coefficients of classical symbols is continuous, by the
closed graph theorem: the full symbols of the images converge. -/
private theorem continuous_map_of_map_smul {V₁ W₁ V₂ W₂ : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℂ V₁] [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [NormedAddCommGroup W₂] [NormedSpace ℂ W₂]
    [CompleteSpace W₂] (Φ : (V₁ →L[ℂ] W₁) →L[ℝ] (V₂ →L[ℂ] W₂))
    (hΦ : ∀ (c : ℂ) (T : V₁ →L[ℂ] W₁), Φ (c • T) = c • Φ T) :
    Continuous fun a : ClassicalSymbol n V₁ W₁ m ↦ a.map Φ := by
  let L : ClassicalSymbol n V₁ W₁ m →ₗ[ℂ] ClassicalSymbol n V₂ W₂ m :=
    { toFun a := a.map Φ
      map_add' a b := ClassicalSymbol.ext <| Symbol.ext <| funext fun z ↦ by simp
      map_smul' c a := ClassicalSymbol.ext <| Symbol.ext <| funext fun z ↦ by simp [hΦ] }
  refine L.continuous_of_seq_closed_graph_of_hasZeroSequenceOfUnits fun a a₀ b ha hb ↦ ?_
  refine ClassicalSymbol.ext (tendsto_nhds_unique
    ((ClassicalSymbol.continuous_toSymbol.tendsto b).comp hb) ?_)
  simpa only [L, Function.comp_def, LinearMap.coe_mk, AddHom.coe_mk, ClassicalSymbol.toSymbol_map]
    using (((Symbol.continuous_map Φ).comp ClassicalSymbol.continuous_toSymbol).tendsto a₀).comp ha

/-- **The matrix-valued symbol of a chart compression depends continuously on the operator**, for
the coefficient and remainder seminorms of classical symbols. -/
theorem continuous_sectionChartCompressionSymbol {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t] (hE : e.source ⊆ t.baseSet)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (hF : e.source ⊆ t'.baseSet)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    Continuous (e.sectionChartCompressionSymbol (m := m) he t hE t' hF φ ψ) := by
  obtain ⟨ρ, hρs, hρ⟩ := e.exists_tsupport_subset_source_and_eq_one he φ ψ
  refine Continuous.congr ?_ fun P ↦ (sectionChartCompressionSymbol_eq_sum he t hE t' hF φ ψ
    (finBasis ℂ V) (finBasis ℂ W) (hρs.trans hE) (hρs.trans hF) hρ P).symm
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_map_of_map_smul _ fun c T ↦ by ext; simp).comp
      ((classicalPseudodifferentialOperators.continuous_chartCompressionSymbol he φ ψ).comp
        (continuous_entry ..))

/-! ### Localized operators from their entries and symbols -/

/-- **One pair of trivializations controls the localized operator.** Let `ψ` and `χ` be cutoffs
supported in the base sets of trivializations `t` of `E` and `t'` of `F`, and `g` and `f` smooth
functions with `ψ = 1` on the support of `g` and `χ = 1` on that of `f`. If all matrix entries
`h ↦ χ ℓ(t' (P(y) (h ψ t⁻¹ v)))` of a family of operators `P(y)` are continuous, then so is the
family of operators `f P(y) g`. -/
theorem continuous_smul_comp_smul_of_continuous_entry
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    {ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hψ : tsupport ψ ⊆ t.baseSet)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hχ : tsupport χ ⊆ t'.baseSet)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hf : ∀ x ∈ tsupport f, χ x = 1)
    (hg : ∀ x ∈ tsupport g, ψ x = 1)
    {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m}
    (hP : ∀ (v : V) (ℓ : W →L[ℂ] ℂ), Continuous fun y ↦ entry t ψ hψ v t' χ hχ ℓ (P y)) :
    Continuous fun y ↦ (⟨_, smul_mem_sectionClassicalPseudodifferentialOperators
      (comp_smul_mem_sectionClassicalPseudodifferentialOperators (P y).property
        (ContMDiffMap.ofReal g)) (ContMDiffMap.ofReal f)⟩ :
        sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
          m) := by
  have hgE : tsupport g ⊆ t.baseSet := fun x hx ↦
    hψ (subset_tsupport _ (by rw [Function.mem_support, hg x hx]; exact one_ne_zero))
  have hfF : tsupport f ⊆ t'.baseSet := fun x hx ↦
    hχ (subset_tsupport _ (by rw [Function.mem_support, hf x hx]; exact one_ne_zero))
  set bV := finBasis ℂ V
  set bW := finBasis ℂ W
  -- `f P g` is the sum of the entries of `P` in the bases, tensored with cut-off frames.
  have h (k : Fin (finrank ℂ V)) (j : Fin (finrank ℂ W)) :=
    (continuous_toSpanSingleton_comp_comp_cutoffFrameCoeff (m := m) t g hgE
      (bV.coord k).toContinuousLinearMap (t'.cutoffFrameSection f hfF (bW j))).comp
        (hP (bV k) (bW.coord j).toContinuousLinearMap)
  refine (continuous_finsetSum Finset.univ fun j _ ↦
    continuous_finsetSum Finset.univ fun k _ ↦ h k j).congr fun y ↦ Subtype.ext <|
      LinearMap.ext fun u ↦ ContMDiffSection.ext fun x ↦ ?_
  have hgu : ContMDiffMap.ofReal g • u = ∑ k, t.cutoffFrameCoeff g hgE
      (bV.coord k).toContinuousLinearMap u • t.cutoffFrameSection ψ hψ (bV k) :=
    ContMDiffSection.ext fun z ↦ by
      rw [t.sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply g hgE ψ hψ hg bV u z,
        ContMDiffSection.smul_apply_of_normedAlgebra, ContMDiffMap.ofReal_apply]
  simp only [Function.comp_apply, Submodule.coe_sum, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply, coe_entry_apply,
    sectionEntry_apply_eq_cutoffFrameCoeff, LinearMap.smul_apply, LinearMap.id_apply, hgu]
  simp only [← Finset.sum_smul, ← map_sum, ContMDiffSection.smul_apply_of_normedAlgebra,
    ContMDiffSection.coe_sum, Finset.sum_apply]
  -- Expand `f P (g u)` at `x` in the frame `t'`.
  rw [ContMDiffMap.ofReal_apply]
  by_cases hfx : f x = 0
  · simp [hfx]
  have hx := subset_tsupport _ hfx
  conv_rhs => rw [← t'.sum_repr_smul_symmL bW (hfF hx) (P y |>.val _ x), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [t'.cutoffFrameSection_apply_eq_symmL f hfF _ (hfF hx), map_smul, smul_comm _ (f x : ℂ)]
  simp [hf x hx]

/-- **Chart quantizations depend continuously on the symbol.** The quantization of a classical
symbol of order `m` with values in `V →L[ℂ] W`, in a chart and frames and localized by cutoffs, is a
continuous function of the symbol with values in the operators of order `m` between the bundles. -/
theorem continuous_sectionChartQuantization {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) :
    Continuous fun a : ClassicalSymbol n V W m ↦
      (⟨_, e.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators he t t' φ ψ hφ
        hψ a⟩ : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
          (F := F) m) := by
  obtain ⟨ρ, hρ, hρψ⟩ := e.exists_tsupport_subset_eq_one he ψ (t.open_baseSet.mem_nhdsSet.2 hψ)
  obtain ⟨ρ', hρ', hρ'φ⟩ := e.exists_tsupport_subset_eq_one he φ
    (t'.open_baseSet.mem_nhdsSet.2 hφ)
  -- The quantization is the sum of those of the entries, tensored with cut-off frames.
  have h (i : Fin (finrank ℂ V)) (j : Fin (finrank ℂ W)) :=
    (continuous_toSpanSingleton_comp_comp_cutoffFrameCoeff (m := m) t ρ hρ
      ((finBasis ℂ V).coord i).toContinuousLinearMap
      (t'.cutoffFrameSection ρ' hρ' (finBasis ℂ W j))).comp
        ((e.chartQuantizationCLM he φ ψ).continuous.comp (continuous_map_of_map_smul
          (Symbol.entryMap ((finBasis ℂ W).coord j).toContinuousLinearMap (finBasis ℂ V i))
          fun c T ↦ by ext; simp))
  refine (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ h i j).congr fun a ↦ Subtype.ext ?_
  refine Eq.trans ?_ (e.sectionChartQuantization_eq_sum he t t' φ ψ hφ hψ a (finBasis ℂ V)
    (finBasis ℂ W) hρ hρψ hρ' hρ'φ).symm
  simp

/-- **Localized pieces depend continuously on their symbols.** If the matrix-valued symbols of the
compressions of the operators `P(y)` to a chart, by cutoffs `φ` and `ψ`, are a continuous family of
classical symbols, then `φ P(y) ψ` is a continuous family of operators between the bundles. -/
theorem continuous_smul_comp_smul_complexCutoffPullback
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t] (hE : e.source ⊆ t.baseSet)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (hF : e.source ⊆ t'.baseSet)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {P : X → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m}
    (hP : Continuous fun y ↦ e.sectionChartCompressionSymbol he t hE t' hF φ ψ (P y)) :
    Continuous fun y ↦ (⟨_, smul_mem_sectionClassicalPseudodifferentialOperators
      (comp_smul_mem_sectionClassicalPseudodifferentialOperators (P y).property
        (e.complexCutoffPullback he ψ 1)) (e.complexCutoffPullback he φ 1)⟩ :
        sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
          m) := by
  obtain ⟨χ, hχ⟩ := φ.exists_eventually_eq_one_nhdsSet_tsupport_union (n := ⊤) ψ
  refine ((continuous_sectionChartQuantization he t t' χ χ
    ((e.symm_image_tsupport_subset_source χ).trans hF)
    ((e.symm_image_tsupport_subset_source χ).trans hE)).comp hP).congr fun y ↦ Subtype.ext ?_
  exact e.sectionChartQuantization_eq_smul_comp_comp_smul he t t' hE hF
    (e.quantizeSchwartzValue_sectionChartCompressionSymbol he t hE t' hF φ ψ (P y))
    (fun z hz ↦ hχ.self_of_nhdsSet z (Or.inl hz)) fun z hz ↦ hχ.self_of_nhdsSet z (Or.inr hz)

end sectionClassicalPseudodifferentialOperators

end TauCeti
