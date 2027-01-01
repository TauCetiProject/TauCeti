/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.LocallyFiniteSum
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Patching pseudodifferential operators between bundles from chart quantizations

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres `V` and `W`. A pseudodifferential operator `Γ(E) → Γ(F)` is
assembled from local data by **patching**: for finitely many charts `eᵢ`, trivializations `tᵢ` of
`E` and `t'ᵢ` of `F` over their sources, cutoffs and classical symbols `aᵢ` with values in
`V →L[ℂ] W`, the patched operator is the sum `∑ᵢ Op_{eᵢ}(aᵢ)` of the chart quantizations
`s ↦ t'ᵢ⁻¹ (φᵢ · Op(aᵢ) (ψᵢ · tᵢ(s ∘ eᵢ⁻¹))) ∘ eᵢ`
(`OpenPartialHomeomorph.sectionChartQuantization`). Each chart quantization of a classical symbol
of order `m` is a classical pseudodifferential operator of order `m` between the bundles
(`OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators`),
and so is every patched operator.

This file proves the converse, modulo operators of order `-∞`
(`TauCeti.sectionSmoothingPseudodifferentialOperators`), following Hörmander (III, §18.1) and
Melrose (§5.3). Let `P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m`, let
`ρᵢ` be cutoffs in the charts `eᵢ`, `χᵢ` cutoffs equal to `1` near the supports of the `ρᵢ`, and
`aᵢ` the symbol of the chart compression of `P` by `ρᵢ` and `χᵢ`
(`TauCeti.exists_quantizeSchwartzValue_eq_apply_chartCutoffSection`). Then

`(∑ᵢ ρᵢ) P - ∑ᵢ Op_{eᵢ}(aᵢ)` has order `-∞`

(`sum_smul_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`),
where the chart quantizations are localized by cutoffs equal to `1` on the supports of `ρᵢ` and
`χᵢ`. Each `Op_{eᵢ}(aᵢ)` is `ρᵢ P χᵢ`
(`OpenPartialHomeomorph.sectionChartQuantization_eq_smul_comp_comp_smul`), so the difference is
`∑ᵢ ρᵢ P (1 - χᵢ)`, which has order `-∞` by pseudolocality
(`TauCeti.smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`). When the `ρᵢ` add up
to `1`, this says that `P` is its own patched quantization modulo order `-∞`
(`TauCeti.sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`). In
particular two patchings of `P` from its chart symbols, over different atlases, partitions of unity
and cutoffs, differ by an operator of order `-∞`. The identity `Op_{eᵢ}(aᵢ) = ρᵢ P χᵢ` also gives
the chart term the principal symbol `ρᵢ σ_m(P)`, with `ρᵢ` read on `M`, since `χᵢ` is `1` where
`ρᵢ` does not vanish
(`OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_eq_smul`).

On a compact manifold such data exist once and for all: finitely many charts, each with its source
inside the base sets of the preferred trivializations of `E` and `F` at a point, cutoffs in them,
and nonnegative weights `ρᵢ` adding up to `1`, such that every classical pseudodifferential operator
`P` of every order `m` is a sum of chart quantizations of classical symbols of order `m` modulo
order `-∞`, the chart terms having principal symbols `ρᵢ σ_m(P)`
(`TauCeti.exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`).
The same data decompose the operators from the sections of `F` to those of `E`, with the frames
exchanged, and the output cutoffs are `1` on the supports of the weights. Since the weights do not
depend on the operator, they distribute the principal symbols of several operators, in both
directions, over the same charts with the same factors, as for an operator and its formal adjoint.
Consequently the classical pseudodifferential operators of order `m` between the bundles are
exactly the operators spanned by chart quantizations of classical symbols of order `m`, up to
operators of order `-∞`
(`TauCeti.sectionClassicalPseudodifferentialOperators_eq_span_sectionChartQuantization_sup`): the
class defined by its matrix entries in cut-off frames (`TauCeti.sectionEntry`) agrees with the class
of patched quantizations.

These are the bundle versions of the scalar
`TauCeti.mulLeft_sum_comp_sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators` and
`TauCeti.sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators`
(`Manifold/Smoothing.lean`), and the proofs follow theirs. The compact theorem works in charts
restricted to the base sets of the trivializations, with the cutoffs summing to `1` supplied by
`TauCeti.exists_sum_complexCutoffPullback_eq_one`.

On a noncompact manifold infinitely many charts are needed. For charts `eᵢ` and cutoffs `φᵢ`, `ψᵢ`
whose chart preimages `eᵢ⁻¹(supp φᵢ ∪ supp ψᵢ)` form a locally finite family, the **patched
quantization** `TauCeti.sectionPatchedQuantization` is the locally finite sum of the chart
quantizations. It is a classical pseudodifferential operator, properly supported, whose principal
symbol is the locally finite sum of those of the chart quantizations, and it depends additively on
the full symbols. The argument above, with a locally finite partition of unity `ρᵢ`, shows that
`P` is its own patched quantization modulo order `-∞`
(`TauCeti.sub_sectionPatchedQuantization_mem_sectionSmoothingPseudodifferentialOperators`): the
difference `∑ᵢ ρᵢ P (1 - χᵢ)` is a properly supported locally finite sum of operators of order
`-∞`. On a σ-compact manifold such data exist once and for all, with locally finite chart cutoffs
from `TauCeti.exists_locallyFinite_finsum_cutoffPullback_eq_one_of_mem_source`
(`TauCeti.exists_sub_sectionPatchedQuantization_mem_sectionSmoothingPseudodifferentialOperators`).
This reduces constructions on operators between bundles over a σ-compact manifold, such as
asymptotic summation, to constructions on symbols chart by chart. These are the bundle versions of
`TauCeti.patchedQuantization` and
`TauCeti.exists_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators`.

## Main results

* `sum_smul_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`:
  `(∑ᵢ ρᵢ) P` differs from the patched quantization of its chart symbols by an operator of order
  `-∞`.
* `TauCeti.sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`: when
  the `ρᵢ` add up to `1`, `P` itself does.
* `OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_eq_smul`: the
  chart term `Op_{eᵢ}(aᵢ) = ρᵢ P χᵢ` has principal symbol `ρᵢ σ_m(P)`.
* `TauCeti.exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`:
  on a compact manifold, fixed charts, cutoffs and weights exhibit every classical
  pseudodifferential operator between the bundles, in either direction, as a sum of chart
  quantizations modulo order `-∞`, whose chart terms have principal symbols `ρᵢ σ_m(P)`.
* `TauCeti.sectionClassicalPseudodifferentialOperators_eq_span_sectionChartQuantization_sup`: on a
  compact manifold, the classical pseudodifferential operators of order `m` between the bundles are
  the span of the chart quantizations plus the operators of order `-∞`.
* `TauCeti.sectionPatchedQuantization`: the locally finite sum of the chart quantizations of
  classical symbols of order `m`, a classical pseudodifferential operator of order `m`
  (`sectionPatchedQuantization_mem_sectionClassicalPseudodifferentialOperators`), with principal
  symbol `TauCeti.sectionClassicalPrincipalSymbol_sectionPatchedQuantization`.
* `TauCeti.sub_sectionPatchedQuantization_mem_sectionSmoothingPseudodifferentialOperators`: for a
  locally finite partition of unity in charts, `P` differs from the patched quantization of its
  chart symbols by an operator of order `-∞`.
* `TauCeti.exists_sub_sectionPatchedQuantization_mem_sectionSmoothingPseudodifferentialOperators`:
  on a σ-compact manifold, fixed locally finite charts and cutoffs exhibit every classical
  pseudodifferential operator between the bundles as a patched quantization modulo order `-∞`.
* `TauCeti.sectionPatchedSymbolQuantization`: the sum over finitely many charts and frames of the
  local quantizations `tᵢ⁻¹ ((θᵢ · Op(Aᵢ) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))) ∘ eᵢ)` of symbols that need not be
  classical. In cut-off frames it is a finite sum of scalar quantizations in the charts
  (`TauCeti.sectionPatchedSymbolQuantization_eq_sum_patchedSymbolQuantization`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (pseudodifferential operators between sections of vector bundles).
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Distributions Manifold SchwartzMap Topology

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
  {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-! ### Patching modulo operators of order `-∞` -/

section Patching

variable {ι : Type*} {s : Finset ι} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {t' : ι → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (t' i)]
  (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (hF : ∀ i, (e i).source ⊆ (t' i).baseSet)
  {ρ χ φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {a : ι → ClassicalSymbol n V W m}

/-- **Operators between bundles are patched from their chart symbols, modulo order `-∞`.** Let `P`
be a classical pseudodifferential operator of order `m` from the sections of `E` to those of `F`.
For finitely many charts `eᵢ` whose sources lie in the base sets of trivializations `tᵢ` of `E` and
`t'ᵢ` of `F`, let `ρᵢ` be cutoffs, `χᵢ` cutoffs equal to `1` near the supports of the `ρᵢ`, and
`aᵢ` the symbol of the chart compression `u ↦ ρᵢ · t'ᵢ (P (tᵢ⁻¹ ((χᵢ u) ∘ eᵢ))) ∘ eᵢ⁻¹` of `P`.
If `φᵢ` and `ψᵢ` are cutoffs equal to `1` on the supports of `ρᵢ` and `χᵢ`, then `(∑ᵢ ρᵢ) P` and the
patched operator `∑ᵢ Op_{eᵢ}(aᵢ)`, localized by the `φᵢ` and `ψᵢ`, differ by an operator of order
`-∞`. -/
theorem sum_smul_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hχ : ∀ i ∈ s, ∀ᶠ y in 𝓝ˢ (tsupport (ρ i)), χ i y = 1)
    (ha : ∀ i ∈ s, ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue (a i).toSymbol.coefficient u y =
        ρ i y • (t' i).continuousLinearMapAt ℂ ((e i).symm y)
          (P ((t i).chartCutoffSection (he i) (hE i) (χ i) u) ((e i).symm y)))
    (hφ : ∀ i ∈ s, ∀ y ∈ tsupport (ρ i), φ i y = 1)
    (hψ : ∀ i ∈ s, ∀ y ∈ tsupport (χ i), ψ i y = 1) :
    (∑ i ∈ s, (e i).complexCutoffPullback (he i) (ρ i) 1) • P -
        ∑ i ∈ s, (e i).sectionChartQuantization (he i) (t i) (t' i) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (a i) ∈
      sectionSmoothingPseudodifferentialOperators := by
  -- Each chart quantization is `ρᵢ P χᵢ`, so the difference is `∑ᵢ ρᵢ P (1 - χᵢ)`.
  have key : (∑ i ∈ s, (e i).complexCutoffPullback (he i) (ρ i) 1) • P -
      ∑ i ∈ s, (e i).sectionChartQuantization (he i) (t i) (t' i) (φ i) (ψ i)
        (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
        (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (a i) =
      ∑ i ∈ s, (e i).complexCutoffPullback (he i) (ρ i) 1 •
        (P ∘ₗ ((1 - (e i).complexCutoffPullback (he i) (χ i) 1) • LinearMap.id)) := by
    rw [Finset.sum_congr rfl fun i hi ↦
      (e i).sectionChartQuantization_eq_smul_comp_comp_smul (he i) (t i) (t' i) (hE i) (hF i)
        (ha i hi) (hφ i hi) (hψ i hi), Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    ext u x
    simp [sub_smul, smul_sub]
  rw [key]
  exact Submodule.sum_mem _ fun i hi ↦
    smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hP
      (OpenPartialHomeomorph.disjoint_tsupport_complexCutoffPullback_one_sub (he i) (hχ i hi))

/-- **An operator between bundles is the patched quantization of its chart symbols, modulo order
`-∞`.** In the setting of
`sum_smul_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`,
if the cutoffs `ρᵢ`, read on `M`, add up to `1`, then `P - ∑ᵢ Op_{eᵢ}(aᵢ)` has order `-∞`. -/
theorem sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hρ : ∑ i ∈ s, (e i).complexCutoffPullback (he i) (ρ i) 1 = 1)
    (hχ : ∀ i ∈ s, ∀ᶠ y in 𝓝ˢ (tsupport (ρ i)), χ i y = 1)
    (ha : ∀ i ∈ s, ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue (a i).toSymbol.coefficient u y =
        ρ i y • (t' i).continuousLinearMapAt ℂ ((e i).symm y)
          (P ((t i).chartCutoffSection (he i) (hE i) (χ i) u) ((e i).symm y)))
    (hφ : ∀ i ∈ s, ∀ y ∈ tsupport (ρ i), φ i y = 1)
    (hψ : ∀ i ∈ s, ∀ y ∈ tsupport (χ i), ψ i y = 1) :
    P - ∑ i ∈ s, (e i).sectionChartQuantization (he i) (t i) (t' i) (φ i) (ψ i)
        (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
        (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (a i) ∈
      sectionSmoothingPseudodifferentialOperators := by
  simpa only [hρ, one_smul] using
    sum_smul_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators
      hE hF hP hχ ha hφ hψ

end Patching

/-! ### Principal symbols of the chart terms -/

section ChartTerm

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
  (hE : e.source ⊆ t.baseSet) (hF : e.source ⊆ t'.baseSet)

/-- **The principal symbol of a chart term.** Let `a` be the symbol of the chart compression
`u ↦ ρ · t' (P (t⁻¹ ((χ u) ∘ e))) ∘ e⁻¹` of a classical operator `P` of order `m`, where the cutoff
`χ` equals `1` on the support of `ρ`. Localized by cutoffs `φ` and `ψ` equal to `1` on the supports
of `ρ` and `χ`, its chart quantization `Op_e(a)` has principal symbol `ρ(e x) σ_m(P)(x, ξ)`, with
`ρ ∘ e` extended by `0` off the chart source. -/
theorem
    _root_.OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_eq_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {ρ χ φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχ : ∀ y ∈ tsupport ρ, χ y = 1)
    {a : ClassicalSymbol n V W m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        ρ y • t'.continuousLinearMapAt ℂ (e.symm y)
          (P (t.chartCutoffSection he hE χ u) (e.symm y)))
    (hφ : ∀ y ∈ tsupport ρ, φ y = 1) (hψ : ∀ y ∈ tsupport χ, ψ y = 1) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (e.sectionChartQuantization he t t' φ ψ
        ((e.symm_image_tsupport_subset_source φ).trans hF)
        ((e.symm_image_tsupport_subset_source ψ).trans hE) a) x ξ =
      (e.cutoffPullback he ρ 1 x : ℂ) • sectionClassicalPrincipalSymbol m P x ξ := by
  -- `Op_e(a)` is `ρ P χ`, and `χ` is `1` where `ρ` does not vanish.
  have hρχ := congr($(e.complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset
    he (ψ := ρ) (χ := χ) hχ) x)
  rw [ContMDiffMap.coe_mul, Pi.mul_apply] at hρχ
  rw [e.sectionChartQuantization_eq_smul_comp_comp_smul he t t' hE hF ha hφ hψ,
    sectionClassicalPrincipalSymbol_smul_left
      (comp_smul_mem_sectionClassicalPseudodifferentialOperators hP _),
    sectionClassicalPrincipalSymbol_comp_smul hP, smul_smul, hρχ,
    e.complexCutoffPullback_one_apply]

end ChartTerm

/-! ### Locally finite patching -/

section LocallyFinite

variable {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (t' : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t' i)]
  (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (hF : ∀ i, (e i).source ⊆ (t' i).baseSet)
  (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n V W m)

/-- The **patched quantization** `s ↦ ∑ᵢ Op_{eᵢ}(aᵢ) s` of classical symbols `aᵢ` with values in
`V →L[ℂ] W`, in charts `eᵢ` of the maximal atlas whose sources lie in the base sets of
trivializations `tᵢ` of `E` and `t'ᵢ` of `F`, with cutoffs `φᵢ`, `ψᵢ` in the chart targets whose
chart preimages `eᵢ⁻¹(supp φᵢ ∪ supp ψᵢ)` form a locally finite family: the locally finite sum of
the chart quantizations (`OpenPartialHomeomorph.sectionChartQuantization`). -/
def sectionPatchedQuantization
    (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i))) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ :=
  ContMDiffSection.locallyFiniteSum (fun i ↦ (e i).sectionChartQuantization (he i) (t i) (t' i)
      (φ i) (ψ i) (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
      (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (a i)) fun s ↦
    hS.subset fun i _ hx ↦ image_mono subset_union_left
      ((e i).tsupport_sectionChartQuantization_subset (he i) _ _ _ _ _ _ _ s
        (ContMDiffSection.mem_tsupport_of_ne_zero _ hx))

/-- The patched quantization is evaluated pointwise as the locally finite sum of the chart
quantizations. -/
@[simp]
theorem sectionPatchedQuantization_apply
    (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)))
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
    sectionPatchedQuantization he t t' hE hF φ ψ a hS s x =
      ∑ᶠ i, (e i).sectionChartQuantization (he i) (t i) (t' i) (φ i) (ψ i)
        (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
        (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (a i) s x :=
  ContMDiffSection.locallyFiniteSum_apply s x

/-- The `i`-th chart quantization of a patched quantization is supported in
`eᵢ⁻¹(supp φᵢ ∪ supp ψᵢ)`. -/
theorem tsupport_sectionChartQuantization_subset_union {m' : ℝ}
    (b : ι → ClassicalSymbol n V W m') (i : ι) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ((e i).sectionChartQuantization (he i) (t i) (t' i) (φ i) (ψ i)
        (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
        (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (b i) s).tsupport ⊆
      (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)) :=
  ((e i).tsupport_sectionChartQuantization_subset (he i) _ _ _ _ _ _ _ s).trans
    (image_mono subset_union_left)

/-- At each point only finitely many chart quantizations of a patched quantization are nonzero. -/
theorem finite_support_sectionChartQuantization_apply {m' : ℝ}
    (b : ι → ClassicalSymbol n V W m')
    (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)))
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
    (Function.support fun i ↦ (e i).sectionChartQuantization (he i) (t i) (t' i) (φ i) (ψ i)
      (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
      (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (b i) s x).Finite :=
  (hS.point_finite x).subset fun i hi ↦ tsupport_sectionChartQuantization_subset_union he t t' hE hF
    φ ψ b i s (ContMDiffSection.mem_tsupport_of_ne_zero _ hi)

/-- **Patched quantization between bundles.** The patched quantization of classical symbols of
order `m` is a classical pseudodifferential operator of order `m` from the sections of `E` to those
of `F`. -/
theorem sectionPatchedQuantization_mem_sectionClassicalPseudodifferentialOperators
    (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i))) :
    sectionPatchedQuantization he t t' hE hF φ ψ a hS ∈
      sectionClassicalPseudodifferentialOperators m :=
  locallyFiniteSum_mem_sectionClassicalPseudodifferentialOperators hS
    (fun i ↦ image_union (e i).symm _ _ ▸
      ((e i).isCompact_symm_image_tsupport (φ i)).union ((e i).isCompact_symm_image_tsupport (ψ i)))
    (fun i ↦ (e i).sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators (he i)
      _ _ _ _ _ _ _)
    (tsupport_sectionChartQuantization_subset_union he t t' hE hF φ ψ a)
    fun i _ hs ↦ (e i).sectionChartQuantization_eq_zero (he i) _ _ _ _ _ _ _ fun p hp ↦
      hs.self_of_nhdsSet p (image_mono subset_union_right hp)

/-- **The principal symbol of a patched quantization** is the locally finite sum of the principal
symbols of its chart quantizations. -/
theorem sectionClassicalPrincipalSymbol_sectionPatchedQuantization
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i))) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (sectionPatchedQuantization he t t' hE hF φ ψ a hS) x ξ =
      ∑ᶠ i, sectionClassicalPrincipalSymbol m ((e i).sectionChartQuantization (he i) (t i) (t' i)
        (φ i) (ψ i) (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
        (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (a i)) x ξ :=
  sectionClassicalPrincipalSymbol_locallyFiniteSum hS
    (tsupport_sectionChartQuantization_subset_union he t t' hE hF φ ψ a)
    (fun i ↦ (e i).sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators (he i)
      _ _ _ _ _ _ _)
    (sectionPatchedQuantization_mem_sectionClassicalPseudodifferentialOperators he t t' hE hF φ ψ a
      hS) x ξ

/-- The patched quantization only depends on the full symbols, also for classical symbols of
different orders. -/
theorem sectionPatchedQuantization_congr {m' : ℝ} {b : ι → ClassicalSymbol n V W m'}
    (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)))
    (h : ∀ i, (a i).toSymbol.coefficient = (b i).toSymbol.coefficient) :
    sectionPatchedQuantization he t t' hE hF φ ψ a hS =
      sectionPatchedQuantization he t t' hE hF φ ψ b hS := by
  ext s x
  simp only [sectionPatchedQuantization_apply,
    (e _).sectionChartQuantization_congr (he _) _ _ _ _ _ _ _ (h _)]

/-- The patched quantization is additive in the full symbols, also for classical symbols of
different orders: if the full symbols of `aᵢ` are the sums of those of `bᵢ` and `cᵢ`, then
`∑ᵢ Op_{eᵢ}(aᵢ) = ∑ᵢ Op_{eᵢ}(bᵢ) + ∑ᵢ Op_{eᵢ}(cᵢ)`. -/
theorem sectionPatchedQuantization_eq_add {m₁ m₂ : ℝ} {b : ι → ClassicalSymbol n V W m₁}
    {c : ι → ClassicalSymbol n V W m₂}
    (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)))
    (h : ∀ i,
      (a i).toSymbol.coefficient = (b i).toSymbol.coefficient + (c i).toSymbol.coefficient) :
    sectionPatchedQuantization he t t' hE hF φ ψ a hS =
      sectionPatchedQuantization he t t' hE hF φ ψ b hS +
        sectionPatchedQuantization he t t' hE hF φ ψ c hS := by
  ext s x
  rw [LinearMap.add_apply, ContMDiffSection.coe_add, Pi.add_apply,
    sectionPatchedQuantization_apply, sectionPatchedQuantization_apply,
    sectionPatchedQuantization_apply,
    ← finsum_add_distrib (finite_support_sectionChartQuantization_apply he t t' hE hF φ ψ b hS s x)
      (finite_support_sectionChartQuantization_apply he t t' hE hF φ ψ c hS s x)]
  simp only [(e _).sectionChartQuantization_eq_add (he _) _ _ _ _ _ _ _ (h _), LinearMap.add_apply,
    ContMDiffSection.coe_add, Pi.add_apply]

/-- The patched quantization is homogeneous in the full symbols, also for classical symbols of
different orders: if the full symbols of `aᵢ` are `c` times those of `bᵢ`, then
`∑ᵢ Op_{eᵢ}(aᵢ) = c • ∑ᵢ Op_{eᵢ}(bᵢ)`. -/
theorem sectionPatchedQuantization_eq_smul {m₁ : ℝ} {b : ι → ClassicalSymbol n V W m₁} (c : ℂ)
    (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)))
    (h : ∀ i, (a i).toSymbol.coefficient = c • (b i).toSymbol.coefficient) :
    sectionPatchedQuantization he t t' hE hF φ ψ a hS =
      c • sectionPatchedQuantization he t t' hE hF φ ψ b hS := by
  ext s x
  rw [LinearMap.smul_apply, ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply,
    sectionPatchedQuantization_apply, sectionPatchedQuantization_apply,
    smul_finsum' _ (finite_support_sectionChartQuantization_apply he t t' hE hF φ ψ b hS s x)]
  simp only [(e _).sectionChartQuantization_eq_smul (he _) _ _ _ _ _ _ _ c (h _),
    LinearMap.smul_apply, ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply]

variable {ρ χ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}

/-- **An operator between bundles is a patched quantization modulo order `-∞`.** Let `P` be a
classical pseudodifferential operator of order `m` from the sections of `E` to those of `F`. Let
`ρᵢ` be cutoffs in charts `eᵢ`, whose sources lie in the base sets of trivializations `tᵢ` of `E`
and `t'ᵢ` of `F`, with pullbacks adding up to `1`, `χᵢ` cutoffs equal to `1` near the supports of
the `ρᵢ`, and `aᵢ` the symbol of the chart compression of `P` by `ρᵢ` and `χᵢ`. If `φᵢ` and `ψᵢ`
are cutoffs equal to `1` on the supports of `ρᵢ` and `χᵢ`, with locally finite chart preimages,
then `P` and the patched quantization `∑ᵢ Op_{eᵢ}(aᵢ)` differ by an operator of order `-∞`. This
is the locally finite counterpart of
`TauCeti.sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`. -/
theorem sub_sectionPatchedQuantization_mem_sectionSmoothingPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hρ : ∀ x, ∑ᶠ i, (e i).complexCutoffPullback (he i) (ρ i) 1 x = 1)
    (hχ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ρ i)), χ i y = 1)
    (ha : ∀ i (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue (a i).toSymbol.coefficient u y =
        ρ i y • (t' i).continuousLinearMapAt ℂ ((e i).symm y)
          (P ((t i).chartCutoffSection (he i) (hE i) (χ i) u) ((e i).symm y)))
    (hφ : ∀ i, ∀ y ∈ tsupport (ρ i), φ i y = 1) (hψ : ∀ i, ∀ y ∈ tsupport (χ i), ψ i y = 1)
    (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i))) :
    P - sectionPatchedQuantization he t t' hE hF φ ψ a hS ∈
      sectionSmoothingPseudodifferentialOperators := by
  -- The operators `Tᵢ = ρᵢ P (1 - χᵢ)` have outputs supported where `φᵢ = 1`.
  set ρ' := fun i ↦ (e i).complexCutoffPullback (he i) (ρ i) 1
  set T := fun i ↦ ρ' i • (P ∘ₗ ((1 - (e i).complexCutoffPullback (he i) (χ i) 1) • LinearMap.id))
  have hρS (i : ι) : tsupport (ρ' i) ⊆ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)) :=
    ((e i).tsupport_complexCutoffPullback_subset_inter (he i) _ _).trans (image_mono fun y hy ↦
      Or.inl (subset_tsupport _ (by simp [hφ i y hy.1])))
  have hTsupp (i : ι) (s) : (T i s).tsupport ⊆ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)) :=
    (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ _).trans
      (inter_subset_left.trans (hρS i))
  have hT (s) : LocallyFinite fun i ↦ {x | T i s x ≠ 0} :=
    hS.subset fun i x hx ↦ hTsupp i s (ContMDiffSection.mem_tsupport_of_ne_zero _ hx)
  -- Since `∑ᵢ ρᵢ = 1` and `Op_{eᵢ}(aᵢ) = ρᵢ P χᵢ`, the difference is `∑ᵢ Tᵢ`.
  have key : P - sectionPatchedQuantization he t t' hE hF φ ψ a hS =
      ContMDiffSection.locallyFiniteSum T hT := by
    ext s x
    have hfin : (Function.support fun i ↦ ρ' i x).Finite :=
      (hS.point_finite x).subset fun i hi ↦ hρS i (subset_tsupport _ hi)
    rw [LinearMap.sub_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
      sectionPatchedQuantization_apply, ContMDiffSection.locallyFiniteSum_apply]
    simp only [(e _).sectionChartQuantization_eq_smul_comp_comp_smul (he _) _ _ (hE _) (hF _)
      (ha _) (hφ _) (hψ _), T, ρ', LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, ContMDiffSection.smul_apply_of_normedAlgebra, sub_smul, one_smul,
      map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, smul_sub]
    rw [finsum_sub_distrib (hfin.subset fun i hi h ↦ hi (by simp [ρ', h]))
      (hfin.subset fun i hi h ↦ hi (by simp [ρ', h])), ← finsum_smul' hfin, hρ x, one_smul]
  have hprop : IsSectionProperlySupported (ContMDiffSection.locallyFiniteSum T hT) :=
    key ▸ (mem_sectionClassicalPseudodifferentialOperators_iff.1 (sub_mem hP
      (sectionPatchedQuantization_mem_sectionClassicalPseudodifferentialOperators he t t' hE hF φ ψ
        a hS))).1
  rw [key]
  exact mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun m' ↦
    locallyFiniteSum_mem_sectionClassicalPseudodifferentialOperators_of_isSectionProperlySupported
      hS (fun i ↦ mem_sectionSmoothingPseudodifferentialOperators_iff.1
        (smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hP
          ((e i).disjoint_tsupport_complexCutoffPullback_one_sub (he i) (hχ i))) m')
      hTsupp hprop

end LocallyFinite

/-- **On a σ-compact manifold, operators between bundles are patched quantizations modulo order
`-∞`.** There are points `cᵢ`, charts `e_x` of the maximal atlas at every `x` whose sources lie in
the base sets of the trivializations of `E` and `F` at `x`, and cutoffs `φᵢ`, `ψᵢ` in the targets of
the charts `e_{cᵢ}`, whose chart preimages form a locally finite family, such that every classical
pseudodifferential operator `P` of any order `m` from the sections of `E` to those of `F` differs
from the patched quantization `∑ᵢ Op_{e_{cᵢ}}(aᵢ)` of classical symbols `aᵢ` of order `m`
(`TauCeti.sectionPatchedQuantization`) by an operator of order `-∞`. The charts and cutoffs do not
depend on `P`. -/
theorem exists_sub_sectionPatchedQuantization_mem_sectionSmoothingPseudodifferentialOperators
    [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] :
    ∃ (ι : Type u) (c : ι → M) (e : M → OpenPartialHomeomorph M (CoordinateSpace n))
      (he : ∀ x, e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (hE : ∀ x, (e x).source ⊆ (trivializationAt V E x).baseSet)
      (hF : ∀ x, (e x).source ⊆ (trivializationAt W F x).baseSet)
      (φ ψ : ∀ i, 𝓓(⟨(e (c i)).target, (e (c i)).open_target⟩, ℝ))
      (hS : LocallyFinite fun i ↦ (e (c i)).symm '' (tsupport (φ i) ∪ tsupport (ψ i))),
      ∀ (m : ℝ) (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
        P ∈ sectionClassicalPseudodifferentialOperators m → ∃ a : ι → ClassicalSymbol n V W m,
          P - sectionPatchedQuantization (fun i ↦ he (c i)) (fun i ↦ trivializationAt V E (c i))
              (fun i ↦ trivializationAt W F (c i)) (fun i ↦ hE (c i)) (fun i ↦ hF (c i)) φ ψ a hS ∈
            sectionSmoothingPseudodifferentialOperators := by
  -- At each `x`, a chart `e x` of the maximal atlas at `x` over which both bundles are trivial.
  choose e he hx hE hF using fun x : M ↦
    exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, CoordinateSpace n) ∞ V E W F x
  -- A partition of unity `ρᵢ` in the charts `e_{cᵢ}`, inside open sets `Wᵢ` with locally finite
  -- preimages.
  obtain ⟨ι, c, ρ, U, hU, hUf, hρ⟩ :=
    exists_locallyFinite_finsum_cutoffPullback_eq_one_of_mem_source e he hx
  -- Cutoffs `χᵢ = 1` near `supp ρᵢ` and `ψᵢ = 1` near `supp χᵢ`, all supported in `Uᵢ`.
  choose χ _ hχ hχU using fun i ↦
    (ρ i).exists_cutoff_of_mem_nhdsSet_tsupport (n := ⊤) ((hU i).1.mem_nhdsSet.2 (hU i).2.1)
  choose ψ _ hψ hψU using fun i ↦
    (χ i).exists_cutoff_of_mem_nhdsSet_tsupport (n := ⊤) (hχU i)
  have hS : LocallyFinite fun i ↦ (e (c i)).symm '' (tsupport (χ i) ∪ tsupport (ψ i)) :=
    hUf.subset fun i ↦ image_mono
      (union_subset (subset_of_mem_nhdsSet (hχU i)) (subset_of_mem_nhdsSet (hψU i)))
  -- The pullbacks of the `ρᵢ`, read as complex functions, add up to `1`.
  have hρ' (x : M) : ∑ᶠ i, (e (c i)).complexCutoffPullback (he (c i)) (ρ i) 1 x = 1 := by
    rw [finsum_complexCutoffPullback_one_apply (fun i ↦ he (c i)), hρ x, Complex.ofReal_one]
  refine ⟨ι, c, e, he, hE, hF, χ, ψ, hS, fun m P hP ↦ ?_⟩
  choose a ha using fun i ↦ exists_quantizeSchwartzValue_eq_apply_chartCutoffSection (he (c i))
    (trivializationAt V E (c i)) (hE (c i)) hP (trivializationAt W F (c i)) (hF (c i)) (ρ i) (χ i)
  exact ⟨a, sub_sectionPatchedQuantization_mem_sectionSmoothingPseudodifferentialOperators
    (fun i ↦ he (c i)) _ _ (fun i ↦ hE (c i)) (fun i ↦ hF (c i)) χ ψ a hP hρ' hχ ha
    (fun i y hy ↦ (hχ i).self_of_nhdsSet y hy) (fun i y hy ↦ (hψ i).self_of_nhdsSet y hy) hS⟩

/-! ### Patched quantizations of symbols over finitely many charts -/

/-- **The patched quantization of symbols on a bundle.** Let `eᵢ` be finitely many charts whose
sources lie in the base sets of trivializations `tᵢ` of `E`, with cutoffs `φᵢ` and `θᵢ` in their
targets, and let `Aᵢ` be symbols with compact spatial support, with values in the operators on the
model fibre `V`. The complex-linear operator sends a smooth section `u` of `E` to the sum over `i`
of the sections `tᵢ⁻¹ ((θᵢ wᵢ) ∘ eᵢ)`, extended by `0`, of the Schwartz functions
`wᵢ = Op(Aᵢ) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))`. Unlike in `TauCeti.sectionPatchedQuantization`, the charts are
finitely many and the symbols `Aᵢ` need not be classical, as for the weakly parametric resolvent
parametrices on a bundle (`Manifold/VectorBundle/ResolventParametrix/WeakParameter/Basic.lean`). -/
def sectionPatchedSymbolQuantization {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    {m : ℝ} (A : ι → Symbol n V V m) (hA : ∀ i, (A i).HasCompactSpatialSupport) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ where
  toFun u := ∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i)
    (((hA i).hasCompactSupport_quantizeSchwartzValue ((e i).sectionCutoffPushforwardSchwartz
      (he i) (t i) (φ i) (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i))
        u)).toSchwartzMap (Symbol.contDiff_quantizeSchwartzValue _ _))
  map_add' u u' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext x
    by_cases hx : x ∈ (e i).source
    · obtain ⟨C, -, hC⟩ := Symbol.exists_bound_coefficient_slice (A i) (e i x)
      simp only [ContMDiffSection.coe_add, Pi.add_apply,
        (t i).chartCutoffSection_apply_of_mem (he i) (hE i) _ _ hx,
        HasCompactSupport.toSchwartzMap_toFun, map_add]
      rw [quantizeSchwartzValue_add_right
          (Symbol.continuous_coefficient_slice _ (e i x)).aestronglyMeasurable hC, smul_add,
        ← (t i).symmL_apply (R := ℂ) (hE i hx), ← (t i).symmL_apply (R := ℂ) (hE i hx),
        ← (t i).symmL_apply (R := ℂ) (hE i hx), map_add]
    · simp [(t i).chartCutoffSection_apply_of_notMem (he i) (hE i) _ _ hx]
  map_smul' a u := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext x
    by_cases hx : x ∈ (e i).source
    · simp [(t i).chartCutoffSection_apply_of_mem (he i) (hE i) _ _ hx,
        ← (t i).symmL_apply (R := ℂ) (hE i hx), quantizeSchwartzValue_smul_right,
        smul_comm (θ i (e i x)) a]
    · simp [(t i).chartCutoffSection_apply_of_notMem (he i) (hE i) _ _ hx]

/-- The patched quantization of `Aᵢ` applied to `u` is the sum over the charts of the sections
`tᵢ⁻¹ ((θᵢ wᵢ) ∘ eᵢ)` of the Schwartz functions `wᵢ = Op(Aᵢ) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))`. -/
theorem sectionPatchedSymbolQuantization_eq_sum {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    {m : ℝ} (A : ι → Symbol n V V m) (hA : ∀ i, (A i).HasCompactSpatialSupport)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (w : ι → 𝓢(CoordinateSpace n, V))
    (hw : ∀ i, ⇑(w i) = quantizeSchwartzValue (A i).coefficient
      ((e i).sectionCutoffPushforwardSchwartz (he i) (t i) (φ i)
        (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) u)) :
    sectionPatchedSymbolQuantization he hE φ θ A hA u =
      ∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i) (w i) :=
  Finset.sum_congr rfl fun i _ ↦ congrArg _ <| SchwartzMap.ext fun y ↦ by
    rw [hw i, HasCompactSupport.toSchwartzMap_toFun]

/-- The patched quantization of `Aᵢ` applied to `u` is a sum over the charts of sections
`tᵢ⁻¹ ((θᵢ wᵢ) ∘ eᵢ)` of some Schwartz functions `wᵢ` with values `Op(Aᵢ) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))`. -/
theorem exists_sectionPatchedSymbolQuantization_eq_sum {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    {m : ℝ} (A : ι → Symbol n V V m) (hA : ∀ i, (A i).HasCompactSpatialSupport)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ w : ι → 𝓢(CoordinateSpace n, V),
      (∀ i, ⇑(w i) = quantizeSchwartzValue (A i).coefficient
        ((e i).sectionCutoffPushforwardSchwartz (he i) (t i) (φ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i)) u)) ∧
      sectionPatchedSymbolQuantization he hE φ θ A hA u =
        ∑ i, (t i).chartCutoffSection (he i) (hE i) (θ i) (w i) :=
  ⟨fun i ↦ ((hA i).hasCompactSupport_quantizeSchwartzValue _).toSchwartzMap
      (Symbol.contDiff_quantizeSchwartzValue _ _),
    fun _ ↦ funext (HasCompactSupport.toSchwartzMap_toFun _ _), rfl⟩

/-- **The patched quantization in frames.** Let `(bⱼ)` be a basis of `V` and `ρᵢ` real smooth
functions on `M`, supported in the base sets of the `tᵢ` and equal to `1` on `eᵢ⁻¹(supp φᵢ)` and
`eᵢ⁻¹(supp θᵢ)`. Then the patched quantization of the `Aᵢ` is the sum over `i`, `k` and `j` of the
scalar quantizations in the chart `eᵢ` of the entries `bⱼ* ∘ Aᵢ ∘ bₖ`, applied to the cut-off frame
coefficients `ρᵢ bₖ*(tᵢ u)` and multiplied by the cut-off frame sections `ρᵢ tᵢ⁻¹ bⱼ`. -/
theorem sectionPatchedSymbolQuantization_eq_sum_patchedSymbolQuantization {ι κ : Type*} [Fintype ι]
    [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    {m : ℝ} (A : ι → Symbol n V V m) (hA : ∀ i, (A i).HasCompactSpatialSupport)
    (b : Module.Basis κ ℂ V) {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (hρ1 : ∀ i, ∀ y ∈ tsupport (φ i) ∪ tsupport (θ i), ρ i ((e i).symm y) = 1) :
    sectionPatchedSymbolQuantization he hE φ θ A hA = ∑ i, ∑ k, ∑ j,
      (LinearMap.toSpanSingleton _ _
          ((t i).cutoffFrameSection (ρ i) (hρ i) (b j))).restrictScalars ℂ ∘ₗ
        patchedSymbolQuantization (ι := Unit) (fun _ ↦ he i) (fun _ ↦ φ i) (fun _ ↦ θ i)
          (fun _ ↦ (A i).map (Symbol.entryMap (b.coord j).toContinuousLinearMap (b k))) ∘ₗ
        (t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap := by
  ext u x
  obtain ⟨w, hw, hu⟩ := exists_sectionPatchedSymbolQuantization_eq_sum he hE φ θ A hA u
  simp only [hu, LinearMap.sum_apply, ContMDiffSection.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra, Trivialization.cutoffFrameSection_apply,
    patchedSymbolQuantization_apply, Finset.univ_unique, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x ∈ (e i).source
  swap
  · simp [(t i).chartCutoffSection_apply_of_notMem (he i) (hE i) _ _ hx,
      (e i).complexCutoffPullback_apply_of_notMem (he i) _ _ hx]
  simp only [(t i).chartCutoffSection_apply_of_mem (he i) (hE i) _ _ hx,
    (e i).complexCutoffPullback_apply_of_mem (he i) _ _ hx, ContMDiffMap.coe_ofContDiff,
    ← (t i).symmL_apply (R := ℂ) (hE i hx)]
  by_cases hθx : θ i (e i x) = 0
  · simp [hθx]
  have hρx : ρ i x = 1 := by
    simpa [(e i).left_inv hx] using hρ1 i (e i x) (Or.inr (subset_tsupport _ hθx))
  -- Expand `Op(Aᵢ) v` in the basis `(bⱼ)`, and each coordinate in the entries of `Aᵢ`.
  have key : w i (e i x) = ∑ j, (∑ k, quantizeSchwartzValue
      ((A i).map (Symbol.entryMap (b.coord j).toContinuousLinearMap (b k))).coefficient
        ((e i).cutoffPushforwardSchwartz (he i) (φ i) ((t i).cutoffFrameCoeff (ρ i) (hρ i)
          (b.coord k).toContinuousLinearMap u)) (e i x)) • b j := by
    conv_lhs => rw [hw i, ← b.sum_repr (quantizeSchwartzValue (A i).coefficient _ (e i x))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Module.Basis.coord_apply, ← LinearMap.coe_toContinuousLinearMap',
      Symbol.apply_quantizeSchwartzValue_eq_sum (A i) b]
    simp_rw [(e i).postcompCLM_sectionCutoffPushforwardSchwartz (he i) (t i) (φ i) _ (hρ i)
      fun y hy ↦ hρ1 i y (Or.inl hy)]
  simp only [hρx, one_smul]
  rw [key, Finset.smul_sum, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_assoc, map_smul, Finset.smul_sum, Finset.sum_smul]

/-! ### Operators on a compact manifold -/

section Compact

variable [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

omit [CompactSpace M] in
/-- One direction of
`TauCeti.exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`:
for finitely many charts `eₓ` whose sources lie in the base sets of trivializations `tₓ` of `E` and
`t'ₓ` of `F`, weights `ρₓ` whose pullbacks add up to `1`, cutoffs `χₓ` equal to `1` near their
supports and `ψₓ` equal to `1` on the supports of the `χₓ`, every classical `P` of order `m` is the
sum of its chart terms `Op_{eₓ}(aₓ)` modulo order `-∞`, with principal symbols `ρₓ σ_m(P)`. -/
private theorem exists_sub_sum_sectionChartQuantization_mem_and_sectionClassicalPrincipalSymbol
    {s : Finset M} {e : M → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ x, e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : M → Trivialization V (π V E)) [∀ x, MemTrivializationAtlas (t x)]
    (t' : M → Trivialization W (π W F)) [∀ x, MemTrivializationAtlas (t' x)]
    (hE : ∀ x, (e x).source ⊆ (t x).baseSet) (hF : ∀ x, (e x).source ⊆ (t' x).baseSet)
    {ρ χ ψ : ∀ x, 𝓓(⟨(e x).target, (e x).open_target⟩, ℝ)}
    (hρ : ∑ x ∈ s, (e x).complexCutoffPullback (he x) (ρ x) 1 = 1)
    (hχ : ∀ x, ∀ᶠ y in 𝓝ˢ (tsupport (ρ x)), χ x y = 1)
    (hψ : ∀ x, ∀ y ∈ tsupport (χ x), ψ x y = 1)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ a : ∀ _ : M, ClassicalSymbol n V W m,
      P - ∑ x ∈ s, (e x).sectionChartQuantization (he x) (t x) (t' x) (χ x) (ψ x)
          (((e x).symm_image_tsupport_subset_source (χ x)).trans (hF x))
          (((e x).symm_image_tsupport_subset_source (ψ x)).trans (hE x)) (a x) ∈
        sectionSmoothingPseudodifferentialOperators ∧
      ∀ x y (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ),
        sectionClassicalPrincipalSymbol m ((e x).sectionChartQuantization (he x) (t x) (t' x)
            (χ x) (ψ x) (((e x).symm_image_tsupport_subset_source (χ x)).trans (hF x))
            (((e x).symm_image_tsupport_subset_source (ψ x)).trans (hE x)) (a x)) y ξ =
          ((e x).cutoffPullback (he x) (ρ x) 1 y : ℂ) •
            sectionClassicalPrincipalSymbol m P y ξ := by
  -- `a x` is the symbol of the chart compression of `P` by `ρ x` and `χ x`.
  choose a ha using fun x ↦ exists_quantizeSchwartzValue_eq_apply_chartCutoffSection (he x)
    (t x) (hE x) hP (t' x) (hF x) (ρ x) (χ x)
  exact ⟨a, sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators
    hE hF hP hρ (fun x _ ↦ hχ x) (fun x _ ↦ ha x)
    (fun x _ ↦ (hχ x).self_of_nhdsSet) (fun x _ ↦ hψ x),
    fun x ↦ (e x).sectionClassicalPrincipalSymbol_sectionChartQuantization_eq_smul (he x) _ _
      (hE x) (hF x) hP (fun y hy ↦ (hχ x).self_of_nhdsSet y hy) (ha x)
      (fun y hy ↦ (hχ x).self_of_nhdsSet y hy) (hψ x)⟩

/-- **On a compact manifold, operators between bundles are finite sums of chart quantizations
modulo order `-∞`.** If `M` is compact, there are finitely many points `x`, charts `eₓ` of the
maximal atlas whose sources lie in the base sets of the trivializations of `E` and `F` at `x`,
cutoffs `φₓ`, `ψₓ` in their targets, and weights `ρₓ` in their targets whose pullbacks `ρₓ ∘ eₓ`,
extended by `0` off the chart sources, are nonnegative and add up to `1`, with `φₓ = 1` on the
support of `ρₓ`, with the following property. Every classical pseudodifferential operator `P` of
any order `m` from the sections of `E` to those of `F` differs from a sum `∑ₓ Op_{eₓ}(aₓ)` of chart
quantizations of classical symbols `aₓ` of order `m` by an operator of order `-∞`, and each chart
term has principal symbol `σ_m(Op_{eₓ}(aₓ))(y, ξ) = ρₓ(eₓ y) σ_m(P)(y, ξ)`. The same holds for
every classical `P'` from the sections of `F` to those of `E`, with the frames exchanged. The
charts, cutoffs and weights do not depend on the operator, so the same weights distribute the
principal symbols of operators in both directions over the same charts, as for an operator and its
formal adjoint. -/
theorem exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators :
    ∃ (s : Finset M) (e : M → OpenPartialHomeomorph M (CoordinateSpace n))
      (he : ∀ x, e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (hE : ∀ x, (e x).source ⊆ (trivializationAt V E x).baseSet)
      (hF : ∀ x, (e x).source ⊆ (trivializationAt W F x).baseSet)
      (φ ψ ρ : ∀ x, 𝓓(⟨(e x).target, (e x).open_target⟩, ℝ)),
      (∀ x y, 0 ≤ (e x).cutoffPullback (he x) (ρ x) 1 y) ∧
        (∀ y, ∑ x ∈ s, (e x).cutoffPullback (he x) (ρ x) 1 y = 1) ∧
        (∀ x, ∀ z ∈ tsupport (ρ x), φ x z = 1) ∧
        (∀ (m : ℝ) (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
          P ∈ sectionClassicalPseudodifferentialOperators m →
            ∃ a : ∀ _ : M, ClassicalSymbol n V W m,
              P - ∑ x ∈ s, (e x).sectionChartQuantization (he x) (trivializationAt V E x)
                  (trivializationAt W F x) (φ x) (ψ x)
                  (((e x).symm_image_tsupport_subset_source (φ x)).trans (hF x))
                  (((e x).symm_image_tsupport_subset_source (ψ x)).trans (hE x)) (a x) ∈
                sectionSmoothingPseudodifferentialOperators ∧
              ∀ x y (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ),
                sectionClassicalPrincipalSymbol m ((e x).sectionChartQuantization (he x)
                    (trivializationAt V E x) (trivializationAt W F x) (φ x) (ψ x)
                    (((e x).symm_image_tsupport_subset_source (φ x)).trans (hF x))
                    (((e x).symm_image_tsupport_subset_source (ψ x)).trans (hE x)) (a x)) y ξ =
                  ((e x).cutoffPullback (he x) (ρ x) 1 y : ℂ) •
                    sectionClassicalPrincipalSymbol m P y ξ) ∧
        ∀ (m : ℝ) (P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
          P' ∈ sectionClassicalPseudodifferentialOperators m →
            ∃ a' : ∀ _ : M, ClassicalSymbol n W V m,
              P' - ∑ x ∈ s, (e x).sectionChartQuantization (he x) (trivializationAt W F x)
                  (trivializationAt V E x) (φ x) (ψ x)
                  (((e x).symm_image_tsupport_subset_source (φ x)).trans (hE x))
                  (((e x).symm_image_tsupport_subset_source (ψ x)).trans (hF x)) (a' x) ∈
                sectionSmoothingPseudodifferentialOperators ∧
              ∀ x y (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ),
                sectionClassicalPrincipalSymbol m ((e x).sectionChartQuantization (he x)
                    (trivializationAt W F x) (trivializationAt V E x) (φ x) (ψ x)
                    (((e x).symm_image_tsupport_subset_source (φ x)).trans (hE x))
                    (((e x).symm_image_tsupport_subset_source (ψ x)).trans (hF x)) (a' x)) y ξ =
                  ((e x).cutoffPullback (he x) (ρ x) 1 y : ℂ) •
                    sectionClassicalPrincipalSymbol m P' y ξ := by
  -- At each `x`, a chart `e x` of the maximal atlas at `x` over which both bundles are trivial.
  choose e he hx hE hF using fun x : M ↦
    exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, CoordinateSpace n) ∞ V E W F x
  -- Cutoffs `ρ x` in the charts `e x` at the finitely many `x ∈ s` whose pullbacks are
  -- nonnegative and add up to `1`; `χ x` and `ψ x` are cutoffs equal to `1` near the supports of
  -- `ρ x` and `χ x`.
  obtain ⟨s, ρ, hρ0, hρ⟩ := exists_sum_complexCutoffPullback_eq_one e he hx
  choose χ _ hχ _ using fun x ↦
    (ρ x).exists_cutoff_of_mem_nhdsSet_tsupport (n := ⊤) Filter.univ_mem
  obtain ⟨ψ, hψ⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) χ
  refine ⟨s, e, he, hE, hF, χ, ψ, ρ, hρ0, fun y ↦ ?_, fun x ↦ (hχ x).self_of_nhdsSet,
    fun m P hP ↦ ?_, fun m P' hP' ↦ ?_⟩
  · have := congr($hρ y)
    simp only [ContMDiffMap.coe_sum, Finset.sum_apply,
      OpenPartialHomeomorph.complexCutoffPullback_one_apply, ContMDiffMap.coe_one,
      Pi.one_apply] at this
    exact_mod_cast this
  · exact exists_sub_sum_sectionChartQuantization_mem_and_sectionClassicalPrincipalSymbol he _ _
      hE hF hρ hχ hψ hP
  · exact exists_sub_sum_sectionChartQuantization_mem_and_sectionClassicalPrincipalSymbol he _ _
      hF hE hρ hχ hψ hP'

variable (n M V E W F m) in
/-- **On a compact manifold, the classical pseudodifferential operators between bundles are the
patched quantizations, modulo order `-∞`.** If `M` is compact, the classical pseudodifferential
operators of order `m` from the sections of `E` to those of `F` are the operators of order `-∞`
plus the complex span of the chart quantizations `Op_e(a)` of classical symbols `a` of order `m`
with values in `V →L[ℂ] W`, over all charts `e` of the maximal atlas, trivializations `t` of `E`
and `t'` of `F` in their atlases, and cutoffs `φ`, `ψ` in the chart target such that `e⁻¹(supp φ)`
lies in the base set of `t'` and `e⁻¹(supp ψ)` in that of `t`. -/
theorem sectionClassicalPseudodifferentialOperators_eq_span_sectionChartQuantization_sup :
    sectionClassicalPseudodifferentialOperators (V := V) (E := E) (W := W) (F := F) m =
      Submodule.span ℂ
          {Q | ∃ (e : OpenPartialHomeomorph M (CoordinateSpace n))
            (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
            (t : Trivialization V (π V E)) (_ : MemTrivializationAtlas t)
            (t' : Trivialization W (π W F)) (_ : MemTrivializationAtlas t')
            (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
            (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) (a : ClassicalSymbol n V W m),
            e.sectionChartQuantization he t t' φ ψ hφ hψ a = Q} ⊔
        sectionSmoothingPseudodifferentialOperators := by
  refine le_antisymm (fun P hP ↦ ?_) (sup_le (Submodule.span_le.2 ?_)
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators m))
  · obtain ⟨s, e, he, hE, hF, φ, ψ, _, -, -, -, h, -⟩ :=
      exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators
        (n := n) (M := M) (V := V) (E := E) (W := W) (F := F)
    obtain ⟨a, ha, -⟩ := h m P hP
    -- `P` is the sum of the chart quantizations plus an operator of order `-∞`.
    refine Submodule.mem_sup.2 ⟨_, ?_, _, ha, add_sub_cancel _ _⟩
    exact Submodule.sum_mem _ fun x _ ↦ Submodule.subset_span ⟨e x, he x, _, inferInstance, _,
      inferInstance, φ x, ψ x, _, _, a x, rfl⟩
  · rintro _ ⟨e, he, t, _, t', _, φ, ψ, hφ, hψ, a, rfl⟩
    exact e.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators he t t' φ ψ hφ
      hψ a

end Compact

end TauCeti
