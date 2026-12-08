/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FullSymbol.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.IsManifold.MaximalAtlas

/-!
# Existence of full symbols of operators between bundles

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres `V` and `W`. A full symbol of an operator `P : Γ(E) → Γ(F)` in a
chart `e` and frames `t`, `t'` (`TauCeti.HasSectionChartFullSymbol`) is a single classical symbol
`a` on `ℝⁿ` whose chart quantizations agree with the compressions `φ P ψ` modulo order `-∞` for
**all** cutoffs `φ`, `ψ` with compact supports in the chart target. This file shows that every
classical pseudodifferential operator has full symbols in every chart that is relatively compact
in a larger chart, and deduces that the full symbols of an operator determine its class modulo
order `-∞`. These are the bundle versions of the results of
`TauCeti.Analysis.Pseudodifferential.Manifold.FullSymbol.Existence`, and the proofs follow theirs.

Full symbols need not exist in an arbitrary chart, since a symbol on `ℝⁿ` is bounded with all its
derivatives on compact sets of positions, while an operator may degenerate at the boundary of the
chart target. On `M = (0, 1)` with the identity chart, multiplication by `1 / x` is a classical
operator of order `0`, and its full symbol would have the principal part `1 / x` on `(0, 1)`. A
homogeneous term on `ℝ` is continuous, hence bounded near `x = 0` on the unit sphere of
frequencies, so no such symbol exists.

* `TauCeti.exists_hasSectionChartFullSymbol`: let `e₁` be a chart whose source lies in the base
  sets of `t` and `t'`, and `e` a chart with the same inverse on its target, which lies in a compact
  subset `K` of the target of `e₁`. Then every classical pseudodifferential operator `P` of order
  `m` has a full symbol of order `m` in `e`, `t`, `t'`. It is the symbol `a` of the compression
  `ρ P ρ` in `e₁` (`TauCeti.exists_quantizeSchwartzValue_eq_apply_chartCutoffSection`), for a
  cutoff `ρ` equal to `1` near `K`. For cutoffs `φ`, `ψ` in `e`, on whose supports `ρ` equals
  `1`, the chart quantization of `a` localized by `φ` and `ψ` is exactly `φ P ψ`
  (`OpenPartialHomeomorph.sectionChartQuantization_eq_smul_comp_comp_smul_of_eq_one`), read in
  `e₁` or in `e` alike (`OpenPartialHomeomorph.sectionChartQuantization_eq_of_eqOn_symm`,
  `OpenPartialHomeomorph.complexCutoffPullback_congr`).
* `TauCeti.exists_forall_hasSectionChartFullSymbol`: every point `x` of `M` lies in the source of
  a chart `eₓ` of the maximal atlas, inside the base sets of the trivializations of `E` and `F` at
  `x`, in which every classical pseudodifferential operator has a full symbol
  (`OpenPartialHomeomorph.exists_mem_maximalAtlas_target_subset_isCompact`).
* `exists_locallyFinite_finsum_complexCutoffPullback_eq_one_forall_hasSectionChartFullSymbol`,
  in the namespace `TauCeti`: on a σ-compact manifold, a locally finite family of such charts
  carries cutoffs `φᵢ` whose pullbacks add up to `1` and cutoffs `ψᵢ` equal to `1` near the
  supports of the `φᵢ` (`TauCeti.exists_locallyFinite_finsum_cutoffPullback_eq_one_of_mem_source`).
* `sub_mem_sectionSmoothingPseudodifferentialOperators_iff_forall_hasSectionChartFullSymbol`:
  two classical pseudodifferential operators of order `m` differ by an operator of order `-∞`
  exactly when every full symbol of the first, in every chart and pair of frames, is a full symbol
  of the second. Conversely, `TauCeti.hasSectionChartFullSymbol_sectionPatchedQuantization`
  builds an operator with prescribed full symbols from a compatible family over a locally finite
  family of charts.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Definition
  18.1.20 and the discussion following it (full symbols of operators between bundles).
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Propositions 5.1 and 5.2.
-/

public section

noncomputable section

open Bundle Set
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
  {m : ℝ}
  {P P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- **Full symbols exist in relatively compact charts.** Let `e₁` be a chart of the maximal atlas
whose source lies in the base sets of trivializations `t` of `E` and `t'` of `F`, and `e` a chart
with the same inverse as `e₁` on its target, which lies in a compact subset `K` of the target of
`e₁`. Then every classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` has a full
symbol of order `m` in the chart `e` and the frames `t`, `t'`: the symbol of the compression of `P`
in `e₁` by a cutoff equal to `1` near `K`. -/
theorem exists_hasSectionChartFullSymbol (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {e₁ : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : Trivialization V (π V E)} [MemTrivializationAtlas t] (hE₁ : e₁.source ⊆ t.baseSet)
    {t' : Trivialization W (π W F)} [MemTrivializationAtlas t'] (hF₁ : e₁.source ⊆ t'.baseSet)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) (hKe₁ : K ⊆ e₁.target)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (heK : e.target ⊆ K)
    (hee₁ : EqOn e.symm e₁.symm e.target) (hE : e.source ⊆ t.baseSet)
    (hF : e.source ⊆ t'.baseSet) :
    ∃ a : ClassicalSymbol n V W m, HasSectionChartFullSymbol P he t hE t' hF a := by
  -- A cutoff `ρ` in `e₁` equal to `1` near `K`, and the symbol `a` of the compression `ρ P ρ`.
  obtain ⟨ρ, hρ, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨e₁.target, e₁.open_target⟩)
    (n := ⊤) hK hKe₁
  obtain ⟨a, ha⟩ :=
    exists_quantizeSchwartzValue_eq_apply_chartCutoffSection he₁ t hE₁ hP t' hF₁ ρ ρ
  refine ⟨a, hasSectionChartFullSymbol_iff.2 fun φ ψ ↦ ?_⟩
  -- The cutoffs `φ` and `ψ` in `e`, read as cutoffs in `e₁`, on whose supports `ρ` equals `1`.
  have hsub (χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) : tsupport χ ⊆ e₁.target :=
    χ.tsupport_subset.trans (heK.trans hKe₁)
  let φ₁ : 𝓓(⟨e₁.target, e₁.open_target⟩, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hsub φ⟩
  let ψ₁ : 𝓓(⟨e₁.target, e₁.open_target⟩, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hsub ψ⟩
  have hφ₁ : (φ₁ : CoordinateSpace n → ℝ) = φ := TestFunction.coe_mk
  have hψ₁ : (ψ₁ : CoordinateSpace n → ℝ) = ψ := TestFunction.coe_mk
  have hρ1 (χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) : ∀ y ∈ tsupport χ, ρ y = 1 :=
    fun y hy ↦ hρ.self_of_nhdsSet y (heK (χ.tsupport_subset hy))
  rw [e.complexCutoffPullback_congr he he₁ hφ₁.symm (hee₁.mono φ.tsupport_subset),
    e.complexCutoffPullback_congr he he₁ hψ₁.symm (hee₁.mono ψ.tsupport_subset),
    e.sectionChartQuantization_eq_of_eqOn_symm he t t' φ ψ _ _ a he₁ hφ₁.symm hψ₁.symm
      (hee₁.mono (union_subset φ.tsupport_subset ψ.tsupport_subset))
      ((e₁.symm_image_tsupport_subset_source φ₁).trans hF₁)
      ((e₁.symm_image_tsupport_subset_source ψ₁).trans hE₁),
    e₁.sectionChartQuantization_eq_smul_comp_comp_smul_of_eq_one he₁ t t' hE₁ hF₁ ha
      (by rw [hφ₁]; exact hρ1 φ) (by rw [hψ₁]; exact hρ1 ψ), sub_self]
  exact zero_mem _

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- **Charts in which every operator has a full symbol.** Every point `x` of `M` lies in the
source of a chart `eₓ` of the maximal atlas, whose source lies in the base sets of the
trivializations of `E` and `F` at `x`, such that every classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of every order `m` has a full symbol of order `m` in `eₓ` and these frames. -/
theorem exists_forall_hasSectionChartFullSymbol :
    ∃ (e : M → OpenPartialHomeomorph M (CoordinateSpace n))
      (he : ∀ x, e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (hE : ∀ x, (e x).source ⊆ (trivializationAt V E x).baseSet)
      (hF : ∀ x, (e x).source ⊆ (trivializationAt W F x).baseSet),
      (∀ x, x ∈ (e x).source) ∧
        ∀ (m : ℝ) (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
          P ∈ sectionClassicalPseudodifferentialOperators m → ∀ x,
            ∃ a : ClassicalSymbol n V W m, HasSectionChartFullSymbol P (he x)
              (trivializationAt V E x) (hE x) (trivializationAt W F x) (hF x) a := by
  choose e he e₁ he₁ K hx hee₁ he₁U hsymm hK heK hKe₁ using fun x : M ↦
    OpenPartialHomeomorph.exists_mem_maximalAtlas_target_subset_isCompact (𝕜 := ℝ)
      (E := CoordinateSpace n) (M := M) (n := ∞)
      ((trivializationAt V E x).open_baseSet.inter (trivializationAt W F x).open_baseSet)
      ⟨FiberBundle.mem_baseSet_trivializationAt' x, FiberBundle.mem_baseSet_trivializationAt' x⟩
  have hE (x : M) : (e x).source ⊆ (trivializationAt V E x).baseSet :=
    ((hee₁ x).trans (he₁U x)).trans inter_subset_left
  have hF (x : M) : (e x).source ⊆ (trivializationAt W F x).baseSet :=
    ((hee₁ x).trans (he₁U x)).trans inter_subset_right
  exact ⟨e, he, hE, hF, hx, fun m P hP x ↦ exists_hasSectionChartFullSymbol hP (he₁ x)
    ((he₁U x).trans inter_subset_left) ((he₁U x).trans inter_subset_right) (hK x) (hKe₁ x) (he x)
    (heK x) (hsymm x) (hE x) (hF x)⟩

/-- On a σ-compact manifold there are charts `eᵢ`, each source lying in the base sets of the
trivializations of `E` and `F` at a point `cᵢ`, with cutoffs `φᵢ` in the charts whose pullbacks add
up to `1` and cutoffs `ψᵢ` equal to `1` near the supports of the `φᵢ`, with locally finite chart
preimages, in which every classical pseudodifferential operator `Γ(E) → Γ(F)` of every order has a
full symbol. -/
theorem exists_locallyFinite_finsum_complexCutoffPullback_eq_one_forall_hasSectionChartFullSymbol
    [SigmaCompactSpace M] :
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
    ((hO i).1.mem_nhdsSet.2 (hO i).2.1) (ρ i).tsupport_subset
  refine ⟨κ, c, fun i ↦ e₀ (c i), fun i ↦ he₀ (c i), fun i ↦ hE₀ (c i), fun i ↦ hF₀ (c i), ρ, χ,
    hOf.subset fun i ↦ image_mono (union_subset (hO i).2.1 (hχO i)), fun x ↦ ?_, hχ,
    fun m P hP i ↦ hfull m P hP (c i)⟩
  rw [finsum_complexCutoffPullback_one_apply (fun i ↦ he₀ (c i)), hρ x, Complex.ofReal_one]

/-- **Operators are determined by their full symbols.** Two classical pseudodifferential operators
`P`, `P' : Γ(E) → Γ(F)` of order `m` differ by an operator of order `-∞` exactly when every full
symbol of `P`, in every chart of the maximal atlas and every pair of frames over its source, is a
full symbol of `P'`. -/
theorem sub_mem_sectionSmoothingPseudodifferentialOperators_iff_forall_hasSectionChartFullSymbol
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m) :
    P - P' ∈ sectionSmoothingPseudodifferentialOperators ↔
      ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
        (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (t : Trivialization V (π V E)) [MemTrivializationAtlas t] (hE : e.source ⊆ t.baseSet)
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (hF : e.source ⊆ t'.baseSet)
        (a : ClassicalSymbol n V W m),
        HasSectionChartFullSymbol P he t hE t' hF a →
          HasSectionChartFullSymbol P' he t hE t' hF a := by
  refine ⟨fun h _ _ _ _ _ _ _ _ _ ha ↦ ha.of_sub_mem h, fun h ↦ ?_⟩
  obtain ⟨e, he, hE, hF, hx, hex⟩ :=
    exists_forall_hasSectionChartFullSymbol (n := n) (M := M) (V := V) (E := E) (W := W) (F := F)
  choose a ha using hex m P hP
  exact (sub_mem_sectionSmoothingPseudodifferentialOperators_iff_hasSectionChartFullSymbol hP hP'
    (fun x ↦ ⟨x, hx x⟩) ha).2 fun x ↦ h _ _ _ _ _ _ _ (ha x)

end TauCeti
