/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.FullSymbol.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.IsManifold.MaximalAtlas

/-!
# Existence of full symbols in charts

Let `M` be a manifold modelled on `ℝⁿ`. A full symbol of an operator `P` on the complex-valued
smooth functions on `M` in a chart `e` (`TauCeti.HasChartFullSymbol`) is a single classical symbol
`a` on `ℝⁿ` whose chart quantizations agree with the compressions `φ P ψ` modulo order `-∞` for
**all** cutoffs `φ`, `ψ` with compact supports in the chart target. This file shows that every
classical pseudodifferential operator has full symbols in every chart that is relatively compact
in a larger chart, and deduces that the full symbols of an operator determine it modulo order
`-∞`. The same results for operators between vector bundles are in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FullSymbol.Existence`.

Full symbols need not exist in an arbitrary chart, since a symbol on `ℝⁿ` is bounded with all its
derivatives on compact sets of positions, while an operator may degenerate at the boundary of the
chart target. On `M = (0, 1)` with the identity chart, multiplication by `1 / x` is a classical
operator of order `0`, and its full symbol would have the principal part `1 / x` on `(0, 1)`. A
homogeneous term on `ℝ` is continuous, hence bounded near `x = 0` on the unit sphere of
frequencies, so no such symbol exists.

* `TauCeti.exists_hasChartFullSymbol`: let `e` be a chart with the same inverse as a chart `e₁` on
  its target, which lies in a compact subset `K` of the target of `e₁`. Then every classical
  pseudodifferential operator `P` of order `m` has a full symbol of order `m` in `e`. It is the
  symbol `a` of the chart compression `ρ P ρ` in `e₁`, for a cutoff `ρ` equal to `1` near `K`. For
  cutoffs `φ`, `ψ` in `e`, on whose supports `ρ` equals `1`, the chart quantization of `a`
  localized by `φ` and `ψ` is exactly `φ P ψ`
  (`OpenPartialHomeomorph.chartQuantization_eq_mulLeft_comp_comp_mulLeft_of_eq_one`), read in `e₁`
  or in `e` alike (`OpenPartialHomeomorph.chartQuantization_eq_of_eqOn_symm`,
  `OpenPartialHomeomorph.complexCutoffPullback_congr`).
* `TauCeti.exists_forall_hasChartFullSymbol`: every point `x` of `M` lies in the source of a chart
  `eₓ` of the maximal atlas in which every classical pseudodifferential operator has a full symbol
  (`OpenPartialHomeomorph.exists_mem_maximalAtlas_target_subset_isCompact`).
* `TauCeti.exists_locallyFinite_finsum_complexCutoffPullback_eq_one_forall_hasChartFullSymbol`:
  on a σ-compact manifold, such charts carry cutoffs `φᵢ` whose pullbacks add up to `1` and cutoffs
  `ψᵢ` equal to `1` near their supports, with locally finite chart preimages, as the patched
  quantization `TauCeti.patchedQuantization` needs.
* `TauCeti.sub_mem_smoothingPseudodifferentialOperators_iff_forall_hasChartFullSymbol`: two
  classical pseudodifferential operators of order `m` differ by an operator of order `-∞` exactly
  when every full symbol of the first, in every chart, is a full symbol of the second. Conversely,
  `TauCeti.hasChartFullSymbol_patchedQuantization` builds an operator with prescribed full symbols
  from a compatible family over a locally finite family of charts.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem
  18.1.17 and Definition 18.1.20.
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Propositions 5.1 and 5.2.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold Distributions Topology

namespace TauCeti

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {m : ℝ}
  {P P' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- **Full symbols exist in relatively compact charts.** Let `e` be a chart of the maximal atlas
with the same inverse as a chart `e₁` of the maximal atlas on its target, which lies in a compact
subset `K` of the target of `e₁`. Then every classical pseudodifferential operator `P` of order
`m` has a full symbol of order `m` in `e`: the symbol of the chart compression of `P` in `e₁` by a
cutoff equal to `1` near `K`. -/
theorem exists_hasChartFullSymbol (hP : P ∈ classicalPseudodifferentialOperators m)
    {e₁ : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) (hKe₁ : K ⊆ e₁.target)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (heK : e.target ⊆ K)
    (hee₁ : EqOn e.symm e₁.symm e.target) :
    ∃ a : ClassicalSymbol n ℂ ℂ m, HasChartFullSymbol P he a := by
  -- A cutoff `ρ` in `e₁` equal to `1` near `K`, and the symbol `a` of the compression `ρ P ρ`.
  obtain ⟨ρ, hρ, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨e₁.target, e₁.open_target⟩)
    (n := ⊤) hK hKe₁
  obtain ⟨a, ha⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hP).2 e₁ he₁ ρ ρ
  refine ⟨a, (hasChartFullSymbol_iff he a).2 fun φ ψ ↦ ?_⟩
  -- The cutoffs `φ` and `ψ` in `e`, read as cutoffs in `e₁`, on whose supports `ρ` equals `1`.
  have hsub (χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) : tsupport χ ⊆ e₁.target :=
    χ.tsupport_subset.trans (heK.trans hKe₁)
  let φ₁ : 𝓓(⟨e₁.target, e₁.open_target⟩, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hsub φ⟩
  let ψ₁ : 𝓓(⟨e₁.target, e₁.open_target⟩, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hsub ψ⟩
  have hφ₁ : (φ₁ : CoordinateSpace n → ℝ) = φ := TestFunction.coe_mk
  have hψ₁ : (ψ₁ : CoordinateSpace n → ℝ) = ψ := TestFunction.coe_mk
  have hρ1 (χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) : EqOn ρ 1 (tsupport χ) :=
    fun y hy ↦ hρ.self_of_nhdsSet y (heK (χ.tsupport_subset hy))
  rw [e.complexCutoffPullback_congr he he₁ hφ₁.symm (hee₁.mono φ.tsupport_subset),
    e.complexCutoffPullback_congr he he₁ hψ₁.symm (hee₁.mono ψ.tsupport_subset),
    e.chartQuantization_eq_of_eqOn_symm he he₁ hφ₁.symm hψ₁.symm
      (hee₁.mono (union_subset φ.tsupport_subset ψ.tsupport_subset)),
    e₁.chartQuantization_eq_mulLeft_comp_comp_mulLeft_of_eq_one he₁ ha
      (by rw [hφ₁]; exact hρ1 φ) (by rw [hψ₁]; exact hρ1 ψ), sub_self]
  exact zero_mem _

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- **Charts in which every operator has a full symbol.** Every point `x` of `M` lies in the
source of a chart `eₓ` of the maximal atlas such that every classical pseudodifferential operator
of every order `m` has a full symbol of order `m` in `eₓ`. -/
theorem exists_forall_hasChartFullSymbol :
    ∃ (e : M → OpenPartialHomeomorph M (CoordinateSpace n))
      (he : ∀ x, e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
      (∀ x, x ∈ (e x).source) ∧
        ∀ (m : ℝ) (P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
          C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
          P ∈ classicalPseudodifferentialOperators m → ∀ x,
            ∃ a : ClassicalSymbol n ℂ ℂ m, HasChartFullSymbol P (he x) a := by
  choose e he e₁ he₁ K hx _ _ hsymm hK heK hKe₁ using fun x : M ↦
    OpenPartialHomeomorph.exists_mem_maximalAtlas_target_subset_isCompact (𝕜 := ℝ)
      (E := CoordinateSpace n) (M := M) (n := ∞) isOpen_univ (mem_univ x)
  exact ⟨e, he, hx, fun m P hP x ↦
    exists_hasChartFullSymbol hP (he₁ x) (hK x) (hKe₁ x) (he x) (heK x) (hsymm x)⟩

/-- **Charts with full symbols and cutoffs for patched quantizations.** On a σ-compact manifold
there are charts `eᵢ` of the maximal atlas in which every classical pseudodifferential operator of
every order `m` has a full symbol of order `m`, with cutoffs `φᵢ` whose pullbacks add up to `1`
and cutoffs `ψᵢ` equal to `1` near their supports, whose chart preimages form a locally finite
family. -/
theorem exists_locallyFinite_finsum_complexCutoffPullback_eq_one_forall_hasChartFullSymbol
    [SigmaCompactSpace M] :
    ∃ (κ : Type u) (e : κ → OpenPartialHomeomorph M (CoordinateSpace n))
      (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (φ ψ : (i : κ) → 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
      (LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i))) ∧
        (∀ x, ∑ᶠ i, (e i).complexCutoffPullback (he i) (φ i) 1 x = 1) ∧
        (∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1) ∧
        ∀ (m : ℝ) (P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
          C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
          P ∈ classicalPseudodifferentialOperators m → ∀ i,
            ∃ a : ClassicalSymbol n ℂ ℂ m, HasChartFullSymbol P (he i) a := by
  obtain ⟨e, he, hx, hfull⟩ := exists_forall_hasChartFullSymbol (n := n) (M := M)
  obtain ⟨κ, c, φ, ψ, hS, hφ, hψ⟩ :=
    exists_locallyFinite_finsum_complexCutoffPullback_eq_one_of_mem_source e he hx
  exact ⟨κ, fun i ↦ e (c i), fun i ↦ he (c i), φ, ψ, hS, hφ, hψ,
    fun m P hP i ↦ hfull m P hP (c i)⟩

/-- **Operators are determined by their full symbols.** Two classical pseudodifferential operators
`P` and `P'` of order `m` differ by an operator of order `-∞` exactly when every full symbol of
`P`, in every chart of the maximal atlas, is a full symbol of `P'`. -/
theorem sub_mem_smoothingPseudodifferentialOperators_iff_forall_hasChartFullSymbol
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hP' : P' ∈ classicalPseudodifferentialOperators m) :
    P - P' ∈ smoothingPseudodifferentialOperators ↔
      ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
        (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (a : ClassicalSymbol n ℂ ℂ m), HasChartFullSymbol P he a → HasChartFullSymbol P' he a := by
  refine ⟨fun h _ _ _ ha ↦ ha.of_sub_mem h, fun h ↦ ?_⟩
  obtain ⟨e, he, hx, hex⟩ := exists_forall_hasChartFullSymbol (n := n) (M := M)
  choose a ha using hex m P hP
  exact (sub_mem_smoothingPseudodifferentialOperators_iff_hasChartFullSymbol hP hP' he
    (fun x ↦ ⟨x, hx x⟩) ha).2 fun x ↦ h _ _ _ (ha x)

end TauCeti
