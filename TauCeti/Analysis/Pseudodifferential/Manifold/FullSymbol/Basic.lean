/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Compression
public import TauCeti.Analysis.Pseudodifferential.Manifold.PatchedQuantization
import TauCeti.Algebra.GroupWithZero.Indicator
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Full symbols in charts and compatible families of local symbols

Let `M` be a manifold modelled on `ℝⁿ`. The principal symbol of a classical pseudodifferential
operator is a function on the cotangent bundle, but its full symbol is only defined chart by chart,
and only modulo smoothing symbols. A classical symbol `a` on `ℝⁿ` is a **full symbol of `P` in the
chart `e`** (`TauCeti.HasChartFullSymbol`) when for all cutoffs `φ`, `ψ` with compact supports in
the chart target, the compression `u ↦ φ · P (ψ u)` and the chart quantization
`u ↦ (φ · Op(a) (ψ · (u ∘ e⁻¹))) ∘ e` (`OpenPartialHomeomorph.chartQuantization`) differ by an
operator of order `-∞`; here `φ` and `ψ` are read on `M` through the chart. As for the chart
quantizations and the patched quantization (`TauCeti.patchedQuantization`), the symbol is a
classical symbol on `ℝⁿ`, of which only the values over the chart target matter.

The full symbols of one operator in two charts are related on the overlap: the two chart
quantizations, localized by the cutoffs of both charts, agree modulo order `-∞`
(`TauCeti.HasChartFullSymbol.isChartSymbolCompatible`). This is the relation
`TauCeti.IsChartSymbolCompatible`. Read in the second chart, a quantization in the first chart is
the quantization of a symbol with the complete expansion of the change of coordinates
(`OpenPartialHomeomorph.exists_isAsymptoticSum_complexChartCompression_chartQuantization_eq`).
So compatibility says exactly that on the overlap the full symbols are related by this expansion,
modulo smoothing symbols, and not only through their principal symbols
(`TauCeti.isChartSymbolCompatible_iff_forall_isAsymptoticSum_kuranishiTerm`): for the transition
map `κ = e ∘ e'⁻¹` and overlap cutoffs `Φ`, `Ψ`, the compression `Φ (a' # Ψ)` of the symbol `a'` in
`e'` is an asymptotic sum `∑ₖ Φ Tₖ(a)` of the terms `Tₖ(a) = TauCeti.kuranishiTerm κ Ψ a k` of the
change of coordinates of the symbol `a` in `e`. Sharing the principal symbol is not enough: see the
example for the coordinate `y = eˣ` in
`TauCeti.Examples.Analysis.Pseudodifferential.GlobalQuantization`.

Conversely, a compatible family of full local symbols determines a classical pseudodifferential
operator modulo order `-∞`, independently of the atlas, the partition of unity and the cutoffs used
to patch it:

* `TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_mulLeft_comp_comp_mulLeft_mem`:
  order `-∞` is local. A classical pseudodifferential operator `P` has order `-∞` as soon as all
  its compressions `φ P ψ` by cutoffs in the charts of a family covering `M` do.
* `TauCeti.sub_mem_smoothingPseudodifferentialOperators_iff_hasChartFullSymbol`: so an operator is
  determined modulo order `-∞` by its full symbols in the charts of a covering family.
* `TauCeti.hasChartFullSymbol_patchedQuantization`: the patched quantization
  `∑ᵢ φᵢ Op_{eᵢ}(aᵢ) ψᵢ` of a family `aᵢ`, for a partition of unity `φᵢ` and cutoffs `ψᵢ` equal
  to `1` near the supports of the `φᵢ`, has the full symbol `b` in every chart `e` for which `b` is
  compatible with all the `aᵢ`. In particular, for a compatible family, the patched quantization
  has the full symbol `aⱼ` in every chart `eⱼ` of the family.
* `TauCeti.patchedQuantization_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators`:
  the patched quantizations of two compatible families, mutually compatible, differ by an operator
  of order `-∞`. Taking the same family twice, the patched quantization of a compatible family does
  not depend on the partition of unity and the cutoffs modulo order `-∞`.

## Main definitions

* `TauCeti.HasChartFullSymbol P he a`: `a` is a full symbol of `P` in the chart `e`, modulo order
  `-∞`.
* `TauCeti.IsChartSymbolCompatible he a he' a'`: the symbols `a` in the chart `e` and `a'` in the
  chart `e'` agree on the chart overlap modulo order `-∞`.

## Main results

* `TauCeti.HasChartFullSymbol.isChartSymbolCompatible`: the full symbols of one operator in two
  charts are compatible.
* `TauCeti.isChartSymbolCompatible_iff_forall_isAsymptoticSum_kuranishiTerm`: compatibility is the
  complete change of coordinates of the full symbols, modulo smoothing symbols.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem
  18.1.17 and Definition 18.1.20.
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Propositions 5.1 and 5.2.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {m m' : ℝ}
  {P P' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {e e' : OpenPartialHomeomorph M (CoordinateSpace n)}

/-! ### Full symbols in a chart -/

/-- **A full symbol in a chart.** The classical symbol `a` is a full symbol of the operator `P` in
the chart `e`, modulo order `-∞`, when for all cutoffs `φ`, `ψ` with compact supports in the chart
target the compression `u ↦ φ · P (ψ u)` differs from the chart quantization
`u ↦ (φ · Op(a) (ψ · (u ∘ e⁻¹))) ∘ e` by an operator of order `-∞`. The cutoffs are read on `M`
through the chart and extended by `0`. -/
def HasChartFullSymbol
    (P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (a : ClassicalSymbol n ℂ ℂ m) : Prop :=
  ∀ φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ),
    LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ P ∘ₗ
        LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1) - e.chartQuantization he φ ψ a ∈
      smoothingPseudodifferentialOperators

theorem hasChartFullSymbol_iff (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (a : ClassicalSymbol n ℂ ℂ m) :
    HasChartFullSymbol P he a ↔ ∀ φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ),
      LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1) - e.chartQuantization he φ ψ a ∈
        smoothingPseudodifferentialOperators :=
  Iff.rfl

/-- A full symbol of `P` is a full symbol of every operator differing from `P` by an operator of
order `-∞`. -/
theorem HasChartFullSymbol.of_sub_mem
    {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M} {a : ClassicalSymbol n ℂ ℂ m}
    (ha : HasChartFullSymbol P he a) (hPP' : P - P' ∈ smoothingPseudodifferentialOperators) :
    HasChartFullSymbol P' he a := fun φ ψ ↦ by
  set Φ := e.complexCutoffPullback he φ 1
  set Ψ := e.complexCutoffPullback he ψ 1
  have key : LinearMap.mulLeft ℂ Φ ∘ₗ P' ∘ₗ LinearMap.mulLeft ℂ Ψ - e.chartQuantization he φ ψ a =
      (LinearMap.mulLeft ℂ Φ ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ Ψ - e.chartQuantization he φ ψ a) -
        LinearMap.mulLeft ℂ Φ ∘ₗ (P - P') ∘ₗ LinearMap.mulLeft ℂ Ψ := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub]
    abel
  rw [key]
  exact sub_mem (ha φ ψ) (mulLeft_comp_mem_smoothingPseudodifferentialOperators
    (comp_mulLeft_mem_smoothingPseudodifferentialOperators hPP' Ψ) Φ)

/-- The zero symbol is a full symbol of the zero operator in every chart. -/
theorem hasChartFullSymbol_zero (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) :
    HasChartFullSymbol 0 he (0 : ClassicalSymbol n ℂ ℂ m) := fun φ ψ ↦ by
  rw [e.chartQuantization_eq_smul he φ ψ (b := (0 : ClassicalSymbol n ℂ ℂ m)) 0
    (by rw [zero_smul, ClassicalSymbol.toSymbol_zero, Symbol.coefficient_zero]), zero_smul,
    LinearMap.zero_comp, LinearMap.comp_zero, sub_zero]
  exact zero_mem _

/-- A symbol is a full symbol of the zero operator in a chart exactly when all its chart
quantizations have order `-∞`. -/
theorem hasChartFullSymbol_zero_iff
    {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M} {a : ClassicalSymbol n ℂ ℂ m} :
    HasChartFullSymbol 0 he a ↔ ∀ φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ),
      e.chartQuantization he φ ψ a ∈ smoothingPseudodifferentialOperators := by
  simp only [hasChartFullSymbol_iff, LinearMap.zero_comp, LinearMap.comp_zero, zero_sub,
    neg_mem_iff]

/-- Full symbols in a chart are additive: if `a` is a full symbol of `P` and `b` one of `Q` in the
chart `e`, then `a + b` is a full symbol of `P + Q` in `e`. -/
theorem HasChartFullSymbol.add
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {a b : ClassicalSymbol n ℂ ℂ m} (ha : HasChartFullSymbol P he a)
    (hb : HasChartFullSymbol Q he b) : HasChartFullSymbol (P + Q) he (a + b) := fun φ ψ ↦ by
  rw [e.chartQuantization_eq_add he φ ψ (b := a) (c := b)
    (by rw [ClassicalSymbol.toSymbol_add, Symbol.coefficient_add]), LinearMap.add_comp,
    LinearMap.comp_add, add_sub_add_comm]
  exact add_mem (ha φ ψ) (hb φ ψ)

/-- Full symbols in a chart are homogeneous: if `a` is a full symbol of `P` in the chart `e`, then
`c • a` is a full symbol of `c • P` in `e`. -/
theorem HasChartFullSymbol.smul
    {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M} {a : ClassicalSymbol n ℂ ℂ m}
    (ha : HasChartFullSymbol P he a) (c : ℂ) : HasChartFullSymbol (c • P) he (c • a) :=
  fun φ ψ ↦ by
  rw [e.chartQuantization_eq_smul he φ ψ (b := a) c
    (by rw [ClassicalSymbol.toSymbol_smul, Symbol.coefficient_smul]), LinearMap.smul_comp,
    LinearMap.comp_smul]
  -- `smul_sub` matches the action of `ℂ` on operators only after unfolding instances.
  convert Submodule.smul_mem _ c (ha φ ψ) using 1
  rw [smul_sub]

/-! ### Compatible symbols -/

/-- **Compatible symbols in two charts.** The classical symbol `a` in the chart `e` and the
classical symbol `a'` in the chart `e'` are compatible when their chart quantizations agree on the
chart overlap modulo order `-∞`: for cutoffs `φ`, `ψ` in `e` and `ρ`, `τ` in `e'`, all read on `M`,
the operators `ρ Op_e(a) τ` and `φ Op_{e'}(a') ψ`, where `Op_e(a)` is localized by `φ` and `ψ` and
`Op_{e'}(a')` by `ρ` and `τ`, differ by an operator of order `-∞`. Both are the localization of the
same operator to `φ ρ` on the left and `ψ τ` on the right. The full symbols of one operator in two
charts are compatible (`TauCeti.HasChartFullSymbol.isChartSymbolCompatible`). -/
def IsChartSymbolCompatible (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (a : ClassicalSymbol n ℂ ℂ m) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (a' : ClassicalSymbol n ℂ ℂ m') : Prop :=
  ∀ (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ρ τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)),
    LinearMap.mulLeft ℂ (e'.complexCutoffPullback he' ρ 1) ∘ₗ e.chartQuantization he φ ψ a ∘ₗ
        LinearMap.mulLeft ℂ (e'.complexCutoffPullback he' τ 1) -
      LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ e'.chartQuantization he' ρ τ a' ∘ₗ
        LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1) ∈
      smoothingPseudodifferentialOperators

theorem isChartSymbolCompatible_iff
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (a : ClassicalSymbol n ℂ ℂ m)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (a' : ClassicalSymbol n ℂ ℂ m') :
    IsChartSymbolCompatible he a he' a' ↔
      ∀ (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ρ τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)),
        LinearMap.mulLeft ℂ (e'.complexCutoffPullback he' ρ 1) ∘ₗ e.chartQuantization he φ ψ a ∘ₗ
            LinearMap.mulLeft ℂ (e'.complexCutoffPullback he' τ 1) -
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ e'.chartQuantization he' ρ τ a' ∘ₗ
            LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1) ∈
          smoothingPseudodifferentialOperators :=
  Iff.rfl

/-- Compatibility of symbols in two charts is symmetric. -/
theorem IsChartSymbolCompatible.symm
    {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M} {a : ClassicalSymbol n ℂ ℂ m}
    {he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {a' : ClassicalSymbol n ℂ ℂ m'} (h : IsChartSymbolCompatible he a he' a') :
    IsChartSymbolCompatible he' a' he a := fun ρ τ φ ψ ↦ by
  rw [← neg_sub]
  exact neg_mem (h φ ψ ρ τ)

/-- Compatibility of symbols in two charts is additive: if `a` in `e` is compatible with `a'` in
`e'` and `b` in `e` with `b'` in `e'`, then `a + b` is compatible with `a' + b'`. -/
theorem IsChartSymbolCompatible.add
    {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M} {a b : ClassicalSymbol n ℂ ℂ m}
    {he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {a' b' : ClassicalSymbol n ℂ ℂ m'} (ha : IsChartSymbolCompatible he a he' a')
    (hb : IsChartSymbolCompatible he b he' b') :
    IsChartSymbolCompatible he (a + b) he' (a' + b') := fun φ ψ ρ τ ↦ by
  rw [e.chartQuantization_eq_add he φ ψ (b := a) (c := b)
      (by rw [ClassicalSymbol.toSymbol_add, Symbol.coefficient_add]),
    e'.chartQuantization_eq_add he' ρ τ (b := a') (c := b')
      (by rw [ClassicalSymbol.toSymbol_add, Symbol.coefficient_add]),
    LinearMap.add_comp, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_add,
    add_sub_add_comm]
  exact add_mem (ha φ ψ ρ τ) (hb φ ψ ρ τ)

/-- Compatibility of symbols in two charts is homogeneous: if `a` in `e` is compatible with `a'` in
`e'`, then `c • a` is compatible with `c • a'`. -/
theorem IsChartSymbolCompatible.smul
    {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M} {a : ClassicalSymbol n ℂ ℂ m}
    {he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {a' : ClassicalSymbol n ℂ ℂ m'} (h : IsChartSymbolCompatible he a he' a') (c : ℂ) :
    IsChartSymbolCompatible he (c • a) he' (c • a') := fun φ ψ ρ τ ↦ by
  rw [e.chartQuantization_eq_smul he φ ψ (b := a) c
      (by rw [ClassicalSymbol.toSymbol_smul, Symbol.coefficient_smul]),
    e'.chartQuantization_eq_smul he' ρ τ (b := a') c
      (by rw [ClassicalSymbol.toSymbol_smul, Symbol.coefficient_smul]),
    LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_smul]
  -- `smul_sub` matches the action of `ℂ` on operators only after unfolding instances.
  convert Submodule.smul_mem _ c (h φ ψ ρ τ) using 1
  rw [smul_sub]

/-- **A symbol is compatible with itself.** In a single chart, the operators `ρ Op(a) τ`
localized by `φ` and `ψ` and `φ Op(a) ψ` localized by `ρ` and `τ` are equal: both are
`u ↦ (φ ρ · Op(a) (ψ τ · (u ∘ e⁻¹))) ∘ e`. -/
theorem isChartSymbolCompatible_self
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (a : ClassicalSymbol n ℂ ℂ m) :
    IsChartSymbolCompatible he a he a := fun φ ψ ρ τ ↦ by
  -- The inputs `ψ · ((τ u) ∘ e⁻¹)` and `τ · ((ψ u) ∘ e⁻¹)` of `Op(a)` are the same.
  have hv (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      e.cutoffPushforwardSchwartz he ψ (e.complexCutoffPullback he τ 1 * u) =
        e.cutoffPushforwardSchwartz he τ (e.complexCutoffPullback he ψ 1 * u) := by
    ext y
    simp only [OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply, ContMDiffMap.coe_mul,
      Pi.mul_apply]
    by_cases hy : y ∈ e.target
    · simp only [OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _
        (e.map_target hy), e.right_inv hy, ContMDiffMap.coe_one, Pi.one_apply]
      simp only [Complex.real_smul, mul_one]
      ring
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (ψ.tsupport_subset h),
        image_eq_zero_of_notMem_tsupport fun h ↦ hy (τ.tsupport_subset h), zero_smul, zero_smul]
  convert zero_mem (smoothingPseudodifferentialOperators (n := n) (M := M)) using 1
  rw [sub_eq_zero]
  ext u p
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  by_cases hp : p ∈ e.source
  · rw [e.chartQuantization_apply_of_mem he φ ψ a _
        (e.cutoffPushforwardSchwartz_apply he ψ _) hp,
      e.chartQuantization_apply_of_mem he ρ τ a _ (e.cutoffPushforwardSchwartz_apply he τ _) hp,
      hv, OpenPartialHomeomorph.complexCutoffPullback_one_apply,
      OpenPartialHomeomorph.complexCutoffPullback_one_apply,
      e.cutoffPullback_one_apply_of_mem he _ hp, e.cutoffPullback_one_apply_of_mem he _ hp]
    simp only [Complex.real_smul]
    ring
  · rw [e.chartQuantization_apply_of_notMem he φ ψ a _ hp,
      e.chartQuantization_apply_of_notMem he ρ τ a _ hp, mul_zero, mul_zero]

/-- **The full symbols of one operator in two charts are compatible.** If `a` is a full symbol of
`P` in the chart `e` and `a'` a full symbol of `P` in the chart `e'`, then `a` and `a'` agree on
the chart overlap modulo order `-∞`: both localizations are `φ ρ P ψ τ` modulo order `-∞`. -/
theorem HasChartFullSymbol.isChartSymbolCompatible
    {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M} {a : ClassicalSymbol n ℂ ℂ m}
    {he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {a' : ClassicalSymbol n ℂ ℂ m'} (ha : HasChartFullSymbol P he a)
    (ha' : HasChartFullSymbol P he' a') : IsChartSymbolCompatible he a he' a' := fun φ ψ ρ τ ↦ by
  set Φ := e.complexCutoffPullback he φ 1
  set Ψ := e.complexCutoffPullback he ψ 1
  set R := e'.complexCutoffPullback he' ρ 1
  set T := e'.complexCutoffPullback he' τ 1
  -- Insert `Φ R P Ψ T = R Φ P T Ψ` and regroup.
  have key : LinearMap.mulLeft ℂ R ∘ₗ e.chartQuantization he φ ψ a ∘ₗ LinearMap.mulLeft ℂ T -
        LinearMap.mulLeft ℂ Φ ∘ₗ e'.chartQuantization he' ρ τ a' ∘ₗ LinearMap.mulLeft ℂ Ψ =
      LinearMap.mulLeft ℂ Φ ∘ₗ (LinearMap.mulLeft ℂ R ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ T -
          e'.chartQuantization he' ρ τ a') ∘ₗ LinearMap.mulLeft ℂ Ψ -
        LinearMap.mulLeft ℂ R ∘ₗ (LinearMap.mulLeft ℂ Φ ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ Ψ -
          e.chartQuantization he φ ψ a) ∘ₗ LinearMap.mulLeft ℂ T := by
    ext u p
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply,
      mul_left_comm T Ψ u]
    ring
  rw [key]
  exact sub_mem
    (mulLeft_comp_mem_smoothingPseudodifferentialOperators
      (comp_mulLeft_mem_smoothingPseudodifferentialOperators (ha' ρ τ) Ψ) Φ)
    (mulLeft_comp_mem_smoothingPseudodifferentialOperators
      (comp_mulLeft_mem_smoothingPseudodifferentialOperators (ha φ ψ) T) R)

/-- **An operator is determined by its full symbols modulo order `-∞`.** Let `e` be a family of
charts of the maximal atlas whose sources cover `M`, and let `P` be a classical pseudodifferential
operator with full symbol `aᵢ` in each chart `eᵢ`. A classical pseudodifferential operator `P'` of
the same order differs from `P` by an operator of order `-∞` exactly when it has the same full
symbols. -/
theorem sub_mem_smoothingPseudodifferentialOperators_iff_hasChartFullSymbol
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] (hP : P ∈ classicalPseudodifferentialOperators m')
    (hP' : P' ∈ classicalPseudodifferentialOperators m')
    {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source) {a : ι → ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ i, HasChartFullSymbol P (he i) (a i)) :
    P - P' ∈ smoothingPseudodifferentialOperators ↔ ∀ i, HasChartFullSymbol P' (he i) (a i) := by
  refine ⟨fun hPP' i ↦ (ha i).of_sub_mem hPP', fun ha' ↦ ?_⟩
  refine mem_smoothingPseudodifferentialOperators_of_forall_mulLeft_comp_comp_mulLeft_mem
    (sub_mem hP hP') he hcover fun i φ ψ ↦ ?_
  rw [LinearMap.sub_comp, LinearMap.comp_sub,
    ← sub_sub_sub_cancel_right _ _ ((e i).chartQuantization (he i) φ ψ (a i))]
  exact sub_mem (ha i φ ψ) (ha' i φ ψ)

/-! ### Compatibility through the change of coordinates -/

section CoordinateChange

variable (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

/-- The compression `Φ (a' # Ψ)` of `a'` by the overlap cutoffs `Φ = ρ · (φ ∘ κ)` and
`Ψ = τ · (ψ ∘ κ)`, where `κ = e ∘ e'⁻¹`, quantizes to the compression to the chart `e'`, by cutoffs
`ρ₀` and `τ₀` equal to `1` on the supports of `ρ` and `τ`, of the localization `φ Op_{e'}(a') ψ`
compared by `TauCeti.IsChartSymbolCompatible`. -/
private theorem quantizeSchwartzValue_compress_overlapCutoff (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {ρ τ ρ₀ τ₀ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hρ₀ : ∀ y ∈ tsupport ρ, ρ₀ y = 1)
    (hτ₀ : ∀ y ∈ tsupport τ, τ₀ y = 1) (a' : ClassicalSymbol n ℂ ℂ m')
    (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (a'.toSymbol.compress (OpenPartialHomeomorph.overlapCutoff he he' ρ φ)
        (OpenPartialHomeomorph.overlapCutoff he he' τ ψ)
        (OpenPartialHomeomorph.overlapCutoff_spec he he' ρ φ).1
        (OpenPartialHomeomorph.overlapCutoff_spec he he' τ ψ).1
        (OpenPartialHomeomorph.overlapCutoff_spec he he' τ ψ).2.1).coefficient u x =
      e'.complexChartCompression he' ρ₀ τ₀
        (LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ e'.chartQuantization he' ρ τ a' ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1))
        (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  obtain ⟨hΨ, hΨc, -⟩ := OpenPartialHomeomorph.overlapCutoff_spec he he' τ ψ
  -- The input `Ψ u` of `Op(a')` is the reading in `e'`, by `τ`, of `ψ · τ₀ u` on `M`.
  have hv (y : CoordinateSpace n) :
      SchwartzMap.smulLeftCLM ℂ (OpenPartialHomeomorph.overlapCutoff he he' τ ψ) u y =
        τ y • (e.complexCutoffPullback he ψ 1 * e'.complexCutoffPullback he' τ₀
          (ContMDiffMap.ofContDiff u (u.smooth ⊤))) (e'.symm y) := by
    rw [SchwartzMap.smulLeftCLM_apply_apply (hΨc.hasTemperateGrowth hΨ),
      OpenPartialHomeomorph.overlapCutoff_apply]
    by_cases hy : y ∈ e'.target
    · simp only [ContMDiffMap.coe_mul, Pi.mul_apply,
        OpenPartialHomeomorph.complexCutoffPullback_one_apply,
        OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he' _ _ (e'.map_target hy),
        e'.right_inv hy, ContMDiffMap.coe_ofContDiff]
      rw [mul_smul, mul_smul_comm, smul_smul (τ y) (τ₀ y), mul_comm (τ y),
        mul_eq_right_of_ne_zero_imp_eq_one fun h ↦ hτ₀ y (subset_tsupport _ h), ← Complex.real_smul]
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (τ.tsupport_subset h)]
  rw [Symbol.quantizeSchwartzValue_compress, OpenPartialHomeomorph.complexChartCompression_apply,
    OpenPartialHomeomorph.overlapCutoff_apply]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  by_cases hx : x ∈ e'.target
  · rw [e'.chartQuantization_apply_of_mem he' ρ τ a' _ hv (e'.map_target hx), e'.right_inv hx,
      OpenPartialHomeomorph.complexCutoffPullback_one_apply]
    rw [mul_smul, mul_smul_comm, smul_smul (ρ₀ x),
      mul_eq_right_of_ne_zero_imp_eq_one fun h ↦ hρ₀ x (subset_tsupport _ h), ← Complex.real_smul]
  · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (ρ.tsupport_subset h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (ρ₀.tsupport_subset h)]

include he' in
/-- The localizations compared by `TauCeti.IsChartSymbolCompatible` are unchanged by cutoffs `ρ₀`
and `τ₀` in the chart `e'` equal to `1` on the supports of `ρ` and `τ`. -/
private theorem mulLeft_comp_sub_comp_mulLeft_eq (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {ρ τ ρ₀ τ₀ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hρ₀ : ∀ y ∈ tsupport ρ, ρ₀ y = 1)
    (hτ₀ : ∀ y ∈ tsupport τ, τ₀ y = 1)
    (Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (a' : ClassicalSymbol n ℂ ℂ m') :
    LinearMap.mulLeft ℂ (e'.complexCutoffPullback he' ρ₀ 1) ∘ₗ
        (LinearMap.mulLeft ℂ (e'.complexCutoffPullback he' ρ 1) ∘ₗ Q ∘ₗ
            LinearMap.mulLeft ℂ (e'.complexCutoffPullback he' τ 1) -
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ e'.chartQuantization he' ρ τ a' ∘ₗ
            LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1)) ∘ₗ
        LinearMap.mulLeft ℂ (e'.complexCutoffPullback he' τ₀ 1) =
      LinearMap.mulLeft ℂ (e'.complexCutoffPullback he' ρ 1) ∘ₗ Q ∘ₗ
          LinearMap.mulLeft ℂ (e'.complexCutoffPullback he' τ 1) -
        LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ e'.chartQuantization he' ρ τ a' ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1) := by
  have hρρ₀ := e'.complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he'
    (ψ := ρ) (χ := ρ₀) hρ₀
  have hττ₀ := e'.complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he'
    (ψ := τ) (χ := τ₀) hτ₀
  -- The chart quantization in `e'` only sees its input on `e'⁻¹(supp τ)`, where `τ₀ = 1`, and its
  -- output lies in `e'⁻¹(supp ρ)`, where `ρ₀ = 1`.
  have hin (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      e'.chartQuantization he' ρ τ a'
          (e.complexCutoffPullback he ψ 1 * (e'.complexCutoffPullback he' τ₀ 1 * u)) =
        e'.chartQuantization he' ρ τ a' (e.complexCutoffPullback he ψ 1 * u) := by
    refine e'.chartQuantization_apply_eq_of_eqOn he' ρ τ a' ?_
    rintro _ ⟨y, hy, rfl⟩
    have hys := e'.map_target (τ.tsupport_subset hy)
    simp [OpenPartialHomeomorph.complexCutoffPullback_one_apply,
      e'.cutoffPullback_one_apply_of_mem he' _ hys, e'.right_inv (τ.tsupport_subset hy), hτ₀ y hy]
  have hout (w : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (p : M) :
      e'.complexCutoffPullback he' ρ₀ 1 p * e'.chartQuantization he' ρ τ a' w p =
        e'.chartQuantization he' ρ τ a' w p := by
    by_cases hp : p ∈ e'.source
    · rw [e'.chartQuantization_apply_of_mem he' ρ τ a' w
        (e'.cutoffPushforwardSchwartz_apply he' τ w) hp,
        OpenPartialHomeomorph.complexCutoffPullback_one_apply,
        e'.cutoffPullback_one_apply_of_mem he' _ hp]
      exact mul_eq_right_of_ne_zero_imp_eq_one fun h ↦ by
        rw [hρ₀ _ (subset_tsupport _ (left_ne_zero_of_smul h)), Complex.ofReal_one]
    · simp [e'.chartQuantization_apply_of_notMem he' ρ τ a' w hp]
  ext u p
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply, hin]
  rw [← mul_assoc (e'.complexCutoffPullback he' τ 1), hττ₀]
  have hρ := congrArg (fun f ↦ f p) hρρ₀
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply] at hρ
  linear_combination Q (e'.complexCutoffPullback he' τ 1 * u) p * hρ -
    e.complexCutoffPullback he φ 1 p * hout (e.complexCutoffPullback he ψ 1 * u) p

/-- **Compatibility is the complete change of coordinates of the full symbols.** Let `a` and `a'`
be classical symbols of orders `m` and `m' ≤ m` in charts `e` and `e'`, and `κ = e ∘ e'⁻¹` the
transition map.
Then `a` and `a'` are compatible (`TauCeti.IsChartSymbolCompatible`) exactly when, for all cutoffs
`φ`, `ψ` in `e` and `ρ`, `τ` in `e'`, with the overlap cutoffs `Φ = ρ · (φ ∘ κ)` and
`Ψ = τ · (ψ ∘ κ)` (`OpenPartialHomeomorph.overlapCutoff`), the compression `Φ (a' # Ψ)` of `a'`
(`TauCeti.Symbol.compress`) has the asymptotic expansion

`Φ (a' # Ψ) ∼ ∑ₖ Φ Tₖ(a)`, `Tₖ(a) = TauCeti.kuranishiTerm κ Ψ a k`,

the terms of order `m - k` of the change of coordinates of `a` by `κ`. So on the chart overlap the
two full symbols are related by the complete coordinate transformation expansion, modulo smoothing
symbols, and not only through their principal symbols. The terms are those of the full symbol of
`Op_e(a)` read in `e'`
(`OpenPartialHomeomorph.exists_isAsymptoticSum_complexChartCompression_chartQuantization_eq`).
When `m < m'`, compatibility is symmetric (`TauCeti.IsChartSymbolCompatible.symm`), so the roles of
the two charts may be exchanged. -/
theorem isChartSymbolCompatible_iff_forall_isAsymptoticSum_kuranishiTerm
    (a : ClassicalSymbol n ℂ ℂ m) (a' : ClassicalSymbol n ℂ ℂ m') (hm' : m' ≤ m) :
    IsChartSymbolCompatible he a he' a' ↔
      ∀ (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ρ τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)),
        ∃ t : ∀ k : ℕ, Symbol n ℂ ℂ (m - k),
          (∀ k x ξ, (t k).coefficient (x, ξ) =
            OpenPartialHomeomorph.overlapCutoff he he' ρ φ x •
              kuranishiTerm (e'.symm.trans e) (OpenPartialHomeomorph.overlapCutoff he he' τ ψ)
                a.toSymbol.coefficient k (x, ξ)) ∧
          Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m - k)
            (Symbol.inclusion (by simpa using hm') (a'.toSymbol.compress
              (OpenPartialHomeomorph.overlapCutoff he he' ρ φ)
              (OpenPartialHomeomorph.overlapCutoff he he' τ ψ)
              (OpenPartialHomeomorph.overlapCutoff_spec he he' ρ φ).1
              (OpenPartialHomeomorph.overlapCutoff_spec he he' τ ψ).1
              (OpenPartialHomeomorph.overlapCutoff_spec he he' τ ψ).2.1)) t := by
  rw [isChartSymbolCompatible_iff]
  refine forall₄_congr fun φ ψ ρ τ ↦ ?_
  -- Cutoffs `ρ₀`, `τ₀` in `e'` equal to `1` near the supports of `ρ` and `τ`.
  obtain ⟨ρ₀, hρ₀, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    ρ.hasCompactSupport.isCompact ρ.tsupport_subset
  obtain ⟨τ₀, hτ₀, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    τ.hasCompactSupport.isCompact τ.tsupport_subset
  have hρ₀' : ∀ y ∈ tsupport ρ, ρ₀ y = 1 := fun y hy ↦ hρ₀.self_of_nhdsSet y hy
  have hτ₀' : ∀ y ∈ tsupport τ, τ₀ y = 1 := fun y hy ↦ hτ₀.self_of_nhdsSet y hy
  -- The full symbol `b` of `Op_e(a)` read in `e'`, with its expansion.
  obtain ⟨b, t, ht, hbt, hop⟩ :=
    e.exists_isAsymptoticSum_complexChartCompression_chartQuantization_eq he he' φ ψ a ρ τ
  set c := a'.toSymbol.compress (OpenPartialHomeomorph.overlapCutoff he he' ρ φ)
    (OpenPartialHomeomorph.overlapCutoff he he' τ ψ)
    (OpenPartialHomeomorph.overlapCutoff_spec he he' ρ φ).1
    (OpenPartialHomeomorph.overlapCutoff_spec he he' τ ψ).1
    (OpenPartialHomeomorph.overlapCutoff_spec he he' τ ψ).2.1
  set D := LinearMap.mulLeft ℂ (e'.complexCutoffPullback he' ρ 1) ∘ₗ e.chartQuantization he φ ψ a ∘ₗ
      LinearMap.mulLeft ℂ (e'.complexCutoffPullback he' τ 1) -
    LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ e'.chartQuantization he' ρ τ a' ∘ₗ
      LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1)
  -- The compression of the difference `D` of the two localizations is `Op(b - c)`.
  have key (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
      quantizeSchwartzValue (b - Symbol.inclusion hm' c).coefficient u x =
        e'.complexChartCompression he' ρ₀ τ₀ D (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
    rw [Symbol.coefficient_sub, Symbol.coefficient_inclusion,
      Symbol.quantizeSchwartzValue_coefficient_sub, map_sub,
      LinearMap.sub_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
      e'.complexChartCompression_mulLeft_comp_comp_mulLeft_of_eq_one he' hρ₀' hτ₀', ← hop,
      quantizeSchwartzValue_compress_overlapCutoff he he' φ ψ hρ₀' hτ₀']
  have hmk : Tendsto (fun k : ℕ ↦ m - k) atTop atBot :=
    tendsto_atBot_add_const_left atTop m <|
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hiff := hbt.isAsymptoticSum_inclusion_iff_isSmoothing_sub (c := c) hmk (by simp)
    (by simpa using hm') hm'
  refine ⟨fun hD ↦ ⟨t, ht, hiff.2 (isSmoothing_of_eq_complexChartCompression hD he' key)⟩,
    fun ⟨t', ht', h'⟩ ↦ ?_⟩
  -- The terms `t'` are the terms `t`, so `b - c` is smoothing, and so is `D`.
  obtain rfl : t' = t := funext fun k ↦ Symbol.ext <| funext fun p ↦ by rw [ht', ht]
  exact mem_smoothingPseudodifferentialOperators_of_eq_complexChartCompression he'
    (mulLeft_comp_sub_comp_mulLeft_eq he he' φ ψ hρ₀' hτ₀' _ a') (hiff.1 h') key

end CoordinateChange

/-! ### Patched quantization of compatible families -/

section Patching

variable {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ ψ : (i : ι) → 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n ℂ ℂ m)
  (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)))

/-- The outputs of `ρ (φᵢ Op_{eᵢ}(aᵢ) ψᵢ) τ - φᵢ C` are supported in
`eᵢ⁻¹(supp φᵢ ∪ supp ψᵢ)`, for any operator `C`. -/
private theorem tsupport_mulLeft_comp_chartQuantization_comp_mulLeft_sub_subset (i : ι)
    (C : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (R T f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    tsupport ((LinearMap.mulLeft ℂ R ∘ₗ (e i).chartQuantization (he i) (φ i) (ψ i) (a i) ∘ₗ
        LinearMap.mulLeft ℂ T - LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (φ i) 1) ∘ₗ
          C) f) ⊆ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)) := by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_mul]
  exact (tsupport_sub _ _).trans (union_subset
    (tsupport_mul_subset_right.trans ((e i).tsupport_chartQuantization_subset (he i) _ _ _ _))
    (tsupport_mul_subset_left.trans ((e i).tsupport_complexCutoffPullback_subset (he i) _ _))
    |>.trans (image_mono subset_union_left))

/-- At a point, `ρ Q τ - C` is the locally finite sum of the operators
`ρ (φᵢ Op_{eᵢ}(aᵢ) ψᵢ) τ - φᵢ C`, for any operator `C`, since the `φᵢ` add up to `1`. -/
private theorem mulLeft_comp_patchedQuantization_comp_mulLeft_sub_apply
    (hφ : ∀ x, ∑ᶠ i, (e i).complexCutoffPullback (he i) (φ i) 1 x = 1)
    (C : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (R T f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    (LinearMap.mulLeft ℂ R ∘ₗ patchedQuantization he φ ψ a hS ∘ₗ LinearMap.mulLeft ℂ T - C) f x =
      ∑ᶠ i, (LinearMap.mulLeft ℂ R ∘ₗ (e i).chartQuantization (he i) (φ i) (ψ i) (a i) ∘ₗ
        LinearMap.mulLeft ℂ T - LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (φ i) 1) ∘ₗ
          C) f x := by
  -- Only the indices `i` with `x ∈ eᵢ⁻¹(supp φᵢ ∪ supp ψᵢ)` contribute.
  have hfin : {i | x ∈ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i))}.Finite :=
    hS.point_finite x
  have h₁ : (Function.support fun i ↦
      (e i).chartQuantization (he i) (φ i) (ψ i) (a i) (T * f) x).Finite :=
    hfin.subset fun i hi ↦ ((e i).tsupport_chartQuantization_subset (he i) _ _ _ _).trans
      (image_mono subset_union_left) (subset_tsupport _ hi)
  have h₂ : (Function.support fun i ↦ (e i).complexCutoffPullback (he i) (φ i) 1 x).Finite :=
    hfin.subset fun i hi ↦ ((e i).tsupport_complexCutoffPullback_subset (he i) _ _).trans
      (image_mono subset_union_left) (subset_tsupport _ hi)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply,
    patchedQuantization_apply]
  rw [finsum_sub_distrib (h₁.subset (Function.support_mul_subset_right _ _))
    (h₂.subset (Function.support_mul_subset_left _ _)), ← mul_finsum, ← finsum_mul, hφ x, one_mul]

/-- **The patched quantization has the compatible full symbols.** Let `φᵢ` be chart cutoffs whose
pullbacks to `M` add up to `1`, `ψᵢ` cutoffs equal to `1` near the supports of the `φᵢ`, with
locally finite chart preimages, and `aᵢ` classical symbols of order `m`. If a symbol `b` in a chart
`e` is compatible with every `aᵢ`, then `b` is a full symbol of the patched quantization
`Q = ∑ᵢ φᵢ Op_{eᵢ}(aᵢ) ψᵢ` in `e`. In particular, if the `aᵢ` form a compatible family, then `Q`
has the full symbol `aⱼ` in every chart `eⱼ` of the family. -/
theorem hasChartFullSymbol_patchedQuantization
    (hφ : ∀ x, ∑ᶠ i, (e i).complexCutoffPullback (he i) (φ i) 1 x = 1)
    (hψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    {e₀ : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {b : ClassicalSymbol n ℂ ℂ m'} (hb : ∀ i, IsChartSymbolCompatible (he i) (a i) he₀ b) :
    HasChartFullSymbol (patchedQuantization he φ ψ a hS) he₀ b := fun ρ τ ↦ by
  set Q := patchedQuantization he φ ψ a hS
  set C := e₀.chartQuantization he₀ ρ τ b
  set R := e₀.complexCutoffPullback he₀ ρ 1
  set T := e₀.complexCutoffPullback he₀ τ 1
  set Φ := fun i ↦ (e i).complexCutoffPullback (he i) (φ i) 1
  set Ψ := fun i ↦ (e i).complexCutoffPullback (he i) (ψ i) 1
  have hC : C ∈ classicalPseudodifferentialOperators m' :=
    e₀.chartQuantization_mem_classicalPseudodifferentialOperators he₀ ρ τ b
  -- The pieces `Dᵢ = R Opᵢ(aᵢ) T - Φᵢ C`, of order `-∞`, with outputs supported in
  -- `eᵢ⁻¹(supp φᵢ ∪ supp ψᵢ)`.
  set D := fun i ↦ LinearMap.mulLeft ℂ R ∘ₗ (e i).chartQuantization (he i) (φ i) (ψ i) (a i) ∘ₗ
    LinearMap.mulLeft ℂ T - LinearMap.mulLeft ℂ (Φ i) ∘ₗ C
  have hD (i : ι) : D i ∈ smoothingPseudodifferentialOperators := by
    have key : D i = (LinearMap.mulLeft ℂ R ∘ₗ (e i).chartQuantization (he i) (φ i) (ψ i) (a i) ∘ₗ
          LinearMap.mulLeft ℂ T - LinearMap.mulLeft ℂ (Φ i) ∘ₗ C ∘ₗ LinearMap.mulLeft ℂ (Ψ i)) -
        LinearMap.mulLeft ℂ (Φ i) ∘ₗ C ∘ₗ LinearMap.mulLeft ℂ (1 - Ψ i) := by
      ext u p
      simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply, sub_mul,
        one_mul, map_sub]
      ring
    rw [key]
    exact sub_mem (hb i (φ i) (ψ i) ρ τ)
      (mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators hC
        ((e i).disjoint_tsupport_complexCutoffPullback_one_sub (he i) (hψ i)))
  have hDS (i : ι) (f) :=
    tsupport_mulLeft_comp_chartQuantization_comp_mulLeft_sub_subset he φ ψ a i C R T f
  have hDf (f) : LocallyFinite fun i ↦ Function.support (D i f) :=
    hS.subset fun i ↦ (subset_tsupport _).trans (hDS i f)
  -- Since `∑ᵢ Φᵢ = 1`, the sum of the `Dᵢ` is `R Q T - C`.
  have key : LinearMap.mulLeft ℂ R ∘ₗ Q ∘ₗ LinearMap.mulLeft ℂ T - C =
      ContMDiffMap.locallyFiniteSum D hDf := by
    ext f x
    rw [mulLeft_comp_patchedQuantization_comp_mulLeft_sub_apply he φ ψ a hS hφ,
      ContMDiffMap.locallyFiniteSum_apply]
  have hRQT : LinearMap.mulLeft ℂ R ∘ₗ Q ∘ₗ LinearMap.mulLeft ℂ T ∈
      classicalPseudodifferentialOperators m :=
    mulLeft_comp_mem_classicalPseudodifferentialOperators
      (comp_mulLeft_mem_classicalPseudodifferentialOperators
        (patchedQuantization_mem_classicalPseudodifferentialOperators he φ ψ a hS) T) R
  have hprop : IsProperlySupported (ContMDiffMap.locallyFiniteSum D hDf) := by
    rw [← key, sub_eq_add_neg, ← neg_one_smul ℂ C]
    exact (mem_classicalPseudodifferentialOperators_iff.1 hRQT).1.add
      ((mem_classicalPseudodifferentialOperators_iff.1 hC).1.smul (-1))
  rw [key]
  exact mem_smoothingPseudodifferentialOperators_iff.2 fun m'' ↦
    locallyFiniteSum_mem_classicalPseudodifferentialOperators_of_isProperlySupported hS
      (fun i ↦ smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m''
        (hD i)) hDS hprop

/-- **Independence of the atlas, the partition and the cutoffs.** Let
`Q = ∑ᵢ φᵢ Op_{eᵢ}(aᵢ) ψᵢ` and `Q' = ∑ₖ φ'ₖ Op_{e'ₖ}(a'ₖ) ψ'ₖ` be the patched quantizations of two
families of classical symbols of order `m`, each for chart cutoffs adding up to `1` and cutoffs
equal to `1` near their supports. If the first family is compatible and each `a'ₖ` is compatible
with each `aᵢ`, then `Q - Q'` has order `-∞`. Both operators have the full symbol `aᵢ` in every
chart `eᵢ` (`TauCeti.hasChartFullSymbol_patchedQuantization`), and these charts cover `M`. Taking
the same compatible family twice, its patched quantization does not depend on the partition of
unity and the cutoffs, modulo order `-∞`. -/
theorem patchedQuantization_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (hφ : ∀ x, ∑ᶠ i, (e i).complexCutoffPullback (he i) (φ i) 1 x = 1)
    (hψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (ha : ∀ i j, IsChartSymbolCompatible (he i) (a i) (he j) (a j))
    {κ : Type*} {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ k, e' k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ' ψ' : (k : κ) → 𝓓(⟨(e' k).target, (e' k).open_target⟩, ℝ))
    (a' : κ → ClassicalSymbol n ℂ ℂ m)
    (hS' : LocallyFinite fun k ↦ (e' k).symm '' (tsupport (φ' k) ∪ tsupport (ψ' k)))
    (hφ' : ∀ x, ∑ᶠ k, (e' k).complexCutoffPullback (he' k) (φ' k) 1 x = 1)
    (hψ' : ∀ k, ∀ᶠ y in 𝓝ˢ (tsupport (φ' k)), ψ' k y = 1)
    (ha' : ∀ k i, IsChartSymbolCompatible (he' k) (a' k) (he i) (a i)) :
    patchedQuantization he φ ψ a hS - patchedQuantization he' φ' ψ' a' hS' ∈
      smoothingPseudodifferentialOperators :=
  (sub_mem_smoothingPseudodifferentialOperators_iff_hasChartFullSymbol
    (patchedQuantization_mem_classicalPseudodifferentialOperators he φ ψ a hS)
    (patchedQuantization_mem_classicalPseudodifferentialOperators he' φ' ψ' a' hS') he
    (exists_mem_source_of_finsum_complexCutoffPullback_eq_one he φ hφ)
    fun i ↦ hasChartFullSymbol_patchedQuantization he φ ψ a hS hφ hψ (he i) fun j ↦ ha j i).2
    fun i ↦ hasChartFullSymbol_patchedQuantization he' φ' ψ' a' hS' hφ' hψ' (he i) fun k ↦ ha' k i

end Patching

end TauCeti
