/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Chart
public import TauCeti.Analysis.Pseudodifferential.Manifold.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.SmulLeft
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz.Basic
import TauCeti.Algebra.GroupWithZero.Indicator
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Quantizing a symbol in a chart of a manifold

Let `M` be a manifold modelled on `ℝⁿ`, `e` a chart of its maximal smooth atlas, `φ` and `ψ` cutoffs
with compact supports in the chart target and `a` a classical symbol of order `m` on `ℝⁿ`. The
**chart quantization** of `a` is the operator

`u ↦ (φ · Op(a) (ψ · (u ∘ e⁻¹))) ∘ e`

on the complex-valued smooth functions on `M`, extended by `0` off the chart source
(`OpenPartialHomeomorph.chartQuantization`). This is how a pseudodifferential operator on `M` is
assembled from local data: for a finite atlas `eᵢ` with cutoffs `φᵢ`, `ψᵢ` and local symbols `aᵢ`,
the patched operator is `∑ᵢ Op_{eᵢ}(aᵢ)`.

The main result is that a chart quantization is a classical pseudodifferential operator of order
`m` in the sense of `TauCeti.classicalPseudodifferentialOperators`, defined by its compressions to
every chart of the maximal atlas
(`OpenPartialHomeomorph.chartQuantization_mem_classicalPseudodifferentialOperators`). Since these
operators form a submodule, so are the finite sums `∑ᵢ Op_{eᵢ}(aᵢ)`.

The compression of the chart quantization in a second chart `e'`, by cutoffs `φ'` and `ψ'`, is the
operator `u ↦ Φ · Op(a) ((Ψ u) ∘ κ⁻¹) ∘ κ` for the transition map `κ = e ∘ e'⁻¹` and the cutoffs
`Φ = φ' · (φ ∘ κ)` and `Ψ = ψ' · (ψ ∘ κ)` on the chart overlap. By the change of coordinates
theorem between open sets (`TauCeti.ClassicalSymbol.exists_smul_quantizeSchwartzValue_comp_eq`) it
is `Op(b)` for a classical symbol `b` of order `m` whose principal symbol is

`σ(b)(x, ξ) = φ'(x) φ(κ x) ψ'(x) ψ(κ x) σ(a)(κ x, (Dκ(x)*)⁻¹ ξ)`

on the overlap and vanishes off it
(`OpenPartialHomeomorph.exists_complexChartCompression_chartQuantization_eq`). The complete change
of coordinates between open sets
(`TauCeti.Symbol.exists_isAsymptoticSum_kuranishiTerm_and_smul_quantizeSchwartzValue_comp_eq`)
describes the full symbol: `b ∼ ∑ₖ Φ Tₖ(a)` for the terms `Tₖ(a) = TauCeti.kuranishiTerm κ Ψ a k`
of order `m - k`
(`OpenPartialHomeomorph.exists_isAsymptoticSum_complexChartCompression_chartQuantization_eq`).

## Main definitions

* `OpenPartialHomeomorph.chartQuantization`: the quantization `Op_e(a)` of a classical symbol `a`
  in a chart `e`, localized by cutoffs `φ` and `ψ`.

## Main results

* `OpenPartialHomeomorph.isProperlySupported_chartQuantization`: a chart quantization is properly
  supported.
* `OpenPartialHomeomorph.chartQuantization_smulLeft`: multiplying the symbol by a function `θ`
  equal to `1` on the support of `φ` does not change the chart quantization.
* `OpenPartialHomeomorph.chartQuantization_eq_mulLeft_comp_comp_mulLeft`: localization, the chart
  quantization of the symbol of a chart compression of `P` by `φ` and `ψ` is `φ P ψ`, with the
  cutoffs read on `M`. Localized by arbitrary cutoffs `φ₁` and `ψ₁` it is `φ₁ φ P ψ₁ ψ`
  (`OpenPartialHomeomorph.chartQuantization_eq_mulLeft_mul_comp_comp_mulLeft_mul`), hence `φ₁ P ψ₁`
  when `φ` and `ψ` equal `1` on the supports of `φ₁` and `ψ₁`
  (`OpenPartialHomeomorph.chartQuantization_eq_mulLeft_comp_comp_mulLeft_of_eq_one`). Localization
  by cutoffs equal to `1` on the supports of `φ` and `ψ` holds for every symbol, classical or not,
  such as the values of parameter-dependent symbols
  (`OpenPartialHomeomorph.complexCutoffPullback_quantizeSchwartzValue_eq_mul`).
* `OpenPartialHomeomorph.exists_forall_chartQuantization_chartCompressionSymbol_eq`: the operators
  `φ P ψ`, for cutoffs `φ` and `ψ` in a chart, are chart quantizations of the chart compression
  symbols of `P`, localized by the same two cutoffs for every `P`.
* `OpenPartialHomeomorph.chartQuantization_eq_of_eqOn_symm`: the chart quantization only depends on
  the inverse of the chart over the supports of the cutoffs.
* `OpenPartialHomeomorph.exists_complexChartCompression_chartQuantization_eq`: the compression of a
  chart quantization in any chart is the quantization of a classical symbol of the same order, with
  principal symbol transformed by the cotangent map of the transition map.
* `OpenPartialHomeomorph.exists_isAsymptoticSum_complexChartCompression_chartQuantization_eq`:
  the full symbol of that compression is the complete expansion of the change of coordinates.
* `OpenPartialHomeomorph.chartQuantization_mem_classicalPseudodifferentialOperators`: a chart
  quantization of a classical symbol of order `m` is a classical pseudodifferential operator of
  order `m`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem 18.1.17
  and Definition 18.1.20.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3.
-/

public section

noncomputable section

open Set Filter TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace OpenPartialHomeomorph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) {m : ℝ}

include he

/-! ### The chart quantization -/

/-- The pullback by `ψ` of the Schwartz function `ψ₁ · (u ∘ e⁻¹)`, read on `M`, is `ψ₁ ψ u`, with
the cutoffs read on `M` through the chart and extended by `0`. -/
theorem complexCutoffPullback_cutoffPushforwardSchwartz_eq_mul
    (ψ ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    e.complexCutoffPullback he ψ (ContMDiffMap.ofContDiff (e.cutoffPushforwardSchwartz he ψ₁ u)
      ((e.cutoffPushforwardSchwartz he ψ₁ u).smooth ⊤)) =
      e.complexCutoffPullback he ψ₁ 1 * e.complexCutoffPullback he ψ 1 * u := by
  ext q
  by_cases hq : q ∈ e.source
  · simp only [ContMDiffMap.coe_mul, Pi.mul_apply, complexCutoffPullback_apply_of_mem he _ _ hq,
      ContMDiffMap.coe_ofContDiff, cutoffPushforwardSchwartz_apply, e.left_inv hq,
      ContMDiffMap.coe_one, Pi.one_apply, Complex.real_smul]
    ring
  · simp [complexCutoffPullback_apply_of_notMem he _ _ hq]

/-- For a cutoff `ψ₁` equal to `1` on the support of `ψ`, the pullback by `ψ` of the Schwartz
function `ψ₁ · (u ∘ e⁻¹)`, read on `M`, is `ψ u`, with `ψ` read on `M` through the chart. -/
theorem complexCutoffPullback_cutoffPushforwardSchwartz {ψ ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hψ₁ : EqOn ψ₁ 1 (tsupport ψ)) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    e.complexCutoffPullback he ψ (ContMDiffMap.ofContDiff (e.cutoffPushforwardSchwartz he ψ₁ u)
      ((e.cutoffPushforwardSchwartz he ψ₁ u).smooth ⊤)) = e.complexCutoffPullback he ψ 1 * u := by
  rw [complexCutoffPullback_cutoffPushforwardSchwartz_eq_mul,
    mul_comm (e.complexCutoffPullback he ψ₁ 1),
    complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he fun y hy ↦ hψ₁ hy]

/-- The **quantization of a classical symbol `a` in the chart `e`**, localized by cutoffs `φ` and
`ψ` with compact supports in the chart target: the operator
`u ↦ (φ · Op(a) (ψ · (u ∘ e⁻¹))) ∘ e` on the complex-valued smooth functions on `M`, extended by
`0` off the chart source. Here `Op(a)` is the left quantization of `a` on Schwartz functions. -/
def chartQuantization (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n ℂ ℂ m) :
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun u := e.complexCutoffPullback he φ (ContMDiffMap.ofContDiff
    (quantizeSchwartzValue a.toSymbol.coefficient (cutoffPushforwardSchwartz he ψ u))
    (a.toSymbol.contDiff_quantizeSchwartzValue _))
  map_add' u u' := by
    rw [← map_add]
    congr 1
    ext x
    obtain ⟨C, -, hC⟩ := a.toSymbol.exists_bound_coefficient_slice x
    rw [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_ofContDiff,
      ContMDiffMap.coe_ofContDiff, ContMDiffMap.coe_ofContDiff,
      ← quantizeSchwartzValue_add_right
        (a.toSymbol.continuous_coefficient_slice x).aestronglyMeasurable hC]
    rw [map_add]
  map_smul' c u := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext x
    rw [ContMDiffMap.complex_smul_apply, ContMDiffMap.coe_ofContDiff, ContMDiffMap.coe_ofContDiff,
      ← smul_eq_mul, ← quantizeSchwartzValue_smul_right]
    rw [map_smul]

/-- The chart quantization of `a` is the pullback through the cutoff `φ` of `Op(a) v`, for the
Schwartz function `v = ψ · (u ∘ e⁻¹)`. -/
theorem chartQuantization_eq_complexCutoffPullback (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (a : ClassicalSymbol n ℂ ℂ m) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    e.chartQuantization he φ ψ a u =
      e.complexCutoffPullback he φ (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue a.toSymbol.coefficient (cutoffPushforwardSchwartz he ψ u))
        (a.toSymbol.contDiff_quantizeSchwartzValue _)) :=
  (rfl)

/-- On the chart source, the chart quantization of `a` is `φ · Op(a) v` read through the chart,
for the Schwartz function `v = ψ · (u ∘ e⁻¹)`. -/
theorem chartQuantization_apply_of_mem (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (a : ClassicalSymbol n ℂ ℂ m) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    {v : 𝓢(CoordinateSpace n, ℂ)} (hv : ∀ y, v y = ψ y • u (e.symm y)) {p : M}
    (hp : p ∈ e.source) :
    e.chartQuantization he φ ψ a u p =
      φ (e p) • quantizeSchwartzValue a.toSymbol.coefficient v (e p) := by
  have hv' : cutoffPushforwardSchwartz he ψ u = v :=
    SchwartzMap.ext fun y ↦ by rw [cutoffPushforwardSchwartz_apply, hv]
  simp only [chartQuantization, LinearMap.coe_mk, AddHom.coe_mk,
    complexCutoffPullback_apply_of_mem he _ _ hp, ContMDiffMap.coe_ofContDiff, hv']

/-- Off the chart source, the chart quantization vanishes. -/
theorem chartQuantization_apply_of_notMem (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (a : ClassicalSymbol n ℂ ℂ m) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) {p : M}
    (hp : p ∉ e.source) : e.chartQuantization he φ ψ a u p = 0 :=
  complexCutoffPullback_apply_of_notMem he _ _ hp

/-- The chart quantization only depends on the full symbol: classical symbols of possibly different
orders with the same full symbol have the same chart quantization. -/
theorem chartQuantization_congr (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {m' : ℝ}
    {a : ClassicalSymbol n ℂ ℂ m} {b : ClassicalSymbol n ℂ ℂ m'}
    (h : a.toSymbol.coefficient = b.toSymbol.coefficient) :
    e.chartQuantization he φ ψ a = e.chartQuantization he φ ψ b := by
  ext u p
  by_cases hp : p ∈ e.source
  · rw [chartQuantization_apply_of_mem he φ ψ a u (cutoffPushforwardSchwartz_apply he ψ u) hp,
      chartQuantization_apply_of_mem he φ ψ b u (cutoffPushforwardSchwartz_apply he ψ u) hp, h]
  · rw [chartQuantization_apply_of_notMem he φ ψ a u hp,
      chartQuantization_apply_of_notMem he φ ψ b u hp]

/-- The chart quantization is additive in the full symbol, also for classical symbols of different
orders: if the full symbol of `a` is the sum of those of `b` and `c`, then
`Op_e(a) = Op_e(b) + Op_e(c)`. -/
theorem chartQuantization_eq_add (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {m₁ m₂ : ℝ}
    {a : ClassicalSymbol n ℂ ℂ m} {b : ClassicalSymbol n ℂ ℂ m₁} {c : ClassicalSymbol n ℂ ℂ m₂}
    (h : a.toSymbol.coefficient = b.toSymbol.coefficient + c.toSymbol.coefficient) :
    e.chartQuantization he φ ψ a = e.chartQuantization he φ ψ b + e.chartQuantization he φ ψ c := by
  ext u p
  rw [LinearMap.add_apply, ContMDiffMap.coe_add, Pi.add_apply]
  by_cases hp : p ∈ e.source
  · rw [chartQuantization_apply_of_mem he φ ψ a u (cutoffPushforwardSchwartz_apply he ψ u) hp,
      chartQuantization_apply_of_mem he φ ψ b u (cutoffPushforwardSchwartz_apply he ψ u) hp,
      chartQuantization_apply_of_mem he φ ψ c u (cutoffPushforwardSchwartz_apply he ψ u) hp, h,
      Symbol.quantizeSchwartzValue_coefficient_add, smul_add]
  · rw [chartQuantization_apply_of_notMem he φ ψ a u hp,
      chartQuantization_apply_of_notMem he φ ψ b u hp,
      chartQuantization_apply_of_notMem he φ ψ c u hp, add_zero]

/-- The chart quantization is homogeneous in the full symbol, also for classical symbols of
different orders: if the full symbol of `a` is `c` times that of `b`, then
`Op_e(a) = c • Op_e(b)`. -/
theorem chartQuantization_eq_smul (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {m₁ : ℝ}
    {a : ClassicalSymbol n ℂ ℂ m} {b : ClassicalSymbol n ℂ ℂ m₁} (c : ℂ)
    (h : a.toSymbol.coefficient = c • b.toSymbol.coefficient) :
    e.chartQuantization he φ ψ a = c • e.chartQuantization he φ ψ b := by
  ext u p
  rw [LinearMap.smul_apply, ContMDiffMap.complex_smul_apply]
  by_cases hp : p ∈ e.source
  · rw [chartQuantization_apply_of_mem he φ ψ a u (cutoffPushforwardSchwartz_apply he ψ u) hp,
      chartQuantization_apply_of_mem he φ ψ b u (cutoffPushforwardSchwartz_apply he ψ u) hp, h,
      quantizeSchwartzValue_smul_left, smul_eq_mul, Complex.real_smul, Complex.real_smul]
    ring
  · rw [chartQuantization_apply_of_notMem he φ ψ a u hp,
      chartQuantization_apply_of_notMem he φ ψ b u hp, mul_zero]

/-- The chart quantization is additive in the symbol: `Op_e(a + b) = Op_e(a) + Op_e(b)`. -/
@[simp]
theorem chartQuantization_add (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (a b : ClassicalSymbol n ℂ ℂ m) :
    e.chartQuantization he φ ψ (a + b) =
      e.chartQuantization he φ ψ a + e.chartQuantization he φ ψ b :=
  chartQuantization_eq_add he φ ψ (by rw [ClassicalSymbol.toSymbol_add, Symbol.coefficient_add])

/-- The chart quantization is homogeneous in the symbol: `Op_e(c • a) = c • Op_e(a)`. -/
@[simp]
theorem chartQuantization_smul (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (c : ℂ)
    (a : ClassicalSymbol n ℂ ℂ m) :
    e.chartQuantization he φ ψ (c • a) = c • e.chartQuantization he φ ψ a :=
  chartQuantization_eq_smul he φ ψ c
    (by rw [ClassicalSymbol.toSymbol_smul, Symbol.coefficient_smul])

/-- The chart quantization of the zero symbol is zero. -/
@[simp]
theorem chartQuantization_zero (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    e.chartQuantization he φ ψ (0 : ClassicalSymbol n ℂ ℂ m) = 0 := by
  rw [← zero_smul ℂ (0 : ClassicalSymbol n ℂ ℂ m), chartQuantization_smul, zero_smul]

/-- **Localizing the symbol of a chart quantization.** If `θ` is equal to `1` on the support of
`φ`, the chart quantization of `θ a` by `φ` and `ψ` is that of `a`, since `Op(θ a) = θ Op(a)` and
`φ θ = φ`. -/
theorem chartQuantization_smulLeft (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {θ : CoordinateSpace n → ℂ} (hθ : ContDiff ℝ ∞ θ) (hθφ : ∀ y ∈ tsupport φ, θ y = 1)
    (a : ClassicalSymbol n ℂ ℂ m) :
    e.chartQuantization he φ ψ (ClassicalSymbol.smulLeft hθ a) = e.chartQuantization he φ ψ a := by
  ext u p
  by_cases hp : p ∈ e.source
  · rw [chartQuantization_apply_of_mem he φ ψ _ u (cutoffPushforwardSchwartz_apply he ψ u) hp,
      chartQuantization_apply_of_mem he φ ψ a u (cutoffPushforwardSchwartz_apply he ψ u) hp,
      ClassicalSymbol.toSymbol_smulLeft, Symbol.quantizeSchwartzValue_smulLeft]
    by_cases hφp : φ (e p) = 0
    · simp [hφp]
    · rw [hθφ _ (subset_tsupport _ hφp), one_smul]
  · rw [chartQuantization_apply_of_notMem he φ ψ _ u hp,
      chartQuantization_apply_of_notMem he φ ψ a u hp]

/-- **Changing the chart of a chart quantization.** If two charts have the same inverse on the
supports of the cutoffs `φ` and `ψ`, read as test functions on both chart targets, then the
quantizations of `a` in either chart are the same operator. -/
theorem chartQuantization_eq_of_eqOn_symm {e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {φ' ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hφφ' : (φ : CoordinateSpace n → ℝ) = φ') (hψψ' : (ψ : CoordinateSpace n → ℝ) = ψ')
    (h : EqOn e.symm e'.symm (tsupport φ ∪ tsupport ψ)) (a : ClassicalSymbol n ℂ ℂ m) :
    e.chartQuantization he φ ψ a = e'.chartQuantization he' φ' ψ' a := by
  ext u : 1
  rw [chartQuantization_eq_complexCutoffPullback, chartQuantization_eq_complexCutoffPullback,
    e.complexCutoffPullback_congr he he' hφφ' (h.mono subset_union_left),
    e.cutoffPushforwardSchwartz_congr he he' hψψ' (h.mono subset_union_right)]

/-- The chart quantization is supported in the image of the support of `φ` under the inverse of
the chart. -/
theorem tsupport_chartQuantization_subset (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (a : ClassicalSymbol n ℂ ℂ m) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    tsupport (e.chartQuantization he φ ψ a u) ⊆ e.symm '' tsupport φ :=
  tsupport_complexCutoffPullback_subset he φ _

/-- The chart quantization only sees its input on the image of the support of `ψ` under the
inverse of the chart: it vanishes on every input vanishing there. -/
theorem chartQuantization_eq_zero (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (a : ClassicalSymbol n ℂ ℂ m) {u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hu : ∀ p ∈ e.symm '' tsupport ψ, u p = 0) : e.chartQuantization he φ ψ a u = 0 := by
  -- Since `u` vanishes on `e⁻¹(supp ψ)`, the function `ψ · (u ∘ e⁻¹)` is zero.
  have hv (y : CoordinateSpace n) : (0 : 𝓢(CoordinateSpace n, ℂ)) y = ψ y • u (e.symm y) := by
    by_cases hy : y ∈ tsupport ψ
    · rw [hu _ (mem_image_of_mem _ hy), smul_zero, zero_apply]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_apply]
  ext p
  rw [ContMDiffMap.coe_zero, Pi.zero_apply]
  by_cases hp : p ∈ e.source
  · rw [chartQuantization_apply_of_mem he φ ψ a u hv hp, quantizeSchwartzValue_zero_right,
      smul_zero]
  · exact chartQuantization_apply_of_notMem he φ ψ a u hp

/-- The chart quantization only depends on its input on the image of the support of `ψ` under
the inverse of the chart: inputs agreeing there have the same image. -/
theorem chartQuantization_apply_eq_of_eqOn (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (a : ClassicalSymbol n ℂ ℂ m) {u u' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (h : EqOn u u' (e.symm '' tsupport ψ)) :
    e.chartQuantization he φ ψ a u = e.chartQuantization he φ ψ a u' := by
  rw [← sub_eq_zero, ← map_sub]
  exact chartQuantization_eq_zero he φ ψ a fun p hp ↦ by
    rw [ContMDiffMap.coe_sub, Pi.sub_apply, h hp, sub_self]

/-- **Chart quantizations are properly supported.** For every compact set, one may take
`K' = e⁻¹(supp φ) ∪ e⁻¹(supp ψ)`: the output is always supported in `e⁻¹(supp φ)`, and it vanishes
when the input vanishes near `e⁻¹(supp ψ)`. -/
theorem isProperlySupported_chartQuantization (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (a : ClassicalSymbol n ℂ ℂ m) : IsProperlySupported (e.chartQuantization he φ ψ a) :=
  isProperlySupported_iff.2 fun _ _ ↦ ⟨e.symm '' tsupport φ ∪ e.symm '' tsupport ψ,
    (e.isCompact_symm_image_tsupport φ).union (e.isCompact_symm_image_tsupport ψ),
    fun u _ ↦ (tsupport_chartQuantization_subset he φ ψ a u).trans subset_union_left,
    fun u hu p _ ↦ by
      rw [chartQuantization_eq_zero he φ ψ a fun q hq ↦
        (hu.filter_mono (nhdsSet_mono subset_union_right)).self_of_nhdsSet q hq,
        ContMDiffMap.coe_zero, Pi.zero_apply]⟩

/-! ### Localization -/

section Localization

variable {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
  C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- **Localization.** Let `a` be the symbol of the chart compression of an operator `P` by cutoffs
`φ` and `ψ` in a chart `e`. For all cutoffs `φ₁` and `ψ₁`, the chart quantization of `a` localized
by `φ₁` and `ψ₁` is `u ↦ φ₁ φ · P (ψ₁ ψ u)`, where the cutoffs are read on `M` through the chart
and extended by `0`. -/
theorem chartQuantization_eq_mulLeft_mul_comp_comp_mulLeft_mul
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u x =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    (φ₁ ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    e.chartQuantization he φ₁ ψ₁ a =
      LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ₁ 1 * e.complexCutoffPullback he φ 1) ∘ₗ P ∘ₗ
        LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ₁ 1 * e.complexCutoffPullback he ψ 1) := by
  ext u p
  by_cases hp : p ∈ e.source
  · rw [chartQuantization_apply_of_mem he φ₁ ψ₁ a u (cutoffPushforwardSchwartz_apply he ψ₁ u) hp,
      ha, complexChartCompression_apply, e.left_inv hp,
      complexCutoffPullback_cutoffPushforwardSchwartz_eq_mul]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
      complexCutoffPullback_apply_of_mem he _ _ hp, ContMDiffMap.coe_one, Pi.one_apply,
      Complex.real_smul]
    ring
  · simp [chartQuantization_apply_of_notMem he _ _ a u hp,
      complexCutoffPullback_apply_of_notMem he _ _ hp]

/-- **Localization by larger cutoffs, for any symbol.** Let `a` be a symbol, of any order, whose
quantization is the chart compression of an operator `P` by cutoffs `φ` and `ψ` in a chart `e`. For
cutoffs `θ` and `ψ₁` equal to `1` on the supports of `φ` and `ψ`, the pullback through `θ` of
`Op(a) (ψ₁ · (u ∘ e⁻¹))` is `φ · P (ψ u)`, where `φ` and `ψ` are read on `M` through the chart and
extended by `0`. -/
theorem complexCutoffPullback_quantizeSchwartzValue_eq_mul
    {φ ψ θ ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθ : EqOn θ 1 (tsupport φ))
    (hψ₁ : EqOn ψ₁ 1 (tsupport ψ)) {a : Symbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.coefficient u x =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue a.coefficient (e.cutoffPushforwardSchwartz he ψ₁ u))
        (Symbol.contDiff_quantizeSchwartzValue _ _)) =
      e.complexCutoffPullback he φ 1 * P (e.complexCutoffPullback he ψ 1 * u) := by
  ext p
  by_cases hp : p ∈ e.source
  · rw [complexCutoffPullback_apply_of_mem he _ _ hp, ContMDiffMap.coe_ofContDiff, ha,
      complexChartCompression_apply, e.left_inv hp,
      complexCutoffPullback_cutoffPushforwardSchwartz he hψ₁, smul_smul,
      mul_eq_right_of_ne_zero_imp_eq_one fun h ↦ hθ (subset_tsupport _ h),
      ContMDiffMap.coe_mul, Pi.mul_apply, complexCutoffPullback_apply_of_mem he _ _ hp,
      ContMDiffMap.coe_one, Pi.one_apply, smul_one_mul]
  · simp [complexCutoffPullback_apply_of_notMem he _ _ hp]

/-- **Localization by larger cutoffs.** Let `a` be the symbol of the chart compression of an
operator `P` by cutoffs `φ` and `ψ` in a chart `e`. For cutoffs `φ₁` and `ψ₁` equal to `1` on the
supports of `φ` and `ψ`, the chart quantization of `a` localized by `φ₁` and `ψ₁` is
`u ↦ φ · P (ψ u)`, where `φ` and `ψ` are read on `M` through the chart and extended by `0`. -/
theorem chartQuantization_eq_mulLeft_comp_comp_mulLeft {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {a : ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u x =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    {φ₁ ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ₁ : EqOn φ₁ 1 (tsupport φ))
    (hψ₁ : EqOn ψ₁ 1 (tsupport ψ)) :
    e.chartQuantization he φ₁ ψ₁ a =
      LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ P ∘ₗ
        LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1) :=
  LinearMap.ext fun u ↦ complexCutoffPullback_quantizeSchwartzValue_eq_mul he hφ₁ hψ₁ ha u

/-- **Every localized piece of an operator is a chart quantization.** For cutoffs `φ` and `ψ` in a
chart `e` there are cutoffs `φ₁` and `ψ₁` such that for every classical pseudodifferential operator
`P` of order `m`, the operator `φ P ψ` is the chart quantization, localized by `φ₁` and `ψ₁`, of the
symbol of the compression of `P` by `φ` and `ψ`. -/
theorem exists_forall_chartQuantization_chartCompressionSymbol_eq
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    ∃ φ₁ ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ),
      ∀ P : classicalPseudodifferentialOperators (n := n) (M := M) m,
        e.chartQuantization he φ₁ ψ₁ (e.chartCompressionSymbol he φ ψ P) =
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ 1) ∘ₗ P.val ∘ₗ
            LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ 1) := by
  -- Take `φ₁` and `ψ₁` equal to `1` near the supports of `φ` and `ψ`.
  obtain ⟨φ₁, hφ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) φ.hasCompactSupport.isCompact φ.tsupport_subset
  obtain ⟨ψ₁, hψ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  exact ⟨φ₁, ψ₁, fun P ↦ e.chartQuantization_eq_mulLeft_comp_comp_mulLeft he
    (e.quantizeSchwartzValue_chartCompressionSymbol he φ ψ P)
    (fun y hy ↦ hφ₁.self_of_nhdsSet y hy) fun y hy ↦ hψ₁.self_of_nhdsSet y hy⟩

/-- **Localization by smaller cutoffs.** Let `a` be the symbol of the chart compression of an
operator `P` by cutoffs `φ` and `ψ` in a chart `e`. For cutoffs `φ₁` and `ψ₁` on whose supports `φ`
and `ψ` equal `1`, the chart quantization of `a` localized by `φ₁` and `ψ₁` is `u ↦ φ₁ · P (ψ₁ u)`:
the symbol `a` is a full symbol of `P` over the region where `φ` and `ψ` equal `1`. -/
theorem chartQuantization_eq_mulLeft_comp_comp_mulLeft_of_eq_one
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u x =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    {φ₁ ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ₁ : EqOn φ 1 (tsupport φ₁))
    (hψ₁ : EqOn ψ 1 (tsupport ψ₁)) :
    e.chartQuantization he φ₁ ψ₁ a =
      LinearMap.mulLeft ℂ (e.complexCutoffPullback he φ₁ 1) ∘ₗ P ∘ₗ
        LinearMap.mulLeft ℂ (e.complexCutoffPullback he ψ₁ 1) := by
  rw [chartQuantization_eq_mulLeft_mul_comp_comp_mulLeft_mul he ha,
    complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he
      fun y hy ↦ hφ₁ hy,
    complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he
      fun y hy ↦ hψ₁ hy]

/-- **A chart quantization as a multiplication of a pullback.** For a cutoff `θ` equal to `1` on
the support of `φ`, the chart quantization `Op_e(a)` localized by `φ` and `ψ` is
`u ↦ φ · ((θ · Op(a) w) ∘ e)`, where `w = ψ · (u ∘ e⁻¹)` is the reading of `u` in `e` and the
cutoffs `φ` and `θ` are read on `M` through the chart and extended by `0`. -/
theorem mulLeft_complexCutoffPullback_eq_chartQuantization
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθ : ∀ y ∈ tsupport φ, θ y = 1)
    (a : ClassicalSymbol n ℂ ℂ m) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    LinearMap.mulLeft ℂ (ContMDiffMap.ofReal (e.cutoffPullback he φ 1))
        (e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
          (quantizeSchwartzValue a.toSymbol.coefficient (e.cutoffPushforwardSchwartz he ψ u))
          (a.toSymbol.contDiff_quantizeSchwartzValue _))) =
      e.chartQuantization he φ ψ a u := by
  ext p
  simp only [LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    ContMDiffMap.ofReal_apply]
  by_cases hp : p ∈ e.source
  · rw [complexCutoffPullback_apply_of_mem he _ _ hp, cutoffPullback_one_apply_of_mem he _ hp,
      chartQuantization_apply_of_mem he φ ψ a u (cutoffPushforwardSchwartz_apply he ψ u) hp,
      ContMDiffMap.coe_ofContDiff]
    by_cases hφ : φ (e p) = 0
    · simp [hφ]
    · rw [hθ _ (subset_tsupport _ hφ), one_smul, Complex.real_smul]
  · rw [cutoffPullback_apply_of_notMem he _ _ hp, chartQuantization_apply_of_notMem he φ ψ a u hp]
    simp

end Localization

/-! ### Compressions of a chart quantization -/

section Compression

variable {e' : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

include he'

/-- The input of `Op(a)` in the compression of the chart quantization to the chart `e'`: on the
chart overlap, the Schwartz function `ψ · (((ψ' u) ∘ e') ∘ e⁻¹)` read through the transition map
`κ = e ∘ e'⁻¹` is `Ψ u`, for the overlap cutoff `Ψ = ψ' · (ψ ∘ κ)`. -/
theorem cutoffPushforwardSchwartz_complexCutoffPullback_apply
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    ∀ y ∈ (e'.symm.trans e).source, cutoffPushforwardSchwartz he ψ
      (e'.complexCutoffPullback he' ψ' (ContMDiffMap.ofContDiff u (u.smooth ⊤)))
        ((e'.symm.trans e) y) = overlapCutoff he he' ψ' ψ y • u y := by
  intro y hy
  rw [trans_source, symm_source] at hy
  rw [cutoffPushforwardSchwartz_apply, overlapCutoff_apply_of_mem he he' ψ' ψ hy.2, coe_trans,
    Function.comp_apply, e.left_inv hy.2,
    complexCutoffPullback_apply_of_mem he' _ _ (e'.map_target hy.1), e'.right_inv hy.1]
  simp [mul_comm, mul_left_comm]

/-- Off the target of the transition map `e ∘ e'⁻¹`, the Schwartz function
`ψ · (((ψ' u) ∘ e') ∘ e⁻¹)` vanishes: either `ψ` or the pullback by `ψ'` does. -/
theorem cutoffPushforwardSchwartz_complexCutoffPullback_eq_zero
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    ∀ z ∉ (e'.symm.trans e).target, cutoffPushforwardSchwartz he ψ
      (e'.complexCutoffPullback he' ψ' (ContMDiffMap.ofContDiff u (u.smooth ⊤))) z = 0 := by
  intro z hz
  rw [cutoffPushforwardSchwartz_apply]
  by_cases hz' : z ∈ e.target
  · rw [complexCutoffPullback_apply_of_notMem he' _ _ fun h ↦ hz ⟨hz', h⟩, smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz' (ψ.tsupport_subset h), zero_smul]

/-- The compression of a chart quantization `Op_e(a)` to the chart `e'` is `Op(b)` for any symbol
`b` whose quantization is `Φ · (Op(a) v) ∘ κ` whenever `v ∘ κ = Ψ u` on the chart overlap and `v`
vanishes off it, where `κ = e ∘ e'⁻¹` and `Φ`, `Ψ` are the overlap cutoffs. -/
private theorem quantizeSchwartzValue_eq_complexChartCompression_chartQuantization
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n ℂ ℂ m)
    (φ' ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    {b : CoordinateSpace n × CoordinateSpace n → ℂ →L[ℂ] ℂ}
    (hop : ∀ u v : 𝓢(CoordinateSpace n, ℂ),
      (∀ y ∈ (e'.symm.trans e).source,
        v ((e'.symm.trans e) y) = overlapCutoff he he' ψ' ψ y • u y) →
      (∀ z ∉ (e'.symm.trans e).target, v z = 0) → ∀ x,
        overlapCutoff he he' φ' φ x •
            quantizeSchwartzValue a.toSymbol.coefficient v ((e'.symm.trans e) x) =
          quantizeSchwartzValue b u x)
    (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue b u x =
      e'.complexChartCompression he' φ' ψ' (e.chartQuantization he φ ψ a)
        (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  rw [← hop u _ (cutoffPushforwardSchwartz_complexCutoffPullback_apply he he' ψ ψ' u)
    (cutoffPushforwardSchwartz_complexCutoffPullback_eq_zero he he' ψ ψ' u),
    complexChartCompression_apply, overlapCutoff_apply]
  by_cases hx : e'.symm x ∈ e.source
  · rw [chartQuantization_apply_of_mem he φ ψ a _ (cutoffPushforwardSchwartz_apply he ψ _) hx,
      cutoffPullback_one_apply_of_mem he _ hx]
    simp [mul_assoc]
  · rw [chartQuantization_apply_of_notMem he φ ψ a _ hx, cutoffPullback_apply_of_notMem he _ _ hx,
      mul_zero, zero_smul, smul_zero]

/-- **The compression of a chart quantization in another chart.** Let `Op_e(a)` be the
quantization of a classical symbol `a` of order `m` in the chart `e`, localized by `φ` and `ψ`.
Its compression to any chart `e'` of the maximal atlas, by cutoffs `φ'` and `ψ'`, is `Op(b)` for a
classical symbol `b` of order `m`. On the overlap, where the transition map `κ = e ∘ e'⁻¹` is
defined, the principal symbol of `b` is

`σ(b)(x, ξ) = φ'(x) φ(κ x) ψ'(x) ψ(κ x) σ(a)(κ x, (Dκ(x)*)⁻¹ ξ)`,

and off the overlap it vanishes. -/
theorem exists_complexChartCompression_chartQuantization_eq
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n ℂ ℂ m)
    (φ' ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    ∃ b : ClassicalSymbol n ℂ ℂ m,
      (∀ x ∈ (e'.symm.trans e).source, ∀ ξ, b.principal.coefficient (x, ξ) =
        (φ' x * φ (e (e'.symm x)) * (ψ' x * ψ (e (e'.symm x)))) •
          a.principal.coefficient (e (e'.symm x),
            ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (e ∘ e'.symm) x)) ξ)) ∧
      (∀ x ∉ (e'.symm.trans e).source, ∀ ξ, b.principal.coefficient (x, ξ) = 0) ∧
      ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
        quantizeSchwartzValue b.toSymbol.coefficient u x =
          e'.complexChartCompression he' φ' ψ' (e.chartQuantization he φ ψ a)
            (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  set κ := e'.symm.trans e with hκ_def
  have hκ : ContDiffOn ℝ ∞ κ κ.source := contDiffOn_symm_trans_of_mem_maximalAtlas he' he
  have hκ' : ContDiffOn ℝ ∞ κ.symm κ.target := fun _ hz ↦
    (contDiffAt_symm_trans_symm_of_mem_maximalAtlas he' he hz).contDiffWithinAt
  obtain ⟨hΦ, hΦc, hΦs⟩ := overlapCutoff_spec he he' φ' φ
  obtain ⟨hΨ, hΨc, hΨs⟩ := overlapCutoff_spec he he' ψ' ψ
  obtain ⟨b, hb, hop⟩ := a.exists_smul_quantizeSchwartzValue_comp_eq κ hκ hκ' hΦ hΦc hΦs hΨ hΨc hΨs
  refine ⟨b, fun x hx ξ ↦ ?_, fun x hx ξ ↦ ?_,
    quantizeSchwartzValue_eq_complexChartCompression_chartQuantization he he' φ ψ a φ' ψ' hop⟩
  · rw [hb, overlapCutoff_apply_of_mem he he' φ' φ hx.2,
      overlapCutoff_apply_of_mem he he' ψ' ψ hx.2]
    simp [hκ_def]
  · rw [hb, overlapCutoff_apply_of_notMem he he' φ' φ hx, zero_mul, zero_smul]

/-- **The complete expansion of a chart quantization in another chart.** Let `Op_e(a)` be the
quantization of a classical symbol `a` of order `m` in the chart `e`, localized by `φ` and `ψ`. Its
compression to any chart `e'` of the maximal atlas, by cutoffs `φ'` and `ψ'`, is `Op(b)` for a
symbol `b` of order `m` with

`b ∼ ∑ₖ Φ Tₖ(a)` (`TauCeti.Symbol.IsAsymptoticSum`),

where `κ = e ∘ e'⁻¹` is the transition map, `Φ = φ' · (φ ∘ κ)` and `Ψ = ψ' · (ψ ∘ κ)` are the
overlap cutoffs (`OpenPartialHomeomorph.overlapCutoff`) and `Tₖ(a) = TauCeti.kuranishiTerm κ Ψ a k`
is the term of order `m - k` of the change of coordinates, computed from the Kuranishi amplitude of
`a`. This determines `b` modulo smoothing symbols, so it describes the full symbol of the chart
quantization in every other chart, and not only its principal symbol as
`OpenPartialHomeomorph.exists_complexChartCompression_chartQuantization_eq` does. -/
theorem exists_isAsymptoticSum_complexChartCompression_chartQuantization_eq
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n ℂ ℂ m)
    (φ' ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    ∃ (b : Symbol n ℂ ℂ m) (t : ∀ k : ℕ, Symbol n ℂ ℂ (m - k)),
      (∀ k x ξ, (t k).coefficient (x, ξ) = overlapCutoff he he' φ' φ x •
        kuranishiTerm (e'.symm.trans e) (overlapCutoff he he' ψ' ψ) a.toSymbol.coefficient k
          (x, ξ)) ∧
      Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m - k) (Symbol.inclusion (by simp) b) t ∧
      ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
        quantizeSchwartzValue b.coefficient u x =
          e'.complexChartCompression he' φ' ψ' (e.chartQuantization he φ ψ a)
            (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  obtain ⟨hΦ, hΦc, hΦs⟩ := overlapCutoff_spec he he' φ' φ
  obtain ⟨hΨ, hΨc, hΨs⟩ := overlapCutoff_spec he he' ψ' ψ
  obtain ⟨b, t, ht, hbt, hop⟩ :=
    a.toSymbol.exists_isAsymptoticSum_kuranishiTerm_and_smul_quantizeSchwartzValue_comp_eq _
      (contDiffOn_symm_trans_of_mem_maximalAtlas he' he)
      (fun _ hz ↦ (contDiffAt_symm_trans_symm_of_mem_maximalAtlas he' he hz).contDiffWithinAt)
      hΦ hΦc hΦs hΨ hΨc hΨs
  exact ⟨b, t, ht, hbt,
    quantizeSchwartzValue_eq_complexChartCompression_chartQuantization he he' φ ψ a φ' ψ' hop⟩

end Compression

/-- **Chart quantizations are classical pseudodifferential operators.** The quantization of a
classical symbol of order `m` in a chart of the maximal atlas, localized by cutoffs with compact
supports in the chart target, is a classical pseudodifferential operator of order `m` on `M`. -/
theorem chartQuantization_mem_classicalPseudodifferentialOperators
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n ℂ ℂ m) :
    e.chartQuantization he φ ψ a ∈ classicalPseudodifferentialOperators m :=
  mem_classicalPseudodifferentialOperators_iff.2 ⟨isProperlySupported_chartQuantization he φ ψ a,
    fun _ he' φ' ψ' ↦
      let ⟨b, _, _, hb⟩ := exists_complexChartCompression_chartQuantization_eq he he' φ ψ a φ' ψ'
      ⟨b, hb⟩⟩

end OpenPartialHomeomorph
