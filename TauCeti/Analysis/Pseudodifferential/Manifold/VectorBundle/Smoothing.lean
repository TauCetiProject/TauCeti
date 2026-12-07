/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Smoothing
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization
import TauCeti.Topology.Algebra.Support

/-!
# Operators of order `-∞` between vector bundles and pseudolocality

Let `M` be a manifold modelled on `ℝⁿ` and let `E`, `F` be smooth complex vector bundles over `M`
with model fibres `V` and `W`. The **operators of order `-∞`** from the smooth sections of `E` to
those of `F` are the classical pseudodifferential operators between the bundles of every real order
(`TauCeti.sectionSmoothingPseudodifferentialOperators`). This is the bundle version of
`TauCeti.smoothingPseudodifferentialOperators`, and the class modulo which parametrices of
elliptic operators `Γ(E) → Γ(F)` invert them.

An operator has order `-∞` exactly when it is properly supported and all its matrix entries
`f ↦ χ ℓ(t' (P (f ψ t⁻¹ v)))` in cut-off frames (`TauCeti.sectionEntry`) have order `-∞`
(`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry`). In a chart over which
both bundles are trivial, the compression of an operator of order `-∞` is the quantization of a
smoothing symbol with values in `V →L[ℂ] W`
(`TauCeti.exists_isSmoothing_quantizeSchwartzValue_eq_apply_chartCutoffSection`), so every symbol
quantizing to such a compression is smoothing
(`TauCeti.isSmoothing_of_quantizeSchwartzValue_eq_apply_chartCutoffSection`). Conversely, an
operator equal to its localization in such a chart, with a smoothing chart symbol, has order `-∞`
(`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_quantizeSchwartzValue_eq`). The
operators of order `-∞` form a two-sided ideal: composing one with a classical pseudodifferential
operator on either side, through a bundle of finite rank, gives an operator of order `-∞`
(`TauCeti.comp_mem_sectionSmoothingPseudodifferentialOperators_of_left`,
`TauCeti.comp_mem_sectionSmoothingPseudodifferentialOperators_of_right`), since the orders of a
composition add (`TauCeti.comp_mem_sectionClassicalPseudodifferentialOperators`).

The patching of pseudodifferential operators between bundles from local data rests on
**pseudolocality** (Hörmander III, §18.1; Melrose, §5.3): if `P` is a classical pseudodifferential
operator between the bundles and `f`, `g` are smooth functions with disjoint supports, then
`s ↦ f P (g s)` has order `-∞`
(`TauCeti.smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`). Its entries are
`f` times the entries of `P` times `g`, so this is the scalar pseudolocality
`TauCeti.mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators` entry by entry.

## Main definitions

* `TauCeti.sectionSmoothingPseudodifferentialOperators`: the operators of order `-∞` from `Γ(E)`
  to `Γ(F)`.

## Main results

* `TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry`: an operator has order
  `-∞` exactly when it is properly supported and its entries have order `-∞`.
* `TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_forall_mem`: an operator has order
  `-∞` exactly when it has every order `m - N`, `N ∈ ℕ`.
* `TauCeti.exists_isSmoothing_quantizeSchwartzValue_eq_apply_chartCutoffSection`,
  `TauCeti.isSmoothing_of_quantizeSchwartzValue_eq_apply_chartCutoffSection`: the chart
  compressions of an operator of order `-∞` are quantizations of smoothing symbols.
* `OpenPartialHomeomorph.sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`:
  chart quantizations of smoothing symbols have order `-∞`.
* `TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_quantizeSchwartzValue_eq`: an
  operator localized in a chart with a smoothing chart symbol has order `-∞`.
* `TauCeti.smul_mem_sectionSmoothingPseudodifferentialOperators`,
  `TauCeti.comp_smul_mem_sectionSmoothingPseudodifferentialOperators`: multiplying by smooth
  functions on either side keeps the order `-∞`.
* `toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionSmoothingPseudodifferentialOperators`:
  a scalar operator of order `-∞` read through a cut-off frame coefficient and tensored with a
  smooth section is an operator of order `-∞` between the bundles.
* `TauCeti.comp_mem_sectionSmoothingPseudodifferentialOperators_of_left`,
  `TauCeti.comp_mem_sectionSmoothingPseudodifferentialOperators_of_right`: the operators of order
  `-∞` form a two-sided ideal under composition with classical pseudodifferential operators.
* `TauCeti.smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`: pseudolocality.
* `TauCeti.smul_sub_smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`: localization,
  `ρ P` and `ρ P χ` differ by an operator of order `-∞` when `χ = 1` near the support of `ρ`.
* `TauCeti.smul_comp_comp_smul_sub_comp_mem_sectionSmoothingPseudodifferentialOperators`:
  localizing a composition, `φ R P ψ` and `(φ R χ₂) (χ P ψ)` differ by an operator of order `-∞`.
* `TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_smul_comp_smul_mem`: order
  `-∞` is local, decided by the compressions `φ P ψ` by cutoffs in the charts of a covering family.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (pseudodifferential operators on manifolds and between sections of vector bundles).
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3.
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Distributions Manifold SchwartzMap Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

namespace TauCeti

/-! ### Operators of order `-∞` -/

/-- The **operators of order `-∞`** from the smooth sections of `E` to those of `F`: the classical
pseudodifferential operators between the bundles of every real order. Their entries in cut-off
frames are the operators of order `-∞` on `M`
(`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry`). -/
def sectionSmoothingPseudodifferentialOperators :
    Submodule ℂ
      (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :=
  ⨅ m : ℝ, sectionClassicalPseudodifferentialOperators m

theorem mem_sectionSmoothingPseudodifferentialOperators_iff :
    P ∈ sectionSmoothingPseudodifferentialOperators ↔
      ∀ m : ℝ, P ∈ sectionClassicalPseudodifferentialOperators m :=
  Submodule.mem_iInf _

/-- An operator of order `-∞` between bundles is a classical pseudodifferential operator of every
order `m`. -/
theorem sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
    (m : ℝ) :
    sectionSmoothingPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) ≤ sectionClassicalPseudodifferentialOperators m :=
  iInf_le _ m

/-- **Operators of order `-∞` in frames.** An operator between bundles has order `-∞` exactly when
it is properly supported and, for all trivializations `t` of `E` and `t'` of `F` in their atlases,
real smooth functions `ψ` and `χ` supported in their base sets, vectors `v` of the model fibre of
`E` and complex-linear functionals `ℓ` on the model fibre of `F`, its entry
`f ↦ χ ℓ(t' (P (f ψ t⁻¹ v)))` is an operator of order `-∞` on `M`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry :
    P ∈ sectionSmoothingPseudodifferentialOperators ↔ IsSectionProperlySupported P ∧
      ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
        (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ),
        sectionEntry t ψ hψ v t' χ hχ ℓ P ∈ smoothingPseudodifferentialOperators := by
  simp only [mem_sectionSmoothingPseudodifferentialOperators_iff,
    mem_sectionClassicalPseudodifferentialOperators_iff,
    mem_smoothingPseudodifferentialOperators_iff]
  exact ⟨fun hP ↦ ⟨(hP 0).1, fun t _ ψ hψ v t' _ χ hχ ℓ m ↦ (hP m).2 t ψ hψ v t' χ hχ ℓ⟩,
    fun hP m ↦ ⟨hP.1, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ hP.2 t ψ hψ v t' χ hχ ℓ m⟩⟩

/-- **Operators of order `-∞` through the orders `m - N`.** For any real `m`, an operator between
bundles has order `-∞` exactly when it is a classical pseudodifferential operator of order `m - N`
for every natural number `N`. Classical orders only embed in integer steps, so this is not the
definition: its entries have order `m - N` for every `N`, hence order `-∞`
(`TauCeti.mem_smoothingPseudodifferentialOperators_iff_forall_mem`). -/
theorem mem_sectionSmoothingPseudodifferentialOperators_iff_forall_mem (m : ℝ) :
    P ∈ sectionSmoothingPseudodifferentialOperators ↔
      ∀ N : ℕ, P ∈ sectionClassicalPseudodifferentialOperators (m - N) := by
  refine ⟨fun hP N ↦
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators _ hP,
    fun h ↦ mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.2
      ⟨(mem_sectionClassicalPseudodifferentialOperators_iff.1 (h 0)).1,
        fun t _ ψ hψ v t' _ χ hχ ℓ ↦ (mem_smoothingPseudodifferentialOperators_iff_forall_mem m).2
          fun N ↦ (mem_sectionClassicalPseudodifferentialOperators_iff.1 (h N)).2 t ψ hψ v t' χ hχ
            ℓ⟩⟩

/-- **Multiplication on the left.** If `P` has order `-∞` between bundles, then so does
`s ↦ g P s` for every complex-valued smooth function `g`. -/
theorem smul_mem_sectionSmoothingPseudodifferentialOperators
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    g • P ∈ sectionSmoothingPseudodifferentialOperators :=
  mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun m ↦
    smul_mem_sectionClassicalPseudodifferentialOperators
      (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hP m) g

/-- **Multiplication on the right.** If `P` has order `-∞` between bundles, then so does
`s ↦ P (g s)` for every complex-valued smooth function `g`. -/
theorem comp_smul_mem_sectionSmoothingPseudodifferentialOperators
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    P ∘ₗ (g • LinearMap.id) ∈ sectionSmoothingPseudodifferentialOperators :=
  mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun m ↦
    comp_smul_mem_sectionClassicalPseudodifferentialOperators
      (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hP m) g

/-- **Scalar operators of order `-∞` tensored with cut-off frames.** For an operator `A` of order
`-∞` on the complex-valued smooth functions on `M`, a cut-off frame coefficient `ρ ℓ(t s)` of the
sections `s` of `E` and a smooth section `σ` of `F`, the operator `s ↦ A (ρ ℓ(t s)) σ` has order
`-∞` between the bundles. -/
theorem toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionSmoothingPseudodifferentialOperators
    {A : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : A ∈ smoothingPseudodifferentialOperators)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ t.baseSet) (ℓ : V →L[ℂ] ℂ)
    (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    (LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ ∘ₗ A ∘ₗ t.cutoffFrameCoeff ρ hρ ℓ ∈
      sectionSmoothingPseudodifferentialOperators :=
  mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun m ↦
    toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
      (mem_smoothingPseudodifferentialOperators_iff.1 hA m) t ρ hρ ℓ σ

/-- **Operators of order `-∞` in charts.** Let `P` have order `-∞` between bundles, `e` a chart of
the maximal atlas whose source lies in the base sets of trivializations `t` of `E` and `t'` of `F`,
and `φ`, `ψ` cutoffs with compact supports in the chart target. Then for every real `m` the
compression

`u ↦ φ · t' (P (t⁻¹ ((ψ u) ∘ e))) ∘ e⁻¹`

of `P` agrees on Schwartz functions `u : ℝⁿ → V` with the quantization `Op(r)` of a smoothing
symbol `r` of order `m` with values in `V →L[ℂ] W`. -/
theorem exists_isSmoothing_quantizeSchwartzValue_eq_apply_chartCutoffSection
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t] (hE : e.source ⊆ t.baseSet)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (hF : e.source ⊆ t'.baseSet)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (m : ℝ) :
    ∃ r : Symbol n V W m, r.IsSmoothing ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
        quantizeSchwartzValue r.coefficient u y =
          φ y • t'.continuousLinearMapAt ℂ (e.symm y)
            (P (t.chartCutoffSection he hE ψ u) (e.symm y)) := by
  -- The chart symbols of order `m` and of every order `m'` have the same quantization, hence the
  -- same coefficient.
  obtain ⟨a, ha⟩ := exists_quantizeSchwartzValue_eq_apply_chartCutoffSection he t hE
    (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hP m) t' hF φ ψ
  refine ⟨a.toSymbol,
    Symbol.isSmoothing_iff_forall_exists_quantizeSchwartzValue_eq.2 fun m' ↦ ?_, ha⟩
  obtain ⟨b, hb⟩ := exists_quantizeSchwartzValue_eq_apply_chartCutoffSection he t hE
    (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hP m') t' hF φ ψ
  exact ⟨b.toSymbol, fun u _ ↦ funext fun y ↦ (hb u y).trans (ha u y).symm⟩

/-- **The chart symbols of an operator of order `-∞` are smoothing.** If `P` has order `-∞`
between bundles, then every symbol whose quantization is the compression
`u ↦ φ · t' (P (t⁻¹ ((ψ u) ∘ e))) ∘ e⁻¹` of `P` in a chart over which both bundles are trivial is
smoothing: it has the coefficient of the smoothing symbol given by
`TauCeti.exists_isSmoothing_quantizeSchwartzValue_eq_apply_chartCutoffSection`. -/
theorem isSmoothing_of_quantizeSchwartzValue_eq_apply_chartCutoffSection
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : Trivialization V (π V E)} [MemTrivializationAtlas t] (hE : e.source ⊆ t.baseSet)
    {t' : Trivialization W (π W F)} [MemTrivializationAtlas t'] (hF : e.source ⊆ t'.baseSet)
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {m : ℝ} {a : Symbol n V W m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.coefficient u y =
        φ y • t'.continuousLinearMapAt ℂ (e.symm y)
          (P (t.chartCutoffSection he hE ψ u) (e.symm y))) :
    a.IsSmoothing := by
  obtain ⟨r, hr, hrq⟩ :=
    exists_isSmoothing_quantizeSchwartzValue_eq_apply_chartCutoffSection hP he t hE t' hF φ ψ m
  have hcoeff : r.coefficient = a.coefficient :=
    Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦
      funext fun y ↦ (hrq u y).trans (ha u y).symm
  exact hr.of_coefficient_eq hcoeff.symm

end TauCeti

namespace OpenPartialHomeomorph

/-- **Chart quantizations of smoothing symbols have order `-∞`.** If the full symbol of the
classical symbol `a` with values in `V →L[ℂ] W` is smoothing, then its chart quantization in the
chart `e` and the frames `t`, `t'`, by cutoffs `φ`, `ψ`, has order `-∞`. -/
theorem sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) {m : ℝ} {a : ClassicalSymbol n V W m}
    (ha : a.toSymbol.IsSmoothing) :
    e.sectionChartQuantization he t t' φ ψ hφ hψ a ∈
      sectionSmoothingPseudodifferentialOperators := by
  refine mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun μ ↦ ?_
  -- In order `μ`, `a` has the full symbol of a classical symbol `b` of order `μ`.
  obtain ⟨b, hb⟩ := Symbol.isSmoothing_iff.1 ha μ
  rw [e.sectionChartQuantization_congr he t t' φ ψ hφ hψ a
    (b := ClassicalSymbol.ofIsSmoothing b (ha.of_coefficient_eq hb))
    (by rw [ClassicalSymbol.toSymbol_ofIsSmoothing, hb])]
  exact e.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators he _ _ _ _ _ _ _

end OpenPartialHomeomorph

namespace TauCeti

/-- **An operator localized in a chart with a smoothing chart symbol has order `-∞`.** Let `e` be a
chart whose source lies in the base sets of trivializations `t` of `E` and `t'` of `F`, and let
`P` be an operator between the bundles equal to its localization `s ↦ φ · P (ψ s)` by cutoffs `φ`
and `ψ` in `e`, read on `M`. If the compression `u ↦ φ · t' (P (t⁻¹ ((ψ u) ∘ e))) ∘ e⁻¹` of `P` is
the quantization of a smoothing symbol, then `P` has order `-∞`. This is a converse of
`TauCeti.isSmoothing_of_quantizeSchwartzValue_eq_apply_chartCutoffSection`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_of_quantizeSchwartzValue_eq
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : Trivialization V (π V E)} [MemTrivializationAtlas t] (hE : e.source ⊆ t.baseSet)
    {t' : Trivialization W (π W F)} [MemTrivializationAtlas t'] (hF : e.source ⊆ t'.baseSet)
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hP : e.complexCutoffPullback he φ 1 • (P ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id)) =
      P)
    {m : ℝ} {a : Symbol n V W m} (ha : a.IsSmoothing)
    (hop : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.coefficient u y =
        φ y • t'.continuousLinearMapAt ℂ (e.symm y)
          (P (t.chartCutoffSection he hE ψ u) (e.symm y))) :
    P ∈ sectionSmoothingPseudodifferentialOperators := by
  -- `P` is the chart quantization, localized by cutoffs equal to `1` near the supports of `φ` and
  -- `ψ`, of the symbol `a` seen as a classical symbol of any order.
  obtain ⟨φ₁, hφ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    φ.hasCompactSupport.isCompact φ.tsupport_subset
  obtain ⟨ψ₁, hψ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  rw [← hP, ← e.sectionChartQuantization_eq_smul_comp_comp_smul he t t' hE hF
    (a := ClassicalSymbol.ofIsSmoothing a ha)
    (fun u y ↦ by rw [ClassicalSymbol.toSymbol_ofIsSmoothing, hop])
    (fun y hy ↦ hφ₁.self_of_nhdsSet y hy) (fun y hy ↦ hψ₁.self_of_nhdsSet y hy)]
  exact e.sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators he t t' _ _ _ _
    (by rwa [ClassicalSymbol.toSymbol_ofIsSmoothing])

/-! ### Pseudolocality -/

omit [T2Space M] in
/-- The entries of `s ↦ f P (g s)` are the entries of `P`, multiplied by `f` on the left and by `g`
on the right. -/
theorem sectionEntry_smul_comp_smul (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)
    (f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    sectionEntry t ψ hψ v t' χ hχ ℓ (f • (P ∘ₗ (g • LinearMap.id))) =
      LinearMap.mulLeft ℂ f ∘ₗ sectionEntry t ψ hψ v t' χ hχ ℓ P ∘ₗ LinearMap.mulLeft ℂ g := by
  ext u x
  simp [mul_smul, mul_left_comm]

/-- **Pseudolocality.** If `P` is a classical pseudodifferential operator between bundles and `f`,
`g` are smooth functions with disjoint supports, then `s ↦ f P (g s)` has order `-∞`. -/
theorem smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators {m : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hfg : Disjoint (tsupport f) (tsupport g)) :
    f • (P ∘ₗ (g • LinearMap.id)) ∈ sectionSmoothingPseudodifferentialOperators := by
  refine mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.2
    ⟨(mem_sectionClassicalPseudodifferentialOperators_iff.1
      (smul_mem_sectionClassicalPseudodifferentialOperators
        (comp_smul_mem_sectionClassicalPseudodifferentialOperators hP g) f)).1,
      fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_⟩
  rw [sectionEntry_smul_comp_smul]
  exact mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators
    ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 t ψ hψ v t' χ hχ ℓ) hfg

/-- **Localization modulo order `-∞`.** If `P` is a classical pseudodifferential operator between
bundles and the smooth function `χ` equals `1` near the support of the smooth function `ρ`, then
`s ↦ ρ P s` and `s ↦ ρ P (χ s)` differ by an operator of order `-∞`. -/
theorem smul_sub_smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators {m : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {ρ χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hχ : ∀ᶠ x in 𝓝ˢ (tsupport ρ), χ x = 1) :
    ρ • P - ρ • (P ∘ₗ (χ • LinearMap.id)) ∈ sectionSmoothingPseudodifferentialOperators := by
  -- The difference is `ρ P (1 - χ)`, and `1 - χ` vanishes near the support of `ρ`.
  have hdiff : ρ • P - ρ • (P ∘ₗ (χ • LinearMap.id)) = ρ • (P ∘ₗ ((1 - χ) • LinearMap.id)) := by
    ext s x
    simp [sub_smul, smul_sub]
  rw [hdiff]
  exact smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hP
    (disjoint_tsupport_iff_eventuallyEq.2 (hχ.mono fun x hx ↦ by simp [hx]))

/-! ### Order `-∞` is a local property -/

/-- **Order `-∞` is local.** Let `e` be a family of charts of the maximal atlas whose sources cover
`M`. A classical pseudodifferential operator `P` between bundles has order `-∞` as soon as, for
every chart of the family and all cutoffs `φ`, `ψ` in it, the compression `s ↦ φ · P (ψ s)` has
order `-∞`, with `φ` and `ψ` read on `M` through the chart. Each matrix entry of `P` then
satisfies the scalar criterion
`TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_mulLeft_comp_comp_mulLeft_mem`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_of_forall_smul_comp_smul_mem
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (h : ∀ i (φ ψ : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
      (e i).complexCutoffPullback (he i) φ 1 •
          (P ∘ₗ ((e i).complexCutoffPullback (he i) ψ 1 • LinearMap.id)) ∈
        sectionSmoothingPseudodifferentialOperators) :
    P ∈ sectionSmoothingPseudodifferentialOperators := by
  refine mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.2
    ⟨(mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1,
      fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_⟩
  refine mem_smoothingPseudodifferentialOperators_of_forall_mulLeft_comp_comp_mulLeft_mem
    ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 t ψ hψ v t' χ hχ ℓ) he hcover
    fun i φ₁ ψ₁ ↦ ?_
  rw [← sectionEntry_smul_comp_smul]
  exact (mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.1 (h i φ₁ ψ₁)).2
    t ψ hψ v t' χ hχ ℓ

/-! ### Operators of order `-∞` form a two-sided ideal -/

section Ideal

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
  [VectorBundle ℝ U G] [VectorBundle ℂ U G] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  [FiniteDimensional ℂ W]
  {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}

/-- **Operators of order `-∞` absorb composition on the right.** If the middle bundle `F` has
finite-dimensional fibre, `R : Γ(F) → Γ(G)` has order `-∞` and `P : Γ(E) → Γ(F)` is a classical
pseudodifferential operator of some order `m`, then `R ∘ P` has order `-∞`. -/
theorem comp_mem_sectionSmoothingPseudodifferentialOperators_of_left {m : ℝ}
    (hR : R ∈ sectionSmoothingPseudodifferentialOperators)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    R ∘ₗ P ∈ sectionSmoothingPseudodifferentialOperators :=
  mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun m' ↦ sub_add_cancel m' m ▸
    comp_mem_sectionClassicalPseudodifferentialOperators
      (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hR (m' - m)) hP

/-- **Operators of order `-∞` absorb composition on the left.** If the middle bundle `F` has
finite-dimensional fibre, `R : Γ(F) → Γ(G)` is a classical pseudodifferential operator of some
order `m` and `P : Γ(E) → Γ(F)` has order `-∞`, then `R ∘ P` has order `-∞`. -/
theorem comp_mem_sectionSmoothingPseudodifferentialOperators_of_right {m : ℝ}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators) :
    R ∘ₗ P ∈ sectionSmoothingPseudodifferentialOperators :=
  mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun m' ↦ add_sub_cancel m m' ▸
    comp_mem_sectionClassicalPseudodifferentialOperators hR
      (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hP (m' - m))

/-- **Localizing a composition.** Let `χ` be equal to `1` near the support of `φ` and `χ₂` equal to
`1` on the support of `χ`, all cutoffs in a chart `e` read on `M` through the chart. Then
`s ↦ φ R (P (ψ s))` and `s ↦ φ R (χ₂ χ P (ψ s))` differ by an operator of order `-∞`: since
`χ₂ χ = χ`, their difference is `φ R (1 - χ) P ψ`, and `φ R (1 - χ)` has order `-∞` by
pseudolocality. -/
theorem smul_comp_comp_smul_sub_comp_mem_sectionSmoothingPseudodifferentialOperators {m m' : ℝ}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {φ ψ χ χ₂ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hχφ : ∀ᶠ y in 𝓝ˢ (tsupport φ), χ y = 1) (hχ₂χ : ∀ y ∈ tsupport χ, χ₂ y = 1) :
    e.complexCutoffPullback he φ 1 •
        ((R ∘ₗ P) ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id)) -
      (e.complexCutoffPullback he φ 1 •
          (R ∘ₗ (e.complexCutoffPullback he χ₂ 1 • LinearMap.id))) ∘ₗ
        (e.complexCutoffPullback he χ 1 •
          (P ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id))) ∈
      sectionSmoothingPseudodifferentialOperators := by
  set X := e.complexCutoffPullback he χ 1
  have hX : X * e.complexCutoffPullback he χ₂ 1 = X :=
    e.complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he hχ₂χ
  -- Since `χ₂ χ = χ`, the difference is `φ R (1 - χ) P ψ`.
  have hsplit : e.complexCutoffPullback he φ 1 •
        ((R ∘ₗ P) ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id)) -
      (e.complexCutoffPullback he φ 1 •
          (R ∘ₗ (e.complexCutoffPullback he χ₂ 1 • LinearMap.id))) ∘ₗ
        (X • (P ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id))) =
      (e.complexCutoffPullback he φ 1 • (R ∘ₗ ((1 - X) • LinearMap.id))) ∘ₗ
        (P ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id)) := by
    refine LinearMap.ext fun s ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply, smul_smul, mul_comm _ X, hX, sub_smul, one_smul, map_sub, smul_sub]
  rw [hsplit]
  exact comp_mem_sectionSmoothingPseudodifferentialOperators_of_left
    (smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hR
      (e.disjoint_tsupport_complexCutoffPullback_one_sub he hχφ))
    (comp_smul_mem_sectionClassicalPseudodifferentialOperators hP _)

end Ideal

end TauCeti
