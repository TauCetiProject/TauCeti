/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RangeClosure
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Group.ControlledClosure
import TauCeti.Topology.VectorBundle.FrameReading

/-!
# Extending symbol maps to norm closures

Let `E` and `F` be complex vector bundles of finite rank over a manifold `M` modelled on `ℝⁿ`. A
symbol map is a linear map `σ` from a space `D` of operators to the continuous positively
homogeneous `Hom(E, F)`-valued symbols of degree `m`
(`TauCeti.continuousSectionHomogeneousCotangentSymbols`). Let `R : D → H` be a linear map to a
normed space, such as the extension of operators to bounded operators between function spaces. If
the readings of `σ u` over every compact set of positions and nonzero frequencies are bounded by a
multiple of `‖R u‖` (`TauCeti.IsReadingBounded`), then `σ` factors through `R` and extends by
continuity to the closure of the range of `R` (`TauCeti.continuousSymbolExtension`). The extended
symbols are continuous, being locally uniform limits of continuous symbols.

Suppose conversely that every `R u` is close to a subset `𝒦` of `H` as soon as the readings
of `σ u` at the unit frequencies over a partition of unity are small. Then so is every element of
the closure with small extended symbol
(`TauCeti.exists_mem_norm_sub_le_of_forall_norm_chartFrameReading_continuousSymbolExtension_le`),
and the elements with vanishing extended symbol lie in `𝒦` when `𝒦` is closed
(`TauCeti.mem_of_continuousSymbolExtension_eq_zero`). If
moreover `H` is complete, `𝒦` consists of elements of the closure with vanishing
symbol, and every continuous symbol is a limit of symbols `σ u`, then the extended symbol map is
surjective, by successive approximation
(`AddMonoidHom.exists_apply_eq_of_mem_closure_range`,
`TauCeti.continuousSymbolExtension_surjective`). For the extensions of pseudodifferential operators
to Sobolev spaces, and `𝒦` the compact operators, this is the exact sequence of compact operators,
norm limits of pseudodifferential operators and continuous symbols
(`TauCeti.ker_sectionClassicalClosurePrincipalSymbol`,
`TauCeti.sectionClassicalClosurePrincipalSymbol_surjective`).

## Main definitions

* `TauCeti.IsReadingBounded R σ`: the readings of the symbols `σ u` over compact sets are bounded by
  multiples of `‖R u‖`.
* `TauCeti.continuousSymbolExtension`: the extension of the symbol map to the closure of the range
  of `R`.

## Main results

* `TauCeti.continuousSymbolExtension_toRangeClosure`: the extended symbol of `R u` is `σ u`.
* `TauCeti.eq_continuousSymbolExtension`: the extended symbol map is the only one with continuous
  readings which extends `σ`.
* `TauCeti.continuous_apply_continuousSymbolExtension`: the values of the extended symbol at a
  covector depend continuously on the element of the closure.
* `TauCeti.continuousOn_chartFrameReading_continuousSymbolExtension`: the readings of the extended
  symbol are jointly continuous in the element of the closure, the position and the nonzero
  frequency.
* `TauCeti.norm_chartFrameReading_continuousSymbolExtension_le`: estimates of readings of symbols
  pass to the closure.
* `TauCeti.exists_mem_norm_sub_le_of_forall_norm_chartFrameReading_continuousSymbolExtension_le`:
  elements with small extended symbol are close to every set that is close to the `R u` with
  small symbols.
* `TauCeti.mem_of_continuousSymbolExtension_eq_zero`: elements with vanishing extended symbol lie in
  every closed set that is close to the `R u` with small symbols.
* `TauCeti.continuousSymbolExtension_surjective`: surjectivity of the extended symbol map.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.2).
-/

public section

noncomputable section

open Bundle Set Metric
open scoped ContDiff Manifold Distributions Topology

namespace TauCeti

open Bundle.Trivialization (chartFrameDomain chartFrameReading chartFrameReading_apply
  chartFrameReading_add chartFrameReading_const_smul chartFrameReading_sub isOpen_chartFrameDomain
  mem_chartFrameDomain
  tsupport_prod_sphere_subset_chartFrameDomain)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℂ W F]
  {m : ℝ} {D H : Type*} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- A linear map `σ` from `D` to the continuous homogeneous symbols is **bounded in readings** by a
linear map `R : D → H` to a normed space if, for every chart of `M`, all trivializations of `E` and
`F` and every compact set `Q` of positions over their base sets and nonzero frequencies, there is a
constant `C` such that the readings of `σ u` over `Q` are bounded by `C ‖R u‖`. -/
def IsReadingBounded (R : D →ₗ[ℂ] H)
    (σ : D →ₗ[ℂ] continuousSectionHomogeneousCotangentSymbols n V E W F m) : Prop :=
  ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M,
    ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'],
      ∀ Q ⊆ chartFrameDomain t t' c, IsCompact Q →
        ∃ C : ℝ, ∀ u, ∀ z ∈ Q, ‖chartFrameReading t t' c (σ u).val z‖ ≤ C * ‖R u‖

variable {R : D →ₗ[ℂ] H} {σ : D →ₗ[ℂ] continuousSectionHomogeneousCotangentSymbols n V E W F m}

omit [FiniteDimensional ℂ W] in
/-- The characterization of symbol maps bounded in readings by the definition. -/
theorem isReadingBounded_iff : IsReadingBounded R σ ↔
    ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M,
      ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'],
        ∀ Q ⊆ chartFrameDomain t t' c, IsCompact Q →
          ∃ C : ℝ, ∀ u, ∀ z ∈ Q, ‖chartFrameReading t t' c (σ u).val z‖ ≤ C * ‖R u‖ :=
  (Iff.rfl)

/-- The reading of linear maps of the fibres at `x` in the preferred trivializations at `x`. -/
private def preferredReading (x : M) : (E x →ₗ[ℂ] F x) ≃ₗ[ℂ] V →L[ℂ] W :=
  (trivializationAt V E x).frameReadingEquiv ℂ (trivializationAt W F x)
    (FiberBundle.mem_baseSet_trivializationAt V E x)
    (FiberBundle.mem_baseSet_trivializationAt W F x)

omit [FiniteDimensional ℂ W] in
/-- For a nonzero covector `ξ` at `x` there are a position and a nonzero frequency at which the
readings of all families in the preferred chart and trivializations at `x` are the preferred
readings of their values at `ξ`. -/
private theorem exists_forall_chartFrameReading_eq_preferredReading
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    ∃ z ∈ chartFrameDomain (trivializationAt V E x) (trivializationAt W F x)
        (chartAt (CoordinateSpace n) x),
      ∀ s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x,
        chartFrameReading (trivializationAt V E x) (trivializationAt W F x)
          (chartAt (CoordinateSpace n) x) s z = preferredReading x (s x ξ) := by
  set c := chartAt (CoordinateSpace n) x
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp)
      (IsManifold.chart_mem_maximalAtlas (n := ∞) x)
  have hx : x ∈ c.source := mem_chart_source _ x
  refine ⟨(c x, (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x).inverse)), ?_, fun s ↦ ?_⟩
  · rw [mem_chartFrameDomain, c.left_inv hx]
    exact ⟨⟨c.map_source hx, FiberBundle.mem_baseSet_trivializationAt V E x,
      FiberBundle.mem_baseSet_trivializationAt W F x⟩,
      toDual_symm_comp_inverse_mvfderiv_ne_zero hc hx hξ⟩
  · rw [Bundle.Trivialization.chartFrameReading_of_mem _ _ _ hx,
      innerSL_toDual_symm_comp_inverse_mvfderiv hc hx ξ]
    exact (Bundle.Trivialization.frameReadingEquiv_apply _ _ _ _ _).symm

variable (R σ) in
/-- The reading at `x` of the extended symbol at a covector `ξ`: the extension by continuity of the
reading of `u ↦ σ u (x, ξ)`. -/
private def limitReading (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    R.rangeClosure →L[ℂ] V →L[ℂ] W :=
  ((preferredReading (V := V) (W := W) (E := E) (F := F) x).toLinearMap ∘ₗ
    LinearMap.proj ξ ∘ₗ LinearMap.proj x ∘ₗ
      (continuousSectionHomogeneousCotangentSymbols n V E W F m).subtype ∘ₗ σ).extendOfNorm
    R.toRangeClosure

variable (R σ) in
/-- The extended symbol, before its continuity is known. -/
private def limitSymbol (T : R.rangeClosure) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) : E x →ₗ[ℂ] F x :=
  (preferredReading (V := V) (W := W) x).symm (limitReading R σ x ξ T)

private theorem limitReading_toRangeClosure [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (h : IsReadingBounded R σ) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (u : D) :
    limitReading R σ x ξ (R.toRangeClosure u) = preferredReading x ((σ u).val x ξ) := by
  refine LinearMap.extendOfNorm_eq R.denseRange_toRangeClosure ?_ u
  by_cases hξ : ξ = 0
  · refine ⟨0, fun u ↦ ?_⟩
    have h0 : (σ u).val x ξ = 0 := by
      rw [hξ, (mem_continuousSectionHomogeneousCotangentSymbols_iff.1 (σ u).property).1]
    simp [h0]
  obtain ⟨z, hz, hzξ⟩ := exists_forall_chartFrameReading_eq_preferredReading (V := V) (E := E)
    (W := W) (F := F) hξ
  obtain ⟨C, hC⟩ := h _ (IsManifold.chart_mem_maximalAtlas x) (trivializationAt V E x)
    (trivializationAt W F x) {z} (singleton_subset_iff.2 hz) isCompact_singleton
  refine ⟨C, fun u ↦ ?_⟩
  have h := hC u z rfl
  rwa [hzξ, ← R.norm_toRangeClosure] at h

private theorem limitSymbol_toRangeClosure [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (h : IsReadingBounded R σ) (u : D) :
    limitSymbol R σ (R.toRangeClosure u) = (σ u).val := by
  funext x ξ
  rw [limitSymbol, limitReading_toRangeClosure h, LinearEquiv.symm_apply_apply]

/-- The readings of the extended symbol depend continuously on the element of the closure. -/
private theorem continuous_chartFrameReading_limitSymbol
    (c : OpenPartialHomeomorph M (CoordinateSpace n))
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (z : CoordinateSpace n × CoordinateSpace n) :
    Continuous fun T : R.rangeClosure ↦ chartFrameReading t t' c (limitSymbol R σ T) z := by
  simp only [chartFrameReading_apply]
  exact ((t.frameReading ℂ t' (c.symm z.1)) ∘ₗ
    (preferredReading (V := V) (W := W) (E := E) (F := F)
      (c.symm z.1)).symm.toLinearMap).continuous_of_finiteDimensional.comp
    (ContinuousLinearMap.continuous _)

/-- Estimates of readings pass to the closure. -/
private theorem norm_chartFrameReading_limitSymbol_le [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (h : IsReadingBounded R σ) {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {z : CoordinateSpace n × CoordinateSpace n} {C : ℝ} {k : H}
    (hC : ∀ u, ‖chartFrameReading t t' c (σ u).val z‖ ≤ C * ‖R u - k‖) (T : R.rangeClosure) :
    ‖chartFrameReading t t' c (limitSymbol R σ T) z‖ ≤ C * ‖(T : H) - k‖ := by
  refine R.denseRange_toRangeClosure.induction_on (p := fun T : R.rangeClosure ↦
    ‖chartFrameReading t t' c (limitSymbol R σ T) z‖ ≤ C * ‖(T : H) - k‖) T
    (isClosed_le (continuous_chartFrameReading_limitSymbol c t t' z).norm (by fun_prop)) fun u ↦ ?_
  rw [limitSymbol_toRangeClosure h, R.coe_toRangeClosure]
  exact hC u

private theorem limitSymbol_sub (T T' : R.rangeClosure) :
    limitSymbol R σ (T - T') = limitSymbol R σ T - limitSymbol R σ T' := by
  funext x ξ
  simp [limitSymbol]

/-- The extended symbols are continuous homogeneous symbols. -/
private theorem limitSymbol_mem [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (h : IsReadingBounded R σ) (T : R.rangeClosure) :
    limitSymbol R σ T ∈ continuousSectionHomogeneousCotangentSymbols n V E W F m := by
  have hσ (u : D) := mem_continuousSectionHomogeneousCotangentSymbols_iff.1 (σ u).property
  refine mem_continuousSectionHomogeneousCotangentSymbols_iff.2
    ⟨fun x ↦ ?_, fun x ξ r hr ↦ ?_, fun c hc t _ t' _ z hz ↦ ?_⟩
  · have h0 : limitReading R σ x 0 = 0 := R.rangeClosure_ext fun u ↦ by
      rw [limitReading_toRangeClosure h, (hσ u).1, map_zero, _root_.zero_apply]
    rw [limitSymbol, h0, _root_.zero_apply, map_zero]
  · have hr' : limitReading R σ x (r • ξ) = ((r ^ m : ℝ) : ℂ) • limitReading R σ x ξ :=
      R.rangeClosure_ext fun u ↦ by
        rw [limitReading_toRangeClosure h, (hσ u).2.1 x ξ r hr, map_smul,
          _root_.smul_apply, limitReading_toRangeClosure h]
    rw [limitSymbol, hr', _root_.smul_apply, map_smul, limitSymbol]
  · -- Near `z` the reading is a uniform limit of the continuous readings of the `σ u`.
    obtain ⟨Q, hQz, hQt, hQ⟩ :=
      local_compact_nhds ((isOpen_chartFrameDomain t t' c).mem_nhds hz)
    obtain ⟨C, hC⟩ := h c hc t t' Q hQt hQ
    refine ((continuousOn_of_uniform_approx_of_continuousOn fun U hU ↦ ?_).continuousAt
      hQz).continuousWithinAt
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
    obtain ⟨u, hu⟩ := Metric.denseRange_iff.1 R.denseRange_toRangeClosure T (ε / (|C| + 1))
      (by positivity)
    refine ⟨chartFrameReading t t' c (σ u).val, ((hσ u).2.2 c hc t t').mono hQt, fun y hy ↦
      hεU ?_⟩
    have h₁ := norm_chartFrameReading_limitSymbol_le h t t' (k := 0) (C := C)
      (fun u ↦ by simpa using hC u y hy) (T - R.toRangeClosure u)
    have h₂ : chartFrameReading t t' c (limitSymbol R σ (T - R.toRangeClosure u)) y =
        chartFrameReading t t' c (limitSymbol R σ T) y - chartFrameReading t t' c (σ u).val y := by
      rw [limitSymbol_sub, limitSymbol_toRangeClosure h,
        Bundle.Trivialization.chartFrameReading_sub]
    have h₃ : ‖((T - R.toRangeClosure u : R.rangeClosure) : H)‖ = dist T (R.toRangeClosure u) :=
      (dist_eq_norm _ _).symm
    rw [h₂, ← dist_eq_norm, sub_zero, h₃] at h₁
    calc _ ≤ C * dist T (R.toRangeClosure u) := h₁
      _ ≤ (|C| + 1) * dist T (R.toRangeClosure u) := by
        gcongr
        linarith [le_abs_self C]
      _ < ε := by rwa [lt_div_iff₀' (by positivity)] at hu

/-- **The extension of a symbol map to a norm closure.** Let the symbol map `σ : D → Σ^m(E, F)` be
bounded in readings by `R : D → H` (`TauCeti.IsReadingBounded`). This is the extension of
`R u ↦ σ u` by continuity to the closure of the range of `R`, with values in the continuous
homogeneous symbols. -/
def continuousSymbolExtension [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (h : IsReadingBounded R σ) :
    R.rangeClosure →ₗ[ℂ] continuousSectionHomogeneousCotangentSymbols n V E W F m where
  toFun T := ⟨limitSymbol R σ T, limitSymbol_mem h T⟩
  map_add' T T' := Subtype.ext <| funext fun x ↦ funext fun ξ ↦ by simp [limitSymbol]
  map_smul' a T := Subtype.ext <| funext fun x ↦ funext fun ξ ↦ by simp [limitSymbol]

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] (h : IsReadingBounded R σ)

/-- The extended symbol of `R u` is `σ u`. -/
@[simp]
theorem continuousSymbolExtension_toRangeClosure (u : D) :
    continuousSymbolExtension h (R.toRangeClosure u) = σ u :=
  Subtype.ext (limitSymbol_toRangeClosure h u)

/-- The readings of the extended symbol depend continuously on the element of the closure. -/
theorem continuous_chartFrameReading_continuousSymbolExtension
    (c : OpenPartialHomeomorph M (CoordinateSpace n))
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (z : CoordinateSpace n × CoordinateSpace n) :
    Continuous fun T ↦ chartFrameReading t t' c (continuousSymbolExtension h T).val z :=
  continuous_chartFrameReading_limitSymbol c t t' z

/-- The values of the extended symbol at a covector depend continuously on the element of the
closure: so does their image under every linear map from `Hom(E_x, F_x)` to a topological vector
space, such as the evaluation at a vector followed by a linear functional on `F_x`. -/
theorem continuous_apply_continuousSymbolExtension {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (ℓ : (E x →ₗ[ℂ] F x) →ₗ[ℂ] X) :
    Continuous fun T ↦ ℓ ((continuousSymbolExtension h T).val x ξ) :=
  (ℓ ∘ₗ (preferredReading (V := V) (W := W) (E := E) (F := F)
    x).symm.toLinearMap).continuous_of_finiteDimensional.comp (limitReading R σ x ξ).continuous

/-- **Uniqueness of the extended symbol map.** A linear map from the closure of the range of `R` to
the continuous homogeneous symbols whose readings at positions over the base sets and nonzero
frequencies depend continuously on the element of the closure, and which sends every `R u` to
`σ u`, is the extended symbol map. -/
theorem eq_continuousSymbolExtension
    {τ : R.rangeClosure →ₗ[ℂ] continuousSectionHomogeneousCotangentSymbols n V E W F m}
    (hτ : ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M,
      ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'], ∀ z ∈ chartFrameDomain t t' c,
        Continuous fun T ↦ chartFrameReading t t' c (τ T).val z)
    (hτσ : ∀ u, τ (R.toRangeClosure u) = σ u) : τ = continuousSymbolExtension h := by
  refine LinearMap.ext fun T ↦ Subtype.ext (funext fun x ↦ funext fun ξ ↦ ?_)
  by_cases hξ : ξ = 0
  · rw [hξ, (mem_continuousSectionHomogeneousCotangentSymbols_iff.1 (τ T).property).1,
      (mem_continuousSectionHomogeneousCotangentSymbols_iff.1
        (continuousSymbolExtension h T).property).1]
  obtain ⟨z, hz, hzξ⟩ := exists_forall_chartFrameReading_eq_preferredReading (V := V) (E := E)
    (W := W) (F := F) hξ
  -- The two readings at `z` are continuous in `T` and agree on the dense range of `R`.
  have h₁ := congrFun (R.denseRange_toRangeClosure.equalizer
    (hτ _ (IsManifold.chart_mem_maximalAtlas x) (trivializationAt V E x) (trivializationAt W F x) z
      hz)
    (continuous_chartFrameReading_continuousSymbolExtension h (chartAt (CoordinateSpace n) x)
      (trivializationAt V E x) (trivializationAt W F x) z)
    (funext fun u ↦ by simp only [Function.comp_apply, hτσ,
      continuousSymbolExtension_toRangeClosure])) T
  rw [hzξ, hzξ] at h₁
  exact (preferredReading (V := V) (W := W) (E := E) (F := F) x).injective h₁

/-- **Estimates of readings pass to the closure.** If the reading of `σ u` at `z` is bounded by
`C ‖R u - k‖` for every `u`, the reading of the extended symbol of `T` at `z` is bounded by
`C ‖T - k‖`. -/
theorem norm_chartFrameReading_continuousSymbolExtension_le
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {z : CoordinateSpace n × CoordinateSpace n} {C : ℝ} {k : H}
    (hC : ∀ u, ‖chartFrameReading t t' c (σ u).val z‖ ≤ C * ‖R u - k‖) (T : R.rangeClosure) :
    ‖chartFrameReading t t' c (continuousSymbolExtension h T).val z‖ ≤ C * ‖(T : H) - k‖ :=
  norm_chartFrameReading_limitSymbol_le h t t' hC T

/-- **Joint continuity of the readings.** The reading of the extended symbol of `T` at a position
over the base sets and a nonzero frequency depends continuously on the element `T` of the closure,
the position and the frequency together. -/
theorem continuousOn_chartFrameReading_continuousSymbolExtension
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] :
    ContinuousOn (fun p : R.rangeClosure × CoordinateSpace n × CoordinateSpace n ↦
      chartFrameReading t t' c (continuousSymbolExtension h p.1).val p.2)
      (univ ×ˢ chartFrameDomain t t' c) := by
  rintro ⟨T₀, z₀⟩ ⟨-, hz₀⟩
  -- Over a compact neighbourhood `Q` of `z₀` the readings are Lipschitz in `T`, uniformly on `Q`.
  obtain ⟨Q, hQ, hz₀Q, hQt⟩ := exists_compact_subset (isOpen_chartFrameDomain t t' c) hz₀
  obtain ⟨C, hC⟩ := h c hc t t' Q hQt hQ
  refine ((continuousOn_prod_of_continuousOn_lipschitzOnWith _ ⟨|C|, abs_nonneg C⟩
    (fun T _ ↦ ?_) fun z hz ↦ ?_).continuousAt (prod_mem_nhds Filter.univ_mem
      (mem_interior_iff_mem_nhds.1 hz₀Q))).continuousWithinAt
  · exact ((mem_continuousSectionHomogeneousCotangentSymbols_iff.1
      (continuousSymbolExtension h T).property).2.2 c hc t t').mono hQt
  · refine LipschitzOnWith.of_dist_le_mul fun T _ T' _ ↦ ?_
    have hle := norm_chartFrameReading_continuousSymbolExtension_le h t t' (k := 0)
      (fun u ↦ by simpa only [sub_zero] using hC u z hz) (T - T')
    rw [map_sub, Submodule.coe_sub, chartFrameReading_sub, sub_zero, Submodule.norm_coe] at hle
    rw [dist_eq_norm, dist_eq_norm]
    exact hle.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))

/-! ### The kernel and the range -/

section Partition

variable [T2Space M] {ι : Type*} [Fintype ι]
  {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
  (T : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
  (T' : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]
  (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
  (hθT : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet)
  {𝒦 : Set H} {C : ℝ}
  (hlow : ∀ u r, 0 < r → (∀ i, ∀ y ∈ tsupport (θ i), ∀ η : CoordinateSpace n, ‖η‖ = 1 →
    ‖chartFrameReading (T i) (T' i) (c i) (σ u).val (y, η)‖ ≤ r) →
      ∃ k ∈ 𝒦, ‖R u - k‖ ≤ C * r)

include hc hθT in
omit [T2Space M] [Fintype ι] in
/-- The readings of the extended symbols at the unit frequencies over the supports of the `θᵢ` are
bounded by one constant times the norm. -/
private theorem exists_forall_norm_chartFrameReading_continuousSymbolExtension_le [Finite ι] :
    ∃ B, 0 ≤ B ∧ ∀ (S : R.rangeClosure) i, ∀ y ∈ tsupport (θ i), ∀ η : CoordinateSpace n,
      ‖η‖ = 1 → ‖chartFrameReading (T i) (T' i) (c i) (continuousSymbolExtension h S).val (y, η)‖ ≤
        B * ‖(S : H)‖ := by
  have := Fintype.ofFinite ι
  choose A hA using fun i ↦ h (c i) (hc i) (T i) (T' i) _
    (tsupport_prod_sphere_subset_chartFrameDomain (hθT i))
    ((θ i).hasCompactSupport.isCompact.prod (isCompact_sphere 0 1))
  refine ⟨∑ i, |A i|, Finset.sum_nonneg fun i _ ↦ abs_nonneg _, fun S i y hy η hη ↦ ?_⟩
  refine (norm_chartFrameReading_continuousSymbolExtension_le h (T i) (T' i) (k := 0) (C := A i)
    (fun u ↦ by simpa using hA i u (y, η) ⟨hy, by simpa using hη⟩) S).trans ?_
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (Finset.single_le_sum (fun i _ ↦ abs_nonneg (A i)) (Finset.mem_univ i))) (norm_nonneg _)

include hc hθT hlow in
omit [T2Space M] [Fintype ι] in
/-- **Elements with small symbol are close to `𝒦`.** Let `cᵢ` be charts with cutoffs `θᵢ`
supported over trivializations `Tᵢ`, `T'ᵢ` of `E`, `F`, and `𝒦` a subset of `H` such that a bound
`r > 0` for the readings of `σ u` at the unit frequencies over the supports of the `θᵢ` gives an
element of `𝒦` at distance at most `C r` from `R u`. Then a bound `r > 0` for the same readings of
the extended symbol of an element `S` of the closure of the range of `R` gives an element of `𝒦`
at distance at most `(1 + |C|) r` from `S`. -/
theorem exists_mem_norm_sub_le_of_forall_norm_chartFrameReading_continuousSymbolExtension_le
    [Finite ι] {S : R.rangeClosure} {r : ℝ} (hr : 0 < r)
    (hS : ∀ i, ∀ y ∈ tsupport (θ i), ∀ η : CoordinateSpace n, ‖η‖ = 1 →
      ‖chartFrameReading (T i) (T' i) (c i) (continuousSymbolExtension h S).val (y, η)‖ ≤ r) :
    ∃ k ∈ 𝒦, ‖(S : H) - k‖ ≤ (1 + |C|) * r := by
  -- The readings over the partition are bounded with a common constant `B`.
  obtain ⟨B, hB, hBS⟩ := exists_forall_norm_chartFrameReading_continuousSymbolExtension_le h hc T T'
    hθT
  set δ := r / (1 + |C| * B)
  have hδ : 0 < δ := by positivity
  obtain ⟨u, hu⟩ := Metric.denseRange_iff.1 R.denseRange_toRangeClosure S δ hδ
  have hu' : ‖(S : H) - R u‖ < δ := by
    rwa [← dist_eq_norm, ← R.coe_toRangeClosure, ← Subtype.dist_eq]
  obtain ⟨k, hk, hkC⟩ := hlow u (r + B * δ) (by positivity) fun i y hy η hη ↦ by
    -- The symbol `σ u` is that of `S` plus that of `R u - S`.
    have h₁ := hBS (R.toRangeClosure u - S) i y hy η hη
    rw [map_sub, continuousSymbolExtension_toRangeClosure, Submodule.coe_sub, Submodule.coe_sub,
      R.coe_toRangeClosure, norm_sub_rev (R u), Bundle.Trivialization.chartFrameReading_sub] at h₁
    calc _ ≤ ‖chartFrameReading (T i) (T' i) (c i) (continuousSymbolExtension h S).val (y, η)‖ +
          ‖chartFrameReading (T i) (T' i) (c i) (σ u).val (y, η) -
            chartFrameReading (T i) (T' i) (c i) (continuousSymbolExtension h S).val (y, η)‖ :=
          norm_le_norm_add_norm_sub' _ _
      _ ≤ r + B * δ := add_le_add (hS i y hy η hη) (h₁.trans (mul_le_mul_of_nonneg_left hu'.le hB))
  refine ⟨k, hk, ?_⟩
  calc ‖(S : H) - k‖ ≤ ‖(S : H) - R u‖ + ‖R u - k‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ + |C| * (r + B * δ) := add_le_add hu'.le (hkC.trans (by gcongr; exact le_abs_self C))
    _ = (1 + |C|) * r := by
        rw [show δ + |C| * (r + B * δ) = (1 + |C| * B) * δ + |C| * r by ring,
          mul_div_cancel₀ _ (by positivity)]
        ring

include hc hθT hlow in
omit [T2Space M] [Fintype ι] in
/-- **Elements with vanishing symbol.** Let `cᵢ` be charts with cutoffs `θᵢ` supported over
trivializations `Tᵢ`, `T'ᵢ` of `E`, `F`, and `𝒦` a closed subset of `H` such that a bound
`r > 0` for the readings of `σ u` at the unit frequencies over the supports of the `θᵢ` gives an
element of `𝒦` at distance at most `C r` from `R u`. Then every element of the closure of the
range of `R` whose extended symbol vanishes lies in `𝒦`. -/
theorem mem_of_continuousSymbolExtension_eq_zero [Finite ι] (h𝒦 : IsClosed 𝒦)
    {S : R.rangeClosure} (hS : continuousSymbolExtension h S = 0) : (S : H) ∈ 𝒦 := by
  rw [← h𝒦.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk, hkS⟩ :=
    exists_mem_norm_sub_le_of_forall_norm_chartFrameReading_continuousSymbolExtension_le h hc T T'
      hθT hlow (S := S) (by positivity : 0 < ε / (2 + |C|)) fun i y _ η _ ↦ by
        rw [hS, Submodule.coe_zero, Bundle.Trivialization.chartFrameReading_zero, norm_zero]
        positivity
  refine ⟨k, hk, ?_⟩
  rw [dist_eq_norm]
  calc ‖(S : H) - k‖ ≤ (1 + |C|) * (ε / (2 + |C|)) := hkS
    _ < (2 + |C|) * (ε / (2 + |C|)) := by gcongr; linarith
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- The readings of a continuous homogeneous symbol at the unit frequencies over a partition of
unity, as a continuous function on a compact space. -/
private def partitionReading : continuousSectionHomogeneousCotangentSymbols n V E W F m →+
    C(Σ i, ↥(tsupport (θ i) ×ˢ sphere (0 : CoordinateSpace n) 1), V →L[ℂ] W) where
  toFun G := ⟨fun z ↦ chartFrameReading (T z.1) (T' z.1) (c z.1) G.val z.2,
    continuous_sigma fun i ↦ (((mem_continuousSectionHomogeneousCotangentSymbols_iff.1
      G.property).2.2 (c i) (hc i) (T i) (T' i)).mono
        (tsupport_prod_sphere_subset_chartFrameDomain (hθT i))).domRestrict⟩
  map_zero' := by
    ext z : 1
    exact Bundle.Trivialization.chartFrameReading_zero _ _ _ _
  map_add' G G' := by
    ext z : 1
    exact chartFrameReading_add _ _ _ _ _ _

omit [FiniteDimensional ℂ W] [T2Space M] [Fintype ι] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The value of `partitionReading` at a point is the reading there. -/
private theorem partitionReading_apply
    (G : continuousSectionHomogeneousCotangentSymbols n V E W F m)
    (z : Σ i, ↥(tsupport (θ i) ×ˢ sphere (0 : CoordinateSpace n) 1)) :
    partitionReading hc T T' hθT G z =
      chartFrameReading (T z.1) (T' z.1) (c z.1) G.val z.2 :=
  rfl

include hc hθ hθT hlow in
/-- **Surjectivity of the extended symbol map.** Let `H` be complete, and let `cᵢ` be charts with
cutoffs `θᵢ` whose pullbacks add up to `1`, supported over trivializations `Tᵢ`, `T'ᵢ` of `E`, `F`.
Suppose that

* a bound `r > 0` for the readings of `σ u` at the unit frequencies over the supports of the `θᵢ`
  gives an element of a subset `𝒦` at distance at most `C r` from `R u`;
* `𝒦` lies in the closure of the range of `R`, and its elements have vanishing extended symbol;
* the readings of every continuous homogeneous symbol at these frequencies are uniform limits of the
  readings of symbols `σ u`.

Then every continuous homogeneous symbol is the extended symbol of an element of the closure of the
range of `R`. -/
theorem continuousSymbolExtension_surjective [CompleteSpace H]
    (h𝒦R : 𝒦 ⊆ (R.rangeClosure : Set H))
    (h𝒦 : ∀ S : R.rangeClosure, (S : H) ∈ 𝒦 → continuousSymbolExtension h S = 0)
    (happrox : ∀ G ∈ continuousSectionHomogeneousCotangentSymbols n V E W F m, ∀ δ > 0, ∃ u,
      ∀ i, ∀ y ∈ tsupport (θ i), ∀ η : CoordinateSpace n, ‖η‖ = 1 →
        dist (chartFrameReading (T i) (T' i) (c i) (σ u).val (y, η))
          (chartFrameReading (T i) (T' i) (c i) G (y, η)) < δ) :
    Function.Surjective (continuousSymbolExtension h) := by
  intro G
  have (i : ι) : CompactSpace ↥(tsupport (θ i) ×ˢ sphere (0 : CoordinateSpace n) 1) :=
    isCompact_iff_compactSpace.1
      ((θ i).hasCompactSupport.isCompact.prod (isCompact_sphere 0 1))
  -- The supremum norm, given explicitly because instance search does not find it in time.
  let : NormedAddCommGroup
      C(Σ i, ↥(tsupport (θ i) ×ˢ sphere (0 : CoordinateSpace n) 1), V →L[ℂ] W) :=
    ContinuousMap.instNormedAddCommGroup
  obtain ⟨B, hB, hBS⟩ := exists_forall_norm_chartFrameReading_continuousSymbolExtension_le h hc T T'
    hθT
  set ρ := partitionReading (m := m) hc T T' hθT
  -- The readings of `G` are limits of those of the `σ u`, hence those of an extended symbol.
  suffices ∃ S, ρ (continuousSymbolExtension h S) = ρ G by
    obtain ⟨S, hS⟩ := this
    have hS' := mem_continuousSectionHomogeneousCotangentSymbols_iff.1
      (continuousSymbolExtension h S).property
    have hG := mem_continuousSectionHomogeneousCotangentSymbols_iff.1 G.property
    exact ⟨S, Subtype.ext (eq_of_forall_chartFrameReading_eq hc T T' hθ hθT hS'.1 hG.1 hS'.2.1
      hG.2.1 fun i y hy η hη ↦ by
        simpa only [ρ, partitionReading_apply] using
          congr($hS ⟨i, (y, η), hy, by simpa using hη⟩))⟩
  refine AddMonoidHom.exists_apply_eq_of_mem_closure_range
    (ρ.comp (continuousSymbolExtension h).toAddMonoidHom)
    (fun S ↦ (ContinuousMap.norm_le _ (by positivity)).2 fun z ↦ by
      rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, partitionReading_apply,
        ← Submodule.norm_coe S]
      exact hBS S z.1 _ z.2.property.1 _ (by simpa using z.2.property.2))
    R.toRangeClosure.toAddMonoidHom (C := C) (fun u ↦ ?_)
    (Metric.mem_closure_range_iff.2 fun δ hδ ↦ ?_)
  · set g := ρ.comp (continuousSymbolExtension h).toAddMonoidHom (R.toRangeClosure.toAddMonoidHom u)
    -- A vanishing reading is lifted by `0`.
    rcases eq_or_ne g 0 with hg | hg
    · exact ⟨0, by rw [map_zero, hg], by rw [norm_zero, hg, norm_zero, mul_zero]⟩
    obtain ⟨k, hk, hkC⟩ := hlow u ‖g‖ (norm_pos_iff.2 hg) fun i y hy η hη ↦ by
      have h₁ := g.norm_coe_le_norm ⟨i, (y, η), hy, by simpa using hη⟩
      simpa only [g, ρ, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
        partitionReading_apply, continuousSymbolExtension_toRangeClosure] using h₁
    have h₂ : continuousSymbolExtension h (R.toRangeClosure u - ⟨k, h𝒦R hk⟩) =
        continuousSymbolExtension h (R.toRangeClosure u) := by
      rw [map_sub, h𝒦 ⟨k, h𝒦R hk⟩ hk, sub_zero]
    have h₃ : ‖((R.toRangeClosure u - ⟨k, h𝒦R hk⟩ : R.rangeClosure) : H)‖ ≤ C * ‖g‖ := by
      rwa [Submodule.coe_sub, R.coe_toRangeClosure]
    exact ⟨R.toRangeClosure u - ⟨k, h𝒦R hk⟩, congrArg ρ h₂, h₃⟩
  · obtain ⟨u, hu⟩ := happrox G G.property δ hδ
    refine ⟨u, (ContinuousMap.dist_lt_iff hδ).2 fun z ↦ ?_⟩
    have h₁ := hu z.1 z.2.val.1 z.2.property.1 z.2.val.2 (by simpa using z.2.property.2)
    rw [dist_comm]
    simpa only [ρ, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, partitionReading_apply,
      continuousSymbolExtension_toRangeClosure] using h₁

end Partition

end TauCeti
