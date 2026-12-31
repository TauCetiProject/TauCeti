/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import TauCeti.Analysis.CStarAlgebra.Ideal
public import TauCeti.Analysis.CStarAlgebra.Trace.Domain
public import TauCeti.Analysis.Normed.Operator.Compact.Calkin
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.CStarAlgebra.PedersenIdeal.CompactOperator
import TauCeti.Analysis.CStarAlgebra.Trace.Density
import TauCeti.Analysis.InnerProductSpace.Gram.Factor

/-!
# The canonical trace on bounded and on compact operators

Let `H` be a complex Hilbert space. The canonical trace `Tr T = ∑ᵢ ⟪bᵢ, T bᵢ⟫ ∈ [0, ∞]` of a
positive operator (`ContinuousLinearMap.positiveTrace`) is a faithful lower semicontinuous trace on
the C⋆-algebra `B(H)` in Dixmier's sense (`TauCeti.isTrace_positiveTrace`,
`TauCeti.isFaithful_positiveTrace`, `TauCeti.lowerSemicontinuousOn_positiveTrace`). Its domain
ideals are the classical ones: `𝔫_Tr` consists of the Hilbert–Schmidt operators
(`TauCeti.mem_sqIntegrable_positiveTrace_iff`), `𝔪_Tr` is the trace class
(`TauCeti.domain_positiveTrace`), and the linear extension of `Tr` to `𝔪_Tr` is the trace
`ContinuousLinearMap.trace` of trace-class operators (`TauCeti.linearMap_positiveTrace`).

Restricted to the C⋆-algebra `K(H)` of compact operators, `Tr` has the same properties, with the
same domain ideals, as trace-class and Hilbert–Schmidt operators are compact. It is moreover
densely defined there, since the finite-rank operators are dense in `K(H)`
(`TauCeti.isDenselyDefined_positiveTrace_compactOperatorIdeal`), hence semifinite
(`TauCeti.isSemifinite_positiveTrace_compactOperatorIdeal`). On `B(H)` it is densely
defined iff `H` is finite-dimensional (`TauCeti.isDenselyDefined_positiveTrace_iff`).

Additivity, homogeneity and the trace identity are properties of the positive trace. Lower
semicontinuity holds because on positive operators `Tr` is the trace norm, a sum of continuous
functions. A trace-class operator `T` lies in `𝔪_Tr` because `T = W |T|` with `W` bounded and
`|T| = √(T† T)` positive of finite trace.

## Main results

* `TauCeti.isTrace_positiveTrace`, `TauCeti.isFaithful_positiveTrace`,
  `TauCeti.lowerSemicontinuousOn_positiveTrace`: `Tr` is a faithful lower semicontinuous trace on
  `B(H)`.
* `TauCeti.mem_sqIntegrable_positiveTrace_iff`, `TauCeti.domain_positiveTrace`,
  `TauCeti.linearMap_positiveTrace`: `𝔫_Tr`, `𝔪_Tr` and the linear extension.
* `TauCeti.isDenselyDefined_positiveTrace_iff`: `Tr` on `B(H)` is densely defined iff `H` is
  finite-dimensional.
* `TauCeti.isTrace_positiveTrace_compactOperatorIdeal`,
  `TauCeti.isFaithful_positiveTrace_compactOperatorIdeal`,
  `TauCeti.lowerSemicontinuousOn_positiveTrace_compactOperatorIdeal`,
  `TauCeti.isDenselyDefined_positiveTrace_compactOperatorIdeal`,
  `TauCeti.isSemifinite_positiveTrace_compactOperatorIdeal`: the canonical trace on `K(H)`.
* `TauCeti.mem_sqIntegrable_positiveTrace_compactOperatorIdeal_iff`,
  `TauCeti.mem_domain_positiveTrace_compactOperatorIdeal_iff`: its domain ideals.

## References

* Jacques Dixmier, *Traces sur les C*-algèbres*, Ann. Inst. Fourier (Grenoble) 13 (1963),
  219–262.
* B. Simon, *Trace Ideals and Their Applications*, second edition, Mathematical Surveys and
  Monographs 120, American Mathematical Society, 2005, Chapter 2.
-/

public section

open scoped ENNReal NNReal
open ContinuousLinearMap TauCeti.OperatorIdealFamily

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Bounded operators -/

/-- **The canonical trace on `B(H)`** is a trace in Dixmier's sense. -/
theorem isTrace_positiveTrace : IsTrace (positiveTrace : (H →L[ℂ] H) → ℝ≥0∞) where
  map_add_of_nonneg _ _ hS hT :=
    (nonneg_iff_isPositive.1 hS).positiveTrace_add (nonneg_iff_isPositive.1 hT)
  map_nnreal_smul_of_nonneg c T _ := by
    simpa using positiveTrace_smul c T
  map_star_mul_self T := T.positiveTrace_adjoint_comp_self_eq_positiveTrace_self_comp_adjoint

/-- The canonical trace on `B(H)` is faithful. -/
theorem isFaithful_positiveTrace : IsFaithful (positiveTrace : (H →L[ℂ] H) → ℝ≥0∞) :=
  isFaithful_iff.2 fun _ hT h ↦ (nonneg_iff_isPositive.1 hT).positiveTrace_eq_zero_iff.1 h

/-- The canonical trace on `B(H)` is lower semicontinuous on the positive cone for the norm
topology. -/
theorem lowerSemicontinuousOn_positiveTrace :
    LowerSemicontinuousOn (positiveTrace : (H →L[ℂ] H) → ℝ≥0∞) {T | 0 ≤ T} :=
  fun T hT ↦ (lowerSemicontinuous_nuclearENorm.lowerSemicontinuousWithinAt _ T)
    |>.congr_of_eventuallyEq hT <| eventually_mem_nhdsWithin.mono fun _ hS ↦
      (nonneg_iff_isPositive.1 hS).positiveTrace_eq_nuclearENorm.symm

/-- The square-integrable elements of the canonical trace on `B(H)` are the Hilbert–Schmidt
operators. -/
theorem mem_sqIntegrable_positiveTrace_iff {T : H →L[ℂ] H} :
    T ∈ sqIntegrable (positiveTrace : (H →L[ℂ] H) → ℝ≥0∞) ↔
      T ∈ ((hilbertSchmidt ℂ).operatorGauge H H).finiteSubmodule := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ H
  rw [mem_sqIntegrable, mem_finiteSubmodule_hilbertSchmidt_iff T b, lt_top_iff_ne_top,
    ← positiveTrace_adjoint_comp_self T b, star_eq_adjoint, mul_def]

/-- A positive operator of finite canonical trace is trace class. -/
private theorem mem_traceClass_of_mem_finitePart {T : H →L[ℂ] H}
    (hT : T ∈ finitePart (positiveTrace : (H →L[ℂ] H) → ℝ≥0∞)) :
    T ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  rw [mem_finitePart] at hT
  exact (nonneg_iff_isPositive.1 hT.1).mem_traceClass_iff_positiveTrace_ne_top.2 hT.2.ne

/-- The domain of the canonical trace on `B(H)` is the trace class. -/
@[simp]
theorem domain_positiveTrace : domain (positiveTrace : (H →L[ℂ] H) → ℝ≥0∞) =
    ((traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  refine le_antisymm ?_ fun T hT ↦ ?_
  · rw [domain_def, Submodule.span_le]
    exact fun _ ↦ mem_traceClass_of_mem_finitePart
  · -- `T = W |T|` with `W` bounded, and `|T|` is positive of finite trace.
    obtain ⟨W, -, -, hW, -⟩ := exists_contraction_of_gram_eq
      (A := T.modulus) (T := T) (by rw [adjoint_modulus, modulus_comp_modulus])
    rw [← hW]
    refine isTrace_positiveTrace.mul_mem_domain_left W (finitePart_subset_domain ?_)
    exact mem_finitePart.2 ⟨nonneg_iff_isPositive.2 T.isPositive_modulus,
      lt_top_iff_ne_top.2 (T.mem_traceClass_iff_positiveTrace_modulus_ne_top.1 hT)⟩

/-- The linear extension of the canonical trace to its domain, the trace class, is the trace of
trace-class operators. -/
theorem linearMap_positiveTrace
    (T : domain (positiveTrace : (H →L[ℂ] H) → ℝ≥0∞)) :
    isTrace_positiveTrace.linearMap T = (T : H →L[ℂ] H).trace := by
  have hmem (S : domain (positiveTrace : (H →L[ℂ] H) → ℝ≥0∞)) :
      (S : H →L[ℂ] H) ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    domain_positiveTrace (H := H) ▸ S.property
  let f : domain (positiveTrace : (H →L[ℂ] H) → ℝ≥0∞) →ₗ[ℂ] ℂ :=
    { toFun S := (S : H →L[ℂ] H).trace
      map_add' S S' := trace_add (hmem S) (hmem S')
      map_smul' c S := trace_smul c (S : H →L[ℂ] H) }
  have hf : f = isTrace_positiveTrace.linearMap := isTrace_positiveTrace.eq_linearMap
    fun S hS ↦ (nonneg_iff_isPositive.1 (mem_finitePart.1 hS).1).trace_eq_toReal_positiveTrace
  exact (LinearMap.congr_fun hf T).symm

/-- The canonical trace on `B(H)` is densely defined iff `H` is finite-dimensional: its domain
consists of compact operators, and the identity of an infinite-dimensional space is not a norm limit
of these. -/
theorem isDenselyDefined_positiveTrace_iff :
    IsDenselyDefined (positiveTrace : (H →L[ℂ] H) → ℝ≥0∞) ↔ FiniteDimensional ℂ H := by
  rw [isTrace_positiveTrace.isDenselyDefined_iff_dense_domain, domain_positiveTrace]
  refine ⟨fun h ↦ ?_, fun _ ↦ dense_univ.mono fun T _ ↦ mem_finiteSubmodule_traceClass_of_rank_le
    (Module.finrank_eq_rank ℂ (T : H →ₗ[ℂ] H).range).ge⟩
  have hcl : closure (((traceClass ℂ).operatorGauge H H).finiteSubmodule : Set (H →L[ℂ] H)) ⊆
      compactOperatorIdeal ℂ H :=
    closure_minimal (fun _ hT ↦ mem_compactOperatorIdeal.2 <|
      isCompactOperator_of_mem_finiteSubmodule_traceClass hT)
      isClosed_compactOperatorIdeal
  exact isCompactOperator_id_iff_finiteDimensional.1 <|
    mem_compactOperatorIdeal.1 (hcl (h (ContinuousLinearMap.id ℂ H)))

/-! ### Compact operators -/

/-- **The canonical trace on `K(H)`**, the restriction of the one on `B(H)`, is a trace. -/
theorem isTrace_positiveTrace_compactOperatorIdeal :
    IsTrace (positiveTrace ∘ (compactOperatorIdeal ℂ H).starAlgHom) :=
  isTrace_positiveTrace.comp _

/-- The canonical trace on `K(H)` is faithful. -/
theorem isFaithful_positiveTrace_compactOperatorIdeal :
    IsFaithful (positiveTrace ∘ (compactOperatorIdeal ℂ H).starAlgHom) :=
  isFaithful_positiveTrace.comp (compactOperatorIdeal ℂ H).starAlgHom_injective

/-- The canonical trace on `K(H)` is lower semicontinuous on the positive cone. -/
theorem lowerSemicontinuousOn_positiveTrace_compactOperatorIdeal :
    LowerSemicontinuousOn (positiveTrace ∘ (compactOperatorIdeal ℂ H).starAlgHom) {T | 0 ≤ T} := by
  rw [TwoSidedIdeal.coe_starAlgHom]
  exact lowerSemicontinuousOn_positiveTrace.comp continuous_subtypeVal.continuousOn fun _ hT ↦ hT

/-- The square-integrable elements of the canonical trace on `K(H)` are the Hilbert–Schmidt
operators. -/
theorem mem_sqIntegrable_positiveTrace_compactOperatorIdeal_iff {T : compactOperatorIdeal ℂ H} :
    T ∈ sqIntegrable (positiveTrace ∘ (compactOperatorIdeal ℂ H).starAlgHom) ↔
      (T : H →L[ℂ] H) ∈ ((hilbertSchmidt ℂ).operatorGauge H H).finiteSubmodule := by
  rw [← mem_sqIntegrable_positiveTrace_iff, mem_sqIntegrable, mem_sqIntegrable]
  simp

/-- The domain of the canonical trace on `K(H)` is the trace class. -/
theorem mem_domain_positiveTrace_compactOperatorIdeal_iff {T : compactOperatorIdeal ℂ H} :
    T ∈ domain (positiveTrace ∘ (compactOperatorIdeal ℂ H).starAlgHom) ↔
      (T : H →L[ℂ] H) ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  -- The inclusion, as a linear map. The algebraic operations of the ideal are those of `B(H)` by
  -- definition.
  let L : compactOperatorIdeal ℂ H →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun S := S, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hmem {S : compactOperatorIdeal ℂ H} :
      S ∈ finitePart (positiveTrace ∘ (compactOperatorIdeal ℂ H).starAlgHom) ↔
        L S ∈ finitePart positiveTrace := by
    simp only [mem_finitePart, Function.comp_apply, TwoSidedIdeal.starAlgHom_apply]
    rfl
  -- Both domains are spanned by the positive operators of finite trace, which are compact.
  have himage : L '' finitePart (positiveTrace ∘ (compactOperatorIdeal ℂ H).starAlgHom) =
      finitePart positiveTrace := by
    refine Set.Subset.antisymm (Set.image_subset_iff.2 fun _ ↦ hmem.1) fun S hS ↦ ?_
    have hS' := isCompactOperator_of_mem_finiteSubmodule_traceClass
      (mem_traceClass_of_mem_finitePart hS)
    exact ⟨⟨S, mem_compactOperatorIdeal.2 hS'⟩, hmem.2 hS, rfl⟩
  rw [← domain_positiveTrace, domain_def, domain_def, ← himage, Submodule.span_image]
  exact (Subtype.val_injective.mem_set_image (f := L)).symm

/-- The canonical trace on `K(H)` is densely defined: it is finite on the positive finite-rank
operators, which are dense. -/
theorem isDenselyDefined_positiveTrace_compactOperatorIdeal :
    IsDenselyDefined (positiveTrace ∘ (compactOperatorIdeal ℂ H).starAlgHom) := by
  refine isTrace_positiveTrace_compactOperatorIdeal.isDenselyDefined_iff_dense_domain.2 <|
    dense_pedersenIdeal.mono fun T hT ↦ ?_
  rw [SetLike.mem_coe, mem_pedersenIdeal_compactOperatorIdeal_iff] at hT
  have : FiniteDimensional ℂ ((T : H →L[ℂ] H) : H →ₗ[ℂ] H).range := .of_fg hT.fg_range
  exact mem_domain_positiveTrace_compactOperatorIdeal_iff.2 <|
    mem_finiteSubmodule_traceClass_of_rank_le
      (Module.finrank_eq_rank ℂ ((T : H →L[ℂ] H) : H →ₗ[ℂ] H).range).ge

/-- The canonical trace on `K(H)` is semifinite. -/
theorem isSemifinite_positiveTrace_compactOperatorIdeal :
    IsSemifinite (positiveTrace ∘ (compactOperatorIdeal ℂ H).starAlgHom) :=
  isTrace_positiveTrace_compactOperatorIdeal.isSemifinite_of_isDenselyDefined
    lowerSemicontinuousOn_positiveTrace_compactOperatorIdeal
    isDenselyDefined_positiveTrace_compactOperatorIdeal

end TauCeti
