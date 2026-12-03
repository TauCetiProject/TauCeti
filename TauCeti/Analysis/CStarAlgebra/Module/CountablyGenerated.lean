/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.StrictlyPositive
public import TauCeti.Analysis.CStarAlgebra.Ideal
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.Factorization
import TauCeti.Analysis.CStarAlgebra.PositiveLinearFunctional.Basic

/-!
# Countably generated Hilbert C⋆-modules

A Hilbert C⋆-module `E` over `A` is *countably generated* (`CStarModule.IsCountablyGenerated`)
when some countable subset `s ⊆ E` generates it after multiplication by coefficients, complex
linear span and norm closure: the complex span of the vectors `a • x`, `a : A`, `x ∈ s`, is dense
in `E`. For a right Hilbert `B`-module, written `CStarModule Bᵐᵒᵖ E`, the vectors `a • x` are the
products `x b`.

The module-compact operators `K_A(E)` of a complete countably generated module form a σ-unital
C⋆-algebra: they have a strictly positive element
(`CStarModule.IsCountablyGenerated.exists_isStrictlyPositive`). By the factorization theorem each
generator is `x = ⟪y, y⟫_A • y`, and the operators `θ_{y,y} θ_{y,y}` are positive. A positive
functional `φ` on `K_A(E)` vanishing on all of them kills `θ_{y,y} T` for every `T` by the
Cauchy–Schwarz inequality, and `θ_{y,y} θ_{b • y, v} = θ_{b • x, v}`. So `φ` vanishes on the
rank-one operators `θ_{w,v}` for `w` in the closed span of the `b • x`, which is `E`, and hence on
their closed span `K_A(E)`. The strictly positive element is then a weighted sum of the
`θ_{y,y} θ_{y,y}`
(`TauCeti.CStarAlgebra.exists_isStrictlyPositive_of_forall_apply_eq_zero_imp_eq_zero`).

This is the first half of the equivalence between countable generation of `E` and σ-unitality of
`K_A(E)` in HilbertModules H4.1, the input to Kasparov stabilization (H4.2).

## Main declarations

* `CStarModule.IsCountablyGenerated`: countable generation of a Hilbert C⋆-module.
* `CStarModule.IsCountablyGenerated.exists_isStrictlyPositive`: `K_A(E)` has a strictly positive
  element when `E` is complete and countably generated.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 5.
-/

public section

noncomputable section

open TauCeti TauCeti.AdjointableMap
open scoped ComplexOrder

namespace CStarModule

variable (A E : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- A Hilbert C⋆-module `E` over `A` is *countably generated* when some countable subset `s`
generates it after multiplication by coefficients, complex linear span and norm closure: the
complex span of the vectors `a • x`, `a : A`, `x ∈ s`, is dense in `E`. -/
def IsCountablyGenerated : Prop :=
  ∃ s : Set E, s.Countable ∧
    Dense (Submodule.span ℂ {z | ∃ a : A, ∃ x ∈ s, a • x = z} : Set E)

variable {A E}

/-- The rank-one operator `θ_{w,v}` as an element of the C⋆-algebra `K_A(E)`. -/
private def rankOneIdeal (w v : E) : compactOperatorIdeal A E :=
  ⟨rankOne A w v, mem_compactOperatorIdeal.2 (rankOne_mem_compactOperator w v)⟩

/-- For fixed `v`, `w ↦ θ_{w,v}` as a continuous linear map into `K_A(E)`. -/
private def rankOneIdealLeft [CompleteSpace E] (v : E) : E →L[ℂ] compactOperatorIdeal A E :=
  LinearMap.mkContinuous
    { toFun w := rankOneIdeal w v
      map_add' w w' := Subtype.ext (rankOne_add_left w w' v)
      map_smul' c w := Subtype.ext (rankOne_smul_left c w v) }
    ‖v‖ fun w ↦ (norm_rankOne_le w v).trans_eq (mul_comm _ _)

private theorem rankOneIdealLeft_apply [CompleteSpace E] (v w : E) :
    rankOneIdealLeft (A := A) v w = rankOneIdeal w v :=
  (rfl)

/-- An element of the span of the rank-one operators lies in `K_A(E)`. -/
private theorem mem_of_mem_span {S : AdjointableMap A E E}
    (hS : S ∈ Submodule.span ℂ {T | ∃ (x : E) (y : E), rankOne A x y = T}) :
    S ∈ compactOperatorIdeal A E := by
  rw [mem_compactOperatorIdeal, compactOperator_def]
  exact Submodule.le_topologicalClosure _ hS

/-- A positive functional on `K_A(E)` vanishing on every rank-one operator is zero. -/
private theorem eq_zero_of_forall_rankOneIdeal [CompleteSpace E]
    (φ : compactOperatorIdeal A E →P[ℂ] ℂ) (hrank : ∀ w v : E, φ (rankOneIdeal w v) = 0) :
    φ = 0 := by
  -- hence on the span of the rank-one operators
  have hspan (S : AdjointableMap A E E)
      (hS : S ∈ Submodule.span ℂ {T | ∃ (x : E) (y : E), rankOne A x y = T}) :
      ∀ hS' : S ∈ compactOperatorIdeal A E, φ ⟨S, hS'⟩ = 0 := by
    induction hS using Submodule.span_induction with
    | mem S hS =>
      obtain ⟨w, v, rfl⟩ := hS
      exact fun _ ↦ hrank w v
    | zero =>
      intro h
      convert hrank (0 : E) 0 using 2
      exact Subtype.ext (rankOne_zero_left 0).symm
    | add S S' hS hS' ihS ihS' =>
      intro h
      have h₁ : φ (⟨S, mem_of_mem_span hS⟩ + ⟨S', mem_of_mem_span hS'⟩) = 0 := by
        rw [map_add, ihS, ihS', add_zero]
      convert h₁ using 2
    | smul c S hS ih =>
      intro h
      have h₁ : φ (c • ⟨S, mem_of_mem_span hS⟩) = 0 := by
        rw [map_smul, ih, smul_zero]
      convert h₁ using 2
  -- and finally on every module-compact operator, by density of the span
  refine PositiveContinuousLinearMap.ext fun T ↦ ?_
  have hT : (T : AdjointableMap A E E) ∈
      closure (Submodule.span ℂ {T | ∃ (x : E) (y : E), rankOne A x y = T} : Set _) := by
    rw [← Submodule.topologicalClosure_coe, ← compactOperator_def]
    exact mem_compactOperatorIdeal.1 T.property
  obtain ⟨S, hS, hST⟩ := mem_closure_iff_seq_limit.1 hT
  have hSI (n : ℕ) : S n ∈ compactOperatorIdeal A E := mem_of_mem_span (hS n)
  have hlim : Filter.Tendsto (fun n ↦ (⟨S n, hSI n⟩ : compactOperatorIdeal A E))
      Filter.atTop (nhds T) :=
    tendsto_subtype_rng.2 hST
  exact (isClosed_eq (map_continuous φ) continuous_const).mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun n ↦ hspan (S n) (hS n) (hSI n))

/-- **`K_A(E)` is σ-unital for countably generated `E`.** If a complete Hilbert C⋆-module `E` is
countably generated, the C⋆-algebra `K_A(E)` of module-compact operators has a strictly positive
element. -/
theorem IsCountablyGenerated.exists_isStrictlyPositive [CompleteSpace E]
    (h : IsCountablyGenerated A E) :
    ∃ k : compactOperatorIdeal A E, CStarAlgebra.IsStrictlyPositive k := by
  obtain ⟨s, hs, hdense⟩ := h
  have := hs.to_subtype
  choose y hy using fun x : s ↦ (existsUnique_inner_self_smul_eq (A := A) (x : E)).exists
  refine CStarAlgebra.exists_isStrictlyPositive_of_forall_apply_eq_zero_imp_eq_zero
    (b := fun x : s ↦ rankOneIdeal (y x) (y x) * rankOneIdeal (y x) (y x))
    (fun x ↦ ?_) fun φ hφ ↦ ?_
  · have hst : star (rankOneIdeal (A := A) (y x) (y x)) = rankOneIdeal (y x) (y x) :=
      Subtype.ext (star_rankOne _ _)
    simpa [hst] using star_mul_self_nonneg (rankOneIdeal (A := A) (y x) (y x))
  -- `φ` kills `θ_{y,y} T`, by Cauchy–Schwarz
  have hmul (x : s) (T : compactOperatorIdeal A E) : φ (rankOneIdeal (y x) (y x) * T) = 0 := by
    refine PositiveLinearMap.map_mul_eq_zero_of_map_mul_star_eq_zero φ ?_ T
    rw [show star (rankOneIdeal (A := A) (y x) (y x)) = rankOneIdeal (y x) (y x) from
      Subtype.ext (star_rankOne _ _)]
    exact hφ x
  -- `φ` kills `θ_{b • x, v}` for every coefficient `b` and generator `x`
  have hgen (x : s) (b : A) (v : E) : φ (rankOneIdeal (b • (x : E)) v) = 0 := by
    have hθ : rankOneIdeal (A := A) (y x) (y x) * rankOneIdeal (b • y x) v =
        rankOneIdeal (b • (x : E)) v := by
      refine Subtype.ext ?_
      change rankOne A (y x) (y x) * rankOne A (b • y x) v = rankOne A (b • (x : E)) v
      rw [rankOne_mul_rankOne, inner_op_smul_right, (semigroupAction A E).mul_smul, hy x]
    rw [← hθ]
    exact hmul x _
  -- hence `φ` kills every rank-one operator, by density of the generated span
  have hrank (w v : E) : φ (rankOneIdeal w v) = 0 := by
    have hext : φ.toContinuousLinearMap.comp (rankOneIdealLeft v) = 0 :=
      ContinuousLinearMap.ext_on hdense fun z hz ↦ by
        obtain ⟨b, x, hx, rfl⟩ := hz
        simpa [rankOneIdealLeft_apply] using hgen ⟨x, hx⟩ b v
    simpa [rankOneIdealLeft_apply] using DFunLike.congr_fun hext w
  exact eq_zero_of_forall_rankOneIdeal φ hrank

end CStarModule
