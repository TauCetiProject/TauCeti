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

For complete `E`, countable generation is equivalent to σ-unitality of the C⋆-algebra `K_A(E)` of
module-compact operators, that is, to the existence of a strictly positive element
(`CStarModule.isCountablyGenerated_iff_exists_isStrictlyPositive`).

* From generators to a strictly positive element
  (`CStarModule.IsCountablyGenerated.exists_isStrictlyPositive`): by the factorization theorem
  each generator is `x = ⟪y, y⟫_A • y`, and the operators `θ_{y,y} θ_{y,y}` are positive. A
  positive functional `φ` on `K_A(E)` vanishing on all of them kills `θ_{y,y} T` for every `T` by
  the Cauchy–Schwarz inequality, and `θ_{y,y} θ_{b • y, v} = θ_{b • x, v}`. So `φ` vanishes on the
  rank-one operators `θ_{w,v}` for `w` in the closed span of the `b • x`, which is `E`, and hence
  on their closed span `K_A(E)`. The strictly positive element is then a weighted sum of the
  `θ_{y,y} θ_{y,y}`
  (`TauCeti.CStarAlgebra.exists_isStrictlyPositive_of_forall_apply_eq_zero_imp_eq_zero`).
* From a strictly positive element to generators
  (`CStarModule.isCountablyGenerated_of_exists_isStrictlyPositive`): `K_A(E)` then has a
  sequence `u n` with `u n * k → k` for every `k`, and `u n z → z` for every vector, since
  `z = θ_{w,w} w`. Approximating `u n` within `1 / (n + 1)` by a finite sum
  `Σ θ_{x_i, y_i}`, whose value at `z` is `Σ ⟪y_i, z⟫_A • x_i`, the countably many vectors `x_i`
  generate `E`.

This is the equivalence between countable generation of `E` and σ-unitality of `K_A(E)` in
HilbertModules H4.1, the input to Kasparov stabilization (H4.2).

## Main declarations

* `CStarModule.IsCountablyGenerated`: countable generation of a Hilbert C⋆-module.
* `CStarModule.isCountablyGenerated_iff_exists_isStrictlyPositive`: for complete `E`, countable
  generation is equivalent to `K_A(E)` having a strictly positive element, with the two
  directions `CStarModule.IsCountablyGenerated.exists_isStrictlyPositive` and
  `CStarModule.isCountablyGenerated_of_exists_isStrictlyPositive`.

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

/-- A sequence `u n` in `K_A(E)` with `u n * k → k` for every `k` converges strongly to the
identity: `u n z → z` for every `z`, writing `z = θ_{w,w} w` by the factorization theorem. -/
private theorem tendsto_apply_of_tendsto_mul [CompleteSpace E] {u : ℕ → compactOperatorIdeal A E}
    (hu : ∀ k, Filter.Tendsto (fun n ↦ u n * k) Filter.atTop (nhds k)) (z : E) :
    Filter.Tendsto (fun n ↦ (u n : AdjointableMap A E E) z) Filter.atTop (nhds z) := by
  obtain ⟨w, hw⟩ := (existsUnique_inner_self_smul_eq (A := A) z).exists
  have h₁ := (continuous_subtypeVal.tendsto _).comp (hu (rankOneIdeal w w))
  have hc : Continuous fun T : AdjointableMap A E E ↦ T w :=
    ((toContinuousLinearMapₗᵢ (A := A) (E := E) (F := E)).continuous.clm_apply
      (continuous_const (y := w))).congr fun T ↦ by
        simp [toContinuousLinearMapₗᵢ_apply]
  have h₂ : Filter.Tendsto (fun T : AdjointableMap A E E ↦ T w) (nhds (rankOne A w w))
      (nhds (rankOne A w w w)) :=
    hc.tendsto _
  have h₃ := h₂.comp h₁
  rw [rankOne_apply, hw] at h₃
  refine h₃.congr fun n ↦ ?_
  change ((u n : AdjointableMap A E E) * rankOne A w w) w = _
  rw [mul_def, comp_apply, rankOne_apply, hw]

/-- **Countable generation from σ-unitality.** If the C⋆-algebra `K_A(E)` of module-compact
operators on a complete Hilbert C⋆-module `E` has a strictly positive element, then `E` is
countably generated. -/
theorem isCountablyGenerated_of_exists_isStrictlyPositive [CompleteSpace E]
    (h : ∃ k : compactOperatorIdeal A E, CStarAlgebra.IsStrictlyPositive k) :
    IsCountablyGenerated A E := by
  obtain ⟨u, hu⟩ := CStarAlgebra.exists_isStrictlyPositive_iff_exists_seq_tendsto_mul_right.1 h
  -- approximate each `u n` by a finite sum of rank-one operators
  have happrox (n : ℕ) := mem_compactOperator_iff_forall_exists_sum.1
    (mem_compactOperatorIdeal.1 (u n).property) (1 / ((n : ℝ) + 1)) (by positivity)
  choose m x y hxy using happrox
  refine ⟨⋃ n, Set.range (x n), Set.countable_iUnion fun n ↦ Set.countable_range _,
    dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun z ↦ ?_)⟩
  set F : ℕ → AdjointableMap A E E := fun n ↦ ∑ i, rankOne A (x n i) (y n i)
  have hF (n : ℕ) : F n z ∈ Submodule.span ℂ
      {z | ∃ a : A, ∃ x' ∈ ⋃ n, Set.range (x n), a • x' = z} := by
    rw [← toContinuousLinearMap_apply, toContinuousLinearMap_sum, FunLike.coe_sum,
      Finset.sum_apply]
    simp only [toContinuousLinearMap_apply, rankOne_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span
      ⟨_, x n i, Set.mem_iUnion.2 ⟨n, i, rfl⟩, rfl⟩
  have hu' := tendsto_apply_of_tendsto_mul hu z
  -- and `‖F n z - u n z‖ ≤ ‖z‖ / (n + 1)`
  have hFu : Filter.Tendsto (fun n ↦ F n z - (u n : AdjointableMap A E E) z) Filter.atTop
      (nhds 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖z‖)
    calc ‖F n z - (u n : AdjointableMap A E E) z‖
        = ‖(F n - (u n : AdjointableMap A E E)) z‖ := by
          congr 1
      _ ≤ ‖F n - (u n : AdjointableMap A E E)‖ * ‖z‖ := le_opNorm _ _
      _ ≤ ((n : ℝ) + 1)⁻¹ * ‖z‖ := by
          gcongr
          rw [norm_sub_rev, ← one_div]
          exact (hxy n).le
  have hFz := (hFu.add hu').congr fun n ↦ sub_add_cancel _ _
  rw [zero_add] at hFz
  exact mem_closure_of_tendsto hFz (Filter.Eventually.of_forall hF)

/-- **Countable generation and σ-unitality.** A complete Hilbert C⋆-module `E` is countably
generated if and only if the C⋆-algebra `K_A(E)` of module-compact operators is σ-unital, that is,
has a strictly positive element. -/
theorem isCountablyGenerated_iff_exists_isStrictlyPositive [CompleteSpace E] :
    IsCountablyGenerated A E ↔
      ∃ k : compactOperatorIdeal A E, CStarAlgebra.IsStrictlyPositive k :=
  ⟨IsCountablyGenerated.exists_isStrictlyPositive,
    isCountablyGenerated_of_exists_isStrictlyPositive⟩

end CStarModule
