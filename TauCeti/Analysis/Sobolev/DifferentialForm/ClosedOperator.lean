/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.Zero
public import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Closed exterior derivatives on Lᵖ forms

The maximal differential `TauCeti.weakExtDerivPMap` has the distributional graph specified
by `TauCeti.HasWeakExtDerivOn`. Its restriction `TauCeti.weakExtDerivPMap₀` has the graph
obtained by closing the graph on test forms. Both are closed for all exponents from one
through infinity and densely defined for finite exponents. Each has range in the kernel
of the next differential, giving the two de Rham complexes at exponent two.

As in `TauCeti.weakGradientPMap`, `LinearMap.domainOperator` realizes each graph space
as the domain of a partial map. This keeps the ambient Lᵖ topology separate from the
graph norm used for completeness.

## References

* Arnold, Falk and Winther, *Finite element exterior calculus, homological techniques,
  and applications*, Acta Numerica 15 (2006), §2.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace TestFunction
open scoped Distributions ENNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {Ω : Opens V}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

section Maximal

variable [IsFiniteMeasureOnCompacts μ]

private theorem WpForm.value_injective :
    Function.Injective (WpForm.value (μ := μ) (Ω := Ω) (p := p) (k := k)).toLinearMap :=
  fun _ _ h ↦ WpForm.ext h

variable (μ Ω p k) in
/-- The maximal exterior derivative on Lᵖ forms, with no boundary condition. -/
def weakExtDerivPMap :
    Lp (Covector V k) p (μ.restrict Ω) →ₗ.[ℝ] Lp (Covector V (k + 1)) p (μ.restrict Ω) :=
  WpForm.value.toLinearMap.domainOperator WpForm.extDeriv.toLinearMap
    WpForm.value_injective

/-- The graph consists exactly of weak exterior derivative pairs. -/
theorem mem_graph_weakExtDerivPMap_iff
    {x : Lp (Covector V k) p (μ.restrict Ω) × Lp (Covector V (k + 1)) p (μ.restrict Ω)} :
    x ∈ (weakExtDerivPMap μ Ω p k).graph ↔ HasWeakExtDerivOn μ Ω x.1 x.2 := by
  rw [weakExtDerivPMap, LinearMap.mem_graph_domainOperator_iff]
  simp only [ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨u, hu, hd⟩
    rw [← hu, ← hd]
    exact WpForm.hasWeakExtDerivOn u
  · exact fun h ↦ ⟨WpForm.mk _ _ h, WpForm.value_mk _ _ h, WpForm.extDeriv_mk _ _ h⟩

/-- The maximal domain consists of the values of Sobolev forms. -/
theorem mem_domain_weakExtDerivPMap_iff {f : Lp (Covector V k) p (μ.restrict Ω)} :
    f ∈ (weakExtDerivPMap μ Ω p k).domain ↔ ∃ u : WpForm μ Ω p k, WpForm.value u = f := by
  rw [weakExtDerivPMap, LinearMap.mem_domain_domainOperator_iff]
  simp only [ContinuousLinearMap.coe_coe]

@[simp]
theorem value_mem_domain_weakExtDerivPMap (u : WpForm μ Ω p k) :
    WpForm.value u ∈ (weakExtDerivPMap μ Ω p k).domain :=
  mem_domain_weakExtDerivPMap_iff.mpr ⟨u, rfl⟩

/-- Evaluation on a Sobolev representative gives its weak exterior derivative. -/
@[simp]
theorem weakExtDerivPMap_apply_value (u : WpForm μ Ω p k)
    (h : WpForm.value u ∈ (weakExtDerivPMap μ Ω p k).domain) :
    weakExtDerivPMap μ Ω p k ⟨WpForm.value u, h⟩ = WpForm.extDeriv u := by
  rw [weakExtDerivPMap] at *
  exact LinearMap.domainOperator_apply _ _ _ (x := u) rfl

/-- The maximal exterior derivative is closed, including at infinity. -/
theorem isClosed_weakExtDerivPMap : (weakExtDerivPMap μ Ω p k).IsClosed := by
  rw [weakExtDerivPMap]
  exact ContinuousLinearMap.isClosed_domainOperator_of_norm_le (C := 1) fun u ↦ by
    simpa only [one_mul] using WpForm.norm_le_norm_value_add_norm_extDeriv u

/-- Every weak exterior derivative belongs to the next maximal domain and is closed there. -/
theorem range_weakExtDerivPMap_le_ker :
    (weakExtDerivPMap μ Ω p k).toFun.range ≤ (weakExtDerivPMap μ Ω p (k + 1)).ker := by
  intro w hw
  obtain ⟨f, hf⟩ := LinearPMap.mem_range_iff.mp hw
  rw [LinearPMap.mem_ker_iff_mem_graph, mem_graph_weakExtDerivPMap_iff]
  exact (mem_graph_weakExtDerivPMap_iff.mp hf).hasWeakExtDerivOn_deriv_zero.congr_ae_deriv
    (Lp.coeFn_zero _ _ _).symm

end Maximal

variable [μ.IsAddHaarMeasure]

private theorem WpForm0.value_injective :
    Function.Injective
      (WpForm.value ∘L (wpForm0Submodule μ Ω p k).toSubmodule.subtypeL) :=
  WpForm.value_injective.comp Subtype.val_injective

variable (μ Ω p k) in
/-- The minimal exterior derivative on Lᵖ forms, with zero boundary values. -/
def weakExtDerivPMap₀ :
    Lp (Covector V k) p (μ.restrict Ω) →ₗ.[ℝ] Lp (Covector V (k + 1)) p (μ.restrict Ω) :=
  let i := (wpForm0Submodule μ Ω p k).toSubmodule.subtypeL
  (WpForm.value ∘L i).toLinearMap.domainOperator (WpForm.extDeriv ∘L i).toLinearMap
    WpForm0.value_injective

/-- The minimal graph consists of the jets of zero-boundary forms. -/
theorem mem_graph_weakExtDerivPMap₀_iff
    {x : Lp (Covector V k) p (μ.restrict Ω) × Lp (Covector V (k + 1)) p (μ.restrict Ω)} :
    x ∈ (weakExtDerivPMap₀ μ Ω p k).graph ↔
      ∃ u : WpForm0 μ Ω p k, WpForm.value u = x.1 ∧ WpForm.extDeriv u = x.2 := by
  unfold weakExtDerivPMap₀
  rw [LinearMap.mem_graph_domainOperator_iff]
  simp only [ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]

/-- The minimal domain consists of the values of zero-boundary Sobolev forms. -/
theorem mem_domain_weakExtDerivPMap₀_iff {f : Lp (Covector V k) p (μ.restrict Ω)} :
    f ∈ (weakExtDerivPMap₀ μ Ω p k).domain ↔ ∃ u : WpForm0 μ Ω p k, WpForm.value u = f := by
  unfold weakExtDerivPMap₀
  rw [LinearMap.mem_domain_domainOperator_iff]
  simp only [ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]

@[simp]
theorem value_mem_domain_weakExtDerivPMap₀ (u : WpForm0 μ Ω p k) :
    WpForm.value u ∈ (weakExtDerivPMap₀ μ Ω p k).domain :=
  mem_domain_weakExtDerivPMap₀_iff.mpr ⟨u, rfl⟩

/-- Evaluation on a zero-boundary form gives its weak exterior derivative. -/
@[simp]
theorem weakExtDerivPMap₀_apply_value (u : WpForm0 μ Ω p k)
    (h : WpForm.value u ∈ (weakExtDerivPMap₀ μ Ω p k).domain) :
    weakExtDerivPMap₀ μ Ω p k ⟨WpForm.value u, h⟩ = WpForm.extDeriv u := by
  unfold weakExtDerivPMap₀ at *
  exact LinearMap.domainOperator_apply _ _ _ (x := u) rfl

/-- The minimal differential is a restriction of the maximal differential. -/
theorem weakExtDerivPMap₀_le : weakExtDerivPMap₀ μ Ω p k ≤ weakExtDerivPMap μ Ω p k := by
  apply LinearPMap.le_of_le_graph
  intro x hx
  obtain ⟨u, hu, hd⟩ := mem_graph_weakExtDerivPMap₀_iff.mp hx
  rw [mem_graph_weakExtDerivPMap_iff, ← hu, ← hd]
  exact WpForm.hasWeakExtDerivOn u.val

/-- The minimal exterior derivative is closed, including at infinity. -/
theorem isClosed_weakExtDerivPMap₀ : (weakExtDerivPMap₀ μ Ω p k).IsClosed := by
  have : CompleteSpace (WpForm0 μ Ω p k) :=
    (wpForm0Submodule μ Ω p k).isClosed.completeSpace_coe
  unfold weakExtDerivPMap₀
  refine ContinuousLinearMap.isClosed_domainOperator_of_norm_le
    (𝕜 := ℝ) (D := WpForm0 μ Ω p k) (C := 1) ?_
  intro u
  rw [one_mul]
  exact WpForm.norm_le_norm_value_add_norm_extDeriv u.val

/-- The minimal graph is the closure in the product of Lᵖ spaces of the classical
exterior derivative graph on test forms. -/
theorem graph_weakExtDerivPMap₀_eq_closure :
    ((weakExtDerivPMap₀ μ Ω p k).graph : Set _) =
      closure (Set.range fun φ : 𝓓(Ω, Covector V k) ↦
        (ambientToLp ℝ p (μ.restrict Ω) φ,
          ambientToLp ℝ p (μ.restrict Ω) (covectorExtDerivCLM φ))) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨u, hu, hd⟩ := mem_graph_weakExtDerivPMap₀_iff.mp hx
    let J := (WpForm.value (μ := μ) (Ω := Ω) (p := p) (k := k)).prod WpForm.extDeriv
    have hJ : J u.val = x := Prod.ext hu hd
    rw [← hJ]
    have hmem := (mem_wpForm0Submodule_iff u.val).mp u.property
    refine closure_mono ?_ (image_closure_subset_closure_image J.continuous
      ⟨u.val, hmem, rfl⟩)
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    exact ⟨φ, by simp [J]⟩
  · refine closure_minimal ?_ isClosed_weakExtDerivPMap₀
    rintro _ ⟨φ, rfl⟩
    exact mem_graph_weakExtDerivPMap₀_iff.mpr ⟨WpForm0.ofTestFunctionL φ, by simp, by simp⟩

/-- The minimal differentials also form a complex, preserving zero boundary values. -/
theorem range_weakExtDerivPMap₀_le_ker :
    (weakExtDerivPMap₀ μ Ω p k).toFun.range ≤ (weakExtDerivPMap₀ μ Ω p (k + 1)).ker := by
  intro w hw
  obtain ⟨f, hf⟩ := LinearPMap.mem_range_iff.mp hw
  obtain ⟨u, _, hu⟩ := mem_graph_weakExtDerivPMap₀_iff.mp hf
  rw [LinearPMap.mem_ker_iff_mem_graph, mem_graph_weakExtDerivPMap₀_iff]
  exact ⟨WpForm0.extDerivForm u, by simpa using hu, by simp⟩

/-- The minimal domain is dense for finite exponents. -/
theorem dense_domain_weakExtDerivPMap₀ (hp : p ≠ ∞) :
    Dense ((weakExtDerivPMap₀ μ Ω p k).domain : Set (Lp (Covector V k) p (μ.restrict Ω))) := by
  refine (WpForm0.denseRange_value (μ := μ) (Ω := Ω) (k := k) hp).mono ?_
  rintro _ ⟨u, rfl⟩
  exact value_mem_domain_weakExtDerivPMap₀ u

/-- The maximal domain is dense for finite exponents. -/
theorem dense_domain_weakExtDerivPMap (hp : p ≠ ∞) :
    Dense ((weakExtDerivPMap μ Ω p k).domain : Set (Lp (Covector V k) p (μ.restrict Ω))) :=
  (dense_domain_weakExtDerivPMap₀ hp).mono (LinearPMap.domain_mono.monotone weakExtDerivPMap₀_le)

end TauCeti
