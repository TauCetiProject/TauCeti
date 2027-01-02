/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.Zero
public import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Topology.Closure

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

variable (μ Ω p k) in
/-- The maximal exterior derivative on Lᵖ forms, with no boundary condition. -/
def weakExtDerivPMap :
    Lp (Covector V k) p (μ.restrict Ω) →ₗ.[ℝ] Lp (Covector V (k + 1)) p (μ.restrict Ω) :=
  WpForm.value.toLinearMap.domainOperator WpForm.extDeriv.toLinearMap WpForm.value_injective

/-- The graph consists exactly of weak exterior derivative pairs. -/
theorem mem_graph_weakExtDerivPMap_iff
    {x : Lp (Covector V k) p (μ.restrict Ω) × Lp (Covector V (k + 1)) p (μ.restrict Ω)} :
    x ∈ (weakExtDerivPMap μ Ω p k).graph ↔ HasWeakExtDerivOn μ Ω x.1 x.2 := by
  unfold weakExtDerivPMap
  refine (LinearMap.mem_graph_domainOperator_iff _ _ _).trans ?_
  simp only [ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨u, hu, hd⟩
    rw [← hu, ← hd]
    exact WpForm.hasWeakExtDerivOn u
  · exact fun h ↦ ⟨WpForm.mk _ _ h, WpForm.value_mk _ _ h, WpForm.extDeriv_mk _ _ h⟩

/-- The maximal domain consists of the values of Sobolev forms. -/
theorem mem_domain_weakExtDerivPMap_iff {f : Lp (Covector V k) p (μ.restrict Ω)} :
    f ∈ (weakExtDerivPMap μ Ω p k).domain ↔ ∃ u : WpForm μ Ω p k, WpForm.value u = f := by
  unfold weakExtDerivPMap
  exact LinearMap.mem_domain_domainOperator_iff _ _ _

/-- The maximal domain consists of the Lᵖ forms having an Lᵖ weak exterior derivative. -/
theorem mem_domain_weakExtDerivPMap_iff_exists_hasWeakExtDerivOn
    {f : Lp (Covector V k) p (μ.restrict Ω)} :
    f ∈ (weakExtDerivPMap μ Ω p k).domain ↔
      ∃ w : Lp (Covector V (k + 1)) p (μ.restrict Ω), HasWeakExtDerivOn μ Ω f w := by
  simp only [LinearPMap.mem_domain_iff, mem_graph_weakExtDerivPMap_iff]

@[simp]
theorem value_mem_domain_weakExtDerivPMap (u : WpForm μ Ω p k) :
    WpForm.value u ∈ (weakExtDerivPMap μ Ω p k).domain :=
  mem_domain_weakExtDerivPMap_iff.mpr ⟨u, rfl⟩

/-- Evaluate the maximal differential at any domain element with a given representative. -/
theorem weakExtDerivPMap_apply {f : (weakExtDerivPMap μ Ω p k).domain}
    {u : WpForm μ Ω p k} (h : WpForm.value u = f.val) :
    weakExtDerivPMap μ Ω p k f = WpForm.extDeriv u := by
  unfold weakExtDerivPMap at *
  exact LinearMap.domainOperator_apply _ _ _ (x := u) h

/-- Evaluation on a Sobolev representative gives its weak exterior derivative. -/
@[simp]
theorem weakExtDerivPMap_apply_value (u : WpForm μ Ω p k)
    (h : WpForm.value u ∈ (weakExtDerivPMap μ Ω p k).domain) :
    weakExtDerivPMap μ Ω p k ⟨WpForm.value u, h⟩ = WpForm.extDeriv u :=
  weakExtDerivPMap_apply (u := u) rfl

/-- The maximal exterior derivative is closed, including at infinity. -/
theorem isClosed_weakExtDerivPMap : (weakExtDerivPMap μ Ω p k).IsClosed := by
  rw [weakExtDerivPMap]
  exact ContinuousLinearMap.isClosed_domainOperator_of_norm_le (C := 1) fun u ↦ by
    simpa only [one_mul] using WpForm.norm_le_norm_value_add_norm_extDeriv u

open Filter in
open scoped Topology in
/-- The weak exterior derivative passes to simultaneous `Lᵖ` limits of representatives.
Only the differences need to be eventually in `Lᵖ`, as follows from convergence. -/
theorem hasWeakExtDerivOn_of_tendsto_eLpNorm {ι : Type*} {l : Filter ι} [l.NeBot]
    {a : ι → V → Covector V k} {b : ι → V → Covector V (k + 1)}
    {u : V → Covector V k} {w : V → Covector V (k + 1)}
    (hd : ∀ᶠ i in l, HasWeakExtDerivOn μ Ω (a i) (b i))
    (hu : Tendsto (fun i ↦ eLpNorm (a i - u) p (μ.restrict Ω)) l (𝓝 0))
    (hw : Tendsto (fun i ↦ eLpNorm (b i - w) p (μ.restrict Ω)) l (𝓝 0)) :
    HasWeakExtDerivOn μ Ω u w := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have htail : ∀ᶠ i in l, HasWeakExtDerivOn μ Ω (a i) (b i) ∧
      MemLp (a i - u) p (μ.restrict Ω) ∧ MemLp (b i - w) p (μ.restrict Ω) := by
    simp only [memLp_iff_eLpNorm_of_ne_zero hp]
    exact hd.and ((hu.eventually (gt_mem_nhds ENNReal.zero_lt_top)).and
      (hw.eventually (gt_mem_nhds ENNReal.zero_lt_top)))
  -- Translate the graph by one weak pair to cancel any common nonintegrable part.
  obtain ⟨j, hj, ha, hb⟩ := htail.exists
  have hc := isClosed_weakExtDerivPMap (μ := μ) (Ω := Ω) (p := p) (k := k)
  rw [LinearPMap.IsClosed] at hc
  have h : (ha.toLp _, hb.toLp _) ∈ (weakExtDerivPMap μ Ω p k).graph := by
    rw [← SetLike.mem_coe, ← hc.closure_eq, EMetric.mem_closure_iff]
    intro ε hε
    obtain ⟨i, ⟨hi, hai, hbi⟩, hu', hw'⟩ := (htail.and
      ((hu.eventually (gt_mem_nhds hε)).and (hw.eventually (gt_mem_nhds hε)))).exists
    have hA : MemLp (a j - a i) p (μ.restrict Ω) := by
      simpa only [sub_sub_sub_cancel_right] using ha.sub hai
    have hB : MemLp (b j - b i) p (μ.restrict Ω) := by
      simpa only [sub_sub_sub_cancel_right] using hb.sub hbi
    refine ⟨(hA.toLp _, hB.toLp _), mem_graph_weakExtDerivPMap_iff.mpr
      (((hj.sub hi).congr_ae hA.coeFn_toLp.symm).congr_ae_deriv hB.coeFn_toLp.symm), ?_⟩
    simpa only [Prod.edist_eq, Lp.edist_toLp_toLp, sub_sub_sub_cancel_left, max_lt_iff]
      using And.intro hu' hw'
  have hdiff := ((mem_graph_weakExtDerivPMap_iff.mp h).congr_ae
    ha.coeFn_toLp).congr_ae_deriv hb.coeFn_toLp
  simpa only [sub_sub_cancel] using hj.sub hdiff

/-- Every weak exterior derivative belongs to the next maximal domain and is closed there. -/
theorem range_weakExtDerivPMap_le_ker :
    (weakExtDerivPMap μ Ω p k).toFun.range ≤ (weakExtDerivPMap μ Ω p (k + 1)).ker := by
  have hr : (weakExtDerivPMap μ Ω p k).toFun.range = WpForm.extDeriv.toLinearMap.range := by
    unfold weakExtDerivPMap
    exact LinearMap.range_domainOperator _ _ _
  rw [hr]
  rintro _ ⟨u, rfl⟩
  rw [LinearPMap.mem_ker_iff_mem_graph, mem_graph_weakExtDerivPMap_iff]
  exact WpForm.hasWeakExtDerivOn_extDeriv_zero u

end Maximal

variable [μ.IsAddHaarMeasure]

variable (μ Ω p k) in
/-- The minimal exterior derivative on Lᵖ forms, with zero boundary values. -/
def weakExtDerivPMap₀ :
    Lp (Covector V k) p (μ.restrict Ω) →ₗ.[ℝ] Lp (Covector V (k + 1)) p (μ.restrict Ω) :=
  let i := (wpForm0Submodule μ Ω p k).toSubmodule.subtypeL
  (WpForm.value ∘L i).toLinearMap.domainOperator (WpForm.extDeriv ∘L i).toLinearMap
    (WpForm.value_injective.comp Subtype.val_injective)

/-- The minimal graph consists of the jets of zero-boundary forms. -/
theorem mem_graph_weakExtDerivPMap₀_iff
    {x : Lp (Covector V k) p (μ.restrict Ω) × Lp (Covector V (k + 1)) p (μ.restrict Ω)} :
    x ∈ (weakExtDerivPMap₀ μ Ω p k).graph ↔
      ∃ u : WpForm0 μ Ω p k, WpForm.value u = x.1 ∧ WpForm.extDeriv u = x.2 := by
  unfold weakExtDerivPMap₀
  exact LinearMap.mem_graph_domainOperator_iff _ _ _

/-- The minimal domain consists of the values of zero-boundary Sobolev forms. -/
theorem mem_domain_weakExtDerivPMap₀_iff {f : Lp (Covector V k) p (μ.restrict Ω)} :
    f ∈ (weakExtDerivPMap₀ μ Ω p k).domain ↔ ∃ u : WpForm0 μ Ω p k, WpForm.value u = f := by
  unfold weakExtDerivPMap₀
  exact LinearMap.mem_domain_domainOperator_iff _ _ _

@[simp]
theorem value_mem_domain_weakExtDerivPMap₀ (u : WpForm0 μ Ω p k) :
    WpForm.value u ∈ (weakExtDerivPMap₀ μ Ω p k).domain :=
  mem_domain_weakExtDerivPMap₀_iff.mpr ⟨u, rfl⟩

/-- Evaluate the minimal differential at any domain element with a given representative. -/
theorem weakExtDerivPMap₀_apply {f : (weakExtDerivPMap₀ μ Ω p k).domain}
    {u : WpForm0 μ Ω p k} (h : WpForm.value u = f.val) :
    weakExtDerivPMap₀ μ Ω p k f = WpForm.extDeriv u := by
  unfold weakExtDerivPMap₀ at *
  exact LinearMap.domainOperator_apply _ _ _ (x := u) h

/-- Evaluation on a zero-boundary form gives its weak exterior derivative. -/
@[simp]
theorem weakExtDerivPMap₀_apply_value (u : WpForm0 μ Ω p k)
    (h : WpForm.value u ∈ (weakExtDerivPMap₀ μ Ω p k).domain) :
    weakExtDerivPMap₀ μ Ω p k ⟨WpForm.value u, h⟩ = WpForm.extDeriv u :=
  weakExtDerivPMap₀_apply (u := u) rfl

/-- The minimal differential is a restriction of the maximal differential. -/
theorem weakExtDerivPMap₀_le : weakExtDerivPMap₀ μ Ω p k ≤ weakExtDerivPMap μ Ω p k := by
  apply LinearPMap.le_of_le_graph
  intro x hx
  obtain ⟨u, hu, hd⟩ := mem_graph_weakExtDerivPMap₀_iff.mp hx
  rw [mem_graph_weakExtDerivPMap_iff, ← hu, ← hd]
  exact WpForm.hasWeakExtDerivOn u.val

open Covector in
/-- On a `C¹` representative, the minimal differential has its classical value.
The domain condition retains the zero boundary condition. -/
theorem _root_.ContDiffOn.mem_graph_weakExtDerivPMap₀_iff
    {ω : V → V [⋀^Fin k]→L[ℝ] ℝ} (hω : ContDiffOn ℝ 1 ω Ω)
    {u : Lp (Covector V k) p (μ.restrict Ω)} {v : Lp (Covector V (k + 1)) p (μ.restrict Ω)}
    (hu : u =ᵐ[μ.restrict Ω] fun x ↦ toCovector (ω x)) :
    (u, v) ∈ (weakExtDerivPMap₀ μ Ω p k).graph ↔ u ∈ (weakExtDerivPMap₀ μ Ω p k).domain ∧
      v =ᵐ[μ.restrict Ω] fun x ↦ toCovector (extDeriv ω x) := by
  have hval {w : Lp (Covector V (k + 1)) p (μ.restrict Ω)}
      (h : (u, w) ∈ (weakExtDerivPMap₀ μ Ω p k).graph) :=
    (hω.hasWeakExtDerivOn_toCovector_iff hu (v := ⇑w)).mp
      (mem_graph_weakExtDerivPMap_iff.mp (LinearPMap.le_graph_of_le weakExtDerivPMap₀_le h))
  rw [LinearPMap.mem_domain_iff]
  constructor
  · exact fun h ↦ ⟨⟨v, h⟩, hval h⟩
  · rintro ⟨⟨w, hw⟩, hv⟩
    rwa [Lp.ext (hv.trans (hval hw).symm)]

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
  let i := (wpForm0Submodule μ Ω p k).toSubmodule.subtypeL
  let J := (WpForm.value ∘L i).prod (WpForm.extDeriv ∘L i)
  have hc := isClosed_weakExtDerivPMap₀ (μ := μ) (Ω := Ω) (p := p) (k := k)
  have hg : (weakExtDerivPMap₀ μ Ω p k).graph = J.toLinearMap.range := by
    unfold weakExtDerivPMap₀
    exact LinearMap.graph_domainOperator _ _ _
  rw [← IsClosed.closure_eq hc, hg, LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  rw [← Continuous.closure_image_of_dense J.continuous WpForm0.denseRange_ofTestFunctionL,
    ← Set.range_comp]
  simp [Function.comp_def, J, i]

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
