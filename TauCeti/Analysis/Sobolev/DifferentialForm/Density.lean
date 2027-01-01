/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.ClosedOperator
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.DifferentialForm.MeyersSerrin
import TauCeti.Analysis.Sobolev.DifferentialForm.Multiplication
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Test-form density in the whole-space graph norm

For finite exponents, a Sobolev form whose representative has closed support inside the open
domain can be approximated in graph norm by test forms supported in any prescribed neighborhood
of that support. The support may be unbounded and may approach the boundary at infinity.
On the whole space this gives test-form density and equality of the minimal and maximal
exterior derivatives.

As in the scalar result `TauCeti.wkp0Submodule_top_eq_top`, expanding cutoffs remove the tail.
The weak Leibniz rule gives the extra term `dχ ∧ u` in the exterior derivative of `χ • u`.
Its norm tends to zero in `Lᵖ` as the cutoff gradients tend uniformly to zero. This requires
only `u` and `du` in `Lᵖ`. The truncated forms can then be mollified
by `TauCeti.WpForm.exists_testFunction_approximation_of_hasCompactSupport`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace ContinuousAlternatingMap
open scoped Distributions ENNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {Ω : Opens V} {k : ℕ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : V → Covector V k}

namespace WpForm

section Cutoff

variable [IsFiniteMeasureOnCompacts μ]

/-- The exterior derivatives of the truncated forms converge in `Lᵖ` as the cutoffs approach
one pointwise and their gradients tend uniformly to zero. -/
private theorem tendsto_extDeriv_cutoff (hp : p ≠ ∞) (v : WpForm μ Ω p k)
    {χ : ℕ → V → ℝ} {C : ℕ → ℝ} (hC : Tendsto C atTop (𝓝 0))
    (hb : ∀ n x, ‖χ n x‖ ≤ 1 ∧ ‖fderiv ℝ (χ n) x‖ ≤ C n)
    (hlim : ∀ x, Tendsto (fun n ↦ χ n x) atTop (𝓝 1))
    {w : ℕ → WpForm μ Ω p k}
    (hd : ∀ n, extDeriv (w n) =ᵐ[μ.restrict Ω] fun x ↦ χ n x • extDeriv v x +
      Covector.toCovector (alternatizeUncurryFin
        ((fderiv ℝ (χ n) x).smulRight (value v x).ofCovector))) :
    Tendsto (fun n ↦ extDeriv (w n)) atTop (𝓝 (extDeriv v)) := by
  -- Cache the operator-space instances as in WpForm.exists_value_extDeriv_ae_eq_smul.
  let : NormedAddCommGroup (V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) := inferInstance
  let A := (Covector.ofCovectorL V (k + 1)).symm.toContinuousLinearMap.comp
    (alternatizeUncurryFinCLM ℝ V ℝ)
  let D (n : ℕ) (x : V) := (fderiv ℝ (χ n) x).smulRight (value v x).ofCovector
  have hD (n : ℕ) (x : V) : ‖D n x‖ ≤ C n * ‖value v x‖ := by
    simp only [D, ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul (hb n x).2 (Covector.norm_ofCovector_le _) (norm_nonneg _)
      ((norm_nonneg _).trans (hb n x).2)
  have hae (n) : extDeriv (w n) =ᵐ[μ.restrict Ω] fun x ↦ χ n x • extDeriv v x + A (D n x) := by
    simpa [A, D] using hd n
  refine tendsto_Lp_of_ae_tendsto_of_norm_le hp (.of_forall hae) .rfl
    ((Lp.memLp (extDeriv v)).norm.add ((Lp.memLp (value v)).norm.const_mul ‖A‖)) ?_ ?_
  · filter_upwards [hC.eventually (ge_mem_nhds zero_lt_one)] with n hn
    refine .of_forall fun x ↦ (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb n x).1
    · exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((hD n x).trans (mul_le_of_le_one_left (norm_nonneg _) hn)) (norm_nonneg _))
  · refine .of_forall fun x ↦ ?_
    have hzero : Tendsto (fun n ↦ D n x) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ hD n x) (by simpa using hC.mul_const ‖value v x‖)
    simpa using ((hlim x).smul_const (extDeriv v x)).add (A.continuous.tendsto _ |>.comp hzero)

/-- Truncation in the graph norm on any open set, with compactly supported representatives
whose supports stay inside the original support. -/
theorem exists_hasCompactSupport_approximation (hp : p ≠ ∞) (v : WpForm μ Ω p k)
    (hv : value v =ᵐ[μ.restrict Ω] u) :
    ∃ (w : ℕ → WpForm μ Ω p k) (g : ℕ → V → Covector V k),
      (∀ n, value (w n) =ᵐ[μ.restrict Ω] g n ∧ HasCompactSupport (g n) ∧
        tsupport (g n) ⊆ tsupport u) ∧ Tendsto w atTop (𝓝 v) := by
  obtain ⟨χ, C, hC, hχ, hlim⟩ := exists_expanding_cutoff (E := V)
  choose w hw hd using fun n ↦ exists_value_extDeriv_ae_eq_smul v (hχ n).1.contDiffOn
    ((hχ n).1.continuous.memLp_of_hasCompactSupport (hχ n).2.1)
    (((hχ n).1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hχ n).2.1.fderiv ℝ))
  refine ⟨w, fun n x ↦ χ n x • u x, fun n ↦
    ⟨(hw n).trans ?_, (hχ n).2.1.smul_right, tsupport_smul_subset_right _ _⟩, ?_⟩
  · filter_upwards [hv] with x hx
    rw [hx]
  apply isClosedEmbedding_value_prod_extDeriv.isInducing.tendsto_nhds_iff.mpr
  simp only [Function.comp_def, ContinuousLinearMap.prod_apply]
  refine Tendsto.prodMk_nhds ?_ (tendsto_extDeriv_cutoff hp v hC (fun n ↦ (hχ n).2.2) hlim hd)
  refine tendsto_Lp_of_ae_tendsto_of_norm_le hp (.of_forall hw) .rfl (Lp.memLp (value v)).norm
    (.of_forall fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((hχ n).2.2 x).1
  · simpa using (hlim x).smul_const (value v x)

end Cutoff

variable [μ.IsAddHaarMeasure]

/-- Approximate a form supported inside the domain by test forms in any neighborhood of its
support. No compactness or uniform separation from the boundary is required. -/
theorem exists_testFunction_approximation_of_tsupport_subset (hp : p ≠ ∞)
    (v : WpForm μ Ω p k) (hv : value v =ᵐ[μ.restrict Ω] u) (hs : tsupport u ⊆ Ω)
    {U : Set V} (hU : U ∈ 𝓝ˢ (tsupport u)) :
    ∃ φ : ℕ → 𝓓(Ω, Covector V k), (∀ n, tsupport (φ n) ⊆ U) ∧
      Tendsto (fun n ↦ ofTestFunctionL (φ n)) atTop (𝓝 v) := by
  let S := {w : WpForm μ Ω p k | ∃ φ : 𝓓(Ω, Covector V k), tsupport φ ⊆ U ∧ ofTestFunctionL φ = w}
  obtain ⟨w, g, hw, hlim⟩ := exists_hasCompactSupport_approximation hp v hv
  have hmem (n) : w n ∈ closure S := by
    obtain ⟨he, hc, hsub⟩ := hw n
    obtain ⟨φ, hφ, hconv⟩ := exists_testFunction_approximation_of_hasCompactSupport hp
      (w n) he hc (hsub.trans hs) (nhdsSet_mono hsub hU)
    exact mem_closure_of_tendsto hconv (.of_forall fun j ↦ ⟨φ j, hφ j, rfl⟩)
  obtain ⟨z, hz, hzlim⟩ := mem_closure_iff_seq_limit.mp
    (isClosed_closure.mem_of_tendsto hlim (.of_forall hmem))
  choose φ hφ he using hz
  exact ⟨φ, hφ, hzlim.congr fun n ↦ (he n).symm⟩

/-- A representative supported inside the domain has zero boundary values for finite `p`. -/
theorem mem_wpForm0Submodule_of_tsupport_subset (hp : p ≠ ∞) (v : WpForm μ Ω p k)
    (hv : value v =ᵐ[μ.restrict Ω] u) (hs : tsupport u ⊆ Ω) :
    v ∈ wpForm0Submodule μ Ω p k := by
  obtain ⟨w, g, hw, hlim⟩ := exists_hasCompactSupport_approximation hp v hv
  exact (wpForm0Submodule μ Ω p k).isClosed.mem_of_tendsto hlim (.of_forall fun n ↦
    mem_wpForm0Submodule_of_hasCompactSupport hp (w n) (hw n).1 (hw n).2.1 ((hw n).2.2.trans hs))

end WpForm

variable [μ.IsAddHaarMeasure]

/-- A simultaneous `Lᵖ` limit of weak derivative pairs whose first components have closed
support inside the domain belongs to the minimal graph. The approximants need neither
smoothness nor a uniform distance from the boundary. The proof adapts the maximal-graph
convergence argument of `TauCeti.hasWeakExtDerivOn_of_tendsto_eLpNorm`. -/
theorem mem_graph_weakExtDerivPMap₀_of_tendsto_eLpNorm (hp : p ≠ ∞)
    {ι : Type*} {l : Filter ι} [l.NeBot] {a : ι → V → Covector V k}
    {b : ι → V → Covector V (k + 1)} {w : V → Covector V (k + 1)}
    (hu : MemLp u p (μ.restrict Ω)) (hw : MemLp w p (μ.restrict Ω))
    (hd : ∀ᶠ i in l, HasWeakExtDerivOn μ Ω (a i) (b i))
    (hs : ∀ᶠ i in l, tsupport (a i) ⊆ Ω)
    (ha : Tendsto (fun i ↦ eLpNorm (a i - u) p (μ.restrict Ω)) l (𝓝 0))
    (hb : Tendsto (fun i ↦ eLpNorm (b i - w) p (μ.restrict Ω)) l (𝓝 0)) :
    (hu.toLp u, hw.toLp w) ∈ (weakExtDerivPMap₀ μ Ω p k).graph := by
  have hc := isClosed_weakExtDerivPMap₀ (μ := μ) (Ω := Ω) (p := p) (k := k)
  rw [← SetLike.mem_coe, ← IsClosed.closure_eq hc, EMetric.mem_closure_iff]
  intro ε hε
  obtain ⟨i, ⟨hi, hsi⟩, hai, hbi⟩ := ((hd.and hs).and
    ((ha.eventually (gt_mem_nhds hε)).and (hb.eventually (gt_mem_nhds hε)))).exists
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hA := (memLp_sub_iff_memLp_left hu).mp
    ((memLp_iff_eLpNorm_of_ne_zero hp₀).mpr (hai.trans_le le_top))
  have hB := (memLp_sub_iff_memLp_left hw).mp
    ((memLp_iff_eLpNorm_of_ne_zero hp₀).mpr (hbi.trans_le le_top))
  let v := WpForm.mk (hA.toLp _) (hB.toLp _)
    ((hi.congr_ae hA.coeFn_toLp.symm).congr_ae_deriv hB.coeFn_toLp.symm)
  have hv := WpForm.mem_wpForm0Submodule_of_tsupport_subset hp v
    (by rw [WpForm.value_mk]; exact hA.coeFn_toLp) hsi
  refine ⟨(hA.toLp _, hB.toLp _), mem_graph_weakExtDerivPMap₀_iff.mpr
    ⟨⟨v, hv⟩, WpForm.value_mk .., WpForm.extDeriv_mk ..⟩, ?_⟩
  rw [edist_comm, Prod.edist_eq, Lp.edist_toLp_toLp, Lp.edist_toLp_toLp]
  exact max_lt hai hbi

/-- On the whole space every Sobolev form of finite exponent has zero boundary values. -/
theorem wpForm0Submodule_top_eq_top (hp : p ≠ ∞) (k : ℕ) :
    wpForm0Submodule μ ⊤ p k = ⊤ := by
  refine eq_top_iff.mpr fun v _ ↦ ?_
  exact WpForm.mem_wpForm0Submodule_of_tsupport_subset hp v .rfl (subset_univ _)

/-- Test forms are dense in the whole-space graph norm for every finite exponent. -/
theorem WpForm.denseRange_ofTestFunctionL_top (hp : p ≠ ∞) (k : ℕ) :
    DenseRange (ofTestFunctionL (μ := μ) (Ω := ⊤) (p := p) (k := k)) := by
  intro v
  rw [← mem_wpForm0Submodule_iff, wpForm0Submodule_top_eq_top hp]
  trivial

/-- On the whole space the minimal and maximal exterior derivatives coincide for finite `p`.
In particular their Hilbert space adjoints coincide at `p = 2`. -/
theorem weakExtDerivPMap₀_top_eq_weakExtDerivPMap (hp : p ≠ ∞) (k : ℕ) :
    weakExtDerivPMap₀ μ ⊤ p k = weakExtDerivPMap μ ⊤ p k := by
  refine LinearPMap.eq_of_le_of_domain_eq weakExtDerivPMap₀_le
    (le_antisymm weakExtDerivPMap₀_le.1 ?_)
  intro x hx
  obtain ⟨v, hv⟩ := mem_domain_weakExtDerivPMap_iff.mp hx
  refine mem_domain_weakExtDerivPMap₀_iff.mpr ⟨⟨v, ?_⟩, hv⟩
  simp [WpForm0, wpForm0Submodule_top_eq_top hp]

end TauCeti
