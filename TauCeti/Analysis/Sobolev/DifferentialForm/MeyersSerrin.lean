/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.Zero
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Sobolev.DifferentialForm.Leibniz
import TauCeti.Analysis.Sobolev.DifferentialForm.Local
import TauCeti.Analysis.Sobolev.DifferentialForm.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum

/-!
# Smooth approximation of Sobolev differential forms

On any open set, forms with smooth representatives are dense in the graph norm of the weak
exterior derivative for `1 ≤ p < ∞` (`TauCeti.WpForm.dense_contDiffOn_representatives`).
Individual coefficients need not have weak gradients.
Testing against a reflected translate of the kernel shows directly that mollification commutes
with the exterior derivative in the interior.

The localization follows `TauCeti.Wkp.dense_contDiffOn_representatives`. Multiply the form by
each member of a smooth partition of unity and extend these compactly supported pieces by zero
together with their weak exterior derivatives.
Mollifying these pieces with suitably small radii gives a locally finite sum on the open set.
Only the errors need to be summable in the graph norm.

## References

* N. G. Meyers and J. Serrin, *H = W*, Proc. Nat. Acad. Sci. U.S.A. 51 (1964), 1055–1056.
* L. C. Evans, *Partial Differential Equations*, §§5.3.1–5.3.2.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace ContinuousLinearMap ContinuousAlternatingMap
open scoped ContDiff Distributions Convolution ENNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {Ω : Opens V} {k : ℕ}
  {u : V → Covector V k} {w : V → Covector V (k + 1)}

/-- Interior mollification commutes with the weak exterior derivative. The original form is locally
integrable on the whole space, but the derivative identity is required only on `Ω`, which
contains the support of the reflected translate of the kernel at `x`. -/
theorem HasWeakExtDerivOn.extDeriv_convolution_left [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    [SFinite μ] (h : HasWeakExtDerivOn μ Ω u w) (hu : LocallyIntegrable u μ)
    {ρ : V → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (x : V) (hx : ∀ t ∈ tsupport ρ, x - t ∈ Ω) :
    extDeriv (fun y ↦ ((ρ ⋆[lsmul ℝ ℝ, μ] u) y).ofCovector) x =
      ((ρ ⋆[lsmul ℝ ℝ, μ] w) x).ofCovector := by
  -- Cache the operator-space instances as in HasWeakExtDerivOn.contDiffOn_smul.
  let : NormedAddCommGroup (V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) := inferInstance
  have hconv {j : ℕ} (f : V → Covector V j) :
      (fun y ↦ ((ρ ⋆[lsmul ℝ ℝ, μ] f) y).ofCovector) =
        ρ ⋆[lsmul ℝ ℝ, μ] (fun y ↦ (f y).ofCovector) := by
    funext y
    simp only [convolution_lsmul_swap, ← Covector.ofCovectorL_apply,
      ← ContinuousLinearEquiv.integral_comp_comm, map_smul]
  have hu' := locallyIntegrableOn_univ.mp
    (hu.locallyIntegrableOn univ).covector_ofCovector
  let L := lsmul ℝ ℝ (E := V [⋀^Fin k]→L[ℝ] ℝ)
  have hd := (hc.hasFDerivAt_convolution_left L (hρ.of_le (by simp)) hu' x).fderiv
  have hi := ((hc.fderiv ℝ).convolutionExists_left (𝕜 := ℝ)
    (F := V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) (L.precompL V)
    (hρ.continuous_fderiv (by simp)) hu' x).integrable_swap
  have ht := h.integral_smul_ofCovector (reflectTranslateTestFunction ρ x hρ hc hx)
  -- Pass alternation through the integral of the differentiated kernel.
  rw [hconv u, extDeriv, hd, convolution_eq_swap]
  rw [← alternatizeUncurryFinCLM_apply,
    ← (alternatizeUncurryFinCLM ℝ V ℝ (n := k)).integral_comp_comm (𝕜 := ℝ) hi]
  simp only [reflectTranslateTestFunction_apply, fderiv_reflectTranslateTestFunction] at ht
  rw [congrFun (hconv w) x, convolution_lsmul_swap, ht, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  beta_reduce
  rw [← alternatizeUncurryFinCLM_apply, ← map_neg]
  congr 1
  ext v
  simp [L]

namespace WpForm

variable [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Approximate a Sobolev form with compact support in `Ω` by test forms in the graph norm.
The supports can all be kept inside any given neighborhood `U` of the support. -/
theorem exists_testFunction_approximation_of_hasCompactSupport (hp : p ≠ ⊤)
    (v : WpForm μ Ω p k) (hv : value v =ᵐ[μ.restrict Ω] u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ Ω) {U : Set V} (hU : U ∈ 𝓝ˢ (tsupport u)) :
    ∃ φ : ℕ → 𝓓(Ω, Covector V k), (∀ n, tsupport (φ n) ⊆ U) ∧
      Tendsto (fun n ↦ ofTestFunctionL (φ n)) atTop (𝓝 v) := by
  have hu : MemLp u p μ := MemLp.of_restrict_of_support_subset Ω.isOpen.nullMeasurableSet
    ((Lp.memLp (value v)).ae_eq hv) (subset_tsupport u |>.trans hs)
  let w := (Ω : Set V).indicator (extDeriv v : V → Covector V (k + 1))
  have hw : MemLp w p μ :=
    (memLp_indicator_iff_restrict Ω.isOpen.nullMeasurableSet).mpr (Lp.memLp (extDeriv v))
  have hd : HasWeakExtDerivOn μ ⊤ u w :=
    ((hasWeakExtDerivOn v).congr_ae hv).indicator_of_tsupport_subset hs
  obtain ⟨δ, hδ, K, hK, hKU, -, hsupp⟩ :=
    hc.exists_shrinking_normed_convolution_tsupport_subset (μ := μ)
      (inter_mem (Ω.isOpen.mem_nhdsSet.mpr hs) hU)
  let ρ := fun n ↦ ContDiffBump.shrinking (c := (0 : V)) hδ n
  let φ : ℕ → 𝓓(Ω, Covector V k) := fun n ↦
    ⟨(ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] u,
      (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
        (hu.locallyIntegrable Fact.out),
      hK.of_isClosed_subset (isClosed_tsupport _) (hsupp n),
      (hsupp n).trans (hKU.trans inter_subset_left)⟩
  have hcoe (n : ℕ) : ⇑(φ n) = (ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] u := rfl
  have hφ (n : ℕ) : ⇑(TestFunction.covectorExtDerivCLM (φ n)) =
      (ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] w := by
    funext x
    rw [TestFunction.covectorExtDerivCLM_apply]
    simp only [hcoe]
    simpa only [Covector.toCovector_ofCovector] using congrArg Covector.toCovector
      (hd.extDeriv_convolution_left (hu.locallyIntegrable Fact.out)
        (ρ := (ρ n).normed μ) (ρ n).contDiff_normed (ρ n).hasCompactSupport_normed x
        (fun _ _ ↦ trivial))
  refine ⟨φ, fun n ↦ (hsupp n).trans (hKU.trans inter_subset_right), ?_⟩
  apply isClosedEmbedding_value_prod_extDeriv.isInducing.tendsto_nhds_iff.mpr
  -- Apply the same approximate identity to the form and to its derivative.
  have hlim {j : ℕ} {f : V → Covector V j} (hf : MemLp f p μ)
      {g : Lp (Covector V j) p (μ.restrict Ω)} (hg : g =ᵐ[μ.restrict Ω] f)
      {ψ : ℕ → 𝓓(Ω, Covector V j)} (hψ : ∀ n, ⇑(ψ n) = (ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] f) :
      Tendsto (fun n ↦ TestFunction.ambientToLp ℝ p (μ.restrict Ω) (ψ n)) atTop (𝓝 g) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_normed_convolution_sub hp (ContDiffBump.tendsto_rOut_shrinking hδ) hf)
      (fun _ ↦ zero_le) fun n ↦ ?_
    rw [eLpNorm_congr_ae (((TestFunction.coeFn_ambientToLp (ψ n)).trans
      (EventuallyEq.of_eq (hψ n))).sub hg)]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  simp only [Function.comp_def, ContinuousLinearMap.prod_apply,
    value_ofTestFunctionL, extDeriv_ofTestFunctionL]
  exact (hlim hu hv hcoe).prodMk_nhds
    (hlim hw (indicator_ae_eq_restrict Ω.isOpen.nullMeasurableSet).symm hφ)

/-- A Sobolev form with a representative compactly supported inside the domain has zero
boundary values for every finite exponent. -/
theorem mem_wpForm0Submodule_of_hasCompactSupport (hp : p ≠ ⊤)
    (v : WpForm μ Ω p k) (hv : value v =ᵐ[μ.restrict Ω] u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ Ω) : v ∈ wpForm0Submodule μ Ω p k := by
  obtain ⟨φ, -, hφ⟩ := exists_testFunction_approximation_of_hasCompactSupport hp v hv hc hs
    (U := univ) univ_mem
  exact (mem_wpForm0Submodule_iff v).mpr (mem_closure_of_tendsto hφ
    (.of_forall fun n ↦ mem_range_self (φ n)))

omit [μ.IsAddHaarMeasure] in
/-- Multiplication by a smooth scalar function with essentially bounded value and derivative
preserves the Sobolev space of forms. The second component is given by the Leibniz rule. -/
theorem exists_value_extDeriv_ae_eq_smul [IsFiniteMeasureOnCompacts μ]
    (v : WpForm μ Ω p k) {ζ : V → ℝ} (hζ : ContDiffOn ℝ ∞ ζ Ω)
    (hb : MemLp ζ ⊤ (μ.restrict Ω)) (hd : MemLp (fderiv ℝ ζ) ⊤ (μ.restrict Ω)) :
    ∃ b : WpForm μ Ω p k, value b =ᵐ[μ.restrict Ω] (fun x ↦ ζ x • value v x) ∧
      extDeriv b =ᵐ[μ.restrict Ω] fun x ↦ ζ x • extDeriv v x +
        Covector.toCovector (alternatizeUncurryFin
          ((fderiv ℝ ζ x).smulRight (value v x).ofCovector)) := by
  -- Cache the operator-space instances as in HasWeakExtDerivOn.contDiffOn_smul.
  let : NormedAddCommGroup (V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) := inferInstance
  have hv := hb.smul (r := p) (Lp.memLp (value v))
  have hdv := hb.smul (r := p) (Lp.memLp (extDeriv v))
  have hprod := (smulRightL ℝ ℝ ℝ V (V [⋀^Fin k]→L[ℝ] ℝ)).memLp_of_bilin p hd
    ((Covector.ofCovectorL V k).toContinuousLinearMap.comp_memLp (value v))
  have hterm := hprod.continuousLinearMap_comp
    ((Covector.ofCovectorL V (k + 1)).symm.toContinuousLinearMap.comp
      (alternatizeUncurryFinCLM ℝ V ℝ))
  have hw : MemLp (fun x ↦ ζ x • extDeriv v x +
      Covector.toCovector (alternatizeUncurryFin
        ((fderiv ℝ ζ x).smulRight (value v x).ofCovector))) p (μ.restrict Ω) := by
    simpa [Pi.add_def, Function.comp_def] using hdv.add hterm
  have h := (hasWeakExtDerivOn v).contDiffOn_smul hζ
  refine ⟨mk (hv.toLp _) (hw.toLp _) ((h.congr_ae hv.coeFn_toLp.symm).congr_ae_deriv
    hw.coeFn_toLp.symm), ?_, ?_⟩
  · rw [value_mk]
    exact hv.coeFn_toLp
  · rw [extDeriv_mk]
    exact hw.coeFn_toLp

/-- The correction replacing one piece `ζ v` by a test form can be arbitrarily small in the
graph norm while keeping the new support inside the open set where `χ` is nonzero. -/
private theorem exists_cutoff_correction (hp : p ≠ ⊤) (v : WpForm μ Ω p k)
    {ζ χ : V → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) (hs : tsupport ζ ⊆ Ω)
    (hχ : Continuous χ) (hone : EqOn χ 1 (tsupport ζ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : WpForm μ Ω p k) (φ : 𝓓(Ω, Covector V k)), ‖e‖ ≤ ε ∧
      (∀ y, χ y = 0 → φ y = 0) ∧
      value e =ᵐ[μ.restrict Ω] fun x ↦ φ x - ζ x • value v x := by
  obtain ⟨b, hb, -⟩ := exists_value_extDeriv_ae_eq_smul v hζ.contDiffOn
    (hζ.continuous.memLp_of_hasCompactSupport hc)
    ((hζ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ))
  have hsub := tsupport_smul_subset_left ζ (value v : V → Covector V k)
  have hU : Function.support χ ∈ 𝓝ˢ (tsupport fun x ↦ ζ x • value v x) :=
    hχ.isOpen_support.mem_nhdsSet.mpr fun x hx ↦ by
      simp [Function.mem_support, hone (hsub hx)]
  obtain ⟨φ, hφ, hlim⟩ := exists_testFunction_approximation_of_hasCompactSupport hp b hb
    hc.smul_right (hsub.trans hs) hU
  obtain ⟨n, hn⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp hlim).eventually
    (Iic_mem_nhds hε)).exists
  refine ⟨ofTestFunctionL (φ n) - b, φ n, hn, fun y hy ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hφ n h hy), ?_⟩
  rw [map_sub, value_ofTestFunctionL]
  exact (Lp.coeFn_sub _ _).trans ((TestFunction.coeFn_ambientToLp (φ n)).sub hb)

/-- **Meyers–Serrin for differential forms.** On every open set, the forms with smooth
representatives are dense in the graph norm of the weak exterior derivative for `1 ≤ p < ∞`.
There is no regularity requirement on the boundary. -/
theorem dense_contDiffOn_representatives (hp : p ≠ ⊤) (k : ℕ) :
    Dense {v : WpForm μ Ω p k | ∃ f : V → Covector V k, ContDiffOn ℝ ∞ f Ω ∧
      value v =ᵐ[μ.restrict Ω] f} := by
  rw [Metric.dense_iff]
  intro v ε hε
  obtain ⟨ζ, χ, hζ, -, -, hχ, hone, hfin⟩ := Ω.isOpen.exists_contDiff_decomposition_cutoff
  have hgeom := hasSum_geometric_two' (ε / 2)
  choose e φ he hφ hae using fun j ↦ exists_cutoff_correction hp v (hζ j).1 (hζ j).2.1
    (hζ j).2.2 (hχ j).1.continuous (hone j) (by positivity : 0 < ε / 2 / 2 / 2 ^ j)
  -- Sum the corrections in the graph space. The uncorrected pieces need not be summable.
  have hsum : Summable e := hgeom.summable.of_norm_bounded he
  refine ⟨v + ∑' j, e j, ?_, fun x ↦ ∑' j, φ j x, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (tsum_of_norm_bounded hgeom he).trans_lt (half_lt_self hε)
  · intro x hx
    obtain ⟨m, hm⟩ := hfin x hx
    refine (Finset.contDiffAt_tsum_of_eventually_eq_zero (Finset.range m)
      (fun j _ ↦ (φ j).contDiff.contDiffAt) ?_).contDiffWithinAt
    filter_upwards [hm] with y hy j hj
    exact hφ j y (hy.1 j (by simpa using hj))
  -- At each interior point both sums reduce to finite sums on the same index set.
  have herr : value (∑' j, e j) =ᵐ[μ.restrict Ω] fun x ↦ (∑' j, φ j x) - value v x := by
    apply Lp.ae_eq_of_hasSum_of_ae_hasSum (hsum.hasSum.mapL value)
    filter_upwards [ae_all_iff.mpr hae, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    obtain ⟨m, hm⟩ := hfin x hxΩ
    have hzero (j) (hj : j ∉ Finset.range m) := hm.self_of_nhds.1 j (by simpa using hj)
    have hζx : HasSum (fun j ↦ ζ j x) 1 := by
      rw [← hm.self_of_nhds.2 m le_rfl]
      refine hasSum_sum_of_ne_finset_zero fun j hj ↦ image_eq_zero_of_notMem_tsupport fun h ↦ ?_
      exact one_ne_zero ((hone j h).symm.trans (hzero j hj))
    have hφx : HasSum (fun j ↦ φ j x) (∑ j ∈ Finset.range m, φ j x) :=
      hasSum_sum_of_ne_finset_zero fun j hj ↦ hφ j x (hzero j hj)
    simp only [hx, hφx.tsum_eq]
    simpa only [one_smul] using hφx.sub (hζx.smul_const (value v x))
  rw [map_add]
  filter_upwards [Lp.coeFn_add (value v) (value (∑' j, e j)), herr] with x hx h
  rw [hx, Pi.add_apply, h, add_sub_cancel]

/-- Every Sobolev form of finite exponent is the graph-norm limit of a sequence of forms
represented by smooth functions on the domain. -/
theorem exists_contDiffOn_approximation (hp : p ≠ ⊤) (v : WpForm μ Ω p k) :
    ∃ (a : ℕ → WpForm μ Ω p k) (f : ℕ → V → Covector V k),
      (∀ j, ContDiffOn ℝ ∞ (f j) Ω) ∧ (∀ j, value (a j) =ᵐ[μ.restrict Ω] f j) ∧
      Tendsto a atTop (𝓝 v) := by
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp (dense_contDiffOn_representatives hp k v)
  choose f hf hae using ha
  exact ⟨a, f, hf, hae, hlim⟩

end WpForm

end TauCeti
