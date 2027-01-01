/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Pullback.Lp
public import TauCeti.Analysis.Sobolev.DifferentialForm.Zero
public import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.FDeriv
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.DifferentialForm.ClosedOperator
import TauCeti.Analysis.Sobolev.DifferentialForm.Local
import TauCeti.Analysis.Sobolev.DifferentialForm.MeyersSerrin
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Lipschitz pullback of differential forms

The classical pullback formula involves the derivative of the map. For a Lipschitz map this
derivative need only exist almost everywhere. Nevertheless the pullback of a continuously
differentiable form has a weak exterior derivative given by the same formula applied to its
exterior derivative. No injectivity assumption is needed for this assertion.

We use `LipschitzWith.exists_seq_contDiff_lipschitzWith_tendstoUniformly_ae_fderiv` locally to
pass Mathlib's `extDeriv_pullback` to the limit in the closed graph of the weak derivative.
For nonsmooth forms we approximate the form itself in the local L¹ graph norm by
Meyers–Serrin. A bound on the pushforward measure makes precomposition well defined
on equivalence classes and gives the estimate needed for this second limit.

* `TauCeti.HasWeakExtDerivOn.pullback` proves commutation for locally Lipschitz maps of
  bounded compression.
* `TauCeti.WpForm.pullback` is the bounded operator for 1 ≤ p ≤ ∞ when the derivative is
  essentially bounded. Its estimate uses the exterior powers of the derivative.
* `DifferentiableOn.exists_wpForm_pullback_of_leftInvOn` treats differentiable changes
  of variables with bounded derivatives in both directions on arbitrary open sets.
* `OpenPartialHomeomorph.wpFormEquiv` implements bi-Lipschitz changes of variables.
  It preserves the zero-boundary subspace for p < ∞.

The bi-Lipschitz result extends the p = 2 setting of R. Picard, *An elementary proof
for a compact imbedding result in generalized electromagnetic theory*, Math. Z. 187
(1984), Chapter 3, pp. 161–162. The operator construction follows the patterns of
`W1p.compL` and `OpenPartialHomeomorph.fractionalSobolevEquiv`. The graph norm estimate in
`TauCeti.WpForm.norm_pullback_le` adapts the product norm argument from
`TauCeti.FractionalSobolev.norm_compOfMapLeSmul_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff NNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {U : Opens E} {V : Opens F} {f : E → F} {k : ℕ} {K : ℝ≥0}
  {u : F → Covector F k} {w : F → Covector F (k + 1)}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

section Smooth

variable [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ F] in
private theorem hasWeakExtDerivOn_pullback_of_contDiff (hf : ContDiff ℝ ∞ f)
    (hm : MapsTo f U V) (hω : ContDiffOn ℝ 1 (fun y ↦ (u y).ofCovector) V) :
    HasWeakExtDerivOn μ U (pullbackForm f u)
      (pullbackForm f fun y ↦ Covector.toCovector (extDeriv (fun z ↦ (u z).ofCovector) y)) := by
  have h : ContDiffOn ℝ 1 (pullbackForm f u) U := by
    intro x hx
    have hpb := (hf.contDiffAt (x := x) |>.of_le (by simp : (1 : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞)))
      |>.differentialForm_pullback (hω.contDiffAt (V.isOpen.mem_nhds (hm hx)))
    simpa +unfoldPartialApp only [Function.comp_def, Covector.ofCovectorL_symm_apply,
      funext (pullbackForm_apply f u)] using
      ((Covector.ofCovectorL E k).symm.contDiff.contDiffAt.comp x hpb).contDiffWithinAt
        (s := (U : Set E))
  apply h.hasWeakExtDerivOn_extDeriv.congr_ae_deriv
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
  have hd := (hω.differentiableOn one_ne_zero).differentiableAt (V.isOpen.mem_nhds (hm hx))
  simp only [ofCovector_pullbackForm, extDeriv_pullback hd hf.contDiffAt (by simp)]
  simp [pullbackForm_apply]

private theorem hasWeakExtDerivOn_pullback_ball (hf : LipschitzWith K f)
    (hu : ContDiffOn ℝ 1 u V) {x : E} {r R : ℝ} (hR : 0 < R)
    (hV : closedBall (f x) R ⊆ V) (hm : MapsTo f (ball x r) (ball (f x) (R / 2))) :
    HasWeakExtDerivOn μ ⟨ball x r, isOpen_ball⟩ (pullbackForm f u)
      (pullbackForm f fun y ↦ Covector.toCovector (extDeriv (fun z ↦ (u z).ofCovector) y)) := by
  let B : Opens E := ⟨ball x r, isOpen_ball⟩
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨g, hg, hlip, ht, hd⟩ := hf.exists_seq_contDiff_lipschitzWith_tendstoUniformly_ae_fderiv
    (isCompact_closedBall x r)
  have hm' : ∀ᶠ i in atTop, MapsTo (g i) B (closedBall (f x) R) := by
    filter_upwards [Metric.tendstoUniformly_iff.1 ht _ (half_pos hR)] with i hi
    intro y hy
    apply mem_closedBall.2
    exact (dist_triangle_left _ _ (f y)).trans (by
      linarith [hi y, mem_ball.1 (hm hy), dist_comm (f y) (g i y)])
  have hac := (Measure.absolutelyContinuous_isAddHaarMeasure μ Measure.addHaar).restrict
    (closedBall x r)
  have hlim {j : ℕ} {v : F → Covector F j} (hv : ContinuousOn v V) :=
    tendsto_eLpNorm_sub_pullbackForm ENNReal.one_ne_top (isCompact_closedBall (f x) R)
      (hv.mono hV) (.of_forall fun i ↦ (hlip i).lipschitzOnWith) hm'
      (.of_forall ht.tendsto_at)
      (ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall (hd.filter_mono hac.ae_le))
  have hω : ContDiffOn ℝ 1 (fun y ↦ (u y).ofCovector) V := by
    simpa only [Function.comp_def, Covector.ofCovectorL_apply] using
      (Covector.ofCovectorL F k).contDiff.comp_contDiffOn hu
  have hw : ContinuousOn (fun y ↦ Covector.toCovector
      (extDeriv (fun z ↦ (u z).ofCovector) y)) V := by
    simpa only [Function.comp_def, Covector.ofCovectorL_symm_apply] using
      (Covector.ofCovectorL F (k + 1)).symm.continuous.comp_continuousOn
        (contDiffOn_extDeriv (r := 0) hω V.isOpen (by simp)).continuousOn
  exact hasWeakExtDerivOn_of_tendsto_eLpNorm (hm'.mono fun i hi ↦
    hasWeakExtDerivOn_pullback_of_contDiff (hg i) (hi.mono_right hV) hω)
    (hlim hu.continuousOn) (hlim hw)

/-- A locally Lipschitz map pulls back a C¹ form and its classical exterior derivative
to a weak exterior derivative pair. The source and target may have different dimensions. -/
theorem _root_.ContDiffOn.hasWeakExtDerivOn_pullback (hu : ContDiffOn ℝ 1 u V)
    (hf : LocallyLipschitzOn U f) (hm : MapsTo f U V) :
    HasWeakExtDerivOn μ U (pullbackForm f u)
      (pullbackForm f fun y ↦ Covector.toCovector (extDeriv (fun z ↦ (u z).ofCovector) y)) := by
  refine hasWeakExtDerivOn_iff_locally.2 fun x hx ↦ ?_
  obtain ⟨L, s, hs, hl⟩ := hf hx
  rw [U.isOpen.nhdsWithin_eq hx] at hs
  obtain ⟨g, hg, heq⟩ := hl.extend_finite_dimension
  obtain ⟨R, hR, hV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (V.isOpen.mem_nhds (heq (mem_of_mem_nhds hs) ▸ hm hx : g x ∈ V))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hs (hg.continuous.continuousAt (x := x) (ball_mem_nhds (g x) (half_pos hR))))
  have he {j : ℕ} (v : F → Covector F j) :
      pullbackForm g v =ᵐ[μ.restrict (ball x r)] pullbackForm f v := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hey : g =ᶠ[𝓝 y] f := (isOpen_ball.eventually_mem hy).mono fun z hz ↦
      (heq (hsub hz).1).symm
    simp only [pullbackForm_apply, hey.eq_of_nhds, hey.fderiv_eq]
  have h := hasWeakExtDerivOn_pullback_ball (μ := μ) hg hu hR hV
    (r := r) (fun _ hy ↦ (hsub hy).2)
  exact ⟨_, mem_ball_self hr, (h.congr_ae (he _)).congr_ae_deriv (he _)⟩

end Smooth

open scoped ENNReal

variable [MeasurableSpace F] {ν : Measure F} {C p : ℝ≥0∞}

section Weak

variable [BorelSpace F] [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]

open WpForm in
private theorem pullback_of_memLp_one (h : HasWeakExtDerivOn ν V u w)
    (hu : MemLp u 1 (ν.restrict V)) (hw : MemLp w 1 (ν.restrict V))
    (hf : LipschitzOnWith K f U) (hm : MapsTo f U V) (hC : C ≠ ⊤)
    (hmap : (μ.restrict U).map f ≤ C • ν.restrict V) :
    HasWeakExtDerivOn μ U (pullbackForm f u) (pullbackForm f w) := by
  let v := WpForm.mk (hu.toLp _) (hw.toLp _)
    ((h.congr_ae hu.coeFn_toLp.symm).congr_ae_deriv hw.coeFn_toLp.symm)
  obtain ⟨a, b, hb, heq, ht⟩ := exists_contDiffOn_approximation ENNReal.one_ne_top v
  let c (i : ℕ) (y : F) := Covector.toCovector (_root_.extDeriv (fun z ↦ (b i z).ofCovector) y)
  have hb₁ (i) := (hb i).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hc (i) : extDeriv (a i) =ᵐ[ν.restrict V] c i :=
    ((hasWeakExtDerivOn (a i)).congr_ae (heq i)).ae_eq_extDeriv (hb₁ i)
  have hfm : AEMeasurable f (μ.restrict U) :=
    hf.continuousOn.aemeasurable U.isOpen.measurableSet
  have hd := hf.ae_norm_fderiv_le ℝ (μ := μ) U.isOpen
  let T (j : ℕ) := pullbackFormL (k := j) (p := 1) hfm hC hmap hd
  have hcl := isClosed_weakExtDerivPMap (μ := μ) (Ω := U) (p := 1) (k := k)
  rw [LinearPMap.IsClosed] at hcl
  have hlim := ((T k ∘L value).continuous.continuousAt.tendsto.comp ht).prodMk_nhds
    ((T (k + 1) ∘L extDeriv).continuous.continuousAt.tendsto.comp ht)
  have hgraph := hcl.mem_of_tendsto hlim <| .of_forall fun i ↦
    mem_graph_weakExtDerivPMap_iff.mpr <|
      (((hb₁ i).hasWeakExtDerivOn_pullback hf.locallyLipschitzOn hm).congr_ae
        (coeFn_pullbackFormL hfm hC hmap hd (heq i)).symm).congr_ae_deriv
        (coeFn_pullbackFormL hfm hC hmap hd (hc i)).symm
  have hv : value v =ᵐ[ν.restrict V] u := by rw [value_mk]; exact hu.coeFn_toLp
  have hv' : extDeriv v =ᵐ[ν.restrict V] w := by rw [extDeriv_mk]; exact hw.coeFn_toLp
  exact ((mem_graph_weakExtDerivPMap_iff.mp hgraph).congr_ae
    (coeFn_pullbackFormL hfm hC hmap hd hv)).congr_ae_deriv
    (coeFn_pullbackFormL hfm hC hmap hd hv')

/-- Pullback commutes with the weak exterior derivative for locally Lipschitz maps of
bounded compression. The pushforward bound ensures that changing representatives on a
null set has no effect. Neither the form nor its derivative needs global integrability. -/
theorem HasWeakExtDerivOn.pullback (h : HasWeakExtDerivOn ν V u w)
    (hf : LocallyLipschitzOn U f) (hm : MapsTo f U V) (hC : C ≠ ⊤)
    (hmap : (μ.restrict U).map f ≤ C • ν.restrict V) :
    HasWeakExtDerivOn μ U (pullbackForm f u) (pullbackForm f w) := by
  refine hasWeakExtDerivOn_iff_locally.2 fun x hx ↦ ?_
  obtain ⟨R, hR, hV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (V.isOpen.mem_nhds (hm hx))
  let W : Opens F := ⟨ball (f x) R, isOpen_ball⟩
  have hWV : W ≤ V := ball_subset_closedBall.trans hV
  obtain ⟨L, s, hs, hl⟩ := hf hx
  rw [U.isOpen.nhdsWithin_eq hx] at hs
  have hfx := hf.continuousOn.continuousAt (U.isOpen.mem_nhds hx)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs
    (inter_mem (U.isOpen.mem_nhds hx) (hfx (ball_mem_nhds (f x) hR))))
  let B : Opens E := ⟨ball x r, isOpen_ball⟩
  have hBW : MapsTo f B W := fun _ hy ↦ (hsub hy).2.2
  have hmem {j : ℕ} {g : F → Covector F j} (hg : LocallyIntegrableOn g V ν) :
      MemLp g 1 (ν.restrict W) := memLp_one_iff_integrable.mpr
    ((hg.integrableOn_compact_subset hV (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
  refine ⟨B, mem_ball_self hr, pullback_of_memLp_one (h.mono hWV)
    (hmem h.locallyIntegrableOn) (hmem h.locallyIntegrableOn_deriv)
    (hl.mono (hsub.trans inter_subset_left)) hBW hC ?_⟩
  have hfm : AEMeasurable f (μ.restrict U) :=
    hf.continuousOn.aemeasurable U.isOpen.measurableSet
  have hle := Measure.restrict_mono_measure hmap (W : Set F)
  rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset hWV,
    Measure.restrict_map_of_aemeasurable hfm W.isOpen.measurableSet] at hle
  apply le_trans _ hle
  apply Measure.map_mono_of_aemeasurable _ hfm.restrict
  rw [Measure.restrict_restrict' U.isOpen.measurableSet]
  exact Measure.restrict_mono_set _ (fun y hy ↦ ⟨hBW hy, (hsub hy).2.1⟩)

namespace WpForm

variable [Fact (1 ≤ p)] (hf : LocallyLipschitzOn U f) (hm : MapsTo f U V) (hC : C ≠ ⊤)
  (hmap : (μ.restrict U).map f ≤ C • ν.restrict V)
  (hd : ∀ᵐ x ∂μ.restrict U, ‖fderiv ℝ f x‖ ≤ K)

include hm in
private theorem hasWeakExtDerivOn_pullbackFormL (v : WpForm ν V p k) :
    HasWeakExtDerivOn μ U
      (pullbackFormL (hf.continuousOn.aemeasurable U.isOpen.measurableSet) hC hmap hd (value v))
      (pullbackFormL (hf.continuousOn.aemeasurable U.isOpen.measurableSet) hC hmap hd
        (extDeriv v)) := by
  have hfm : AEMeasurable f (μ.restrict U) := hf.continuousOn.aemeasurable U.isOpen.measurableSet
  exact (((hasWeakExtDerivOn v).pullback hf hm hC hmap).congr_ae
    (coeFn_pullbackFormL hfm hC hmap hd .rfl).symm).congr_ae_deriv
    (coeFn_pullbackFormL hfm hC hmap hd .rfl).symm

/-- The bounded pullback of Sobolev forms by a locally Lipschitz map with bounded
derivative and dominated pushforward. Both bounds may be essential bounds. -/
def pullback : WpForm ν V p k →L[ℝ] WpForm μ U p k where
  toFun v := mk _ _ (hasWeakExtDerivOn_pullbackFormL hf hm hC hmap hd v)
  map_add' v v' := by apply ext; simp
  map_smul' c v := by apply ext; simp
  cont := by
    apply isClosedEmbedding_value_prod_extDeriv.isInducing.continuous_iff.mpr
    simp only [Function.comp_def, ContinuousLinearMap.prod_apply, value_mk, extDeriv_mk]
    fun_prop

/-- The value of the pullback is the Lᵖ pullback of the value. -/
@[simp]
theorem value_pullback (v : WpForm ν V p k) :
    value (pullback hf hm hC hmap hd v) =
      pullbackFormL (hf.continuousOn.aemeasurable U.isOpen.measurableSet) hC hmap hd (value v) :=
  value_mk _ _ _

/-- Pullback by the identity fixes every Sobolev form. -/
@[simp]
theorem pullback_id_apply (hi : LocallyLipschitzOn U (id : E → E))
    (hiU : MapsTo (id : E → E) U U)
    (hμ : (μ.restrict U).map id ≤ C • μ.restrict U)
    (hD : ∀ᵐ x ∂μ.restrict U, ‖fderiv ℝ (id : E → E) x‖ ≤ K)
    (v : WpForm μ U p k) : pullback hi hiU hC hμ hD v = v :=
  ext (by simp)

/-- Pullback commutes with weak exterior differentiation in Lᵖ. -/
@[simp]
theorem extDeriv_pullback (v : WpForm ν V p k) :
    extDeriv (pullback hf hm hC hmap hd v) =
      pullbackFormL (hf.continuousOn.aemeasurable U.isOpen.measurableSet) hC hmap hd (extDeriv v) :=
  extDeriv_mk _ _ _

/-- Pullback is a cochain map on the graph spaces. -/
@[simp]
theorem extDerivForm_pullback (v : WpForm ν V p k) :
    extDerivForm (pullback hf hm hC hmap hd v) =
      pullback hf hm hC hmap hd (extDerivForm v) :=
  ext (by simp)

/-- Pullback acts almost everywhere on the jet by pulling back its two components
in their respective degrees. -/
theorem coeFn_pullback (v : WpForm ν V p k) :
    (pullback hf hm hC hmap hd v).val =ᵐ[μ.restrict U] fun x ↦ WithLp.toLp 2
      (pullbackForm f (fun y ↦ (v.val y).fst) x, pullbackForm f (fun y ↦ (v.val y).snd) x) := by
  let w := pullback hf hm hC hmap hd v
  have hv : value w =ᵐ[μ.restrict U] pullbackForm f (fun y ↦ (v.val y).fst) := by
    rw [value_pullback]
    exact coeFn_pullbackFormL _ _ _ _ (coeFn_value v)
  have hw : extDeriv w =ᵐ[μ.restrict U] pullbackForm f (fun y ↦ (v.val y).snd) := by
    rw [extDeriv_pullback]
    exact coeFn_pullbackFormL _ _ _ _ (coeFn_extDeriv v)
  filter_upwards [coeFn_value w, coeFn_extDeriv w, hv, hw] with x h₁ h₂ h₃ h₄
  exact (WithLp.ext_iff 2).2 (Prod.ext (h₁.symm.trans h₃) (h₂.symm.trans h₄))

/-- The larger of the two pointwise growth bounds controls the graph norm,
including at infinite exponent. -/
theorem norm_pullback_le (v : WpForm ν V p k) :
    ‖pullback hf hm hC hmap hd v‖ ≤
      max ((K : ℝ) ^ k) ((K : ℝ) ^ (k + 1)) * (C ^ (1 / p).toReal).toReal * ‖v‖ := by
  have hfm := hf.continuousOn.aemeasurable U.isOpen.measurableSet (μ := μ)
  rw [mul_assoc, ← Submodule.norm_coe v, ← Submodule.norm_coe]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Lp.norm_compOfMapLeSmul_le (𝕜 := ℝ) hfm hC hmap v.val) (by positivity))
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hd, coeFn_pullback hf hm hC hmap hd v,
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hfm hC hmap v.val] with x hx hw hv
  rw [hw, hv, Function.comp_apply]
  refine WithLp.prod_mul_norm_le_mul_norm (c := 1) ?_ ?_ |>.trans' (one_mul _).symm.le
  · rw [one_mul, WithLp.toLp_fst]
    exact (norm_pullbackForm_le hx _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [one_mul, WithLp.toLp_snd]
    exact (norm_pullbackForm_le hx _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- For finite exponents pullback preserves zero boundary values when preimages of
compact subsets of the target are compact in the source. -/
theorem pullback_mem_wpForm0Submodule (hp : p ≠ ⊤)
    (hproper : ∀ s ⊆ (V : Set F), IsCompact s → IsCompact ((U : Set E) ∩ f ⁻¹' s))
    {v : WpForm ν V p k} (hv : v ∈ wpForm0Submodule ν V p k) :
    pullback hf hm hC hmap hd v ∈ wpForm0Submodule μ U p k := by
  have hc := (wpForm0Submodule μ U p k).isClosed.preimage
    (pullback (p := p) (k := k) hf hm hC hmap hd).continuous
  refine closure_minimal ?_ hc ((mem_wpForm0Submodule_iff v).mp hv)
  rintro _ ⟨φ, rfl⟩
  let b := (U : Set E).indicator (pullbackForm f φ)
  have hK := hproper _ φ.tsupport_subset φ.hasCompactSupport.isCompact
  have hs : tsupport b ⊆ (U : Set E) ∩ f ⁻¹' tsupport φ := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    have hxU := Set.support_indicator_subset hx
    refine ⟨hxU, ?_⟩
    rw [mem_preimage]
    by_contra h
    exact hx (by simp [b, hxU, pullbackForm_apply, image_eq_zero_of_notMem_tsupport h,
      ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply])
  refine mem_wpForm0Submodule_of_hasCompactSupport hp _ (u := b) ?_
    (hK.of_isClosed_subset (isClosed_tsupport _) hs)
    (hs.trans inter_subset_left)
  rw [value_pullback, value_ofTestFunctionL]
  exact (coeFn_pullbackFormL _ _ _ _ (TestFunction.coeFn_ambientToLp φ)).trans
    (indicator_ae_eq_restrict U.isOpen.nullMeasurableSet).symm

end WpForm

/-- A differentiable change of variables with bounded derivative and a differentiable
left inverse of bounded derivative induces a bounded cochain map on Sobolev forms.
The bound on the inverse is needed only along the image. In particular this applies
to C¹ diffeomorphisms between open sets whose forward and inverse derivatives are
uniformly bounded. Neither open set needs to be convex. -/
theorem _root_.DifferentiableOn.exists_wpForm_pullback_of_leftInvOn
    {W : Opens E} {φ ψ : E → E} {L : ℝ≥0} (hφ : DifferentiableOn ℝ φ U)
    (hψ : DifferentiableOn ℝ ψ W) (hm : MapsTo φ U W) (hi : LeftInvOn ψ φ U)
    (hK : ∀ x ∈ (U : Set E), ‖fderiv ℝ φ x‖ ≤ K)
    (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ ψ (φ x)‖ ≤ L)
    (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ T : ∀ k : ℕ, WpForm μ W p k →L[ℝ] WpForm μ U p k, ∀ k,
      ‖T k‖ ≤ max ((K : ℝ) ^ k) ((K : ℝ) ^ (k + 1)) *
        ((L : ℝ) ^ Module.finrank ℝ E) ^ (1 / p).toReal ∧
      ∀ v, (∀ u : E → Covector E k, WpForm.value v =ᵐ[μ.restrict W] u →
        WpForm.value (T k v) =ᵐ[μ.restrict U] pullbackForm φ u) ∧
        WpForm.extDerivForm (T k v) = T (k + 1) (WpForm.extDerivForm v) := by
  have hf : LocallyLipschitzOn U φ := by
    intro x hx
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp U.isOpen x hx
    refine ⟨K, ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), ?_⟩
    exact (convex_ball x r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦ hφ.differentiableAt (U.isOpen.mem_nhds (hrU hy)))
      (fun y hy ↦ hK y (hrU hy))
  have hmap := map_restrict_le_smul_restrict_of_leftInvOn_of_norm_fderiv_le μ
    (hf.continuousOn.aemeasurable U.isOpen.measurableSet) W.isOpen hψ hm hi hL
  have hd := (ae_restrict_mem (μ := μ) U.isOpen.measurableSet).mono hK
  refine ⟨fun _ ↦ WpForm.pullback hf hm ENNReal.ofReal_ne_top hmap hd, fun k ↦ ⟨?_, ?_⟩⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simpa only [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity :
      0 ≤ (L : ℝ) ^ Module.finrank ℝ E)] using
        WpForm.norm_pullback_le hf hm ENNReal.ofReal_ne_top hmap hd v
  · intro v
    refine ⟨fun u hu ↦ ?_, WpForm.extDerivForm_pullback _ _ _ _ _ _⟩
    rw [WpForm.value_pullback]
    exact coeFn_pullbackFormL _ _ _ _ hu

end Weak

end TauCeti

namespace OpenPartialHomeomorph

open TauCeti TauCeti.WpForm
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (e : OpenPartialHomeomorph E E)
  {K L : ℝ≥0} (he : LipschitzOnWith K e e.source) (hi : LipschitzOnWith L e.symm e.target)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

private def wpFormPullback :
    WpForm volume ⟨e.target, e.open_target⟩ p k →L[ℝ] WpForm volume ⟨e.source, e.open_source⟩ p k :=
  WpForm.pullback (U := ⟨e.source, e.open_source⟩) (V := ⟨e.target, e.open_target⟩)
    he.locallyLipschitzOn e.mapsTo (by finiteness)
    (e.map_restrict_volume_le_smul hi) (he.ae_norm_fderiv_le ℝ e.open_source)

private theorem wpFormPullback_symm_wpFormPullback
    (v : WpForm volume ⟨e.target, e.open_target⟩ p k) :
    e.symm.wpFormPullback hi he (e.wpFormPullback he hi v) = v := by
  apply WpForm.ext
  unfold wpFormPullback
  -- The inverse chart has source `e.target` and target `e.source` by definition.
  erw [value_pullback, value_pullback]
  exact e.pullbackFormL_symm_pullbackFormL he hi (value v)

variable (p k) in
/-- Bi-Lipschitz changes of variables give continuous linear equivalences of Sobolev
spaces of differential forms, in all degrees and for all exponents from one to infinity. -/
def wpFormEquiv :
    WpForm volume ⟨e.target, e.open_target⟩ p k ≃L[ℝ] WpForm volume ⟨e.source, e.open_source⟩ p k :=
  ContinuousLinearEquiv.ofContinuousLinearMap (e.wpFormPullback he hi)
    (e.symm.wpFormPullback hi he)
    (ContinuousLinearMap.ext (e.symm.wpFormPullback_symm_wpFormPullback hi he))
    (ContinuousLinearMap.ext (e.wpFormPullback_symm_wpFormPullback he hi))

variable (p k) in
/-- The inverse equivalence is pullback by the inverse chart. -/
@[simp]
theorem wpFormEquiv_symm : (e.wpFormEquiv he hi p k).symm = e.symm.wpFormEquiv hi he p k := by
  unfold wpFormEquiv
  exact ContinuousLinearEquiv.symm_ofContinuousLinearMap _ _ _ _

-- Apply the chart rules before `Opens.coe_mk` changes the implicit Lᵖ domains.
/-- Pulling back by the chart and then its inverse fixes the form. -/
@[simp↓]
theorem wpFormEquiv_symm_wpFormEquiv (v : WpForm volume ⟨e.target, e.open_target⟩ p k) :
    e.symm.wpFormEquiv hi he p k (e.wpFormEquiv he hi p k v) = v := by
  rw [← wpFormEquiv_symm]
  exact (e.wpFormEquiv he hi p k).symm_apply_apply v

/-- Pulling back by the inverse chart and then the chart fixes the form. -/
@[simp↓]
theorem wpFormEquiv_wpFormEquiv_symm (v : WpForm volume ⟨e.source, e.open_source⟩ p k) :
    e.wpFormEquiv he hi p k (e.symm.wpFormEquiv hi he p k v) = v := by
  rw [← wpFormEquiv_symm]
  exact (e.wpFormEquiv he hi p k).apply_symm_apply v

/-- The forward equivalence acts by the Sobolev pullback with volume distortion at most
the inverse Lipschitz constant raised to the ambient dimension. -/
theorem wpFormEquiv_apply (v : WpForm volume ⟨e.target, e.open_target⟩ p k) :
    e.wpFormEquiv he hi p k v =
      WpForm.pullback (U := ⟨e.source, e.open_source⟩) he.locallyLipschitzOn e.mapsTo
        (by finiteness) (e.map_restrict_volume_le_smul hi)
        (he.ae_norm_fderiv_le ℝ e.open_source) v := by
  unfold wpFormEquiv wpFormPullback
  exact congrFun (ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _) v

/-- The equivalence intertwines successive differentials of the Sobolev complexes. -/
@[simp↓]
theorem extDerivForm_wpFormEquiv (v : WpForm volume ⟨e.target, e.open_target⟩ p k) :
    extDerivForm (e.wpFormEquiv he hi p k v) = e.wpFormEquiv he hi p (k + 1) (extDerivForm v) := by
  rw [wpFormEquiv_apply, wpFormEquiv_apply, extDerivForm_pullback]

private theorem wpFormEquiv_mem (hp : p ≠ ⊤)
    {v : WpForm volume ⟨e.target, e.open_target⟩ p k}
    (hv : v ∈ wpForm0Submodule volume ⟨e.target, e.open_target⟩ p k) :
    e.wpFormEquiv he hi p k v ∈ wpForm0Submodule volume ⟨e.source, e.open_source⟩ p k := by
  rw [wpFormEquiv_apply]
  refine pullback_mem_wpForm0Submodule _ _ _ _ _ hp (fun s hs hc ↦ ?_) hv
  rw [Opens.coe_mk, ← e.symm_image_eq_source_inter_preimage hs]
  exact hc.image_of_continuousOn (e.symm.continuousOn.mono hs)

/-- The equivalence restricts to a bijection between the zero-boundary spaces. -/
@[simp↓]
theorem wpFormEquiv_mem_wpForm0Submodule_iff (hp : p ≠ ⊤)
    (v : WpForm volume ⟨e.target, e.open_target⟩ p k) :
    e.wpFormEquiv he hi p k v ∈ wpForm0Submodule volume ⟨e.source, e.open_source⟩ p k ↔
      v ∈ wpForm0Submodule volume ⟨e.target, e.open_target⟩ p k := by
  refine ⟨fun hv ↦ ?_, e.wpFormEquiv_mem he hi hp⟩
  rw [← e.wpFormEquiv_symm_wpFormEquiv he hi v]
  exact e.symm.wpFormEquiv_mem hi he hp hv

end OpenPartialHomeomorph
