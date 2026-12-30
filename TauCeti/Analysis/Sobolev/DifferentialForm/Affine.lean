/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Covector.Pullback
public import TauCeti.Analysis.Sobolev.DifferentialForm.Zero
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Affine
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.Topology.Algebra.Module.Equiv.SMul

/-!
# Affine pullback of Sobolev differential forms

An invertible affine change of variables preserves the weak exterior derivative. Transporting
the scalar test and its directions together gives the result directly for locally integrable
forms, even when individual coefficients have no weak gradient. The argument uses the
same transport of tests as `HasWeakDivergenceOn.pullback_continuousLinearEquiv`, now
applied to the alternating sum of all derivative terms.

For `F x = B x + b`, the pullback on degree-`k` forms has norm at most
`‖B‖ ^ k * |det B| ^ (-1 / p)` on `Lᵖ`, including the essential supremum case. Restricting
`Measure.map_affine_addHaar_eq_smul` gives the change of measure on arbitrary sets.
The bound is attained for dilations on the full inverse image.

`ContinuousLinearEquiv.pullbackWpForm` acts on the graph spaces and commutes with
`WpForm.extDerivForm`. If the affine map carries the source onto the target, pullback in
the opposite direction is its inverse and zero boundary values correspond.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {k : ℕ} {p : ℝ≥0∞}

/-- Pullback by an invertible affine map commutes with weak exterior differentiation.
The source need only map into the open set on which the weak derivative is given. -/
theorem TauCeti.HasWeakExtDerivOn.pullback_affine {U V : Opens E}
    {u : E → Covector E k}
    {w : E → Covector E (k + 1)} (h : HasWeakExtDerivOn μ V u w)
    (B : E ≃L[ℝ] E) (b : E) (hUV : MapsTo (fun x ↦ B x + b) U V) :
    HasWeakExtDerivOn μ U (fun x ↦ Covector.pullbackL k (B : E →L[ℝ] E) (u (B x + b)))
      (fun x ↦ Covector.pullbackL (k + 1) (B : E →L[ℝ] E) (w (B x + b))) := by
  have hloc {j : ℕ} {f : E → Covector E j} (hf : LocallyIntegrableOn f V μ) :
      LocallyIntegrableOn (fun x ↦ Covector.pullbackL j (B : E →L[ℝ] E) (f (B x + b))) U μ :=
    (Covector.pullbackL j (B : E →L[ℝ] E)).locallyIntegrableOn_comp
      ((hf.comp_add_right_of_mapsTo (mapsTo_preimage (· + b) V)
        ).comp_continuousLinearEquiv_of_mapsTo B hUV)
  refine hasWeakExtDerivOn_iff_testFunction.mpr
    ⟨hloc h.locallyIntegrableOn, hloc h.locallyIntegrableOn_deriv, fun φ v ↦ ?_⟩
  let W : Opens E := ⟨(· + b) ⁻¹' V, V.isOpen.preimage (by fun_prop)⟩
  have hBW : MapsTo B U W := hUV
  have hWV : MapsTo (· + b) W V := mapsTo_preimage _ _
  let ψ := translateTestFunction hWV (B.transportTestFunction ℝ hBW φ)
  -- Change variables in the tested coefficient and in each directional integral.
  have hint (f : E → ℝ) :
      |LinearMap.det (B : E →ₗ[ℝ] E)|⁻¹ • (∫ y, f y ∂μ) = ∫ x, f (B x + b) ∂μ := by
    simpa [add_comm b] using
      ((B : E →ₗ[ℝ] E).integral_preimage_affine b f univ μ).symm
  have he := congrArg (fun r : ℝ ↦ |LinearMap.det (B : E →ₗ[ℝ] E)|⁻¹ • r)
    (h.integral_testFunction ψ (B ∘ v))
  rw [smul_neg, Finset.smul_sum] at he
  simp only [smul_comm |LinearMap.det (B : E →ₗ[ℝ] E)|⁻¹ ((-1 : ℝ) ^ _), hint] at he
  simpa [ψ, ContinuousLinearEquiv.lineDeriv_transportTestFunction, Function.comp_def,
    Fin.removeNth_comp] using he

namespace ContinuousLinearEquiv

variable (B : E ≃L[ℝ] E) (b : E) [Fact (1 ≤ p)]

section Lp

variable {U V : Set E} (hUV : MapsTo (fun x ↦ B x + b) U V)

include hUV in
private theorem map_restrict_affine_le (μ : Measure E) [μ.IsAddHaarMeasure] :
    (μ.restrict U).map (fun x ↦ B x + b) ≤
      ENNReal.ofReal |(B : E →L[ℝ] E).det|⁻¹ • μ.restrict V := by
  have he : MeasurableEmbedding (fun x ↦ B x + b) :=
    (measurableEmbedding_addRight b).comp B.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hmap : μ.map (fun x ↦ B x + b) = ENNReal.ofReal |(B : E →L[ℝ] E).det|⁻¹ • μ := by
    simpa only [add_comm b, abs_inv, det_coe] using Measure.map_affine_addHaar_eq_smul μ B b
  rw [← Measure.restrict_smul, ← hmap, he.restrict_map]
  exact Measure.map_mono (Measure.restrict_mono hUV.subset_preimage le_rfl) he.measurable

/-- Pullback of `Lᵖ` forms by `x ↦ B x + b`, with the linear part acting on each argument.
The source and target may be arbitrary sets. -/
def pullbackFormLp :
    Lp (Covector E k) p (μ.restrict V) →L[ℝ] Lp (Covector E k) p (μ.restrict U) :=
  (Covector.pullbackL k (B : E →L[ℝ] E)).compLpL p (μ.restrict U) ∘L
    Lp.compOfMapLeSmul ℝ (by fun_prop) ENNReal.ofReal_ne_top (B.map_restrict_affine_le b hUV μ)

/-- Almost everywhere, affine pullback is composition followed by covector pullback. -/
theorem coeFn_pullbackFormLp (u : Lp (Covector E k) p (μ.restrict V)) :
    B.pullbackFormLp b hUV u =ᵐ[μ.restrict U]
      fun x ↦ Covector.pullbackL k (B : E →L[ℝ] E) (u (B x + b)) := by
  rw [pullbackFormLp, ContinuousLinearMap.comp_apply]
  refine ((Covector.pullbackL k (B : E →L[ℝ] E)).coeFn_compLpL _).trans ?_
  filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (by fun_prop) ENNReal.ofReal_ne_top
    (B.map_restrict_affine_le b hUV μ) u] with x hx
  exact congrArg (Covector.pullbackL k (B : E →L[ℝ] E)) hx

include hUV in
private theorem norm_le_of_ae_eq_affine_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : F →L[ℝ] F} {K : ℝ} (hT : ‖T‖ ≤ K) {u : Lp F p (μ.restrict V)}
    {v : Lp F p (μ.restrict U)} (he : v =ᵐ[μ.restrict U] fun x ↦ T (u (B x + b))) :
    ‖v‖ ≤ K * |(B : E →L[ℝ] E).det| ^ (-1 / p.toReal) * ‖u‖ := by
  have hm := B.map_restrict_affine_le b hUV μ
  have hle := Lp.norm_compOfMapLeSmul_le (𝕜 := ℝ) (by fun_prop) ENNReal.ofReal_ne_top hm u
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
    Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)] at hle
  rw [mul_assoc]
  refine (Lp.norm_le_mul_norm_of_ae_le_mul ?_).trans
    (mul_le_mul_of_nonneg_left (by simpa [neg_div] using hle) ((norm_nonneg T).trans hT))
  filter_upwards [he, Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (by fun_prop)
    ENNReal.ofReal_ne_top hm u] with x hx hy
  rw [hx, hy]
  exact T.le_of_opNorm_le hT _

/-- The degree-dependent affine scaling bound, valid also for `p = ∞`. -/
theorem norm_pullbackFormLp_le (u : Lp (Covector E k) p (μ.restrict V)) :
    ‖B.pullbackFormLp b hUV u‖ ≤
      ‖(B : E →L[ℝ] E)‖ ^ k * |(B : E →L[ℝ] E).det| ^ (-1 / p.toReal) * ‖u‖ :=
  B.norm_le_of_ae_eq_affine_comp b hUV (Covector.norm_pullbackL_le k _)
    (B.coeFn_pullbackFormLp b hUV u)

/-- For a dilation followed by translation the pullback bound is exact on the full preimage.
The exponent is `k - dim E / p`, with the second term zero for `p = ∞`. -/
theorem norm_pullbackFormLp_smulLeft (c : ℝˣ)
    (hU : U = (fun x ↦ (c : ℝ) • x + b) ⁻¹' V)
    (u : Lp (Covector E k) p (μ.restrict V)) :
    ‖(ContinuousLinearEquiv.smulLeft c : E ≃L[ℝ] E).pullbackFormLp b
        (U := U) (by
          simp only [hU, smulLeft_apply_apply, Units.smul_def]
          exact mapsTo_preimage _ _) u‖ =
      |(c : ℝ)| ^ ((k : ℝ) - Module.finrank ℝ E / p.toReal) * ‖u‖ := by
  let D : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft c
  have hD : (D : E →L[ℝ] E) = (c : ℝ) • ContinuousLinearMap.id ℝ E := by
    rw [ContinuousLinearEquiv.coe_smulLeft, Units.smul_def]
  have hm : MapsTo (fun x ↦ D x + b) U V := by
    simp only [D, hU, smulLeft_apply_apply, Units.smul_def]
    exact mapsTo_preimage _ _
  have he : D.pullbackFormLp b hm u =ᵐ[μ.restrict U]
      (c : ℝ) ^ k • fun x ↦ u ((c : ℝ) • x + b) := by
    filter_upwards [D.coeFn_pullbackFormLp b hm u] with x hx
    rw [hx, hD, Covector.pullbackL_smul, Covector.pullbackL_id]
    simp [D, Units.smul_def]
  have hs := μ.eLpNorm_comp_smul_restrict_preimage (fun y ↦ u (y + b)) c.ne_zero p
    ((· + b) ⁻¹' V)
  rw [eLpNorm_comp_add_right_restrict_preimage, ← preimage_comp, Function.comp_def] at hs
  rw [Lp.norm_def, eLpNorm_congr_ae he, eLpNorm_const_smul, hU, hs, Lp.norm_def,
    Real.rpow_sub (abs_pos.mpr c.ne_zero), Real.rpow_natCast]
  simp [Real.eNorm_eq_ofReal_abs, Real.rpow_nonneg (abs_nonneg _), div_eq_mul_inv, mul_assoc]

@[simp]
theorem pullbackFormLp_refl (h : MapsTo (fun x ↦ ContinuousLinearEquiv.refl ℝ E x + 0) U U)
    (u : Lp (Covector E k) p (μ.restrict U)) :
    (ContinuousLinearEquiv.refl ℝ E).pullbackFormLp 0 h u = u := by
  apply Lp.ext
  simpa using (ContinuousLinearEquiv.refl ℝ E).coeFn_pullbackFormLp 0 h u

variable {W : Set E} (A : E ≃L[ℝ] E) (a : E) (hVW : MapsTo (fun y ↦ A y + a) V W)

/-- Pullbacks compose in reverse order, with the translation transformed by the outer map. -/
theorem pullbackFormLp_pullbackFormLp (u : Lp (Covector E k) p (μ.restrict W)) :
    B.pullbackFormLp b hUV (A.pullbackFormLp a hVW u) =
      (B.trans A).pullbackFormLp (A b + a)
        (U := U) (by intro x hx; simpa [add_assoc] using hVW (hUV hx)) u := by
  have h := QuasiMeasurePreserving.of_map_le_smul (by fun_prop)
    (B.map_restrict_affine_le b hUV μ)
  apply Lp.ext
  refine (B.coeFn_pullbackFormLp b hUV _).trans (Filter.EventuallyEq.trans ?_
    ((B.trans A).coeFn_pullbackFormLp _ _ _).symm)
  filter_upwards [h.ae_eq_comp (A.coeFn_pullbackFormLp a hVW u)] with x hx
  dsimp only [Function.comp_apply] at hx
  rw [hx, ← ContinuousLinearEquiv.comp_coe, Covector.pullbackL_comp]
  simp [add_assoc]

variable (hVU : MapsTo (fun y ↦ B.symm y + -(B.symm b)) V U)

/-- The two affine changes of coordinates cancel on `Lᵖ` forms. -/
@[simp]
theorem pullbackFormLp_symm_pullbackFormLp (u : Lp (Covector E k) p (μ.restrict V)) :
    B.symm.pullbackFormLp (-(B.symm b)) hVU (B.pullbackFormLp b hUV u) = u := by
  simp [pullbackFormLp_pullbackFormLp]

/-- Pulling back first by the inverse affine map and then by the original recovers the form. -/
@[simp]
theorem pullbackFormLp_pullbackFormLp_symm (u : Lp (Covector E k) p (μ.restrict U)) :
    B.pullbackFormLp b hUV (B.symm.pullbackFormLp (-(B.symm b)) hVU u) = u := by
  simp [pullbackFormLp_pullbackFormLp]

end Lp

variable {U V : Opens E} (hUV : MapsTo (fun x ↦ B x + b) U V)

/-- The graph of weak exterior differentiation is preserved by affine pullback on `Lᵖ`. -/
theorem _root_.TauCeti.HasWeakExtDerivOn.pullbackFormLp
    {u : Lp (Covector E k) p (μ.restrict V)} {w : Lp (Covector E (k + 1)) p (μ.restrict V)}
    (h : HasWeakExtDerivOn μ V u w) (B : E ≃L[ℝ] E) (b : E)
    (hUV : MapsTo (fun x ↦ B x + b) U V) :
    HasWeakExtDerivOn μ U (B.pullbackFormLp b hUV u) (B.pullbackFormLp b hUV w) :=
  ((h.pullback_affine B b hUV).congr_ae (B.coeFn_pullbackFormLp b hUV _).symm).congr_ae_deriv
    (B.coeFn_pullbackFormLp b hUV _).symm

open TauCeti.WpForm

/-- Pullback by the invertible affine map `x ↦ B x + b` on the Sobolev graph spaces. -/
def pullbackWpForm : WpForm μ V p k →L[ℝ] WpForm μ U p k where
  toFun u := WpForm.mk _ _ ((hasWeakExtDerivOn u).pullbackFormLp B b hUV)
  map_add' u v := by apply WpForm.ext; simp
  map_smul' c u := by apply WpForm.ext; simp
  cont := by
    apply isClosedEmbedding_value_prod_extDeriv.isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def, ContinuousLinearMap.prod_apply, value_mk, extDeriv_mk]
    fun_prop

/-- The underlying form of the Sobolev pullback is the `Lᵖ` pullback. -/
@[simp]
theorem value_pullbackWpForm (u : WpForm μ V p k) :
    value (B.pullbackWpForm b hUV u) = B.pullbackFormLp b hUV (value u) := by
  simp [pullbackWpForm]

/-- The weak exterior derivative transforms by pullback in the next degree. -/
@[simp]
theorem extDeriv_pullbackWpForm (u : WpForm μ V p k) :
    extDeriv (B.pullbackWpForm b hUV u) = B.pullbackFormLp b hUV (extDeriv u) := by
  simp [pullbackWpForm]

/-- Affine pullback is a cochain map of the Sobolev de Rham complexes. -/
@[simp]
theorem extDerivForm_pullbackWpForm (u : WpForm μ V p k) :
    extDerivForm (B.pullbackWpForm b hUV u) = B.pullbackWpForm b hUV (extDerivForm u) := by
  apply WpForm.ext
  simp

/-- The graph norm bound uses the larger of the two degree factors, since the jet carries
the Euclidean product norm pointwise. -/
theorem norm_pullbackWpForm_le (u : WpForm μ V p k) :
    ‖B.pullbackWpForm b hUV u‖ ≤
      max (‖(B : E →L[ℝ] E)‖ ^ k) (‖(B : E →L[ℝ] E)‖ ^ (k + 1)) *
        |(B : E →L[ℝ] E).det| ^ (-1 / p.toReal) * ‖u‖ := by
  let h := Wkp.IsChangeOfVariables.continuousLinearEquiv_add (k := 0) B b hUV
  let T := (Covector.pullbackL k (B : E →L[ℝ] E)).withLpProdMap 2
    (Covector.pullbackL (k + 1) (B : E →L[ℝ] E))
  have ht : ‖T‖ ≤ max (‖(B : E →L[ℝ] E)‖ ^ k) (‖(B : E →L[ℝ] E)‖ ^ (k + 1)) := by
    rw [ContinuousLinearMap.norm_withLpProdMap]
    exact max_le_max (Covector.norm_pullbackL_le _ _) (Covector.norm_pullbackL_le _ _)
  let v := B.pullbackWpForm b hUV u
  have hv := coeFn_value v
  have hd := coeFn_extDeriv v
  rw [value_pullbackWpForm] at hv
  rw [extDeriv_pullbackWpForm] at hd
  have he : (v.val : E → FormJet E k) =ᵐ[μ.restrict U] fun x ↦ T (u.val (B x + b)) := by
    filter_upwards [hv, hd, B.coeFn_pullbackFormLp b hUV (value u),
      B.coeFn_pullbackFormLp b hUV (extDeriv u), h.ae_comp (coeFn_value u),
      h.ae_comp (coeFn_extDeriv u)] with x hx hy hx' hy' hx'' hy''
    rw [ContinuousLinearMap.withLpProdMap_apply]
    exact (WithLp.ext_iff 2).2 (Prod.ext
      (hx.symm.trans (hx'.trans (congrArg _ hx''))) (hy.symm.trans (hy'.trans (congrArg _ hy''))))
  simpa only [Submodule.norm_coe, v] using
    B.norm_le_of_ae_eq_affine_comp b hUV ht (u := u.val) (v := v.val) he

/-! ## Composition and inverse changes of variables -/

@[simp]
theorem pullbackWpForm_refl (h : MapsTo (fun x ↦ ContinuousLinearEquiv.refl ℝ E x + 0) U U)
    (u : WpForm μ U p k) :
    (ContinuousLinearEquiv.refl ℝ E).pullbackWpForm 0 h u = u := by
  apply WpForm.ext
  simp

variable {W : Opens E} (A : E ≃L[ℝ] E) (a : E) (hVW : MapsTo (fun y ↦ A y + a) V W)

/-- Composition of affine pullbacks on the graph spaces. -/
theorem pullbackWpForm_pullbackWpForm (u : WpForm μ W p k) :
    B.pullbackWpForm b hUV (A.pullbackWpForm a hVW u) =
      (B.trans A).pullbackWpForm (A b + a)
        (U := U) (by intro x hx; simpa [add_assoc] using hVW (hUV hx)) u := by
  apply WpForm.ext
  simp only [value_pullbackWpForm, pullbackFormLp_pullbackFormLp]

variable (hVU : MapsTo (fun y ↦ B.symm y + -(B.symm b)) V U)

/-- The two affine changes of coordinates cancel on Sobolev forms. -/
@[simp]
theorem pullbackWpForm_symm_pullbackWpForm (u : WpForm μ V p k) :
    B.symm.pullbackWpForm (-(B.symm b)) hVU (B.pullbackWpForm b hUV u) = u := by
  apply WpForm.ext
  simp

/-- Pullback by the inverse followed by pullback by the original map on Sobolev forms. -/
@[simp]
theorem pullbackWpForm_pullbackWpForm_symm (u : WpForm μ U p k) :
    B.pullbackWpForm b hUV (B.symm.pullbackWpForm (-(B.symm b)) hVU u) = u := by
  apply WpForm.ext
  simp

/-! ## Zero boundary values -/

open TestFunction
include hVU

/-- When the inverse takes `V` back into `U`, the pullback of an embedded test form is
again an embedded test form. This support condition matters even for the identity linear part. -/
theorem exists_pullbackWpForm_ofTestFunctionL (φ : 𝓓(V, Covector E k)) :
    ∃ ψ : 𝓓(U, Covector E k), B.pullbackWpForm b hUV (ofTestFunctionL (μ := μ) (p := p) φ) =
      ofTestFunctionL ψ := by
  let W : Opens E := ⟨B.symm ⁻¹' U, U.isOpen.preimage B.symm.continuous⟩
  have hW : MapsTo (· + -b) V W := by
    intro y hy
    exact mem_preimage.mpr (by simpa using hVU hy)
  have hWU : MapsTo B.symm W U := mapsTo_preimage _ _
  let ψ := postcompCLM (Covector.pullbackL k (B : E →L[ℝ] E))
    (B.symm.transportTestFunction ℝ hWU (translateTestFunction hW φ))
  refine ⟨ψ, WpForm.ext ?_⟩
  rw [value_pullbackWpForm, value_ofTestFunctionL, value_ofTestFunctionL]
  let h := Wkp.IsChangeOfVariables.continuousLinearEquiv_add (k := 0) B b hUV
  apply Lp.ext
  refine (B.coeFn_pullbackFormLp b hUV _).trans
    (Filter.EventuallyEq.trans ?_ (coeFn_ambientToLp ψ).symm)
  filter_upwards [h.ae_comp (coeFn_ambientToLp (𝕜 := ℝ) (p := p) (ν := μ.restrict V) φ)]
    with x hx
  simp [ψ, postcompCLM_apply, hx]

/-- Pullback preserves the graph-norm closure of test forms on corresponding domains. -/
theorem pullbackWpForm_mem_wpForm0Submodule (u : WpForm0 μ V p k) :
    B.pullbackWpForm b hUV u ∈ wpForm0Submodule μ U p k := by
  refine WpForm0.denseRange_ofTestFunctionL.induction_on u
    ((wpForm0Submodule μ U p k).isClosed.preimage
      ((B.pullbackWpForm b hUV).continuous.comp continuous_subtypeVal)) ?_
  intro φ
  obtain ⟨ψ, hψ⟩ := B.exists_pullbackWpForm_ofTestFunctionL (μ := μ) (p := p) b hUV hVU φ
  rw [WpForm0.coe_ofTestFunctionL, hψ]
  exact ofTestFunctionL_mem_wpForm0Submodule ψ

/-- On corresponding domains an affine change of variables both preserves and reflects
zero boundary values. -/
theorem pullbackWpForm_mem_wpForm0Submodule_iff (u : WpForm μ V p k) :
    B.pullbackWpForm b hUV u ∈ wpForm0Submodule μ U p k ↔ u ∈ wpForm0Submodule μ V p k := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ B.pullbackWpForm_mem_wpForm0Submodule b hUV hVU ⟨u, hu⟩⟩
  have hinv : MapsTo (fun x ↦ B.symm.symm x + -(B.symm.symm (-(B.symm b)))) U V := by
    simpa using hUV
  rw [← B.pullbackWpForm_symm_pullbackWpForm b hUV hVU u]
  exact B.symm.pullbackWpForm_mem_wpForm0Submodule _ hVU hinv ⟨_, hu⟩

end ContinuousLinearEquiv
