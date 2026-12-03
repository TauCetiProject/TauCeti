/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates

/-!
# Pulling Sobolev one-forms back along a diffeomorphism

Let `M` and `N` be smooth Hausdorff manifolds without boundary modelled on a finite-dimensional
real inner product space `E`, carrying finite bundle atlases (so they are compact), let
`φ : M → N` be a smooth diffeomorphism and `F` a finite-dimensional real normed space. An
`F`-valued one-form `θ` on `N` pulls back to the one-form

`φ^* θ : x ↦ θ (φ x) ∘ dφ_x`

on `M`. This file shows that the pullback is a continuous linear map between the Sobolev spaces
of one-forms

`W^{k,p}(N; T^*N ⊗ F) → W^{k,p}(M; T^*M ⊗ F)`,  `[θ] ↦ [φ^* θ]`,

for every order `k` and every `1 ≤ p ≤ ∞`, and for any finite bundle atlases on either side
(`TauCeti.SobolevSection.compDiffeomorphOneFormL`). It is functorial
(`TauCeti.SobolevSection.compDiffeomorphOneFormL_refl`,
`TauCeti.SobolevSection.compDiffeomorphOneFormL_trans`), hence an isomorphism of Banach spaces with
inverse the pullback along `φ⁻¹` (`TauCeti.SobolevSection.compDiffeomorphOneFormEquiv`), and an
involutive diffeomorphism gives a continuous involution of the Sobolev one-forms
(`TauCeti.SobolevSection.compDiffeomorphOneFormL_comp_self`). Together with the pullback of
sections of trivial bundles (`TauCeti.SobolevSection.compDiffeomorphL`), this is how the deck
translation of a double cover of a torus `ℂ ⧸ Λ'` acts on both the domain `W^{1,p}` and the target
`Lᵖ` of the realization of a Cauchy–Riemann operator on the cover.

**Chart readings.** In chart `i` of an atlas `A` of `M × F` and the same chart of its image atlas
`A.map φ` (`TauCeti.FiniteBundleAtlas.map`), the coordinate expression
`Φᵢ = chart'ᵢ ∘ φ ∘ chartᵢ⁻¹` of `φ` is a change of variables of every order
(`TauCeti.FiniteBundleAtlas.exists_isChangeOfVariables_map`), and its derivative is the
derivative of `φ` in the tangent coordinates at the chart centres
(`MDifferentiableAt.fderiv_writtenInExtChartAt_eq_inTangentCoordinates`). So the reading of
`φ^* θ` at `y` is the reading of `θ` at `Φᵢ y` precomposed with the derivative `DΦᵢ(y)`
(`TauCeti.FiniteBundleAtlas.coord_tangentHom_comp_mfderiv`), and the pullback is, chartwise, a
change of variables followed by multiplication by the smooth operator coefficient
`L ↦ L ∘ DΦᵢ`, which is continuous on Sobolev functions (`TauCeti.Wkp.compL`,
`TauCeti.Wkp.contDiffOnCLMApplyL`). Changes of atlas on both sides
(`TauCeti.SobolevSection.changeAtlas`) give the map for arbitrary atlases.

## Main definitions

* `TauCeti.SobolevSection.compDiffeomorphOneFormL`: the pullback of Sobolev one-forms.
* `TauCeti.SobolevSection.compDiffeomorphOneFormEquiv`: the pullback as an isomorphism.

## Main results

* `TauCeti.FiniteBundleAtlas.coord_tangentHom_comp_mfderiv`: the chart readings of a pulled-back
  one-form.
* `TauCeti.SobolevSection.Represents.compDiffeomorphOneFormL`: the pullback of the class of `θ`
  is the class of `φ^* θ`.
* `TauCeti.SobolevSection.compDiffeomorphOneFormL_refl`,
  `TauCeti.SobolevSection.compDiffeomorphOneFormL_trans`: functoriality.
* `TauCeti.SobolevSection.compDiffeomorphOneFormL_comp_self`: the pullback along an involution is
  an involution.

## References

* R. S. Palais, *Foundations of Global Non-linear Analysis*, Benjamin (1968), §9.
* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer (1998), §2.2.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

universe u


namespace TauCeti

namespace FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- The preferred trivialization of a trivial bundle is the identity on fibres. -/
private theorem continuousLinearMapAt_trivializationAt_trivial_apply [NormedSpace ℝ F]
    (c x : M) (w : F) :
    (trivializationAt F (Trivial M F) c).continuousLinearMapAt ℝ x w = w := by
  -- The preferred trivialization of `Trivial M F` is `Bundle.Trivial.trivialization M F` by
  -- definition, on which Mathlib's simp lemma applies.
  change (Bundle.Trivial.trivialization M F).continuousLinearMapAt ℝ x w = w
  simp

/-! ### Chart readings of pulled-back one-forms -/

section Reading

variable [NormedSpace ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  (A : FiniteBundleAtlas E M F (Trivial M F)) (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)
  (hφ : ∀ i, closure (φ '' A.dom i) ⊆ (chartAt E (φ (A.center i))).source)

/-- **Readings of a pulled-back one-form.** On the image of chart `i` of `A`, the reading of the
pullback `x ↦ θ (φ x) ∘ dφ_x` of an `F`-valued one-form `θ` on `N` is the reading of `θ` in chart
`i` of the image atlas `A.map φ`, at the image of the point under the coordinate expression of `φ`,
precomposed with the derivative of that coordinate expression. -/
theorem coord_tangentHom_comp_mfderiv
    (θ : ∀ y : N, TangentSpace 𝓘(ℝ, E) y →L[ℝ] Trivial N F y) {i : Fin A.n} {y : E}
    (hy : y ∈ A.image i) :
    A.tangentHom.coord i (fun x : M ↦ (θ (φ x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x)) y =
      ((A.map φ.toHomeomorph hφ).tangentHom.coord i θ
          ((A.map φ.toHomeomorph hφ).chart i (φ ((A.chart i).symm y)))).comp
        (fderiv ℝ (fun y ↦ (A.map φ.toHomeomorph hφ).chart i (φ ((A.chart i).symm y))) y) := by
  have hx : (A.chart i).symm y ∈ A.dom i := A.symm_mem_dom hy
  have hxs : (A.chart i).symm y ∈ (A.chart i).source := A.dom_subset_chart_source i hx
  have hyt : y ∈ (A.chart i).target := by
    obtain ⟨x, hx', rfl⟩ := A.mem_image.1 hy
    exact (A.chart i).map_source (A.dom_subset_chart_source i hx')
  have hφx : φ ((A.chart i).symm y) ∈ ((A.map φ.toHomeomorph hφ).chart i).source :=
    hφ i (subset_closure (mem_image_of_mem φ hx))
  -- The coordinate expression of `φ` is its expression in the extended charts at the centres,
  -- whose derivative is the derivative of `φ` in the tangent coordinates at the centres.
  have hW : (fun y ↦ (A.map φ.toHomeomorph hφ).chart i (φ ((A.chart i).symm y))) =
      writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) (A.center i) φ :=
    (rfl)
  have hφd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ ((A.chart i).symm y) :=
    φ.mdifferentiable (by simp) _
  have key := MDifferentiableAt.fderiv_writtenInExtChartAt_eq_inTangentCoordinates hφd hxs hφx
  rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp, (A.chart i).right_inv hyt]
    at key
  rw [coord_tangentHom]
  -- `rw` cannot see through the instance arguments of the tangent bundle of `N` here.
  erw [coord_tangentHom (A.map φ.toHomeomorph hφ)]
  rw [hW, key]
  simp only [ContinuousLinearMap.inCoordinates, inTangentCoordinates, id]
  rw [((A.map φ.toHomeomorph hφ).chart i).left_inv hφx]
  ext v
  simp only [ContinuousLinearMap.comp_apply, continuousLinearMapAt_trivializationAt_trivial_apply]
  -- The chart `i` of the image atlas is centred at `φ (A.center i)`, so its tangent
  -- trivialization is undone by its inverse at `φ x`, a point of the chart source.
  have hb : φ ((A.chart i).symm y) ∈
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (φ (A.center i))).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hφx
  exact congrArg (θ _) (Trivialization.symmL_continuousLinearMapAt _ hb _).symm

/-- The coordinate expression `y ↦ chart'ᵢ (φ (chartᵢ⁻¹ y))` of `φ` from chart `i` of `A` to
chart `i` of its image atlas. -/
private def coordMap (i : Fin A.n) (y : E) : E :=
  (A.map φ.toHomeomorph hφ).chart i (φ ((A.chart i).symm y))

/-- An open set on which the coordinate expression of `φ` is defined and smooth. -/
private def coordDomain (i : Fin A.n) : Set E :=
  (A.chart i).target ∩ (A.chart i).symm ⁻¹' (φ ⁻¹' ((A.map φ.toHomeomorph hφ).chart i).source)

omit [NormedSpace ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] in
private theorem isOpen_coordDomain (i : Fin A.n) :
    IsOpen (coordDomain A φ hφ i) :=
  (A.chart i).isOpen_inter_preimage_symm
    (((A.map φ.toHomeomorph hφ).chart i).open_source.preimage φ.continuous)

omit [NormedSpace ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] in
private theorem closure_image_subset_coordDomain (i : Fin A.n) :
    closure (A.image i : Set E) ⊆ coordDomain A φ hφ i := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := A.closure_image_subset_chart_image_closure_dom i hy
  have hxs : x ∈ (A.chart i).source := A.closure_dom_subset_source i hx
  refine ⟨(A.chart i).map_source hxs, ?_⟩
  simp only [mem_preimage, (A.chart i).left_inv hxs]
  exact hφ i (image_closure_subset_closure_image φ.continuous (mem_image_of_mem φ hx))

omit [NormedSpace ℝ F] in
private theorem contDiffOn_coordMap (i : Fin A.n) :
    ContDiffOn ℝ ∞ (coordMap A φ hφ i) (coordDomain A φ hφ i) := by
  rw [← contMDiffOn_iff_contDiffOn]
  refine contMDiffOn_chart.comp ((φ.contMDiff.contMDiffOn (s := univ)).comp
    (contMDiffOn_chart_symm.mono inter_subset_left) fun _ _ ↦ mem_univ _) fun y hy ↦ hy.2

/-- The operator coefficient `L ↦ L ∘ DΦᵢ(y)` by which the readings of a pulled-back one-form
in chart `i` are multiplied, for the coordinate expression `Φᵢ` of `φ`. -/
private def coeff (i : Fin A.n) (y : E) : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ E E F).flip (fderiv ℝ (coordMap A φ hφ i) y)

end Reading

/-! ### Precomposition from the image atlas -/

section Sobolev

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  (A : FiniteBundleAtlas E M F (Trivial M F)) (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)
  (hφ : ∀ i, closure (φ '' A.dom i) ⊆ (chartAt E (φ (A.center i))).source)
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem contDiffOn_coeff (i : Fin A.n) :
    ContDiffOn ℝ ∞ (coeff A φ hφ i) (coordDomain A φ hφ i) :=
  contDiffOn_clm_apply.2 fun _ ↦ contDiffOn_const.clm_comp
    ((contDiffOn_coordMap A φ hφ i).fderiv_of_isOpen (m := ∞) (isOpen_coordDomain A φ hφ i)
      (by simp))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The chart images of the one-form atlas of `A` are those of `A`. -/
private theorem sectionChartData_image_tangentHom_eq (i : Fin A.n) :
    A.tangentHom.sectionChartData.image i = A.image i :=
  SetLike.coe_injective (A.sectionChartData_image_tangentHom i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
private theorem isCompact_closure_sectionChartData_image (i : Fin A.n) :
    IsCompact (closure (A.tangentHom.sectionChartData.image i : Set E)) := by
  rw [sectionChartData_image_tangentHom_eq]
  exact A.isCompact_closure_image i

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ, E) ∞ N] in
private theorem closure_sectionChartData_image_subset_coordDomain (i : Fin A.n) :
    closure (A.tangentHom.sectionChartData.image i : Set E) ⊆ coordDomain A φ hφ i := by
  rw [sectionChartData_image_tangentHom_eq]
  exact closure_image_subset_coordDomain A φ hφ i

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The coordinate expression of `φ` is a change of variables of every order between the chart
images of the one-form atlases of `A` and of its image atlas. -/
private theorem exists_isChangeOfVariables_coordMap (i : Fin A.n) :
    ∃ L c, Wkp.IsChangeOfVariables k (A.tangentHom.sectionChartData.image i)
      ((A.map φ.toHomeomorph hφ).tangentHom.sectionChartData.image i) (coordMap A φ hφ i) L c := by
  rw [sectionChartData_image_tangentHom_eq,
    SetLike.coe_injective ((A.map φ.toHomeomorph hφ).sectionChartData_image_tangentHom i)]
  obtain ⟨L, c, h⟩ := A.exists_isChangeOfVariables_map φ hφ k i
  exact ⟨L, c, h⟩

/-- Chartwise precomposition with the coordinate expressions of `φ`, followed by multiplication
by their derivatives, from tuples of Sobolev functions on the chart images of the image atlas to
tuples on the chart images of `A`, both read as one-forms. -/
private def compOneFormData :
    (A.map φ.toHomeomorph hφ).tangentHom.sectionChartData.SobolevData μ p k →L[ℝ]
      A.tangentHom.sectionChartData.SobolevData μ p k :=
  ContinuousLinearMap.pi fun i ↦
    (Wkp.contDiffOnCLMApplyL (isOpen_coordDomain A φ hφ i).uniqueDiffOn
      (isCompact_closure_sectionChartData_image A i)
      (closure_sectionChartData_image_subset_coordDomain A φ hφ i) k
      (finBasis ℝ (E →L[ℝ] F)) (finBasis ℝ (E →L[ℝ] F)) (contDiffOn_coeff A φ hφ i)).comp
    ((ContinuousLinearMap.piMap fun _ : Fin (finrank ℝ (E →L[ℝ] F)) ↦
      Wkp.compL (exists_isChangeOfVariables_coordMap A φ hφ k i).choose_spec.choose_spec).comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : Fin (A.map φ.toHomeomorph hφ).tangentHom.sectionChartData.n ↦
        ∀ _ : Fin (finrank ℝ (E →L[ℝ] F)),
          Wkp μ ((A.map φ.toHomeomorph hφ).tangentHom.sectionChartData.image i) p k) i))

private theorem compOneFormData_apply
    (w : (A.map φ.toHomeomorph hφ).tangentHom.sectionChartData.SobolevData μ p k) (i : Fin A.n) :
    compOneFormData A φ hφ μ p k w i =
      Wkp.contDiffOnCLMApplyL (isOpen_coordDomain A φ hφ i).uniqueDiffOn
        (isCompact_closure_sectionChartData_image A i)
        (closure_sectionChartData_image_subset_coordDomain A φ hφ i) k
        (finBasis ℝ (E →L[ℝ] F)) (finBasis ℝ (E →L[ℝ] F)) (contDiffOn_coeff A φ hφ i)
        fun l ↦ Wkp.compL (exists_isChangeOfVariables_coordMap A φ hφ k i).choose_spec.choose_spec
          (w i l) :=
  (rfl)

/-- If the chart data of `w` for the image atlas are the readings of the one-form `θ`, the chart
data of `compOneFormData w` are the readings of the pullback of `θ` in the charts of `A`. -/
private theorem chartValueL_compOneFormData_ae
    {w : (A.map φ.toHomeomorph hφ).tangentHom.sectionChartData.SobolevData μ p k}
    {θ : ∀ y : N, TangentSpace 𝓘(ℝ, E) y →L[ℝ] Trivial N F y}
    (hθ : ∀ i, (A.map φ.toHomeomorph hφ).tangentHom.sectionChartData.chartValueL μ p k i w
      =ᵐ[μ.restrict ((A.map φ.toHomeomorph hφ).tangentHom.image i)]
        (A.map φ.toHomeomorph hφ).tangentHom.coord i θ)
    (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p k i (compOneFormData A φ hφ μ p k w)
      =ᵐ[μ.restrict (A.tangentHom.image i)]
        A.tangentHom.coord i fun x : M ↦ (θ (φ x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x) := by
  have h := (exists_isChangeOfVariables_coordMap A φ hφ k i).choose_spec.choose_spec
  have hθ' : (A.map φ.toHomeomorph hφ).tangentHom.sectionChartData.chartValueL μ p k i w
      =ᵐ[μ.restrict ((A.map φ.toHomeomorph hφ).tangentHom.sectionChartData.image i)]
        (A.map φ.toHomeomorph hφ).tangentHom.coord i θ := by
    have hset : ((A.map φ.toHomeomorph hφ).tangentHom.sectionChartData.image i : Set E) =
        (A.map φ.toHomeomorph hφ).tangentHom.image i :=
      congrArg SetLike.coe ((A.map φ.toHomeomorph hφ).tangentHom.sectionChartData_image i)
    simpa only [hset] using hθ i
  have hv : ∀ᵐ y ∂μ.restrict (A.tangentHom.sectionChartData.image i), ∀ m,
      Wkp.value k (compOneFormData A φ hφ μ p k w i m) y =
        (finBasis ℝ (E →L[ℝ] F)).repr (coeff A φ hφ i y (∑ l,
          Wkp.value k (Wkp.compL (mu := μ) (p := p) h (w i l)) y •
            finBasis ℝ (E →L[ℝ] F) l)) m :=
    ae_all_iff.2 fun m ↦ by
      rw [compOneFormData_apply]
      exact Wkp.value_contDiffOnCLMApplyL_ae _ _ _ k _ _ _ _ m
  have hset : (A.tangentHom.image i : Set E) = A.tangentHom.sectionChartData.image i :=
    congrArg SetLike.coe (A.tangentHom.sectionChartData_image i).symm
  simp only [hset]
  filter_upwards [A.tangentHom.sectionChartData.chartValueL_apply_ae μ p k i
      (compOneFormData A φ hφ μ p k w), hv,
    ae_all_iff.2 fun l ↦ Wkp.value_compL_ae h (w i l),
    h.ae_comp ((A.map φ.toHomeomorph hφ).tangentHom.sectionChartData.chartValueL_apply_ae
      μ p k i w),
    h.ae_comp hθ', ae_restrict_mem (A.tangentHom.sectionChartData.image i).isOpen.measurableSet]
    with y h₁ h₂ h₃ h₄ h₅ hy
  rw [h₁]
  simp only [h₂, h₃, Basis.sum_repr]
  -- The tuple read at the image point is the reading of `θ` there.
  have hread : (∑ l, Wkp.value k (w i l) (coordMap A φ hφ i y) • finBasis ℝ (E →L[ℝ] F) l) =
      (A.map φ.toHomeomorph hφ).tangentHom.coord i θ (coordMap A φ hφ i y) :=
    h₄.symm.trans h₅
  have hyA : y ∈ A.image i := by
    rw [← sectionChartData_image_tangentHom_eq A i]
    exact hy
  rw [hread, coeff, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  exact (coord_tangentHom_comp_mfderiv A φ hφ θ hyA).symm

/-- Pullback of one-forms along `φ`, from Sobolev one-forms for the image atlas of `A` to Sobolev
one-forms for `A`. -/
private def compOneFormL :
    SobolevSection (A.map φ.toHomeomorph hφ).tangentHom μ p k →L[ℝ]
      SobolevSection A.tangentHom μ p k :=
  ((compOneFormData A φ hφ μ p k).comp (Submodule.subtypeL _)).codRestrict _
    fun w : SobolevSection (A.map φ.toHomeomorph hφ).tangentHom μ p k ↦ by
    obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord w
    exact (A.tangentHom.sectionChartData.mem_sobolevSections_iff μ p k).2
      ⟨fun x : M ↦ (θ (φ x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x),
        fun i ↦ (chartValueL_compOneFormData_ae A φ hφ μ p k hθ i).trans
          (A.tangentHom.sectionChartData_coord_ae_eq μ i _).symm⟩

private theorem represents_compOneFormL
    {w : SobolevSection (A.map φ.toHomeomorph hφ).tangentHom μ p k}
    {θ : ∀ y : N, TangentSpace 𝓘(ℝ, E) y →L[ℝ] Trivial N F y} (hθ : w.Represents θ) :
    (compOneFormL A φ hφ μ p k w).Represents
      fun x : M ↦ (θ (φ x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x) := by
  intro i
  rw [compOneFormL, ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  exact chartValueL_compOneFormData_ae A φ hφ μ p k hθ i

end Sobolev

end FiniteBundleAtlas

/-! ### Pullback of one-forms along a diffeomorphism -/

namespace SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (A : FiniteBundleAtlas E M F (Trivial M F)) (B : FiniteBundleAtlas E N F (Trivial N F))
  (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **Pullback of Sobolev one-forms along a diffeomorphism.** For a smooth diffeomorphism
`φ : M → N` of compact Hausdorff manifolds, the continuous linear map
`W^{k,p}(N; T^*N ⊗ F) → W^{k,p}(M; T^*M ⊗ F)` sending the class of a one-form `θ` to the class of
`x ↦ θ (φ x) ∘ dφ_x` (`TauCeti.SobolevSection.Represents.compDiffeomorphOneFormL`), for the Sobolev
spaces of one-forms built from any finite bundle atlases `B` of `N × F` and `A` of `M × F`. -/
def compDiffeomorphOneFormL :
    SobolevSection B.tangentHom μ p k →L[ℝ] SobolevSection A.tangentHom μ p k :=
  have := A.compactSpace
  have hA := FiniteBundleAtlas.exists_closure_image_dom_subset_source (E := E) (F := F)
    φ.toHomeomorph
  (changeAtlas transfersTo_of_contMDiffVectorBundle).comp
    ((FiniteBundleAtlas.compOneFormL hA.choose φ hA.choose_spec μ p k).comp
      (changeAtlas transfersTo_of_contMDiffVectorBundle))

/-- The definition of `compDiffeomorphOneFormL`: change from `B` to the image atlas of the atlas
chosen by `TauCeti.FiniteBundleAtlas.exists_closure_image_dom_subset_source`, pull back chartwise,
and change from the chosen atlas to `A`. -/
private theorem compDiffeomorphOneFormL_apply (w : SobolevSection B.tangentHom μ p k) :
    haveI := A.compactSpace
    compDiffeomorphOneFormL A B φ μ p k w =
      changeAtlas transfersTo_of_contMDiffVectorBundle
        (FiniteBundleAtlas.compOneFormL
          (FiniteBundleAtlas.exists_closure_image_dom_subset_source (F := F) φ.toHomeomorph).choose
          φ (FiniteBundleAtlas.exists_closure_image_dom_subset_source φ.toHomeomorph).choose_spec
          μ p k (changeAtlas transfersTo_of_contMDiffVectorBundle w)) :=
  rfl

variable {A B φ μ p k}

/-- **The pullback of a Sobolev one-form is represented by the pulled-back one-form**: if `θ`
represents `w`, then `x ↦ θ (φ x) ∘ dφ_x` represents `compDiffeomorphOneFormL A B φ μ p k w`. -/
theorem Represents.compDiffeomorphOneFormL {w : SobolevSection B.tangentHom μ p k}
    {θ : ∀ y : N, TangentSpace 𝓘(ℝ, E) y →L[ℝ] Trivial N F y} (hθ : w.Represents θ) :
    (compDiffeomorphOneFormL A B φ μ p k w).Represents
      fun x : M ↦ (θ (φ x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x) := by
  rw [compDiffeomorphOneFormL_apply]
  exact chartValueL_changeAtlas_ae _ (FiniteBundleAtlas.represents_compOneFormL _ φ _ μ p k
    (chartValueL_changeAtlas_ae _ hθ))

/-- The pullback of `w` is the Sobolev one-form represented by the pullback of any one-form
representing `w`. -/
theorem compDiffeomorphOneFormL_apply_eq_iff {w : SobolevSection B.tangentHom μ p k}
    {θ : ∀ y : N, TangentSpace 𝓘(ℝ, E) y →L[ℝ] Trivial N F y} (hθ : w.Represents θ)
    {w' : SobolevSection A.tangentHom μ p k} :
    compDiffeomorphOneFormL A B φ μ p k w = w' ↔
      w'.Represents fun x : M ↦ (θ (φ x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x) :=
  ⟨fun h ↦ h ▸ Represents.compDiffeomorphOneFormL hθ,
    fun h ↦ eq_of_ae_eq_coord (Represents.compDiffeomorphOneFormL hθ) h⟩

/-- Pullback along the identity, from the Sobolev one-forms for one atlas of `M` to those for
another, is the change of atlas. -/
theorem compDiffeomorphOneFormL_refl_eq_changeAtlas {A' : FiniteBundleAtlas E M F (Trivial M F)}
    (h : TransfersTo A'.tangentHom A.tangentHom μ p k) :
    compDiffeomorphOneFormL A A' (Diffeomorph.refl 𝓘(ℝ, E) M ∞) μ p k = changeAtlas h := by
  ext1 w
  obtain ⟨θ, hθ⟩ := exists_ae_eq_coord w
  refine (compDiffeomorphOneFormL_apply_eq_iff hθ).2 ?_
  simp only [Diffeomorph.coe_refl, id_eq, mfderiv_id]
  exact chartValueL_changeAtlas_ae h hθ

/-- Pullback along the identity is the identity. -/
@[simp]
theorem compDiffeomorphOneFormL_refl :
    compDiffeomorphOneFormL A A (Diffeomorph.refl 𝓘(ℝ, E) M ∞) μ p k =
      ContinuousLinearMap.id ℝ _ := by
  rw [compDiffeomorphOneFormL_refl_eq_changeAtlas transfersTo_refl, changeAtlas_refl]

/-- **Functoriality.** Pullback along `ψ ∘ φ` is pullback along `ψ` followed by pullback along
`φ`. -/
theorem compDiffeomorphOneFormL_trans {P : Type*} [TopologicalSpace P] [ChartedSpace E P]
    [IsManifold 𝓘(ℝ, E) ∞ P] [T2Space P]
    (C : FiniteBundleAtlas E P F (Trivial P F)) (ψ : N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ P) :
    compDiffeomorphOneFormL A C (φ.trans ψ) μ p k =
      (compDiffeomorphOneFormL A B φ μ p k).comp (compDiffeomorphOneFormL B C ψ μ p k) := by
  ext1 w
  obtain ⟨θ, hθ⟩ := exists_ae_eq_coord w
  refine (compDiffeomorphOneFormL_apply_eq_iff hθ).2 ?_
  have h := Represents.compDiffeomorphOneFormL (A := A) (φ := φ)
    (Represents.compDiffeomorphOneFormL (A := B) (φ := ψ) hθ)
  rw [ContinuousLinearMap.comp_apply]
  convert h using 2 with x
  rw [Diffeomorph.coe_trans, Function.comp_apply, ContinuousLinearMap.comp_assoc,
    mfderiv_comp x (ψ.mdifferentiable (by simp) (φ x)) (φ.mdifferentiable (by simp) x)]

/-- **Involutions.** Pullback along an involutive diffeomorphism, such as the deck transformation
of a double cover, is an involution of the Sobolev one-forms. -/
theorem compDiffeomorphOneFormL_comp_self {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hφ : ∀ x, φ (φ x) = x) :
    (compDiffeomorphOneFormL A A φ μ p k).comp (compDiffeomorphOneFormL A A φ μ p k) =
      ContinuousLinearMap.id ℝ _ := by
  have hφφ : φ.trans φ = Diffeomorph.refl 𝓘(ℝ, E) M ∞ := Diffeomorph.ext hφ
  rw [← compDiffeomorphOneFormL_trans, hφφ, compDiffeomorphOneFormL_refl]

variable (A B φ μ p k) in
/-- **Pullback of one-forms along a diffeomorphism as an isomorphism** of the Sobolev spaces of
`F`-valued one-forms on `N` and on `M`, with inverse the pullback along `φ⁻¹`. -/
def compDiffeomorphOneFormEquiv :
    SobolevSection B.tangentHom μ p k ≃L[ℝ] SobolevSection A.tangentHom μ p k :=
  .ofContinuousLinearMap (compDiffeomorphOneFormL A B φ μ p k)
    (compDiffeomorphOneFormL B A φ.symm μ p k)
    (by rw [← compDiffeomorphOneFormL_trans, φ.self_trans_symm, compDiffeomorphOneFormL_refl])
    (by rw [← compDiffeomorphOneFormL_trans, φ.symm_trans_self, compDiffeomorphOneFormL_refl])

@[simp]
theorem coe_compDiffeomorphOneFormEquiv :
    ⇑(compDiffeomorphOneFormEquiv A B φ μ p k) = compDiffeomorphOneFormL A B φ μ p k :=
  ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _

@[simp]
theorem compDiffeomorphOneFormEquiv_symm :
    (compDiffeomorphOneFormEquiv A B φ μ p k).symm = compDiffeomorphOneFormEquiv B A φ.symm μ p k :=
  ContinuousLinearEquiv.symm_ofContinuousLinearMap _ _ _ _

end SobolevSection

end TauCeti
