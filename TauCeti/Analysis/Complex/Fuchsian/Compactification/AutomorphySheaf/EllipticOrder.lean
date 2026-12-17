/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.LineBundle
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
public import TauCeti.Geometry.Manifold.VectorBundle.PreferredChartReading
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Finite
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import Mathlib.Data.ENat.Monoid

/-!
# Orders of local automorphic forms at elliptic points

Let `τ` lie over `x` on the compactified quotient, with stabilizer of order `e` in the
effective group. A local section of the automorphy line bundle of order `m` at `x`
gives a form of order `m * e + r` at `τ`, where `r` is the order of the local frame
viewed as an automorphic form on the upper half-plane. This last order can be positive
even though the frame generates the sheaf on the quotient.

* `Subgroup.CompactifiedQuotient.IsAutomorphyFrame.analyticOrderAt_section` gives the formula
  in terms of the coefficient of a local form.
* `Subgroup.CompactifiedQuotient.analyticOrderAt_automorphyBundleSectionsEquiv` gives it
  directly for a section in the preferred trivialization of the automorphy line bundle.
* `Subgroup.CompactifiedQuotient.le_analyticOrderAt_automorphyBundleSectionsEquiv_iff`
  detects an arbitrary vanishing condition on the section by testing the form.

The formulas allow the zero germ, whose order is infinite.
-/

public section

open Filter MulAction Opposite TopologicalSpace UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups Topology
open TauCeti (preferredChartReading extendSectionByZero holomorphicSectionSheaf)
open TauCeti.RiemannSurface

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]

variable {Γ' : _root_.Subgroup SL(2, ℝ)} {k : ℤ}
  (hΓ : Γ'.map (QuotientGroup.mk' (_root_.Subgroup.center SL(2, ℝ))) = Γ)
  (hk : -1 ∈ Γ' → Even k) {U : Opens Γ.CompactifiedQuotient}

/-- The order of a local form upstairs is the ramification-weighted order of its coefficient
downstairs plus the order of the local frame upstairs. -/
theorem IsAutomorphyFrame.analyticOrderAt_section {V : Opens Γ.CompactifiedQuotient}
    {F G : ℍ → ℂ} (hF : IsAutomorphyFrame Γ' k V F)
    (hle : Γ'.map (QuotientGroup.mk' (_root_.Subgroup.center SL(2, ℝ))) ≤ Γ)
    (hG : IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) G)
    {τ : ℍ} (hτ : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U ⊓ V) :
    analyticOrderAt (G ∘ (chartAt ℂ τ).symm) (chartAt ℂ τ τ) =
      analyticOrderAt (hF.coeff hle hG ∘
        (chartAt ℂ (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))).symm)
        (chartAt ℂ (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))
          (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))) *
        Nat.card (stabilizer Γ τ) +
      analyticOrderAt (F ∘ (chartAt ℂ τ).symm) (chartAt ℂ τ τ) := by
  let p := ofQuotient ∘ Quotient.mk (orbitRel Γ ℍ)
  have hp := (contMDiff_ofQuotient_quotientMk Γ).continuous
  have hd := V.isOpen.mem_nhds hτ.2
  have hu : ∀ᶠ σ in 𝓝 τ, p σ ∈ V :=
    (hp.continuousAt (x := τ)).eventually hd
  have hf : AnalyticAt ℂ (F ∘ (chartAt ℂ τ).symm)
      (chartAt ℂ τ τ) := by
    apply TauCeti.analyticAt_comp_chartAt_symm
    filter_upwards [hu] with σ hσ
    exact hF.isAutomorphySection.mdifferentiableAt σ hσ
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (hF.coeff hle hG) (p τ) := by
    refine (TauCeti.contMDiffAt_iff_eventually_mdifferentiableAt (by simp)).2 ?_
    filter_upwards [U.isOpen.mem_nhds hτ.1, hd] with y hy hy'
    exact hF.mdifferentiableAt_coeff hle hG ⟨hy, hy'⟩
  have heq : G ∘ (chartAt ℂ τ).symm =ᶠ[𝓝 (chartAt ℂ τ τ)]
      (hF.coeff hle hG ∘ p ∘ (chartAt ℂ τ).symm) *
        (F ∘ (chartAt ℂ τ).symm) := by
    filter_upwards [((chartAt ℂ τ).tendsto_symm (mem_chart_source ℂ τ)).eventually hu] with z hz
    exact hF.eq_coeff_mul hle hG hz
  have ha := analyticAt_comp_ofQuotient_quotientMk_comp_chartAt_symm τ hc
  have hord := analyticOrderAt_comp_ofQuotient_quotientMk_comp_chartAt_symm τ hc
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul ha hf, hord]

/-- Vanishing order of the local form associated to a holomorphic section of the automorphy
line bundle. The preferred chart reading uses the section extended by zero outside `U`. -/
theorem analyticOrderAt_automorphyBundleSectionsEquiv
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    {τ : ℍ} (hτ : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U) :
    analyticOrderAt ((automorphyBundleSectionsEquiv hΓ hk U s : ℍ → ℂ) ∘
          (chartAt ℂ τ).symm)
        (chartAt ℂ τ τ) =
      analyticOrderAt
        (preferredChartReading ℂ ℂ (extendSectionByZero ⇑s)
          (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)))
        (chartAt ℂ (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))
          (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))) *
        Nat.card (stabilizer Γ τ) +
      analyticOrderAt (automorphyFrameAt hΓ hk (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))
          ∘ (chartAt ℂ τ).symm)
        (chartAt ℂ τ τ) := by
  let x := ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)
  have hG := mem_automorphySections_iff.mp (automorphyBundleSectionsEquiv hΓ hk U s).property
  have heq : preferredChartReading ℂ ℂ (extendSectionByZero ⇑s) x =
      automorphyCoeff hΓ hk hG x ∘ (chartAt ℂ x).symm :=
    funext fun _ ↦ trivializationAt_extendSectionByZero_eq_automorphyCoeff hΓ hk s x _
  rw [heq, automorphyCoeff_def]
  exact (isAutomorphyFrame_automorphyFrameAt hΓ hk x).analyticOrderAt_section hΓ.le hG
    ⟨hτ, mem_automorphyFrameDomain hΓ hk x⟩

/-- A local frame has finite analytic order in the chart at every lift of its domain. -/
theorem IsAutomorphyFrame.analyticOrderAt_ne_top {F : ℍ → ℂ}
    (hF : IsAutomorphyFrame Γ' k U F)
    (hle : Γ ≤ Γ'.map (QuotientGroup.mk' (_root_.Subgroup.center SL(2, ℝ))))
    {τ : ℍ} (hτ : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U) :
    analyticOrderAt (F ∘ (chartAt ℂ τ).symm) (chartAt ℂ τ τ) ≠ ⊤ := by
  intro ht
  have hz : {σ : ℍ | F σ = 0} ∈ 𝓝 τ :=
    ((chartAt ℂ τ).eventually_nhds' (fun σ ↦ F σ = 0) (mem_chart_source ℂ τ)).mp
      (analyticOrderAt_eq_top.mp ht)
  have hp : IsOpenMap (ofQuotient ∘ Quotient.mk (orbitRel Γ ℍ) : ℍ → Γ.CompactifiedQuotient) :=
    isOpenMap_ofQuotient.comp isOpenMap_quotient_mk'_mul
  have hx := hF.subset_closure_ne_zero hτ
  obtain ⟨_, ⟨σ, hσ, rfl⟩, ρ, heq, hρ⟩ :=
    mem_closure_iff_nhds.mp hx _ (hp.image_mem_nhds hz)
  obtain ⟨γ, hγ⟩ := orbitRel_apply.mp (Quotient.exact (ofQuotient_injective heq))
  obtain ⟨g, hg, hmap⟩ := _root_.Subgroup.mem_map.mp (hle γ.property)
  simp only [Subgroup.smul_def] at hγ
  rw [← hmap, QuotientGroup.mk'_apply, UpperHalfPlane.pslMk_smul] at hγ
  apply hρ
  rw [← hγ, hF.isAutomorphySection.apply_smul g hg σ, hσ, mul_zero]

/-- A section vanishes to order at least `n` precisely when the order of its associated
form is at least the ramification-weighted prescription plus the order of the frame.
Taking `n = ⊤` detects vanishing of the germ. -/
theorem le_analyticOrderAt_automorphyBundleSectionsEquiv_iff
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    {τ : ℍ} (hτ : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U) (n : ℕ∞) :
    n * Nat.card (stabilizer Γ τ) +
        analyticOrderAt (automorphyFrameAt hΓ hk (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))
          ∘ (chartAt ℂ τ).symm)
        (chartAt ℂ τ τ) ≤
      analyticOrderAt ((automorphyBundleSectionsEquiv hΓ hk U s : ℍ → ℂ) ∘
          (chartAt ℂ τ).symm)
        (chartAt ℂ τ τ) ↔
      n ≤ analyticOrderAt
        (preferredChartReading ℂ ℂ (extendSectionByZero ⇑s)
          (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)))
        (chartAt ℂ (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))
          (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))) := by
  have ho := analyticOrderAt_automorphyBundleSectionsEquiv hΓ hk s hτ
  let x := ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)
  have hf := (isAutomorphyFrame_automorphyFrameAt hΓ hk x).analyticOrderAt_ne_top hΓ.ge
    (τ := τ) (mem_automorphyFrameDomain hΓ hk x)
  rw [ho, ENat.add_le_add_iff_right hf,
    ENat.mul_le_mul_right_iff (Nat.cast_ne_zero.mpr (card_stabilizer_pos Γ τ).ne')
      (ENat.natCast_ne_top _)]

end Subgroup.CompactifiedQuotient
