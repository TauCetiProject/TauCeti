/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.LineBundle
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Manifold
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

* `Subgroup.CompactifiedQuotient.analyticOrderAt_automorphySection` gives the formula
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

/-- In a chart on the upper half-plane the pullback of a vector-valued holomorphic
function is analytic. Its order is multiplied by the cardinality of the stabilizer. -/
theorem analyticAt_and_order_comp_ofQuotient_quotientMk (τ : ℍ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Γ.CompactifiedQuotient → E}
    (hF : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω F (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))) :
    let p := fun σ : ℍ ↦ (ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ) : Γ.CompactifiedQuotient)
    AnalyticAt ℂ (F ∘ p ∘ (chartAt ℂ τ).symm) (chartAt ℂ τ τ) ∧
    analyticOrderAt (F ∘ p ∘ (chartAt ℂ τ).symm) (chartAt ℂ τ τ) =
      analyticOrderAt (F ∘ (chartAt ℂ (p τ)).symm) (chartAt ℂ (p τ) (p τ)) *
        Nat.card (stabilizer Γ τ) := by
  intro p
  have hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω p :=
    ((mdifferentiable_ofQuotient (Γ := Γ)).comp (mdifferentiable_quotientMk Γ)).contMDiff
  refine ⟨(hF.comp τ hp.contMDiffAt).contDiffAt_comp_extChartAt_symm.analyticAt, ?_⟩
  let g : ℂ → ℂ := fun z ↦ chartAt ℂ (p τ) (p ((chartAt ℂ τ).symm z))
  have hgτ : g (chartAt ℂ τ τ) = chartAt ℂ (p τ) (p τ) := by
    simp only [g, (chartAt ℂ τ).left_inv (mem_chart_source ℂ τ)]
  have hg : AnalyticAt ℂ g (chartAt ℂ τ τ) :=
    hp.contMDiffAt.contDiffAt_writtenInExtChartAt.analyticAt
  have h : AnalyticAt ℂ (F ∘ (chartAt ℂ (p τ)).symm) (g (chartAt ℂ τ τ)) := by
    rw [hgτ]
    exact hF.contDiffAt_comp_extChartAt_symm.analyticAt
  have he : localMultiplicity p τ = Nat.card (stabilizer Γ τ) :=
    TauCeti.Subgroup.CompactifiedQuotient.localMultiplicity_ofQuotient_quotientMk τ
  have hnc : ¬ EventuallyConst p (𝓝 τ) := fun hc ↦ (card_stabilizer_pos Γ τ).ne'
    (he.symm.trans (localMultiplicity_eq_zero_of_eventuallyConst hc))
  have heq : F ∘ p ∘ (chartAt ℂ τ).symm =ᶠ[𝓝 (chartAt ℂ τ τ)]
      (F ∘ (chartAt ℂ (p τ)).symm) ∘ g := by
    have ht := (hp.continuous.continuousAt (x := τ)).tendsto.comp
      ((chartAt ℂ τ).tendsto_symm (mem_chart_source ℂ τ))
    filter_upwards [ht.eventually ((chartAt ℂ (p τ)).open_source.mem_nhds
      (mem_chart_source ℂ (p τ)))] with z hz
    exact congrArg F ((chartAt ℂ (p τ)).left_inv hz).symm
  rw [analyticOrderAt_congr heq, h.analyticOrderAt_comp hg, hgτ,
    ← he, natCast_localMultiplicity hp.continuous.continuousAt hnc]

variable {Γ' : _root_.Subgroup SL(2, ℝ)} {k : ℤ}
  (hΓ : Γ'.map (QuotientGroup.mk' (_root_.Subgroup.center SL(2, ℝ))) = Γ)
  (hk : -1 ∈ Γ' → Even k) {U : Opens Γ.CompactifiedQuotient}

/-- The order of a local form upstairs is the ramification-weighted order of its coefficient
downstairs plus the order of the chosen local frame upstairs. -/
theorem analyticOrderAt_automorphySection {G : ℍ → ℂ}
    (hG : IsAutomorphySection Γ' k (U : Set Γ.CompactifiedQuotient) G)
    {τ : ℍ} (hτ : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U) :
    let x := (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) : Γ.CompactifiedQuotient)
    analyticOrderAt (G ∘ (chartAt ℂ τ).symm) (chartAt ℂ τ τ) =
      analyticOrderAt (automorphyCoeff hΓ hk hG x ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) *
        Nat.card (stabilizer Γ τ) +
      analyticOrderAt (automorphyFrameAt hΓ hk x ∘ (chartAt ℂ τ).symm) (chartAt ℂ τ τ) := by
  intro x
  let p := fun σ : ℍ ↦ (ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ) : Γ.CompactifiedQuotient)
  have hp : Continuous p :=
    (mdifferentiable_ofQuotient.comp (mdifferentiable_quotientMk Γ)).continuous
  have hd := (automorphyFrameDomain hΓ hk x).isOpen.mem_nhds (mem_automorphyFrameDomain hΓ hk x)
  have hu : ∀ᶠ σ in 𝓝 τ, p σ ∈ automorphyFrameDomain hΓ hk x :=
    (hp.continuousAt (x := τ)).eventually hd
  have hf : AnalyticAt ℂ (automorphyFrameAt hΓ hk x ∘ (chartAt ℂ τ).symm)
      (chartAt ℂ τ τ) := by
    apply TauCeti.analyticAt_comp_chartAt_symm
    filter_upwards [hu] with σ hσ
    exact (isAutomorphyFrame_automorphyFrameAt hΓ hk x).isAutomorphySection.mdifferentiableAt σ hσ
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (automorphyCoeff hΓ hk hG x) (p τ) := by
    refine (TauCeti.contMDiffAt_iff_eventually_mdifferentiableAt (by simp)).2 ?_
    filter_upwards [U.isOpen.mem_nhds hτ, hd] with y hy hy'
    exact mdifferentiableAt_automorphyCoeff hΓ hk hG hy hy'
  have heq : G ∘ (chartAt ℂ τ).symm =ᶠ[𝓝 (chartAt ℂ τ τ)]
      (automorphyCoeff hΓ hk hG x ∘ p ∘ (chartAt ℂ τ).symm) *
        (automorphyFrameAt hΓ hk x ∘ (chartAt ℂ τ).symm) := by
    filter_upwards [((chartAt ℂ τ).tendsto_symm (mem_chart_source ℂ τ)).eventually hu] with z hz
    exact eq_automorphyCoeff_mul hΓ hk hG hz
  obtain ⟨ha, hord⟩ := analyticAt_and_order_comp_ofQuotient_quotientMk τ hc
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul ha hf, hord]

/-- Vanishing order of the local form associated to a holomorphic section of the automorphy
line bundle. The preferred chart reading uses the section extended by zero outside `U`. -/
theorem analyticOrderAt_automorphyBundleSectionsEquiv
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    {τ : ℍ} (hτ : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U) :
    let x := (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) : Γ.CompactifiedQuotient)
    let G := (automorphyBundleSectionsEquiv hΓ hk U s : ℍ → ℂ)
    analyticOrderAt (G ∘ (chartAt ℂ τ).symm) (chartAt ℂ τ τ) =
      analyticOrderAt (preferredChartReading ℂ ℂ (extendSectionByZero ⇑s) x) (chartAt ℂ x x) *
        Nat.card (stabilizer Γ τ) +
      analyticOrderAt (automorphyFrameAt hΓ hk x ∘ (chartAt ℂ τ).symm) (chartAt ℂ τ τ) := by
  intro x G
  have hG := mem_automorphySections_iff.mp (automorphyBundleSectionsEquiv hΓ hk U s).property
  have heq : preferredChartReading ℂ ℂ (extendSectionByZero ⇑s) x =
      automorphyCoeff hΓ hk hG x ∘ (chartAt ℂ x).symm :=
    funext fun _ ↦ trivializationAt_extendSectionByZero_eq_automorphyCoeff hΓ hk s x _
  rw [heq]
  exact analyticOrderAt_automorphySection hΓ hk hG hτ

/-- The order of the chosen frame at a lift of its centre is finite. If the germ vanished,
its zero neighbourhood would project to an open neighbourhood on which every lift is a
zero, contradicting density of the orbits carrying a nonzero value. -/
theorem analyticOrderAt_automorphyFrameAt_ne_top (τ : ℍ) :
    let x := (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) : Γ.CompactifiedQuotient)
    analyticOrderAt (automorphyFrameAt hΓ hk x ∘ (chartAt ℂ τ).symm) (chartAt ℂ τ τ) ≠ ⊤ := by
  intro x ht
  let F := automorphyFrameAt hΓ hk x
  have hF := isAutomorphyFrame_automorphyFrameAt hΓ hk x
  have hz : {σ : ℍ | F σ = 0} ∈ 𝓝 τ :=
    ((chartAt ℂ τ).eventually_nhds' (fun σ ↦ F σ = 0) (mem_chart_source ℂ τ)).mp
      (analyticOrderAt_eq_top.mp ht)
  have hp : IsOpenMap (ofQuotient ∘ Quotient.mk (orbitRel Γ ℍ) : ℍ → Γ.CompactifiedQuotient) :=
    isOpenMap_ofQuotient.comp isOpenMap_quotient_mk'_mul
  have hx := hF.subset_closure_ne_zero (mem_automorphyFrameDomain hΓ hk x)
  obtain ⟨_, ⟨σ, hσ, rfl⟩, ρ, heq, hρ⟩ :=
    mem_closure_iff_nhds.mp hx _ (hp.image_mem_nhds hz)
  obtain ⟨γ, hγ⟩ := orbitRel_apply.mp (Quotient.exact (ofQuotient_injective heq))
  obtain ⟨g, hg, hmap⟩ := _root_.Subgroup.mem_map.mp (hΓ.ge γ.property)
  change (γ : PSL(2, ℝ)) • σ = ρ at hγ
  rw [← hmap, QuotientGroup.mk'_apply, UpperHalfPlane.pslMk_smul] at hγ
  change automorphyFrameAt hΓ hk x σ = 0 at hσ
  apply hρ
  rw [← hγ, hF.isAutomorphySection.apply_smul g hg σ, hσ, mul_zero]

/-- A section vanishes to order at least `n` precisely when the order of its associated
form is at least the ramification-weighted prescription plus the order of the frame.
Taking `n = ⊤` detects vanishing of the germ. -/
theorem le_analyticOrderAt_automorphyBundleSectionsEquiv_iff
    (s : (holomorphicSectionSheaf 𝓘(ℂ) ℂ (automorphyBundleCore hΓ hk).Fiber).obj.obj (op U))
    {τ : ℍ} (hτ : ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) ∈ U) (n : ℕ∞) :
    let x := (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) : Γ.CompactifiedQuotient)
    let G := (automorphyBundleSectionsEquiv hΓ hk U s : ℍ → ℂ)
    n * Nat.card (stabilizer Γ τ) +
        analyticOrderAt (automorphyFrameAt hΓ hk x ∘ (chartAt ℂ τ).symm) (chartAt ℂ τ τ) ≤
      analyticOrderAt (G ∘ (chartAt ℂ τ).symm) (chartAt ℂ τ τ) ↔
      n ≤ analyticOrderAt
        (preferredChartReading ℂ ℂ (extendSectionByZero ⇑s) x) (chartAt ℂ x x) := by
  intro x G
  have ho := analyticOrderAt_automorphyBundleSectionsEquiv hΓ hk s hτ
  have hf := analyticOrderAt_automorphyFrameAt_ne_top hΓ hk τ
  dsimp only at ho hf
  dsimp only [G, x]
  rw [ho, ENat.add_le_add_iff_right hf,
    ENat.mul_le_mul_right_iff (Nat.cast_ne_zero.mpr (card_stabilizer_pos Γ τ).ne')
      (ENat.natCast_ne_top _)]

end Subgroup.CompactifiedQuotient
