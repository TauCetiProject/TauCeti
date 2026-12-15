/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import TauCeti.Analysis.Analytic.DilationEquation.ConstantReduction.Parametric
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.ExtChartAt.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Parametric constant reduction on complex manifolds

For a holomorphic family of systems near a parameter on a complex manifold, the normalized
nonresonant gauge and its inverse are jointly holomorphic on a common product neighbourhood.
Holomorphic pullback preserves the germ of a gauge with the same initial value.

## Main results

* `Filter.Eventually.exists_mdifferentiableOn_constantReductionFamily` constructs the
  holomorphic gauge on a complex manifold.
* `Filter.Eventually.eventually_mdifferentiableAt_and_eventuallyEq_comp_of_comp_mul_mul_eq_mul`
  gives naturality under holomorphic pullback.
-/

public noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

section Manifold

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  {H_M : Type*} [TopologicalSpace H_M] {I : ModelWithCorners ℂ E H_M} [I.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_M S] [IsManifold I 1 S]

omit [FiniteDimensional ℂ E] [CompleteSpace A] [I.Boundaryless] in
private theorem mdifferentiableOn_prod_iff_in_chart {s₀ : S} {r : ℝ} {W : Set S}
    (hW : W ⊆ (extChartAt I s₀).source) {G : ℂ × S → A} :
    MDifferentiableOn (𝓘(ℂ).prod I) 𝓘(ℂ, A) G (ball (0 : ℂ) r ×ˢ W) ↔
      DifferentiableOn ℂ (fun p : ℂ × E ↦ G (p.1, (extChartAt I s₀).symm p.2))
        (ball (0 : ℂ) r ×ˢ (extChartAt I s₀ '' W)) := by
  have hsub : ball (0 : ℂ) r ×ˢ W ⊆ (extChartAt (𝓘(ℂ).prod I) ((0 : ℂ), s₀)).source :=
    fun _ hp ↦ by
      simpa only [extChartAt_prod, PartialEquiv.prod_source, extChartAt_model_space_eq_id,
        PartialEquiv.refl_source, mem_prod, mem_univ, true_and] using hW hp.2
  have himg : extChartAt (𝓘(ℂ).prod I) ((0 : ℂ), s₀) '' (ball (0 : ℂ) r ×ˢ W) =
      ball (0 : ℂ) r ×ˢ (extChartAt I s₀ '' W) := by
    rw [extChartAt_prod_image_prod, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Set.image_id]
  rw [mdifferentiableOn_iff_of_subset_source' (y := (0 : A)) hsub
    (fun _ _ ↦ by simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, mem_univ]),
    himg]
  simp only [Function.comp_def, extChartAt_prod_symm_apply, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]

private theorem exists_differentiableOn_constantReductionFamily_in_chart
    {F : ℂ × S → A} {s₀ : S} {q : ℂ}
    (hF : ∀ᶠ p in 𝓝 ((0 : ℂ), s₀), MDifferentiableAt (𝓘(ℂ).prod I) 𝓘(ℂ, A) F p)
    (hC : IsUnit (F (0, s₀))) (hq : ‖q‖ < 1)
    (hres : ∀ m : ℕ, 0 < m → Bijective (fun X : A ↦ q ^ m • (X * F (0, s₀)) - F (0, s₀) * X)) :
    ∃ r > 0, ∃ V : Set E, IsOpen V ∧ extChartAt I s₀ s₀ ∈ V ∧
      DifferentiableOn ℂ (constantReductionFamily q
        (fun p : ℂ × E ↦ F (p.1, (extChartAt I s₀).symm p.2))) (ball (0 : ℂ) r ×ˢ V) ∧
      DifferentiableOn ℂ (Ring.inverse ∘ constantReductionFamily q
        (fun p : ℂ × E ↦ F (p.1, (extChartAt I s₀).symm p.2))) (ball (0 : ℂ) r ×ˢ V) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ x ∈ V,
        constantReductionFamily q (fun p : ℂ × E ↦ F (p.1, (extChartAt I s₀).symm p.2))
            (q * z, x) * F (0, (extChartAt I s₀).symm x) =
          F (z, (extChartAt I s₀).symm x) *
            constantReductionFamily q (fun p : ℂ × E ↦ F (p.1, (extChartAt I s₀).symm p.2))
              (z, x)) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ x ∈ V,
        IsUnit (constantReductionFamily q
          (fun p : ℂ × E ↦ F (p.1, (extChartAt I s₀).symm p.2)) (z, x))) := by
  let e := extChartAt I s₀
  have hnhds := hF.and ((continuous_snd.tendsto ((0 : ℂ), s₀)).eventually
    (extChartAt_source_mem_nhds (I := I) s₀))
  rw [nhds_prod_eq] at hnhds
  obtain ⟨R, hR, pa, hpa, hprop⟩ := Metric.eventually_nhds_prod_iff.mp hnhds
  obtain ⟨W, hW_sub, hW_open, hsW⟩ := _root_.mem_nhds_iff.mp hpa
  have hW_src : W ⊆ e.source := fun s hs ↦
    (hprop (Metric.mem_ball.mp (mem_ball_self hR)) (hW_sub hs)).2
  have hdiff_chart : DifferentiableOn ℂ (fun p : ℂ × E ↦ F (p.1, e.symm p.2))
      (ball (0 : ℂ) R ×ˢ (e '' W)) :=
    (mdifferentiableOn_prod_iff_in_chart hW_src).mp
      (fun p hp ↦ (hprop (Metric.mem_ball.mp hp.1) (hW_sub hp.2)).1.mdifferentiableWithinAt)
  have heW_open : IsOpen (e '' W) := hW_open.image_extChartAt s₀ hW_src
  have hF_an : AnalyticAt ℂ (fun p : ℂ × E ↦ F (p.1, e.symm p.2)) (0, e s₀) :=
    (hdiff_chart.analyticOnNhd_of_finiteDimensional (isOpen_ball.prod heW_open))
      (0, e s₀) ⟨mem_ball_self hR, mem_image_of_mem e hsW⟩
  exact hF_an.exists_differentiableOn_constantReductionFamily
    (by simpa [e.left_inv (mem_extChartAt_source s₀)] using hC) hq
    (by simpa [e.left_inv (mem_extChartAt_source s₀)] using hres)

/-- **Analytic parameter dependence of local constant reduction (complex manifold parameter
space).**
If `F : ℂ × S → A` is holomorphic near `(0, s₀)` on `ℂ × S` where `S` is a complex manifold,
`F(0, s₀)` is a unit, `‖q‖ < 1`, and the positive-degree constant-reduction operators at `F(0, s₀)`
are bijective, then on a common product `ball 0 r ×ˢ U`, `constantReductionFamily q F` is jointly
holomorphic (`MDifferentiableOn` and `ContMDiffOn _ _ ω`), invertible with jointly holomorphic
inverse, equal to `1` at `z = 0`, and solves `H(q z, s) * F(0, s) = F(z, s) * H(z, s)`. -/
theorem _root_.Filter.Eventually.exists_mdifferentiableOn_constantReductionFamily
    {F : ℂ × S → A} {s₀ : S} {q : ℂ}
    (hF : ∀ᶠ p in 𝓝 ((0 : ℂ), s₀), MDifferentiableAt (𝓘(ℂ).prod I) 𝓘(ℂ, A) F p)
    (hC : IsUnit (F (0, s₀))) (hq : ‖q‖ < 1)
    (hres : ∀ m : ℕ, 0 < m → Bijective (fun X : A ↦ q ^ m • (X * F (0, s₀)) - F (0, s₀) * X)) :
    ∃ r > 0, ∃ U : Set S, IsOpen U ∧ s₀ ∈ U ∧
      MDifferentiableOn (𝓘(ℂ).prod I) 𝓘(ℂ, A)
        (constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) ∧
      ContMDiffOn (𝓘(ℂ).prod I) 𝓘(ℂ, A) ω
        (constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) ∧
      MDifferentiableOn (𝓘(ℂ).prod I) 𝓘(ℂ, A)
        (Ring.inverse ∘ constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) ∧
      ContMDiffOn (𝓘(ℂ).prod I) 𝓘(ℂ, A) ω
        (Ring.inverse ∘ constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ U,
        constantReductionFamily q F (q * z, s) * F (0, s) =
          F (z, s) * constantReductionFamily q F (z, s)) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ U, IsUnit (constantReductionFamily q F (z, s))) := by
  let e := extChartAt I s₀
  obtain ⟨r, hr, V, hV_open, hxV, hH_chart, hHinv_chart, heq_chart, hunit_chart⟩ :=
    exists_differentiableOn_constantReductionFamily_in_chart hF hC hq hres
  let U := e.source ∩ e ⁻¹' V
  have hU_open : IsOpen U := isOpen_extChartAt_preimage' s₀ hV_open
  have himgU : e '' U = e.target ∩ V := by
    dsimp only [U]
    rw [e.image_source_inter_eq', e.target_inter_inv_preimage_preimage]
  have transfer {g : A → A}
      (hg : DifferentiableOn ℂ (g ∘ constantReductionFamily q
        (fun p : ℂ × E ↦ F (p.1, e.symm p.2))) (ball 0 r ×ˢ V)) :
      MDifferentiableOn (𝓘(ℂ).prod I) 𝓘(ℂ, A)
        (g ∘ constantReductionFamily q F) (ball 0 r ×ˢ U) := by
    rw [mdifferentiableOn_prod_iff_in_chart (W := U) inter_subset_left, himgU]
    refine (hg.mono (Set.prod_mono Subset.rfl inter_subset_right)).congr fun p _ ↦ ?_
    simp only [Function.comp_apply, constantReductionFamily_comp, e]
  have hH_mdiff : MDifferentiableOn (𝓘(ℂ).prod I) 𝓘(ℂ, A)
      (constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) :=
    transfer (g := id) hH_chart
  have hHinv_mdiff : MDifferentiableOn (𝓘(ℂ).prod I) 𝓘(ℂ, A)
      (Ring.inverse ∘ constantReductionFamily q F) (ball (0 : ℂ) r ×ˢ U) :=
    transfer hHinv_chart
  have hopen : IsOpen (ball (0 : ℂ) r ×ˢ U) := isOpen_ball.prod hU_open
  have hfamily (z : ℂ) (s : S) (hs : s ∈ U) :
      constantReductionFamily q (fun p : ℂ × E ↦ F (p.1, (extChartAt I s₀).symm p.2))
          (z, extChartAt I s₀ s) =
        constantReductionFamily q F (z, s) := by
    rw [constantReductionFamily_comp, (extChartAt I s₀).left_inv hs.1]
  refine ⟨r, hr, U, hU_open, ⟨mem_extChartAt_source s₀, hxV⟩,
    hH_mdiff, hH_mdiff.contMDiffOn hopen, hHinv_mdiff, hHinv_mdiff.contMDiffOn hopen,
    fun z hz s hs ↦ ?_, fun z hz s hs ↦ ?_⟩
  · simpa only [e, hfamily _ s hs, (extChartAt I s₀).left_inv hs.1] using heq_chart z hz (e s) hs.2
  · simpa only [e, hfamily _ s hs] using hunit_chart z hz (e s) hs.2

omit [FiniteDimensional ℂ E] [I.Boundaryless] [IsManifold I 1 S] in
/-- **Naturality under holomorphic pullback.** If `φ : S' → S` is holomorphic near `s'₀`, `F` is
holomorphic near `(0, φ s'₀)` with invertible nonresonant constant term `F(0, φ s'₀)`, and `H`,
`H'` are local holomorphic constant-reduction gauges for `F` near `(0, φ s'₀)` and its pullback
near `(0, s'₀)` with matching initial values `H' (0, s') = H (0, φ s')` near `s'₀`, then
`(z, s') ↦ H (z, φ s')` is holomorphic near `(0, s'₀)` and agrees there with `H'`. -/
theorem
  _root_.Filter.Eventually.eventually_mdifferentiableAt_and_eventuallyEq_comp_of_comp_mul_mul_eq_mul
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {H_M' : Type*} [TopologicalSpace H_M'] {I' : ModelWithCorners ℂ E' H_M'}
    {S' : Type*} [TopologicalSpace S'] [ChartedSpace H_M' S']
    {φ : S' → S} {s'₀ : S'} {q : ℂ}
    (hφ : ∀ᶠ s' in 𝓝 s'₀, MDifferentiableAt I' I φ s')
    {F H : ℂ × S → A} {H' : ℂ × S' → A}
    (hF : ∀ᶠ p in 𝓝 ((0 : ℂ), φ s'₀), MDifferentiableAt (𝓘(ℂ).prod I) 𝓘(ℂ, A) F p)
    (hC : IsUnit (F (0, φ s'₀))) (hq : ‖q‖ < 1)
    (hres : ∀ m : ℕ, 0 < m →
      Bijective (fun X : A ↦ q ^ m • (X * F (0, φ s'₀)) - F (0, φ s'₀) * X))
    (hH : ∀ᶠ p in 𝓝 ((0 : ℂ), φ s'₀), MDifferentiableAt (𝓘(ℂ).prod I) 𝓘(ℂ, A) H p)
    (hHeq : ∀ᶠ p in 𝓝 ((0 : ℂ), φ s'₀), H (q * p.1, p.2) * F (0, p.2) = F p * H p)
    (hH' : ∀ᶠ p in 𝓝 ((0 : ℂ), s'₀), MDifferentiableAt (𝓘(ℂ).prod I') 𝓘(ℂ, A) H' p)
    (hH₀ : ∀ᶠ s' in 𝓝 s'₀, H' (0, s') = H (0, φ s'))
    (hH'eq : ∀ᶠ p in 𝓝 ((0 : ℂ), s'₀),
      H' (q * p.1, p.2) * F (0, φ p.2) = F (p.1, φ p.2) * H' p) :
    (∀ᶠ p in 𝓝 ((0 : ℂ), s'₀),
        MDifferentiableAt (𝓘(ℂ).prod I') 𝓘(ℂ, A) (fun p ↦ H (p.1, φ p.2)) p) ∧
      H' =ᶠ[𝓝 ((0 : ℂ), s'₀)] fun p ↦ H (p.1, φ p.2) := by
  have hφ_cont : ContinuousAt φ s'₀ := hφ.self_of_nhds.continuousAt
  have hsnd := continuous_snd.tendsto ((0 : ℂ), s'₀)
  have hmap : Tendsto (fun p : ℂ × S' ↦ (p.1, φ p.2)) (𝓝 (0, s'₀)) (𝓝 (0, φ s'₀)) :=
    continuousAt_fst.prodMk (hφ_cont.comp continuousAt_snd)
  have hcomp_of {G : ℂ × S → A}
      (hG : ∀ᶠ p in 𝓝 ((0 : ℂ), φ s'₀), MDifferentiableAt (𝓘(ℂ).prod I) 𝓘(ℂ, A) G p) :=
    ((hmap.eventually hG).and (hsnd.eventually hφ)).mono fun p ⟨hpG, hpφ⟩ ↦
      hpG.comp p ((mdifferentiableAt_fst (I := 𝓘(ℂ))).prodMk (hpφ.comp p mdifferentiableAt_snd))
  have hcomp_diff := hcomp_of hH
  have hres₀ := forall_isUnit_constantReductionOperator_iff_bijective.mpr hres
  have hF0_cont : ContinuousAt (fun s' ↦ F (0, φ s')) s'₀ :=
    (hF.self_of_nhds.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).comp hφ_cont
  obtain ⟨U₁, hU₁, _, hres_loc⟩ :=
    exists_nhds_isUnit_norm_inverse_constantReductionOperator_le hq hF0_cont hC hres₀
  have hres_ev : ∀ᶠ s' in 𝓝 s'₀, ∀ m : ℕ, 0 < m →
      Injective (fun X : A ↦ q ^ m • (X * F (0, φ s')) - F (0, φ s') * X) := by
    filter_upwards [hU₁] with s' hs' m hm
    have hbij := forall_isUnit_constantReductionOperator_iff_bijective.mp
      (fun n ↦ ((hres_loc s' hs').2 n).1)
    exact (hbij m hm).injective
  have hslice {G : ℂ × S' → A}
      (hG : ∀ᶠ p in 𝓝 ((0 : ℂ), s'₀), MDifferentiableAt (𝓘(ℂ).prod I') 𝓘(ℂ, A) G p) :
      ∀ᶠ p in 𝓝 ((0 : ℂ), s'₀), DifferentiableAt ℂ (fun z ↦ G (z, p.2)) p.1 :=
    hG.mono fun _ hp ↦ mdifferentiableAt_iff_differentiableAt.mp
      (hp.curry_left (f := Function.curry G))
  have hF_slice : ∀ᶠ s' in 𝓝 s'₀, AnalyticAt ℂ (fun z ↦ F (z, φ s')) 0 := by
    have hd := hslice (hcomp_of hF)
    rw [nhds_prod_eq] at hd
    obtain ⟨r, hr, U, hU, hprop⟩ := Metric.eventually_nhds_prod_iff.mp hd
    filter_upwards [hU] with s' hs'
    have hdiff : DifferentiableOn ℂ (fun z ↦ F (z, φ s')) (ball 0 r) :=
      fun z hz ↦ (hprop (Metric.mem_ball.mp hz) hs').differentiableWithinAt
    exact hdiff.analyticAt (ball_mem_nhds 0 hr)
  exact ⟨hcomp_diff, hF_slice.eventuallyEq_of_comp_mul_mul_eq_mul (q := q)
    (F := fun p ↦ F (p.1, φ p.2)) (hslice hH') (hslice hcomp_diff) hres_ev hH₀ hH'eq
    (hmap.eventually hHeq)⟩

end Manifold

end TauCeti
