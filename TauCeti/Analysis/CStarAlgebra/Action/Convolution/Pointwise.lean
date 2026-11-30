/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.Convolution.L1
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.Analysis.Normed.Module.InfiniteSum
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.MeasureTheory.Group.Convolution.Pointwise
import TauCeti.MeasureTheory.Group.OpenSubgroup
import TauCeti.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Pointwise formulas for Bochner `L¹` twisted convolution and involution

On a locally compact topological group `G` with a regular left-invariant Borel measure `μ`,
`TauCeti.Analysis.CStarAlgebra.Action.Convolution.L1` identifies
`Completion (ConvolutionAlgebra α μ)` isometrically with `Lp A 1 μ` via
`CompactlySupportedL1.completionEquivL1` and defines `CStarAction.convolutionL1`,
`CStarAction.convolutionL1With`, and `CStarAction.twistedInvolutionL1` on `Lp A 1 μ`.

This file derives pointwise almost-everywhere formulas for arbitrary Bochner-integrable functions
and `L¹` classes, without assuming second countability of `G` or σ-finiteness of `μ`:

* `TauCeti.CStarAction.ae_integrable_convolution_integrand`,
  `TauCeti.CStarAction.convolutionL1_toL1_ae_eq`, `TauCeti.CStarAction.coeFn_convolutionL1`,
  `TauCeti.CStarAction.coeFn_convolutionL1_of_ae_eq`: almost-everywhere integrability and
  pointwise Bochner integral formula for `convolutionL1` (via `C_c(G, A)` series expansion or
  open-subgroup Fubini).
* `TauCeti.CStarAction.coeFn_convolutionL1With`,
  `TauCeti.CStarAction.coeFn_convolutionL1With_of_ae_eq`,
  `TauCeti.CStarAction.convolutionL1With_toL1_ae_eq`: when `G` is also Hausdorff (`[T2Space G]`),
  almost-everywhere integral formula for `CStarAction.convolutionL1With` against a regular Haar
  measure via open-subgroup restriction.
* `TauCeti.CStarAction.coeFn_twistedInvolutionL1`,
  `TauCeti.CStarAction.twistedInvolutionL1_trivial`: almost-everywhere modular-weighted formula
  `s ↦ (Measure.modularCharacter s : ℝ) • α s (star (f s⁻¹))` for `twistedInvolutionL1` against a
  regular Haar measure.

## References

* Dana Williams, *Crossed Products of C*-Algebras*, Chapter 2.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press (2016), §§2.5, 3.2.
-/

public section

noncomputable section

open Filter Function MeasureTheory Topology
open scoped CompactlySupported CStarAlgebra ENNReal NNReal

namespace TauCeti.CStarAction

section RegularLeftInvariant

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
  {μ : Measure G} [μ.IsMulLeftInvariant] [μ.Regular]

variable (α : CStarAction G A)

private theorem ae_summable_integral_norm_of_summable {φ ψ : ℕ → C_c(G, A)}
    (hφ : Summable fun m => ‖CompactlySupportedContinuousMap.toLp 1 μ ℂ (φ m)‖)
    (hψ : Summable fun n => ‖CompactlySupportedContinuousMap.toLp 1 μ ℂ (ψ n)‖) :
    ∀ᵐ s ∂μ, Summable fun q : ℕ × ℕ =>
      ∫ r, ‖φ q.1 r * α r (ψ q.2 (r⁻¹ * s))‖ ∂μ := by
  have hprod : Summable fun q : ℕ × ℕ =>
      ‖CompactlySupportedContinuousMap.toLp 1 μ ℂ (φ q.1)‖ *
        ‖CompactlySupportedContinuousMap.toLp 1 μ ℂ (ψ q.2)‖ :=
    Summable.mul_of_nonneg hφ hψ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  let W : ℕ × ℕ → G → ℝ := fun q s => ∫ r, ‖φ q.1 r‖ * ‖ψ q.2 (r⁻¹ * s)‖ ∂μ
  have hW_eLpNorm (q : ℕ × ℕ) :
      eLpNorm (W q) 1 μ ≤
        ENNReal.ofReal (‖CompactlySupportedContinuousMap.toLp 1 μ ℂ (φ q.1)‖ *
          ‖CompactlySupportedContinuousMap.toLp 1 μ ℂ (ψ q.2)‖) := by
    have hnc : Continuous fun r => ‖φ q.1 r‖ := (φ q.1).continuous.norm
    have hns : HasCompactSupport fun r => ‖φ q.1 r‖ := (φ q.1).hasCompactSupport.norm
    have hmc : Continuous fun s => ‖ψ q.2 s‖ := (ψ q.2).continuous.norm
    have hms : HasCompactSupport fun s => ‖ψ q.2 s‖ := (ψ q.2).hasCompactSupport.norm
    have hni : Integrable (fun r => ‖φ q.1 r‖) μ := hnc.integrable_of_hasCompactSupport hns
    have hmi : Integrable (fun s => ‖ψ q.2 s‖) μ := hmc.integrable_of_hasCompactSupport hms
    have hfn_eq :
        hni.toL1 (fun r => ‖φ q.1 r‖) =
          Lp.normLp (CompactlySupportedContinuousMap.toLp 1 μ ℂ (φ q.1)) := by
      rw [CompactlySupportedContinuousMap.toLp_apply, Lp.normLp_toLp]
      rfl
    have hgn_eq :
        hmi.toL1 (fun s => ‖ψ q.2 s‖) =
          Lp.normLp (CompactlySupportedContinuousMap.toLp 1 μ ℂ (ψ q.2)) := by
      rw [CompactlySupportedContinuousMap.toLp_apply, Lp.normLp_toLp]
      rfl
    calc
      eLpNorm (W q) 1 μ
          = eLpNorm (Lp.convolutionL μ 1 ENNReal.one_ne_top (hni.toL1 fun r => ‖φ q.1 r‖)
              (hmi.toL1 fun s => ‖ψ q.2 s‖)) 1 μ :=
            eLpNorm_congr_ae (Lp.convolutionL_toL1_ae_eq hnc hns hmc hms).symm
      _ = ENNReal.ofReal ‖Lp.convolutionL μ 1 ENNReal.one_ne_top (hni.toL1 fun r => ‖φ q.1 r‖)
            (hmi.toL1 fun s => ‖ψ q.2 s‖)‖ := by
          rw [← Lp.eNorm_def, ← ofReal_norm]
      _ ≤ ENNReal.ofReal (‖hni.toL1 fun r => ‖φ q.1 r‖‖ * ‖hmi.toL1 fun s => ‖ψ q.2 s‖‖) :=
          ENNReal.ofReal_le_ofReal (Lp.norm_convolutionL_apply_le _ _)
      _ = ENNReal.ofReal (‖CompactlySupportedContinuousMap.toLp 1 μ ℂ (φ q.1)‖ *
            ‖CompactlySupportedContinuousMap.toLp 1 μ ℂ (ψ q.2)‖) := by
          rw [hfn_eq, hgn_eq, Lp.norm_normLp, Lp.norm_normLp]
  have hW_tsum : ∑' q : ℕ × ℕ, eLpNorm (W q) 1 μ ≠ ∞ := by
    refine lt_top_iff_ne_top.1 ?_
    calc
      ∑' q : ℕ × ℕ, eLpNorm (W q) 1 μ
          ≤ ∑' q : ℕ × ℕ,
              ENNReal.ofReal (‖CompactlySupportedContinuousMap.toLp 1 μ ℂ (φ q.1)‖ *
                ‖CompactlySupportedContinuousMap.toLp 1 μ ℂ (ψ q.2)‖) :=
            tsum_le_tsum hW_eLpNorm
      _ = ENNReal.ofReal (∑' q : ℕ × ℕ,
            ‖CompactlySupportedContinuousMap.toLp 1 μ ℂ (φ q.1)‖ *
              ‖CompactlySupportedContinuousMap.toLp 1 μ ℂ (ψ q.2)‖) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
            hprod]
      _ < ∞ := ENNReal.ofReal_lt_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top Fact.out hW_tsum] with s hsW
  refine .of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun q => ?_) hsW
  refine (integral_mono (α.integrable_integrand (φ q.1) (ψ q.2) μ s).norm ?_
    fun r => ?_).trans (le_abs_self (W q s))
  · exact (by fun_prop : Continuous fun r => ‖φ q.1 r‖ * ‖ψ q.2 (r⁻¹ * s)‖)
      |>.integrable_of_hasCompactSupport
        ((φ q.1).hasCompactSupport.mono' fun r hr =>
          subset_tsupport _ (mem_support.2 fun h => hr (by simp [h])))
  · simpa [StarAlgEquiv.norm_map] using
      norm_mul_le (φ q.1 r) (α r (ψ q.2 (r⁻¹ * s)))

private theorem ae_hasSum_convolution_of_hasSum_toLp {φ ψ : ℕ → C_c(G, A)} {u v : Lp A 1 μ}
    (hφ_sum : HasSum (fun m => CompactlySupportedContinuousMap.toLp 1 μ ℂ (φ m)) u)
    (hφ_norm : Summable fun m => ‖CompactlySupportedContinuousMap.toLp 1 μ ℂ (φ m)‖)
    (hψ_sum : HasSum (fun n => CompactlySupportedContinuousMap.toLp 1 μ ℂ (ψ n)) v)
    (hψ_norm : Summable fun n => ‖CompactlySupportedContinuousMap.toLp 1 μ ℂ (ψ n)‖) :
    ∀ᵐ s ∂μ, HasSum (fun q : ℕ × ℕ => α.convolution μ (φ q.1) (ψ q.2) s)
      (α.convolutionL1 μ u v s) := by
  let F : ℕ × ℕ → Lp A 1 μ := fun q =>
    CompactlySupportedContinuousMap.toLp 1 μ ℂ (α.convolution μ (φ q.1) (ψ q.2))
  have hF_eq (q : ℕ × ℕ) :
      F q = α.convolutionL1 μ (CompactlySupportedContinuousMap.toLp 1 μ ℂ (φ q.1))
        (CompactlySupportedContinuousMap.toLp 1 μ ℂ (ψ q.2)) :=
    (α.convolutionL1_toLp (φ q.1) (ψ q.2)).symm
  have hF_norm : Summable fun q : ℕ × ℕ => ‖F q‖ := by
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
      (Summable.mul_of_nonneg hφ_norm hψ_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    rw [hF_eq q]
    exact α.norm_convolutionL1_apply_le _ _
  have hF_sum : HasSum F (α.convolutionL1 μ u v) := by
    simpa only [← hF_eq, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] using
      TauCeti.hasSum_bilinear_of_summable_norm (B := (α.convolutionL1 μ).toLinearMap₁₂)
        (C := 1) (fun x y => by simpa using α.norm_convolutionL1_apply_le x y)
        hφ_sum hψ_sum hφ_norm hψ_norm
  exact (CompactlySupportedContinuousMap.ae_hasSum_of_hasSum_toLp ℂ hF_sum hF_norm).mono
    fun _ hs => hs.1

private theorem ae_integrable_and_convolutionL1_toL1_ae_eq {f g : G → A} (hf : Integrable f μ)
    (hg : Integrable g μ) :
    ∀ᵐ s ∂μ, Integrable (fun r => f r * α r (g (r⁻¹ * s))) μ ∧
      α.convolutionL1 μ (hf.toL1 f) (hg.toL1 g) s = ∫ r, f r * α r (g (r⁻¹ * s)) ∂μ := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  · have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_regular
    have : μ.IsHaarMeasure := ⟨⟩
    obtain ⟨φ, hφ_sum, hφ_norm⟩ :=
      CompactlySupportedContinuousMap.exists_hasSum_toLp ENNReal.one_ne_top μ ℂ (hf.toL1 f)
    obtain ⟨ψ, hψ_sum, hψ_norm⟩ :=
      CompactlySupportedContinuousMap.exists_hasSum_toLp ENNReal.one_ne_top μ ℂ (hg.toL1 g)
    have hae_f :
        ∀ᵐ r ∂μ, HasSum (fun m => φ m r) (f r) ∧ Summable fun m => ‖φ m r‖ := by
      filter_upwards [CompactlySupportedContinuousMap.ae_hasSum_of_hasSum_toLp ℂ hφ_sum hφ_norm,
        hf.coeFn_toL1] with r ⟨hr, hnr⟩ hfr
      exact ⟨hfr ▸ hr, hnr⟩
    have hae_g : ∀ᵐ t ∂μ, HasSum (fun n => ψ n t) (g t) ∧ Summable fun n => ‖ψ n t‖ := by
      filter_upwards [CompactlySupportedContinuousMap.ae_hasSum_of_hasSum_toLp ℂ hψ_sum hψ_norm,
        hg.coeFn_toL1] with t ⟨ht, hnt⟩ hgt
      exact ⟨hgt ▸ ht, hnt⟩
    filter_upwards [α.ae_summable_integral_norm_of_summable hφ_norm hψ_norm,
      α.ae_hasSum_convolution_of_hasSum_toLp hφ_sum hφ_norm hψ_sum hψ_norm]
      with s hh_sum_int hsuv
    let h : ℕ × ℕ → G → A := fun q r => φ q.1 r * α r (ψ q.2 (r⁻¹ * s))
    have hh_int (q : ℕ × ℕ) : Integrable (h q) μ :=
      α.integrable_integrand (φ q.1) (ψ q.2) μ s
    have hae_sum : ∀ᵐ r ∂μ, HasSum (fun q : ℕ × ℕ => h q r) (f r * α r (g (r⁻¹ * s))) := by
      filter_upwards [hae_f, (Measure.quasiMeasurePreserving_inv_mul_of_regular μ s).ae hae_g]
        with r ⟨hfr, hfnorm⟩ ⟨hgr, hgnorm⟩
      have hαg_sum : HasSum (fun n => α r (ψ n (r⁻¹ * s))) (α r (g (r⁻¹ * s))) :=
        hgr.map (α r) (StarAlgEquiv.isometry (α r)).continuous
      exact TauCeti.hasSum_bilinear_of_summable_norm
        (B := (ContinuousLinearMap.mul ℂ A).toLinearMap₁₂) (C := 1)
        (fun x y => by simpa using norm_mul_le x y)
        hfr hαg_sum hfnorm (by simpa only [StarAlgEquiv.norm_map] using hgnorm)
    let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
    have hint : Integrable (fun r => f r * α r (g (r⁻¹ * s))) μ :=
      TauCeti.integrable_of_hasSum_of_summable_integral_norm (fun n => hh_int (e n))
        (hh_sum_int.comp_injective e.injective) (hae_sum.mono fun _ hr => e.hasSum_iff.2 hr)
    refine ⟨hint, ?_⟩
    have hint_sum := hasSum_integral_of_summable_integral_norm hh_int hh_sum_int
    have hh_eq (q : ℕ × ℕ) : ∫ r, h q r ∂μ = α.convolution μ (φ q.1) (ψ q.2) s := by
      simp [h, α.convolution_apply]
    have hae_tsum : ∀ᵐ r ∂μ, ∑' q : ℕ × ℕ, h q r = f r * α r (g (r⁻¹ * s)) :=
      hae_sum.mono fun _ hr => hr.tsum_eq
    simp_rw [hh_eq, integral_congr_ae hae_tsum] at hint_sum
    exact hsuv.unique hint_sum

/-- **Almost-everywhere integrability of the twisted convolution integrand**: for any
Bochner-integrable `f, g : G → A` on a locally compact group with a regular left-invariant measure,
`r ↦ f r * α r (g (r⁻¹ * s))` is Bochner-integrable for almost every `s : G`. -/
theorem ae_integrable_convolution_integrand {f g : G → A} (hf : Integrable f μ)
    (hg : Integrable g μ) :
    ∀ᵐ s ∂μ, Integrable (fun r => f r * α r (g (r⁻¹ * s))) μ :=
  (α.ae_integrable_and_convolutionL1_toL1_ae_eq hf hg).mono fun _ hs => hs.1

/-- **Pointwise formula for twisted `L¹` convolution**: for any Bochner-integrable `f, g : G → A`
on a locally compact group with a regular left-invariant measure, `convolutionL1` of their classes
is represented almost everywhere by `s ↦ ∫ r, f r * α r (g (r⁻¹ * s)) dμ`. -/
theorem convolutionL1_toL1_ae_eq {f g : G → A} (hf : Integrable f μ) (hg : Integrable g μ) :
    α.convolutionL1 μ (hf.toL1 f) (hg.toL1 g) =ᵐ[μ] fun s => ∫ r, f r * α r (g (r⁻¹ * s)) ∂μ :=
  (α.ae_integrable_and_convolutionL1_toL1_ae_eq hf hg).mono fun _ hs => hs.2

/-- For arbitrary `u, v ∈ Lp A 1 μ` on a locally compact group with a regular left-invariant
measure, `convolutionL1` is represented almost everywhere by
`s ↦ ∫ r, u r * α r (v (r⁻¹ * s)) dμ`. -/
theorem coeFn_convolutionL1 (u v : Lp A 1 μ) :
    α.convolutionL1 μ u v =ᵐ[μ] fun s => ∫ r, u r * α r (v (r⁻¹ * s)) ∂μ := by
  simpa only [Integrable.toL1_coeFn] using
    α.convolutionL1_toL1_ae_eq (L1.integrable_coeFn u) (L1.integrable_coeFn v)

end RegularLeftInvariant

section ActionPointwise

variable {G A : Type*} [Group G] [TopologicalSpace G] [R1Space G] [MeasurableSpace G]
  [BorelSpace G] [NonUnitalCStarAlgebra A] (α : CStarAction G A)

private theorem integrable_action_apply {μ : Measure G} [μ.InnerRegularCompactLTTop]
    (u : Lp A 1 μ) : Integrable (fun s => α s (u s)) μ :=
  (L1.integrable_coeFn u).mono
    (α.aestronglyMeasurable_apply (L1.integrable_coeFn u).aefinStronglyMeasurable)
    (.of_forall fun s => (StarAlgEquiv.norm_map (α s) (u s)).le)

private def actionPointwiseL1 {μ : Measure G} [μ.InnerRegularCompactLTTop] :
    Lp A 1 μ →ₗᵢ[ℂ] Lp A 1 μ where
  toFun u := (α.integrable_action_apply u).toL1 _
  map_add' u v := by
    refine Lp.ext ?_
    filter_upwards [(α.integrable_action_apply (u + v)).coeFn_toL1,
      Lp.coeFn_add ((α.integrable_action_apply u).toL1 _)
        ((α.integrable_action_apply v).toL1 _),
      (α.integrable_action_apply u).coeFn_toL1,
      (α.integrable_action_apply v).coeFn_toL1,
      Lp.coeFn_add u v] with s h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₂, h₃, h₄, h₅, Pi.add_apply, map_add]
  map_smul' c u := by
    simp only [RingHom.id_apply]
    refine Lp.ext ?_
    filter_upwards [(α.integrable_action_apply (c • u)).coeFn_toL1,
      Lp.coeFn_smul c ((α.integrable_action_apply u).toL1 _),
      (α.integrable_action_apply u).coeFn_toL1,
      Lp.coeFn_smul c u] with s h₁ h₂ h₃ h₄
    simp only [h₁, h₂, h₃, h₄, Pi.smul_apply, map_smul]
  norm_map' u := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [(α.integrable_action_apply u).coeFn_toL1] with s hs
    rw [hs, StarAlgEquiv.norm_map]

private theorem coeFn_actionPointwiseL1 {μ : Measure G} [μ.InnerRegularCompactLTTop]
    (u : Lp A 1 μ) :
    α.actionPointwiseL1 u =ᵐ[μ] fun s => α s (u s) :=
  (α.integrable_action_apply u).coeFn_toL1

end ActionPointwise

section RegularHaar

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
  (α : CStarAction G A) {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

private theorem twistedInvolutionL1_toL1 (g : ConvolutionAlgebra α μ) :
    α.twistedInvolutionL1 μ (CompactlySupportedL1.toL1 ℂ g) =
      α.actionPointwiseL1 (star (Lp.modularInversion μ 1 ℝ (CompactlySupportedL1.toL1 ℂ g))) := by
  rw [← ConvolutionAlgebra.toL1_star]
  refine Lp.ext ?_
  filter_upwards [CompactlySupportedL1.coeFn_toL1 ℂ (star g),
    α.coeFn_actionPointwiseL1 (star (Lp.modularInversion μ 1 ℝ (CompactlySupportedL1.toL1 ℂ g))),
    Lp.coeFn_star (Lp.modularInversion μ 1 ℝ (CompactlySupportedL1.toL1 ℂ g)),
    Lp.coeFn_modularInversion (𝕜 := ℝ) (CompactlySupportedL1.toL1 ℂ g),
    (Measure.quasiMeasurePreserving_inv_of_regular μ).ae (CompactlySupportedL1.coeFn_toL1 ℂ g)]
    with s h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, Pi.star_apply, h₄, h₅]
  simp only [ENNReal.toReal_one, inv_one, Real.rpow_one, star_smul, star_trivial]
  have hstar : (star g).toFun s = α.twistedInvolution g.toFun s :=
    congrArg (fun φ : C_c(G, A) => φ s) (ConvolutionAlgebra.toFun_star g)
  rw [twistedInvolution_apply, ← map_smul, Complex.coe_smul] at hstar
  exact hstar

private theorem twistedInvolutionL1_eq_actionPointwiseL1 (f : Lp A 1 μ) :
    α.twistedInvolutionL1 μ f = α.actionPointwiseL1 (star (Lp.modularInversion μ 1 ℝ f)) := by
  have hc₁ : Continuous (α.twistedInvolutionL1 μ) := (α.twistedInvolutionL1 μ).continuous
  have hc₂ : Continuous fun u : Lp A 1 μ =>
      α.actionPointwiseL1 (star (Lp.modularInversion μ 1 ℝ u)) :=
    α.actionPointwiseL1.continuous.comp
      (continuous_star.comp (Lp.modularInversion μ 1 ℝ).continuous)
  refine congrFun ((CompactlySupportedL1.denseRange_toL1 ℂ
    (tag := α) (E := A) (μ := μ)).equalizer hc₁ hc₂ ?_) f
  ext g : 1
  exact α.twistedInvolutionL1_toL1 g

/-- For a regular Haar measure, the twisted `L¹` involution is represented almost everywhere by
`s ↦ (Measure.modularCharacter s : ℝ) • α s (star (f s⁻¹))`. -/
theorem coeFn_twistedInvolutionL1 (f : Lp A 1 μ) :
    α.twistedInvolutionL1 μ f =ᵐ[μ]
      fun s => (Measure.modularCharacter s : ℝ) • α s (star (f s⁻¹)) := by
  rw [α.twistedInvolutionL1_eq_actionPointwiseL1 f]
  filter_upwards [α.coeFn_actionPointwiseL1 (star (Lp.modularInversion μ 1 ℝ f)),
    Lp.coeFn_star (Lp.modularInversion μ 1 ℝ f),
    Lp.coeFn_modularInversion (𝕜 := ℝ) f] with s h₁ h₂ h₃
  rw [h₁, h₂, Pi.star_apply, h₃]
  simp only [ENNReal.toReal_one, inv_one, Real.rpow_one, star_smul, star_trivial]
  rw [← Complex.coe_smul ((Measure.modularCharacter s : ℝ)) (star (f s⁻¹)), map_smul,
    Complex.coe_smul]

/-- For the trivial action and a regular Haar measure, `twistedInvolutionL1` is pointwise `star`
composed with `MeasureTheory.Lp.modularInversion`. -/
@[simp]
theorem twistedInvolutionL1_trivial (f : Lp A 1 μ) :
    (trivial (G := G) (A := A)).twistedInvolutionL1 μ f =
      star (Lp.modularInversion μ 1 ℂ f) := by
  refine Lp.ext ?_
  filter_upwards [(trivial (G := G) (A := A)).coeFn_twistedInvolutionL1 f,
    Lp.coeFn_star (Lp.modularInversion μ 1 ℂ f),
    Lp.coeFn_modularInversion (𝕜 := ℂ) f] with s h₁ h₂ h₃
  rw [h₁, trivial_apply, h₂, Pi.star_apply, h₃]
  simp [ENNReal.toReal_one, star_smul]

section PointwiseConvolution

variable [T2Space G]

private theorem integrable_convolution_prod_subtype
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1)
    {f g : G → A} {H : OpenSubgroup G} (hH : IsSigmaCompact (H : Set G))
    (hf_sub : Integrable (fun r : H => f (r : G)) (μ.comap ((↑) : H → G)))
    (hg_sub : Integrable (fun x : H => g (x : G)) (μ.comap ((↑) : H → G)))
    {s₀ : Set H} (hνs₀ : μ.comap ((↑) : H → G) s₀ < ∞) :
    Integrable (fun q : H × H => M (q.2 : G) ((q.2⁻¹ * q.1 : H) : G)
        (f (q.2 : G) * α (q.2 : G) (g ((q.2⁻¹ * q.1 : H) : G))))
      (((μ.comap ((↑) : H → G)).restrict s₀).prod (μ.comap ((↑) : H → G))) := by
  have _ : SigmaCompactSpace H := isSigmaCompact_iff_sigmaCompactSpace.1 hH
  let ν : Measure H := μ.comap ((↑) : H → G)
  have _ : SigmaFinite ν := H.sigmaFinite_comap μ hH
  let u : H × H → A × A := fun q => (f (q.2 : G), g ((q.2⁻¹ * q.1 : H) : G))
  have hu₁ : AEStronglyMeasurable (fun q : H × H => f (q.2 : G)) ((ν.restrict s₀).prod ν) :=
    hf_sub.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hu₂ : AEStronglyMeasurable (fun q : H × H => g ((q.2⁻¹ * q.1 : H) : G))
      ((ν.restrict s₀).prod ν) :=
    hg_sub.aestronglyMeasurable.comp_inv_mul_swap_prod
  have hu : AEStronglyMeasurable u ((ν.restrict s₀).prod ν) := hu₁.prodMk hu₂
  let Φ : H × H → A × A → A := fun q ab =>
    M (q.2 : G) ((q.2⁻¹ * q.1 : H) : G) (ab.1 * α (q.2 : G) ab.2)
  have hΦ_meas (ab : A × A) : AEStronglyMeasurable (fun q : H × H => Φ q ab)
      ((ν.restrict s₀).prod ν) := by
    refine (Continuous.stronglyMeasurable_prod_of_sigmaCompact ?_).aestronglyMeasurable
    have h1 : Continuous fun q : H × H => (q.2 : G) :=
      continuous_subtypeVal.comp continuous_snd
    have h2 : Continuous fun q : H × H => ((q.2⁻¹ * q.1 : H) : G) :=
      continuous_subtypeVal.comp (continuous_snd.inv.mul continuous_fst)
    have h3 : Continuous fun q : H × H => ab.1 * α (q.2 : G) ab.2 :=
      continuous_const.mul ((α.continuous_orbit ab.2).comp h1)
    have hM_op : ∀ v : A, Continuous fun q : H × H => M (q.2 : G) ((q.2⁻¹ * q.1 : H) : G) v :=
      fun v => (hM_cont v).comp (h1.prodMk h2)
    exact AddMonoidHomClass.continuous_apply_of_bound hM_op
      (fun q v => (M _ _).le_of_opNorm_le (hM_norm _ _) v) h3
  have hΦ_cont (q : H × H) : ContinuousAt (Φ q) (u q) := by
    refine Continuous.continuousAt ?_
    have hlin : Continuous fun ab : A × A => ab.1 * α (q.2 : G) ab.2 :=
      continuous_fst.mul ((StarAlgEquiv.isometry (α (q.2 : G))).continuous.comp continuous_snd)
    exact (M (q.2 : G) ((q.2⁻¹ * q.1 : H) : G)).continuous.comp hlin
  have hG₂_meas :
      AEStronglyMeasurable (fun q : H × H => Φ q (u q)) ((ν.restrict s₀).prod ν) :=
    hu.apply_of_forall_of_continuousAt hΦ_meas (.of_forall hΦ_cont)
  have hnorm : Integrable (fun q : H × H => ‖f (q.2 : G)‖ * ‖g ((q.2⁻¹ * q.1 : H) : G)‖)
      ((ν.restrict s₀).prod ν) :=
    Integrable.smul_comp_inv_mul_swap_restrict_prod (𝕜 := ℝ) (E := ℝ)
      hf_sub.norm (memLp_one_iff_integrable.2 hg_sub.norm) hνs₀
  refine hnorm.mono' hG₂_meas (.of_forall fun q => ?_)
  calc
    ‖Φ q (u q)‖ ≤ 1 * ‖f (q.2 : G) * α (q.2 : G) (g ((q.2⁻¹ * q.1 : H) : G))‖ := by
      simpa only [Φ, u, one_mul] using
        (M (q.2 : G) ((q.2⁻¹ * q.1 : H) : G)).le_of_opNorm_le (hM_norm _ _) _
    _ ≤ ‖f (q.2 : G)‖ * ‖α (q.2 : G) (g ((q.2⁻¹ * q.1 : H) : G))‖ := by
      rw [one_mul]
      exact norm_mul_le _ _
    _ = ‖f (q.2 : G)‖ * ‖g ((q.2⁻¹ * q.1 : H) : G)‖ := by rw [StarAlgEquiv.norm_map]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [μ.IsHaarMeasure] [μ.Regular]
  [T2Space G] in
private theorem setIntegral_image_openSubgroup
    (H : OpenSubgroup G) (s₀ : Set H) (F : G → A) :
    ∫ x in ((↑) : H → G) '' s₀, F x ∂μ =
      ∫ x in s₀, F (x : G) ∂(μ.comap ((↑) : H → G)) := by
  have hmp : MeasurePreserving ((↑) : H → G) (μ.comap ((↑) : H → G)) (μ.restrict (H : Set G)) :=
    ⟨measurable_subtypeVal, map_comap_subtypeVal H.isOpen.measurableSet μ⟩
  have hsub : ((↑) : H → G) '' s₀ ⊆ (H : Set G) := Set.image_subset_iff.2 fun x _ => x.property
  simpa only [Measure.restrict_restrict_of_subset hsub] using
    hmp.setIntegral_image_emb H.measurableEmbedding_coe F s₀

private theorem coeFn_convolutionL1With_ae_restrict_openSubgroup
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1) (f g : Lp A 1 μ)
    {H : OpenSubgroup G} (hH : IsSigmaCompact (H : Set G))
    (hf_off : (f : G → A) =ᵐ[μ.restrict (H : Set G)ᶜ] 0)
    (hg_off : (g : G → A) =ᵐ[μ.restrict (H : Set G)ᶜ] 0)
    (hconv_off :
      (α.convolutionL1With μ M hM_cont hM_norm f g : G → A) =ᵐ[μ.restrict (H : Set G)ᶜ] 0) :
    α.convolutionL1With μ M hM_cont hM_norm f g =ᵐ[μ.restrict (H : Set G)] fun s =>
      ∫ r, M r (r⁻¹ * s) (f r * α r (g (r⁻¹ * s))) ∂μ := by
  have hH_meas : MeasurableSet (H : Set G) := H.isOpen.measurableSet
  let ν : Measure H := μ.comap ((↑) : H → G)
  have _ : SigmaFinite ν := H.sigmaFinite_comap μ hH
  have hf_sub : Integrable (fun r : H => f (r : G)) ν :=
    (integrable_iff_comap_subtypeVal_of_ae_eq_zero hH_meas hf_off).1 (L1.integrable_coeFn f)
  have hg_sub : Integrable (fun x : H => g (x : G)) ν :=
    (integrable_iff_comap_subtypeVal_of_ae_eq_zero hH_meas hg_off).1 (L1.integrable_coeFn g)
  have hconv_sub : Integrable
      (fun x : H => (α.convolutionL1With μ M hM_cont hM_norm f g : G → A) (x : G)) ν :=
    (integrable_iff_comap_subtypeVal_of_ae_eq_zero hH_meas hconv_off).1 (L1.integrable_coeFn _)
  let G₂ : H × H → A := fun q =>
    M (q.2 : G) ((q.2⁻¹ * q.1 : H) : G)
      (f (q.2 : G) * α (q.2 : G) (g ((q.2⁻¹ * q.1 : H) : G)))
  have hG₂_int {s₀ : Set H} (hνs₀ : ν s₀ < ∞) : Integrable G₂ ((ν.restrict s₀).prod ν) :=
    α.integrable_convolution_prod_subtype M hM_cont hM_norm hH hf_sub hg_sub hνs₀
  have houter (x : H) :
      ∫ r : G, M r (r⁻¹ * (x : G)) (f r * α r (g (r⁻¹ * (x : G)))) ∂μ =
        ∫ r : H, G₂ (x, r) ∂ν := by
    have hx_off : (fun r : G => M r (r⁻¹ * (x : G))
        (f r * α r (g (r⁻¹ * (x : G))))) =ᵐ[μ.restrict (H : Set G)ᶜ] 0 := by
      filter_upwards [hf_off] with r hr
      simp [hr]
    rw [integral_eq_subtype_comap_of_ae_eq_zero hH_meas hx_off]
    rfl
  refine (ae_restrict_iff_subtype hH_meas).2 ?_
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s₀ _ _ => hconv_sub.integrableOn)
    (fun s₀ _ hνs₀ => ((hG₂_int hνs₀).integral_prod_left).congr
      (.of_forall fun x => (houter x).symm))
    fun s₀ hs₀ hνs₀ => ?_
  let s : Set G := ((↑) : H → G) '' s₀
  have hμs : μ s < ∞ := by
    have hμ_eq : μ s = ν s₀ :=
      (Measure.comap_apply ((↑) : H → G) Subtype.coe_injective
        (fun _ ht => H.measurableEmbedding_coe.measurableSet_image.2 ht) μ hs₀).symm
    exact hμ_eq ▸ hνs₀
  let S := Set.setIntegralLp (𝕜 := ℝ) (F := A) (p := 1) s hμs
  have hint := α.integrable_mul_translateLpWith M hM_cont hM_norm (L1.integrable_coeFn f) g
  have hS : ∫ r : G, ∫ x in s, M r (r⁻¹ * x) (f r * α r (g (r⁻¹ * x))) ∂μ ∂μ =
      ∫ r : H, ∫ x in s, M (r : G) ((r : G)⁻¹ * x)
        (f (r : G) * α (r : G) (g ((r : G)⁻¹ * x))) ∂μ ∂ν := by
    refine integral_eq_subtype_comap_of_ae_eq_zero hH_meas ?_
    filter_upwards [hf_off] with r hr
    simp [hr]
  calc
    ∫ x in s₀, (α.convolutionL1With μ M hM_cont hM_norm f g : G → A) (x : G) ∂ν
        = ∫ x in s, (α.convolutionL1With μ M hM_cont hM_norm f g : G → A) x ∂μ :=
          (setIntegral_image_openSubgroup H s₀ _).symm
    _ = S (α.convolutionL1With μ M hM_cont hM_norm f g) := (Set.setIntegralLp_apply s hμs _).symm
    _ = ∫ r : G, S (Lp.modulationOp μ ENNReal.one_ne_top M hM_cont hM_norm r
          ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g))) ∂μ := by
        rw [α.convolutionL1With_apply, ← S.integral_comp_comm hint]
    _ = ∫ r : G, ∫ x in s, M r (r⁻¹ * x) (f r * α r (g (r⁻¹ * x))) ∂μ ∂μ := by
        refine integral_congr_ae (.of_forall fun r => ?_)
        dsimp only [S]
        rw [Set.setIntegralLp_apply]
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards
          [Lp.coeFn_modulationOp μ ENNReal.one_ne_top M hM_cont hM_norm r
            ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g)),
          (ContinuousLinearMap.mul ℂ A (f r)).coeFn_compLp (α.translateLp μ 1 r g),
          α.coeFn_translateLp r g] with x h₀ h₁ h₂
        rw [h₀, h₁, ContinuousLinearMap.mul_apply', h₂]
    _ = ∫ r : H, ∫ x in s, M (r : G) ((r : G)⁻¹ * x)
          (f (r : G) * α (r : G) (g ((r : G)⁻¹ * x))) ∂μ ∂ν := hS
    _ = ∫ r : H, ∫ x in s₀, G₂ (x, r) ∂ν ∂ν := by
        refine integral_congr_ae (.of_forall fun r => ?_)
        exact setIntegral_image_openSubgroup H s₀ _
    _ = ∫ x in s₀, ∫ r : H, G₂ (x, r) ∂ν ∂ν :=
        (integral_integral_swap (hG₂_int hνs₀)).symm
    _ = ∫ x in s₀, ∫ r : G, M r (r⁻¹ * (x : G))
          (f r * α r (g (r⁻¹ * (x : G)))) ∂μ ∂ν := by
        refine integral_congr_ae (.of_forall fun x => (houter x).symm)

omit [T2Space G] in
private theorem coeFn_convolutionL1With_ae_restrict_compl
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1) (f g : Lp A 1 μ) (H : OpenSubgroup G)
    (hf_off : (f : G → A) =ᵐ[μ.restrict (H : Set G)ᶜ] 0)
    (hg_off : (g : G → A) =ᵐ[μ.restrict (H : Set G)ᶜ] 0)
    (hconv_off :
      (α.convolutionL1With μ M hM_cont hM_norm f g : G → A) =ᵐ[μ.restrict (H : Set G)ᶜ] 0) :
    α.convolutionL1With μ M hM_cont hM_norm f g =ᵐ[μ.restrict (H : Set G)ᶜ] fun s =>
      ∫ r, M r (r⁻¹ * s) (f r * α r (g (r⁻¹ * s))) ∂μ := by
  have hH_meas : MeasurableSet (H : Set G) := H.isOpen.measurableSet
  filter_upwards [hconv_off, ae_restrict_mem hH_meas.compl] with x hx₁ hxH
  rw [hx₁, Pi.zero_apply]
  symm
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(ae_restrict_iff' hH_meas.compl).1 hf_off,
    (Measure.quasiMeasurePreserving_inv_mul_of_regular μ x).ae
      ((ae_restrict_iff' hH_meas.compl).1 hg_off)] with r hfr hgr
  by_cases hr : r ∈ (H : Set G)
  · have hrx : r⁻¹ * x ∉ (H : Set G) := fun h => hxH (by simpa using H.mul_mem hr h)
    simp [hgr hrx]
  · simp [hfr hr]

/-- **Pointwise representation of `CStarAction.convolutionL1With` on regular Haar groups.**
On a locally compact Hausdorff group with a regular Haar measure `μ` (without σ-compactness or
second countability), for any strongly continuous contractive operator field
`M : G → G → A →L[ℂ] A` and `f, g : Lp A 1 μ`, `α.convolutionL1With μ M hM_cont hM_norm f g`
agrees `μ`-almost everywhere with the pointwise integral
`s ↦ ∫ r, M r (r⁻¹ * s) (f r * α r (g (r⁻¹ * s))) ∂μ`. -/
theorem coeFn_convolutionL1With
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1) (f g : Lp A 1 μ) :
    α.convolutionL1With μ M hM_cont hM_norm f g =ᵐ[μ] fun s =>
      ∫ r, M r (r⁻¹ * s) (f r * α r (g (r⁻¹ * s))) ∂μ := by
  obtain ⟨H, hH, hFH⟩ := exists_openSubgroup_isSigmaCompact_forall_ae_eq_zero
    (ι := Fin 3) (μ := μ)
    (f := ![(f : G → A), (g : G → A),
      (α.convolutionL1With μ M hM_cont hM_norm f g : G → A)])
    fun i => by fin_cases i <;> exact (L1.integrable_coeFn _).aefinStronglyMeasurable
  exact ae_of_ae_restrict_of_ae_restrict_compl (H : Set G)
    (α.coeFn_convolutionL1With_ae_restrict_openSubgroup M hM_cont hM_norm f g hH
      (hFH 0) (hFH 1) (hFH 2))
    (α.coeFn_convolutionL1With_ae_restrict_compl M hM_cont hM_norm f g H
      (hFH 0) (hFH 1) (hFH 2))

/-- Representative-independent almost-everywhere formula for `CStarAction.convolutionL1With` against
a regular Haar measure on a locally compact Hausdorff group. -/
theorem coeFn_convolutionL1With_of_ae_eq
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1)
    {f₀ g₀ : G → A} {f g : Lp A 1 μ} (hf₀ : f =ᵐ[μ] f₀) (hg₀ : g =ᵐ[μ] g₀) :
    α.convolutionL1With μ M hM_cont hM_norm f g =ᵐ[μ] fun s =>
      ∫ r, M r (r⁻¹ * s) (f₀ r * α r (g₀ (r⁻¹ * s))) ∂μ := by
  filter_upwards [α.coeFn_convolutionL1With M hM_cont hM_norm f g] with s hs
  refine hs.trans (integral_congr_ae ?_)
  filter_upwards [hf₀, (Measure.quasiMeasurePreserving_inv_mul_of_regular μ s).ae hg₀]
    with r hrf hrg
  rw [hrf, hrg]

/-- Almost-everywhere formula for `CStarAction.convolutionL1With` applied to the `L¹` classes of two
integrable functions `f₀` and `g₀` against a regular Haar measure on a locally compact Hausdorff
group. -/
theorem convolutionL1With_toL1_ae_eq
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1)
    {f₀ g₀ : G → A} (hf₀ : Integrable f₀ μ) (hg₀ : Integrable g₀ μ) :
    α.convolutionL1With μ M hM_cont hM_norm (hf₀.toL1 f₀) (hg₀.toL1 g₀) =ᵐ[μ] fun s =>
      ∫ r, M r (r⁻¹ * s) (f₀ r * α r (g₀ (r⁻¹ * s))) ∂μ :=
  α.coeFn_convolutionL1With_of_ae_eq M hM_cont hM_norm hf₀.coeFn_toL1 hg₀.coeFn_toL1

/-- Representative-independent almost-everywhere formula for `CStarAction.convolutionL1` against a
regular Haar measure on a locally compact Hausdorff group. -/
theorem coeFn_convolutionL1_of_ae_eq {f₀ g₀ : G → A} {f g : Lp A 1 μ}
    (hf₀ : f =ᵐ[μ] f₀) (hg₀ : g =ᵐ[μ] g₀) :
    α.convolutionL1 μ f g =ᵐ[μ] fun s => ∫ r, f₀ r * α r (g₀ (r⁻¹ * s)) ∂μ := by
  simpa [convolutionL1With_id] using
    α.coeFn_convolutionL1With_of_ae_eq (fun _ _ => .id ℂ A) (fun _ => continuous_const)
      (fun _ _ => ContinuousLinearMap.norm_id_le) hf₀ hg₀

end PointwiseConvolution

end RegularHaar

end TauCeti.CStarAction
