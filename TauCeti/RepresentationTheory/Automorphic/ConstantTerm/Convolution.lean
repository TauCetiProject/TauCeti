/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.MeasureTheory.Group.AveragedConstantTerm
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Basic
import TauCeti.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Constant terms of convolutions with strongly cuspidal functions

Let `Γ` and `N` be subgroups of a second countable locally compact Hausdorff group `𝒢`, with `Γ ∩ N`
discrete and cocompact in `N`, and let `f` be continuous of compact support on `𝒢` and *strongly
cuspidal* along `N`: the integrals `∫ n : N, f (x * n * y)` vanish for all `x`, `y`
(`MeasureTheory.Measure.IsStronglyCuspidal`). Let `μ` be an s-finite left invariant measure on `𝒢`.
This file shows that for every locally integrable left `Γ ∩ N`-invariant `φ` the constant term along
`N` of the right convolution `x ↦ ∫ y, f y • φ (x * y) ∂μ` is zero.

After exchanging the integrals, the constant term is `∫ y, f y • φ_N (x * y) ∂μ`, for `φ_N` the
constant term of `φ`. As `φ_N` is left `N`-invariant, this is zero
(`MeasureTheory.Measure.IsStronglyCuspidal.integral_smul_comp_mul_eq_zero`).

## Main results

* `Subgroup.constantTerm_integral_smul_comp_mul_eq_zero`: right convolution by a function strongly
  cuspidal along `N` kills constant terms along `N`.

## References

* J. Arthur, *An introduction to the trace formula*, in: Harmonic analysis, the trace formula, and
  Shimura varieties, Clay Math. Proc. 4 (2005), 1–263.
-/

public section

open MeasureTheory Measure Function Set
open scoped ENNReal Pointwise

namespace Subgroup

variable {𝒢 : Type*} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [LocallyCompactSpace 𝒢]
  [SecondCountableTopology 𝒢] [T2Space 𝒢] [MeasurableSpace 𝒢] [BorelSpace 𝒢] (Γ N : Subgroup 𝒢)
  [LocallyCompactSpace N] [DiscreteTopology (Γ.subgroupOf N)]
  [CompactSpace (N ⧸ Γ.subgroupOf N)] (μ : Measure 𝒢) [SFinite μ] [μ.IsMulLeftInvariant]
  {lam : Measure N} [lam.IsHaarMeasure]
  {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
  {f : 𝒢 → 𝕜} {φ : 𝒢 → V}

omit [LocallyCompactSpace 𝒢] [T2Space 𝒢] [LocallyCompactSpace N] [NormedSpace ℝ V] in
/-- If `ρ` is a probability measure on `N` carried by a compact set `C`, then `(n, y) ↦ f y • φ (n *
x * y)` is integrable for `f` continuous of compact support and `φ` strongly measurable and locally
integrable: only the values of `φ` on the compact set `C * x * tsupport f` matter. -/
private theorem integrable_prod_smul_comp_mul_mul (hf : Continuous f) (hc : HasCompactSupport f)
    (hφ : StronglyMeasurable φ) (hφi : LocallyIntegrable φ μ) {C : Set N} (hC : IsCompact C)
    {ρ : Measure N} [IsProbabilityMeasure ρ] (hρC : ∀ᵐ n ∂ρ, n ∈ C) (x : 𝒢) :
    Integrable (fun p : N × 𝒢 ↦ f p.2 • φ (p.1 * x * p.2)) (ρ.prod μ) := by
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hc
  have hfm : StronglyMeasurable fun p : N × 𝒢 ↦ f p.2 • φ (p.1 * x * p.2) :=
    (hf.stronglyMeasurable.comp_measurable measurable_snd).smul
      (hφ.comp_measurable (by fun_prop))
  refine ⟨hfm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm' _ hfm.eNorm]
  have hCx : IsCompact ((fun n : N ↦ (n : 𝒢) * x) '' C * tsupport f) :=
    (hC.image (by fun_prop)).mul hc
  calc ∫⁻ y, ∫⁻ n : N, ‖f y • φ (n * x * y)‖ₑ ∂ρ ∂μ
      = ∫⁻ y in tsupport f, ∫⁻ n : N, ‖f y • φ (n * x * y)‖ₑ ∂ρ ∂μ :=
        (setLIntegral_eq_of_support_subset <| support_subset_iff'.2 fun y hy ↦ by
          simp [image_eq_zero_of_notMem_tsupport hy]).symm
    _ ≤ ∫⁻ y in tsupport f, ∫⁻ n : N, ENNReal.ofReal M * ‖φ (n * x * y)‖ₑ ∂ρ ∂μ := by
        gcongr with y n
        rw [eNorm_smul, ← ofReal_norm]
        gcongr
        exact hM y
    _ = ENNReal.ofReal M * ∫⁻ y in tsupport f, ∫⁻ n : N, ‖φ (n * x * y)‖ₑ ∂ρ ∂μ := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal M *
        ∫⁻ y in (fun n : N ↦ (n : 𝒢) * x) '' C * tsupport f, ‖φ y‖ₑ ∂μ := by
        refine mul_le_mul_right ?_ _
        simpa using setLIntegral_lintegral_mul_left_le (ρ := ρ) μ
          (φ := fun n : N ↦ (n : 𝒢) * x) (by fun_prop)
          (hρC.mono fun n hn ↦ mem_image_of_mem _ hn) (tsupport f) hφ.eNorm
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (hφi.integrableOn_isCompact hCx).hasFiniteIntegral

/-- `Subgroup.constantTerm_integral_smul_comp_mul_eq_zero` for strongly measurable `φ`. -/
private theorem constantTerm_integral_smul_comp_mul_eq_zero_of_stronglyMeasurable
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hcusp : lam.IsStronglyCuspidal f) (hφ : StronglyMeasurable φ)
    (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, φ (γ * x) = φ x) (hφi : LocallyIntegrable φ μ) :
    Γ.constantTerm N (fun x ↦ ∫ y, f y • φ (x * y) ∂μ) = 0 := by
  borelize 𝒢 V
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  have : IsClosed (N : Set 𝒢) := N.isClosed_of_weaklyLocallyCompactSpace
  ext x
  -- The constant term is an average over a compact subset `C` of `N`.
  obtain ⟨C, ρ, hC, _, hρC, hρ⟩ := Γ.exists_isProbabilityMeasure_constantTerm_eq_integral N
  have hm : StronglyMeasurable fun x ↦ ∫ y, f y • φ (x * y) ∂μ :=
    StronglyMeasurable.integral_prod_right' (f := fun p : 𝒢 × 𝒢 ↦ f p.2 • φ (p.1 * p.2))
      ((hf.stronglyMeasurable.comp_measurable measurable_snd).smul
        (hφ.comp_measurable (by fun_prop)))
  rw [hρ hm.measurable fun γ hγ x ↦ by simp only [mul_assoc, hinv γ hγ], Pi.zero_apply]
  -- The integrals over `𝒢` and `C` can be exchanged, as `φ` is integrable on `C * x * tsupport f`.
  have hint : Integrable (fun p : N × 𝒢 ↦ f p.2 • φ (p.1 * x * p.2)) (ρ.prod μ) :=
    integrable_prod_smul_comp_mul_mul N μ hf hc hφ hφi hC hρC x
  rw [integral_integral_swap hint]
  have hN (y : 𝒢) : ∫ n, f y • φ (n * x * y) ∂ρ = f y • Γ.constantTerm N φ (x * y) := by
    rw [integral_smul, hρ hφ.measurable hinv]
    simp only [mul_assoc]
  simp only [hN]
  exact hcusp.integral_smul_comp_mul_eq_zero
    (fun n hn ↦ Γ.constantTerm_mul_left N hn hφ.measurable hinv) x

/-- **Right convolution by a strongly cuspidal function kills constant terms.** Let `μ` be an
s-finite left invariant measure on `𝒢`, let `f` be continuous of compact support on `𝒢` and strongly
cuspidal along `N`, and let `φ` be locally integrable for `μ` and left invariant under `Γ ∩ N`. The
constant term along `N` of `x ↦ ∫ y, f y • φ (x * y) ∂μ` is zero. -/
theorem constantTerm_integral_smul_comp_mul_eq_zero (hf : Continuous f) (hc : HasCompactSupport f)
    (hcusp : lam.IsStronglyCuspidal f) (hinv : ∀ γ ∈ Γ ⊓ N, ∀ x, φ (γ * x) = φ x)
    (hφi : LocallyIntegrable φ μ) :
    Γ.constantTerm N (fun x ↦ ∫ y, f y • φ (x * y) ∂μ) = 0 := by
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  have : Countable (Γ.subgroupOf N) := countable_of_discreteTopology _
  have hφm := hφi.aestronglyMeasurable
  -- `φ` is strongly measurable on a conull set `X` that is invariant under `Γ ∩ N`.
  obtain ⟨X, hX, hX0, hXinv, hφX⟩ := exists_measurableSet_forall_mapsTo_of_ae
    (fun γ : Γ.subgroupOf N ↦ (measurePreserving_mul_left μ ((γ : N) : 𝒢)).quasiMeasurePreserving)
    hφm.ae_eq_mk
  have hmem (γ : 𝒢) (hγ : γ ∈ Γ ⊓ N) (x : 𝒢) : γ * x ∈ X ↔ x ∈ X := by
    refine ⟨fun h ↦ ?_, fun h ↦ hXinv ⟨⟨γ, hγ.2⟩, hγ.1⟩ h⟩
    simpa using hXinv (⟨⟨γ, hγ.2⟩, hγ.1⟩⁻¹) h
  have hφ' : X.indicator φ =ᵐ[μ] φ := indicator_ae_eq_of_ae_eq_set (ae_eq_univ.2 hX0) |>.trans
    (by simp)
  have h (x : 𝒢) : ∫ y, f y • φ (x * y) ∂μ = ∫ y, f y • X.indicator φ (x * y) ∂μ :=
    integral_congr_ae <| ((measurePreserving_mul_left μ x).quasiMeasurePreserving.ae hφ').mono
      fun y hy ↦ by simp only [hy]
  simp only [h]
  refine Γ.constantTerm_integral_smul_comp_mul_eq_zero_of_stronglyMeasurable N μ hf hc hcusp ?_
    (fun γ hγ x ↦ ?_) (hφi.congr hφ'.symm)
  · rw [indicator_congr hφX]
    exact hφm.stronglyMeasurable_mk.indicator hX
  · by_cases hx : x ∈ X <;> simp [indicator, hmem γ hγ, hx, hinv γ hγ]

end Subgroup
