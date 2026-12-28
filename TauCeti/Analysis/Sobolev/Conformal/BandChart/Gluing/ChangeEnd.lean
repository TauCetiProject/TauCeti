/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Sobolev.Conformal.Compact
import TauCeti.MeasureTheory.Function.Lp.Linfty.Basic

/-!
# Changing the asymptotics of a first-order operator at an end changes the index by a cylinder

Let `U` be a planar domain with a cylindrical end, given by a conformal band chart `φ`
(`TauCeti.ConformalBandChart`), and let `D₀` and `D` be first-order operators from `W^{1,2}_0(U)` to
`L²(U)` with essentially bounded coefficient fields and the same principal part. Suppose that the
coefficient fields, read along `φ`, converge to fields `G₀(t)` and `G₁(t)` far out on the end,
uniformly in `t`, and that below each height of the end their difference tends to zero off compact
subsets of `U`. This file proves that if `D₀` is Fredholm and the operator `D_N` on the cylinder
`ℝ × S¹` whose coefficient field

`N(s, t) = G₀(t) + χ(s) (G₁(t) - G₀(t)) = (1 - χ(s)) G₀(t) + χ(s) G₁(t)`

(`TauCeti.loopInterpolation G₀ G₁`) interpolates between the two asymptotic fields is Fredholm,
then `D` is Fredholm and

`ind D = ind D₀ + ind D_N`

(`TauCeti.ConformalBandChart.isFredholm_and_index_eq_add_of_tendsto_end`). Here `χ` is the smooth
transition from `0` to `1` on `[0, 1]`. So the index of an operator with the principal part of a
model operator follows from the model's index and an index on the cylinder, whenever the
interpolating cylinder operator is Fredholm; for Cauchy–Riemann operators with nondegenerate
asymptotic loops the latter is a spectral flow.

The proof glues the cylinder operator into the end of `D₀`. The field
`M' = (1 - χ(h - 2R)) M₀ + χ(h - 2R) M`, for the height `h` of the end and the coefficient fields
`M₀` of `D₀` and `M` of `D`, is glued from `M₀` and `N` along a neck of length `2R`, so for large
`R` its operator has index `ind D₀ + ind D_N` by index additivity
(`TauCeti.ConformalBandChart.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`). It
agrees with `M` beyond the height `2R + 1`, and so differs from `D` by a compact operator
(`TauCeti.ConformalSobolev.isFredholm_and_index_eq_of_tendsto_zero`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Chapter 10 and
  Appendix C, on the additivity of the index under gluing.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis, ETH Zürich
  (1995), on reducing the index on a surface with cylindrical ends to a model by gluing cylinders to
  its ends.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real
open scoped ENNReal

namespace TauCeti

open StripSobolev

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

variable [CompleteSpace W] [FiniteDimensional ℝ V]
  {ρ β : ℝ × ℝ → ℝ} {Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ} {τ a : ℝ}

/-- **Changing the asymptotics of an operator at an end.** Let `V` be finite-dimensional, let `ρ` be
a weight on `U` (`TauCeti.ConformalSobolev.IsWeight`), and let the chart, the weight and the far-end
transfer `Tr`, which has the cutoff `β`, satisfy the hypotheses of
`TauCeti.ConformalBandChart.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`. Let
`D₀` and `D` be first-order operators on `U`, from `W^{1,2}_0(U, V)` to `L²(U, W)`, with essentially
bounded coefficient fields `M₀` and `M` that have the same principal part. Suppose that, read along
`φ`, `M₀` converges to `G₀(t)` and `M` to `G₁(t)` as `s → ∞`, uniformly in `t`, and that away from
the end the fields come together: for all `ε > 0` and `T`, off some compact subset of `U` they are
within `ε` of each other where the height of the end is below `T`. Let `D_N` be the operator on the
cylinder `ℝ × S¹` with the coefficient field `TauCeti.loopInterpolation G₀ G₁`, which is
`(1 - χ(s)) G₀(t) + χ(s) G₁(t)` for the smooth transition `χ` from `0` to `1` on `[0, 1]`, and
suppose that this field is essentially bounded. If `D₀` and `D_N` are Fredholm, then `D` is
Fredholm and `ind D = ind D₀ + ind D_N`. -/
theorem isFredholm_and_index_eq_add_of_tendsto_end (hρw : ConformalSobolev.IsWeight U ρ)
    (hρm : Measurable ρ) (hφ : ContDiff ℝ 2 Φ.chart)
    (hφK : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → Φ.chart ζ ∉ K)
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure)
    (hτ : ∀ ζ, ‖Φ.transferCoeff (V := V) ρ β ζ‖ ≤ τ)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    {M₀ M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM₀ : MemLp M₀ ∞ (volume.restrict U))
    (hM : MemLp M ∞ (volume.restrict U))
    (hprin : ∀ᵐ z ∂volume.restrict U, ∀ b c : V, M₀ z (0, b, c) = M z (0, b, c))
    (hlim : ∀ ε > 0, ∀ T : ℝ, ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ᵐ z ∂volume.restrict U, z ∉ K →
      (Φ.bandCoord z).1 < T → ‖M₀ z - M z‖ ≤ ε)
    {G₀ G₁ : ℝ → V × V × V →L[ℝ] W}
    (hG₀ : TendstoUniformlyOn (fun s t ↦ (M₀ (Φ.chart (s, t))).comp
      (Φ.transferCoeff ρ (fun _ ↦ 1) (s, t))) G₀ atTop (Icc 0 1))
    (hG₁ : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp
      (Φ.transferCoeff ρ (fun _ ↦ 1) (s, t))) G₁ atTop (Icc 0 1))
    (hN : MemLp (loopInterpolation G₀ G₁) ∞ stripMeasure)
    (hD₀ : ((jetOperator 2 (volume.restrict U) M₀).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).IsFredholm)
    (hDN : ((jetOperator 2 stripMeasure (loopInterpolation G₀ G₁)).comp
      (CylinderSobolev.H1 V).subtypeL).IsFredholm) :
    ((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).IsFredholm ∧
    ((jetOperator 2 (volume.restrict U) M).comp (ConformalSobolev.H1 V U ρ).subtypeL).index =
      ((jetOperator 2 (volume.restrict U) M₀).comp (ConformalSobolev.H1 V U ρ).subtypeL).index +
      ((jetOperator 2 stripMeasure (loopInterpolation G₀ G₁)).comp
        (CylinderSobolev.H1 V).subtypeL).index := by
  have := FiniteDimensional.completeSpace ℝ V
  obtain ⟨B, hB⟩ := hM₀.exists_ae_norm_le_and_norm_le hM
  obtain ⟨δ, hδ, R₀, hglue⟩ := Φ.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq
    hρm hφ hφK hTr hβN hτ hβ1 hρ hM₀ hN hG₀
    (tendstoUniformlyOn_loopInterpolation_atBot G₀ G₁ _) hD₀ hDN B
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hG₀ δ hδ).and
    (Metric.tendstoUniformlyOn_iff.1 hG₁ δ hδ))
  -- The field `M'`, which is `M₀` below the height `2R` and `M` beyond the height `2R + 1`.
  set R := max R₀ (max S 0)
  obtain ⟨hR₀, hRS, hR⟩ : R₀ ≤ R ∧ S ≤ R ∧ 0 ≤ R := by simp [R]
  have hχ (x : ℝ) : smoothTransition x ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg x, smoothTransition.le_one x⟩
  have hM' := hM₀.one_sub_smul_add_smul hM (smoothTransition.continuous.measurable.comp
    (Φ.measurable_bandCoord.fst.sub_const (2 * R))).aestronglyMeasurable (ae_of_all _ fun _ ↦ hχ _)
  set M' : ℝ × ℝ → V × V × V →L[ℝ] W := fun z ↦
    (1 - smoothTransition ((Φ.bandCoord z).1 - 2 * R)) • M₀ z +
      smoothTransition ((Φ.bandCoord z).1 - 2 * R) • M z
  -- It is glued from `M₀` and `N` along the neck, so its index is the sum of the two indices.
  obtain ⟨hF, hind⟩ := hglue R hR₀ M' hM'
    (hB.mono fun z hz ↦ norm_one_sub_smul_add_smul_le hz.1 hz.2 (hχ _))
    (.of_forall fun z hz ↦ by
      simp [M', smoothTransition.zero_of_nonpos (by linarith : (Φ.bandCoord z).1 - 2 * R ≤ 0),
        hδ.le])
    (by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with ζ hζ hζR
      obtain ⟨h₀, h₁⟩ := hS ζ.1 (hRS.trans hζR)
      simp only [M', Φ.fst_bandCoord_chart, ContinuousLinearMap.add_comp,
        ContinuousLinearMap.smul_comp, loopInterpolation_apply, smoothSegmentPath_def]
      -- A difference of convex combinations with equal weights is the combination of differences.
      convert norm_one_sub_smul_add_smul_le ((dist_eq_norm_sub' _ _).symm.trans_le
        (h₀ ζ.2 hζ.2).le) ((dist_eq_norm_sub' _ _).symm.trans_le (h₁ ζ.2 hζ.2).le)
        (hχ (ζ.1 - 2 * R)) using 2
      module)
  -- It has the principal part of `M` and comes together with `M` off compact sets.
  rw [← hind]
  refine ConformalSobolev.isFredholm_and_index_eq_of_tendsto_zero hρw hM' hM
    (hprin.mono fun z hz b c ↦ ?_) (fun ε hε ↦ ?_) hF
  · simp only [M', add_apply, smul_apply, hz]
    module
  · obtain ⟨K, hK, hKU, hKε⟩ := hlim ε hε (2 * R + 1)
    refine ⟨K, hK, hKU, hKε.mono fun z hz hzK ↦ ?_⟩
    rcases lt_or_ge (Φ.bandCoord z).1 (2 * R + 1) with h | h
    · -- Below the height `2R + 1`, `M' - M` is `1 - χ ∈ [0, 1]` times `M₀ - M`.
      rw [show M' z - M z = (1 - smoothTransition ((Φ.bandCoord z).1 - 2 * R)) • (M₀ z - M z) by
        simp only [M']; module, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hχ _).2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχ _).1)).trans (hz hzK h)
    · simp [M', smoothTransition.one_of_one_le
        (by linarith : 1 ≤ (Φ.bandCoord z).1 - 2 * R), hε.le]

end ConformalBandChart

end TauCeti
