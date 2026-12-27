/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Restriction
import TauCeti.Analysis.Sobolev.Strip.Glued.Kernel
import TauCeti.LinearAlgebra.FiniteDimensional.Kernel
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Cutting the kernel of a cylinder operator glued into the end of an operator on a band-chart domain

At the boundary of a one-parameter family of Floer solutions on a punctured Riemann surface, a
solution breaks off a Floer cylinder at one of its ends. The Fredholm index of the linearized
operator is additive under this degeneration, and the linear part of the argument compares the
kernel of the operator glued along a long neck with the kernels of the two pieces. This file proves
the upper bound, for first-order operators on a domain `U` of the plane with a conformal band
chart `φ` (`TauCeti.ConformalBandChart`) into whose end the operator of a cylinder is glued: for
long necks the kernel of the glued operator is at most as large as the kernels of the pieces
together. The end charts of the pair of pants and the end lift of the PSS planes are such charts.

The setting is that of `TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing`. The operator `D` on
`U` acts from `W^{1,2}_0(U, V)` to `L²(U, W)` through an essentially bounded coefficient field `M`
on the conformal jets of a weight `ρ`, the operator `D_N` of the cylinder through an essentially
bounded coefficient field `N`, and their ends match along `φ`. Sections of the cylinder are moved
to `U` by a far-end transfer `Tr`, which on `L²` jets is the transfer along `φ` with a cutoff `β`
whose jet coefficient is bounded and, beyond some height `a`, is that of the cutoff `1`; beyond
`a` the conformal scale `r` of the chart and the weight also satisfy `r √ρ ≥ 1`. The pieces are
stabilized by bounded linear maps `ι₁ : S₁ → L²(U)` and `ι₂ : S₂ → L²`, the sections `ι₁ σ₁`
vanishing beyond the height `T` and the sections `ι₂ σ₂` for `s < -T`, with kernels `E₁` and `E₂`
of the stabilized operators `A₁ (ξ, σ) = D ξ + ι₁ σ` and `A₂ (ξ, σ) = D_N ξ + ι₂ σ`. A first-order
operator `D'` on `U` whose coefficient field is close to `M` below the height `R` and to the
translated cylinder field `N(s - 2R, t)` beyond it is stabilized by the glued stabilizer `j_R`
(`TauCeti.ConformalBandChart.endGluedStabilizer`), with kernel `E'` of
`A' (ξ, σ₁, σ₂) = D' ξ + j_R (σ₁, σ₂)`.

**Cutting.** An element `ξ` of `W^{1,2}_0(U, V)` is read along the chart with a fixed cutoff `χ`,
which vanishes near the end `s → -∞` of the band, where `r √ρ` may tend to `0`, and is `1` beyond
some height `c` (`TauCeti.ConformalBandChart.restrictH1`). Let `β_R(s) = ψ(2 s / R - 1)` be the
slowly varying cutoff (`TauCeti.slowCutoff`), `0` below `R / 2` and `1` beyond `R`. An element
`(ξ, σ₁, σ₂)` of `E'` is cut into two pieces:

* the cylinder piece `(y(· + 2R, ·), σ₂)`, where `y = β_R χ (ξ ∘ φ)` is `ξ` read along the chart
  and cut off, translated back to the frame of `D_N`;
* the piece `(ξ - Tr y, σ₁)` on `U`.

The two first components add up to `ξ` after transferring the cylinder piece back. Both pieces
nearly lie in the kernels of the pieces:

* Read along the chart, `Tr y` is `β_R ξ` plus `β_R'` times a term of the size of `ξ`, since
  beyond `R / 2` the transfer inverts the reading along the chart
  (`TauCeti.ConformalBandChart.transferCoeff_one_restrictCoeff_apply`). So the operator of `M` on
  the piece on `U` is `(1 - β_R) D ξ` up to that term. By the supports of the stabilizers,
  `(1 - β_R) D' ξ = -ι₁ σ₁`, and `M'` is within `δ` of `M` on the support of `1 - β_R`, below
  `R`.
* The cylinder piece is `D_N` of a cut-off section on which, read along the chart,
  `β_R D' ξ = -(ι₂ σ₂)(· - 2R, ·)`, and the strip estimate
  `TauCeti.StripSobolev.norm_coprod_translate_cutoffL_le` applies, with the closeness of the glued
  field to the translated cylinder field of
  `TauCeti.ConformalBandChart.ae_norm_comp_sub_le`.

Projecting the pieces to `E₁` and `E₂` along the ranges of right inverses `Q₁` and `Q₂` of `A₁` and
`A₂` is therefore injective on `E'` once the errors are small compared with `‖Q₁‖` and `‖Q₂‖`: an
element with both projections zero is bounded by a small multiple of itself. Hence `E'` is
finite-dimensional with `dim E' ≤ dim E₁ + dim E₂` for long necks
(`TauCeti.ConformalBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`).

This is the analogue, for a cylinder glued into the end of a domain of the plane, of the cutting
half of the kernel comparison for two cylinder operators glued along a long neck (in the namespace
`TauCeti.StripSobolev`,
`exists_forall_ge_finiteDimensional_and_finrank_ker_coprod_jetOperator_gluedCoeff_eq`). The reverse
inequality comes from pregluing the kernels of the pieces
(`TauCeti.ConformalBandChart.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`).

## Main results

* `TauCeti.ConformalBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`: for
  long necks the kernel of the stabilized glued operator is finite-dimensional, of dimension at most
  `dim E₁ + dim E₂`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on linear gluing and the kernel of the glued operator through cutting.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real Module
open scoped ENNReal Topology

namespace TauCeti

open StripSobolev

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
  {ρ : ℝ × ℝ → ℝ}

/-! ### Jets read along the chart, cut off and transferred back -/

section Coeff

variable {β : ℝ × ℝ → ℝ} {a c : ℝ} {χ : ℝ → ℝ}

/-- **The transfer inverts the reading along the chart.** Where the cutoff `β` of the transfer is
`1` to first order, `r √ρ ≥ 1` and the cutoff `χ` of the reading is locally `1`, a conformal jet
read along the chart and transferred back is the jet itself. -/
private theorem transferCoeff_restrictCoeff_eq_self
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hχ : ∀ s, c < s → χ =ᶠ[𝓝 s] fun _ ↦ 1) {ζ : ℝ × ℝ} (hζa : a ≤ ζ.1) (hζc : c < ζ.1)
    (v : V × V × V) :
    Φ.transferCoeff ρ β ζ (Φ.restrictCoeff ρ χ ζ v) = v := by
  have h1 := hχ ζ.1 hζc
  rw [hβ1 ζ hζa, Φ.transferCoeff_one_restrictCoeff_apply χ (one_pos.trans_le (hρ ζ hζa)).ne' v,
    h1.eq_of_nhds, h1.deriv_eq]
  simp

/-- **A jet read along the chart, cut off and transferred back.** For `R ≥ 2a` and `R > 2c`,
reading a conformal jet `v` along the chart with the cutoff `χ`, multiplying it by the slow cutoff
`β_R` and transferring it back with the cutoff `β` gives `β_R v + β_R' Ψ v`, where `Ψ v` is the
transfer with the cutoff `1` of the value of the read jet placed in the `s`-derivative slot. Beyond
the height `R / 2` this is the inversion of the reading by the transfer; below it both sides
vanish. -/
private theorem transferCoeff_cutoffCoeff_restrictCoeff
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hχ : ∀ s, c < s → χ =ᶠ[𝓝 s] fun _ ↦ 1) {R : ℝ} (hR : 0 < R) (hRa : 2 * a ≤ R)
    (hRc : 2 * c < R) (ζ : ℝ × ℝ) (v : V × V × V) :
    Φ.transferCoeff ρ β ζ (cutoffCoeff V (slowCutoff R) ζ (Φ.restrictCoeff ρ χ ζ v)) =
      slowCutoff R ζ.1 • v + deriv (slowCutoff R) ζ.1 •
        Φ.transferCoeff ρ (fun _ ↦ 1) ζ (0, (Φ.restrictCoeff ρ χ ζ v).1, 0) := by
  by_cases hζ : R / 2 ≤ ζ.1
  · rw [ContinuousLinearMap.apply_cutoffCoeff,
      Φ.transferCoeff_restrictCoeff_eq_self hβ1 hρ hχ (by linarith) (by linarith),
      hβ1 ζ (by linarith)]
  · have h0 := slowCutoff_eventuallyEq_zero hR (not_le.1 hζ)
    simp [cutoffCoeff_apply, h0.eq_of_nhds, h0.deriv_eq, Prod.mk_zero_zero]

end Coeff

/-- The transfer with the cutoff `1` of a jet with only an `s`-derivative component `e` has norm at
most `‖e‖`: it is `(0, (a / r) e, (b / r) e)` for the unit vector `(a, b) / r`. -/
private theorem norm_transferCoeff_one_sSlot_le (ζ : ℝ × ℝ) (e : V) :
    ‖Φ.transferCoeff ρ (fun _ ↦ 1) ζ (0, e, 0)‖ ≤ ‖e‖ := by
  have hr := Φ.scale_pos ζ
  have hsm (c : ℝ) (hc : |c| ≤ Φ.scale ζ) : ‖(1 * c / Φ.scale ζ) • e‖ ≤ ‖e‖ := by
    rw [norm_smul, Real.norm_eq_abs, one_mul, abs_div, abs_of_pos hr]
    exact mul_le_of_le_one_left (norm_nonneg e) ((div_le_one hr).2 hc)
  rw [transferCoeff_apply]
  simp only [fderiv_const_apply, zero_apply, mul_zero, smul_zero, zero_add,
    sub_zero, add_zero]
  exact norm_prod_le_iff.2 ⟨by simp, norm_prod_le_iff.2
    ⟨hsm _ (Φ.abs_fst_fderiv_chart_le ζ), hsm _ (Φ.abs_snd_fderiv_chart_le ζ)⟩⟩

/-- **The pointwise estimate of the piece on `U`.** At a point of height `s` of the chart, let `m`
and `m'` be the coefficients of `D` and `D'`, `v` the jet of `ξ` and `i₁`, `i₂` the values of
`ι₁ σ₁` and of the translated `ι₂ σ₂`, with `m' v + i₁ + i₂ = 0`, `i₁ = 0` beyond the height `T`
and `i₂ = 0` below `2R - T`. Then `m (v - (β_R v + b' Ψ)) + i₁` is `(1 - β_R) (m - m') v - b' m Ψ`,
of norm at most `(δ + d K B) ‖v‖` when `‖m‖ ≤ B`, `|b'| ≤ d`, `‖Ψ‖ ≤ K ‖v‖` and `‖m' - m‖ ≤ δ`
below `R`. -/
private theorem norm_apply_sub_slowCutoff_add_le {R δ d B K T s b' : ℝ} (hR : 0 < R)
    (hTR : 2 * T ≤ R) (hδ : 0 ≤ δ) (hd : |b'| ≤ d) {m m' : V × V × V →L[ℝ] W} (hB : ‖m‖ ≤ B)
    {v Ψ : V × V × V} (hΨ : ‖Ψ‖ ≤ K * ‖v‖) {i₁ i₂ : W} (hk : m' v + i₁ + i₂ = 0)
    (hi₁ : T < s → i₁ = 0) (hi₂ : s < -T - -(2 * R) → i₂ = 0) (hc : s < R → ‖m' - m‖ ≤ δ) :
    ‖m (v - (slowCutoff R s • v + b' • Ψ)) + i₁‖ ≤ (δ + d * (K * B)) * ‖v‖ := by
  set b := slowCutoff R s with hb
  -- `i₁` vanishes where `β_R ≠ 0`, and `i₂` where `β_R ≠ 1`.
  have hb₁ : b • i₁ = 0 := by
    by_cases hTs : T < s
    · rw [hi₁ hTs, smul_zero]
    · rw [show b = 0 from slowCutoff_eq_zero hR (by linarith), zero_smul]
  have hb₂ : (1 - b) • i₂ = 0 := by
    by_cases hs : s < -T - -(2 * R)
    · rw [hi₂ hs, smul_zero]
    · rw [show b = 1 from slowCutoff_eq_one hR.le (by linarith), sub_self, zero_smul]
  have key : m (v - (b • v + b' • Ψ)) + i₁ = (1 - b) • (m - m') v - b' • m Ψ := by
    have hk' : m' v = -(i₁ + i₂) := eq_neg_of_add_eq_zero_left (by rwa [← add_assoc])
    rw [map_sub, map_add, map_smul, map_smul, sub_apply, smul_sub, hk']
    linear_combination (norm := module) hb₁ - hb₂
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
  refine add_le_add ?_ ?_
  · by_cases hs : s < R
    · calc |1 - b| * ‖(m - m') v‖ ≤ 1 * (δ * ‖v‖) :=
            mul_le_mul (by rw [hb, slowCutoff_apply]; exact abs_one_sub_neckCutoff_le_one _ _)
              (((m - m').le_opNorm v).trans
                (mul_le_mul_of_nonneg_right (by rw [norm_sub_rev]; exact hc hs) (norm_nonneg v)))
              (norm_nonneg _) zero_le_one
        _ = δ * ‖v‖ := one_mul _
    · rw [show b = 1 from slowCutoff_eq_one hR.le (by linarith), sub_self, abs_zero,
        zero_mul]
      exact mul_nonneg hδ (norm_nonneg v)
  · calc |b'| * ‖m Ψ‖ ≤ d * (B * (K * ‖v‖)) :=
          mul_le_mul hd ((m.le_opNorm Ψ).trans (mul_le_mul hB hΨ (norm_nonneg _)
            ((norm_nonneg _).trans hB))) (norm_nonneg _) ((abs_nonneg _).trans hd)
      _ = d * (K * B) * ‖v‖ := by ring

/-! ### The two pieces nearly lie in the kernels of the pieces -/

/-- The kernel equation `D' ξ + ι₁ σ₁ + (ι₂ σ₂)(· - 2R, ·) = 0` of the stabilized glued operator,
read along the chart, at almost every point. -/
private theorem ae_kernel_chart {R : ℝ} {M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM' : MemLp M' ∞ (volume.restrict U)) {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {x : ConformalSobolev.H1 V U ρ} {σ : S₁ × S₂}
    (hx : (((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R)) (x, σ) = 0) :
    ∀ᵐ ζ ∂stripMeasure, M' (Φ.chart ζ) (Φ.lpEquiv.symm (x : Lp (V × V × V) 2 _) ζ) +
      Φ.lpEquiv.symm (ι₁ σ.1) ζ + translateLp (-(2 * R)) (ι₂ σ.2) ζ = 0 := by
  have hM'φ : MemLp (fun ζ ↦ M' (Φ.chart ζ)) ∞ stripMeasure :=
    hM'.comp_quasiMeasurePreserving_top Φ.quasiMeasurePreserving_chart
  set X : Lp (V × V × V) 2 stripMeasure := Φ.lpEquiv.symm (x : Lp (V × V × V) 2 _)
  set I₁ : Lp W 2 stripMeasure := Φ.lpEquiv.symm (ι₁ σ.1)
  set I₂ : Lp W 2 stripMeasure := translateLp (-(2 * R)) (ι₂ σ.2)
  have hker : jetOperator 2 stripMeasure (fun ζ ↦ M' (Φ.chart ζ)) X + I₁ + I₂ = 0 := by
    have h := congrArg Φ.lpEquiv.symm hx
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, endGluedStabilizer_apply, map_add, map_zero,
      LinearIsometryEquiv.symm_apply_apply, Φ.lpEquiv_symm_jetOperator hM'] at h
    rwa [← add_assoc] at h
  filter_upwards [Lp.coeFn_add (jetOperator 2 stripMeasure (fun ζ ↦ M' (Φ.chart ζ)) X + I₁) I₂,
    Lp.coeFn_add (jetOperator 2 stripMeasure (fun ζ ↦ M' (Φ.chart ζ)) X) I₁,
    coeFn_jetOperator hM'φ X, Lp.coeFn_zero W 2 stripMeasure] with ζ h₁ h₂ h₃ h₄
  rw [hker, h₄, Pi.zero_apply, Pi.add_apply, h₂, Pi.add_apply, h₃] at h₁
  exact h₁.symm

/-- Read along the chart, the sections `ι₁ σ` vanish beyond the height `T`. -/
private theorem ae_lpEquiv_symm_eq_zero {T : ℝ} {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict U), T < (Φ.bandCoord z).1 → ι₁ σ z = 0) (σ : S₁) :
    ∀ᵐ ζ ∂stripMeasure, T < ζ.1 → Φ.lpEquiv.symm (ι₁ σ) ζ = 0 := by
  filter_upwards [Φ.coeFn_lpEquiv_symm (ι₁ σ), Φ.quasiMeasurePreserving_chart.ae (hι₁ σ)]
    with ζ h₁ h₂ hζ
  rw [h₁, h₂ (by rwa [fst_bandCoord_chart]), smul_zero]

section Pieces

variable {β : ℝ × ℝ → ℝ} {Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ} {a c : ℝ}
  {χ : ℝ → ℝ} {y₀ : ConformalSobolev.H1 V U ρ →L[ℝ] CylinderSobolev.H1 V}

/-- **The piece on `U` nearly lies in the kernel.** Let `(ξ, σ₁, σ₂)` lie in the kernel of the
stabilized glued operator, with `ι₁ σ₁` vanishing beyond the height `T ≤ R / 2` and `ι₂ σ₂` for
`s < -T`, and `M'` within `δ` of `M` below the height `R`, and let `y₀` read sections of `U` along
the chart with the cutoff `χ`, whose coefficient field is bounded by `K`. Then the stabilized
operator of `U` applied to the piece `(ξ - Tr (β_R y₀ ξ), σ₁)` has norm at most `(δ + d K B) ‖ξ‖`,
where `B` bounds `M` and `d` bounds the derivative of the slow cutoff. -/
private theorem norm_coprod_endCut_fst_le
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hχ : ∀ s, c < s → χ =ᶠ[𝓝 s] fun _ ↦ 1)
    (hχN : MemLp (Φ.restrictCoeff (V := V) ρ χ) ∞ stripMeasure) {K : ℝ}
    (hχK : ∀ ζ, ‖Φ.restrictCoeff (V := V) ρ χ ζ‖ ≤ K)
    (hy₀ : ∀ x, (y₀ x : Lp (V × V × V) 2 stripMeasure) =
      Φ.restrict ρ χ (x : Lp (V × V × V) 2 (volume.restrict U)))
    {R δ d B T : ℝ} (hR : 0 < R) (hRa : 2 * a ≤ R) (hRc : 2 * c < R)
    (hTR : 2 * T ≤ R) (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1)
    (hd : ∀ s, |deriv (slowCutoff R) s| ≤ d) (hδ : 0 ≤ δ)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict U))
    (hM' : MemLp M' ∞ (volume.restrict U)) (hMB : ∀ᵐ z ∂(volume.restrict U), ‖M z‖ ≤ B)
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)} {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict U), T < (Φ.bandCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    (hcore : ∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ)
    {x : ConformalSobolev.H1 V U ρ} {σ : S₁ × S₂}
    (hx : (((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R)) (x, σ) = 0) :
    ‖(((jetOperator 2 (volume.restrict U) M).comp (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁)
        (x - Tr (cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ (y₀ x)), σ.1)‖ ≤
      (δ + d * (K * B)) * ‖x‖ := by
  have hMφ : MemLp (fun ζ ↦ M (Φ.chart ζ)) ∞ stripMeasure :=
    hM.comp_quasiMeasurePreserving_top Φ.quasiMeasurePreserving_chart
  set y := cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ (y₀ x)
  set X : Lp (V × V × V) 2 stripMeasure := Φ.lpEquiv.symm (x : Lp (V × V × V) 2 _)
  set I₁ : Lp W 2 stripMeasure := Φ.lpEquiv.symm (ι₁ σ.1)
  -- The stabilized operator applied to the piece on `U`, read along the chart.
  have hpiece : Φ.lpEquiv.symm ((((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁) (x - Tr y, σ.1)) =
      jetOperator 2 stripMeasure (fun ζ ↦ M (Φ.chart ζ))
        (X - jetOperator 2 stripMeasure (Φ.transferCoeff ρ β)
          (y : Lp (V × V × V) 2 stripMeasure)) + I₁ := by
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, map_add, hTr, Φ.lpEquiv_symm_jetOperator hM,
      map_sub, transfer_apply, LinearIsometryEquiv.symm_apply_apply, X, I₁]
  have hy : (y : Lp (V × V × V) 2 stripMeasure) =ᵐ[stripMeasure] fun ζ ↦
      cutoffCoeff V (slowCutoff R) ζ (Φ.restrictCoeff ρ χ ζ (X ζ)) := by
    filter_upwards [coeFn_cutoffL (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ (y₀ x),
      coeFn_jetOperator hχN X] with ζ h₁ h₂
    rw [h₁, hy₀, restrict_apply, h₂]
  rw [← LinearIsometryEquiv.norm_map Φ.lpEquiv.symm, hpiece, ← Submodule.norm_coe x,
    ← LinearIsometryEquiv.norm_map Φ.lpEquiv.symm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_add (jetOperator 2 stripMeasure (fun ζ ↦ M (Φ.chart ζ))
      (X - jetOperator 2 stripMeasure (Φ.transferCoeff ρ β)
        (y : Lp (V × V × V) 2 stripMeasure))) I₁,
    coeFn_jetOperator hMφ (X - jetOperator 2 stripMeasure (Φ.transferCoeff ρ β)
        (y : Lp (V × V × V) 2 stripMeasure)),
    Lp.coeFn_sub X (jetOperator 2 stripMeasure (Φ.transferCoeff ρ β)
        (y : Lp (V × V × V) 2 stripMeasure)),
    coeFn_jetOperator hβN (y : Lp (V × V × V) 2 stripMeasure), hy, Φ.ae_kernel_chart hM' hx,
    Φ.ae_lpEquiv_symm_eq_zero hι₁ σ.1, ae_translateLp_eq_zero_of_lt_neg_sub hι₂ (-(2 * R)) σ.2,
    Φ.quasiMeasurePreserving_chart.ae hcore, Φ.quasiMeasurePreserving_chart.ae hMB]
    with ζ h₁ h₂ h₃ h₄ h₅ hk hI₁ hI₂ hc hB
  rw [fst_bandCoord_chart] at hc
  rw [h₁, Pi.add_apply, h₂, h₃, Pi.sub_apply, h₄, h₅,
    Φ.transferCoeff_cutoffCoeff_restrictCoeff hβ1 hρ hχ hR hRa hRc]
  -- The term of the derivative of the slow cutoff only matters beyond `R / 2 ≥ a`.
  refine norm_apply_sub_slowCutoff_add_le hR hTR hδ (hd _) hB ?_ hk hI₁ hI₂ hc
  exact (norm_transferCoeff_one_sSlot_le Φ ζ _).trans ((norm_fst_le _).trans
    (((Φ.restrictCoeff ρ χ ζ).le_opNorm (X ζ)).trans
      (mul_le_mul_of_nonneg_right (hχK ζ) (norm_nonneg _))))

/-- **The cylinder piece nearly lies in the kernel.** Let `(ξ, σ₁, σ₂)` lie in the kernel of the
stabilized glued operator, with `ι₁ σ₁` vanishing beyond the height `T ≤ R / 2` and `ι₂ σ₂` for
`s < -T`, and let the coefficient field of `D'` read along the chart be within `ε` of the
translated cylinder field where the slow cutoff is nonzero. Then the stabilized operator of the
cylinder applied to the cylinder piece `((β_R y₀ ξ)(· + 2R, ·), σ₂)` has norm at most
`(ε + d B) ‖y₀ ξ‖`, where `B` bounds `N` and `d` bounds the derivative of the slow cutoff. -/
private theorem norm_coprod_endCut_snd_le
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hχ : ∀ s, c < s → χ =ᶠ[𝓝 s] fun _ ↦ 1)
    (hχN : MemLp (Φ.restrictCoeff (V := V) ρ χ) ∞ stripMeasure)
    (hy₀ : ∀ x, (y₀ x : Lp (V × V × V) 2 stripMeasure) =
      Φ.restrict ρ χ (x : Lp (V × V × V) 2 (volume.restrict U)))
    {R ε d B T : ℝ} (hR : 0 < R) (hRa : 2 * a ≤ R) (hRc : 2 * c < R)
    (hTR : 2 * T ≤ R) (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1)
    (hd : ∀ s, |deriv (slowCutoff R) s| ≤ d) (hε : 0 ≤ ε)
    {M' N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM' : MemLp M' ∞ (volume.restrict U)) (hN : MemLp N ∞ stripMeasure)
    (hNB : ∀ᵐ ζ ∂stripMeasure, ‖N ζ‖ ≤ B)
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)} {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict U), T < (Φ.bandCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    (hGN : ∀ᵐ ζ ∂stripMeasure, slowCutoff R ζ.1 ≠ 0 →
      ‖(M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ β ζ) - N (ζ + (-(2 * R), 0))‖ ≤ ε)
    {x : ConformalSobolev.H1 V U ρ} {σ : S₁ × S₂}
    (hx : (((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R)) (x, σ) = 0) :
    ‖(((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂)
        (translate 2 (CylinderSobolev.testSection V) (2 * R)
          (cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ (y₀ x)), σ.2)‖ ≤
      (ε + d * B) * ‖y₀ x‖ := by
  have hG : MemLp (fun ζ ↦ (M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ β ζ)) ∞ stripMeasure :=
    (hM'.comp_quasiMeasurePreserving_top Φ.quasiMeasurePreserving_chart).clm_comp ∞ hβN
  set X : Lp (V × V × V) 2 stripMeasure := Φ.lpEquiv.symm (x : Lp (V × V × V) 2 _)
  -- Read along the chart, `β_R D' ξ` is minus the translated cylinder stabilizer.
  have hζ : ∀ᵐ ζ ∂stripMeasure, (-translateLp (-(2 * R)) (ι₂ σ.2)) ζ =
      slowCutoff R ζ.1 • jetOperator 2 stripMeasure
        (fun ζ ↦ (M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ β ζ))
          (y₀ x : Lp (V × V × V) 2 stripMeasure) ζ := by
    filter_upwards [Lp.coeFn_neg (translateLp (-(2 * R)) (ι₂ σ.2)),
      coeFn_jetOperator hG (y₀ x : Lp (V × V × V) 2 stripMeasure), coeFn_jetOperator hχN X,
      Φ.ae_kernel_chart hM' hx, Φ.ae_lpEquiv_symm_eq_zero hι₁ σ.1,
      ae_translateLp_eq_zero_of_lt_neg_sub hι₂ (-(2 * R)) σ.2] with ζ h₁ h₂ h₃ hk hI₁ hI₂
    rw [h₁, Pi.neg_apply, h₂, hy₀, restrict_apply, h₃, ContinuousLinearMap.comp_apply]
    have hk' : M' (Φ.chart ζ) (X ζ) =
        -(Φ.lpEquiv.symm (ι₁ σ.1) ζ + translateLp (-(2 * R)) (ι₂ σ.2) ζ) :=
      eq_neg_of_add_eq_zero_left (by rwa [← add_assoc])
    -- Wherever `β_R ≠ 0`, the height exceeds `R / 2`, where the transfer inverts the reading.
    by_cases hζ2 : ζ.1 < -T - -(2 * R)
    · rw [hI₂ hζ2, neg_zero]
      by_cases hζR : ζ.1 ≤ R / 2
      · rw [slowCutoff_eq_zero hR hζR, zero_smul]
      · rw [Φ.transferCoeff_restrictCoeff_eq_self hβ1 hρ hχ (by linarith) (by linarith), hk',
          hI₁ (by linarith), hI₂ hζ2, add_zero, neg_zero, smul_zero]
    · rw [slowCutoff_eq_one hR.le (by linarith), one_smul,
        Φ.transferCoeff_restrictCoeff_eq_self hβ1 hρ hχ (by linarith) (by linarith), hk',
        hI₁ (by linarith), zero_add]
  have h := norm_coprod_translate_cutoffL_le hN hG (-(2 * R)) (contDiff_slowCutoff R)
    (abs_slowCutoff_le_one R) hβ
    ((measurePreserving_add_strip (-(2 * R))).quasiMeasurePreserving.ae hNB) hd hε
    (hGN.mono fun ζ h hζ ↦ (norm_sub_rev _ _).trans_le (h hζ)) hζ
  rwa [neg_neg] at h

end Pieces

/-! ### The kernel of the glued operator -/

section Kernel

variable {β : ℝ × ℝ → ℝ} {Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ} {a c τ : ℝ}
  {χ : ℝ → ℝ} {y₀ : ConformalSobolev.H1 V U ρ →L[ℝ] CylinderSobolev.H1 V}

/-- An element of the kernel of the stabilized glued operator whose two cut pieces are fixed by the
projections `id - Qᵢ Aᵢ` vanishes, once the errors of the pieces are small compared with `‖Q₁‖`
and `‖Q₂‖`: each piece is then bounded by `‖Qᵢ‖` times its small error, and the pieces control the
element, since the piece on `U` plus the transfer of the cylinder piece is `ξ`. -/
private theorem eq_zero_of_endCut
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure)
    (hτ : ∀ᵐ ζ ∂stripMeasure, ‖Φ.transferCoeff (V := V) ρ β ζ‖ ≤ τ)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hχ : ∀ s, c < s → χ =ᶠ[𝓝 s] fun _ ↦ 1)
    (hχN : MemLp (Φ.restrictCoeff (V := V) ρ χ) ∞ stripMeasure) {K : ℝ} (hK0 : 0 ≤ K)
    (hχK : ∀ ζ, ‖Φ.restrictCoeff (V := V) ρ χ ζ‖ ≤ K)
    (hy₀ : ∀ x, (y₀ x : Lp (V × V × V) 2 stripMeasure) =
      Φ.restrict ρ χ (x : Lp (V × V × V) 2 (volume.restrict U)))
    (hy₀K : ∀ x, ‖y₀ x‖ ≤ K * ‖x‖)
    {R δ ε d B B' T : ℝ} (hR : 0 < R) (hRa : 2 * a ≤ R) (hRc : 2 * c < R)
    (hTR : 2 * T ≤ R) (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1)
    (hd : ∀ s, |deriv (slowCutoff R) s| ≤ d) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hB0 : 0 ≤ B) (hB'0 : 0 ≤ B')
    {M M' N : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict U))
    (hM' : MemLp M' ∞ (volume.restrict U)) (hN : MemLp N ∞ stripMeasure)
    (hMB : ∀ᵐ z ∂(volume.restrict U), ‖M z‖ ≤ B) (hNB : ∀ᵐ ζ ∂stripMeasure, ‖N ζ‖ ≤ B')
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)} {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict U), T < (Φ.bandCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    (hcore : ∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ)
    (hGN : ∀ᵐ ζ ∂stripMeasure, slowCutoff R ζ.1 ≠ 0 →
      ‖(M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ β ζ) - N (ζ + (-(2 * R), 0))‖ ≤ ε)
    {Q₁ : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × S₁}
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hsmall : ‖Q₁‖ * (δ + d * (K * B)) + K * ((τ + 1) * ‖Q₂‖) * (ε + d * B') < 1)
    {v : ConformalSobolev.H1 V U ρ × (S₁ × S₂)}
    (hv : (((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R)) v = 0)
    (h₁ : ((v.1 - Tr (cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ (y₀ v.1)),
        v.2.1) : ConformalSobolev.H1 V U ρ × S₁) =
      Q₁ ((((jetOperator 2 (volume.restrict U) M).comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁)
          (v.1 - Tr (cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ (y₀ v.1)),
            v.2.1)))
    (h₂ : ((translate 2 (CylinderSobolev.testSection V) (2 * R) (cutoffL 2 (contDiff_slowCutoff R)
        (abs_slowCutoff_le_one R) hβ (y₀ v.1)), v.2.2) : CylinderSobolev.H1 V × S₂) =
      Q₂ ((((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂)
        (translate 2 (CylinderSobolev.testSection V) (2 * R) (cutoffL 2 (contDiff_slowCutoff R)
          (abs_slowCutoff_le_one R) hβ (y₀ v.1)), v.2.2))) :
    v = 0 := by
  have hv' : (((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R)) (v.1, v.2) =
        0 := hv
  have e₁ := Φ.norm_coprod_endCut_fst_le hTr hβN hβ1 hρ hχ hχN hχK hy₀ hR hRa hRc hTR hβ hd hδ hM
    hM' hMB hι₁ hι₂ hcore hv'
  have e₂ := Φ.norm_coprod_endCut_snd_le hβN hβ1 hρ hχ hχN hy₀ hR hRa hRc hTR hβ hd hε hM' hN hNB
    hι₁ hι₂ hGN hv'
  set y := cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ (y₀ v.1)
  set p₁ : ConformalSobolev.H1 V U ρ × S₁ := (v.1 - Tr y, v.2.1)
  set p₂ : CylinderSobolev.H1 V × S₂ :=
    (translate 2 (CylinderSobolev.testSection V) (2 * R) y, v.2.2)
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd 0)
  have hτ0 : 0 ≤ τ := by
    have : NeZero stripMeasure := ⟨by simp [Measure.restrict_eq_zero, Measure.volume_eq_prod]⟩
    obtain ⟨ζ, hζ⟩ := hτ.exists
    exact (norm_nonneg _).trans hζ
  -- The piece on `U` plus the transfer of the cylinder piece is `ξ`.
  have hTry : ‖Tr y‖ ≤ τ * ‖y‖ := by
    rw [← Submodule.norm_coe (Tr y), hTr, ← Submodule.norm_coe y]
    exact Φ.norm_transfer_apply_le hτ _
  have hξ : ‖v.1‖ ≤ ‖p₁.1‖ + τ * ‖p₂.1‖ :=
    calc ‖v.1‖ = ‖p₁.1 + Tr y‖ := by rw [sub_add_cancel]
      _ ≤ ‖p₁.1‖ + τ * ‖y‖ := (norm_add_le _ _).trans (add_le_add_right hTry _)
      _ = ‖p₁.1‖ + τ * ‖p₂.1‖ := by rw [LinearIsometryEquiv.norm_map]
  have hvp : ‖v‖ ≤ ‖p₁‖ + (τ + 1) * ‖p₂‖ := by
    have h₁' : ‖p₂‖ ≤ (τ + 1) * ‖p₂‖ := le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    refine norm_prod_le_iff.2 ⟨hξ.trans (add_le_add (norm_fst_le p₁) ?_), norm_prod_le_iff.2
      ⟨(norm_snd_le p₁).trans (le_add_of_nonneg_right (by positivity)),
        ((norm_snd_le p₂).trans h₁').trans (le_add_of_nonneg_left (norm_nonneg _))⟩⟩
    exact (mul_le_mul_of_nonneg_left (norm_fst_le p₂) hτ0).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  -- Each piece is bounded by the right inverse applied to its small error.
  have hp₁ : ‖p₁‖ ≤ ‖Q₁‖ * ((δ + d * (K * B)) * ‖v.1‖) :=
    ((congrArg norm h₁).trans_le (Q₁.le_opNorm _)).trans
      (mul_le_mul_of_nonneg_left e₁ (norm_nonneg _))
  have hp₂ : ‖p₂‖ ≤ ‖Q₂‖ * ((ε + d * B') * (K * ‖v.1‖)) :=
    ((congrArg norm h₂).trans_le (Q₂.le_opNorm _)).trans (mul_le_mul_of_nonneg_left
      (e₂.trans (mul_le_mul_of_nonneg_left (hy₀K v.1) (by positivity))) (norm_nonneg _))
  have key : ‖v‖ ≤ (‖Q₁‖ * (δ + d * (K * B)) + K * ((τ + 1) * ‖Q₂‖) * (ε + d * B')) * ‖v‖ :=
    calc ‖v‖ ≤ ‖Q₁‖ * ((δ + d * (K * B)) * ‖v.1‖) +
          (τ + 1) * (‖Q₂‖ * ((ε + d * B') * (K * ‖v.1‖))) :=
        hvp.trans (add_le_add hp₁ (mul_le_mul_of_nonneg_left hp₂ (by linarith)))
      _ = (‖Q₁‖ * (δ + d * (K * B)) + K * ((τ + 1) * ‖Q₂‖) * (ε + d * B')) * ‖v.1‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_fst_le v) (by positivity)
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])

/-- **Cutting is injective on the kernel of the glued operator.** Cutting an element of the kernel
of the stabilized glued operator into the piece on `U` and the cylinder piece and projecting them
to the kernels of the stabilized pieces along the ranges of the right inverses `Q₁` and `Q₂` is
injective once the errors of the pieces are small compared with `‖Q₁‖` and `‖Q₂‖`. So the kernel
of the glued operator is finite-dimensional, of dimension at most `dim E₁ + dim E₂`. -/
private theorem finiteDimensional_and_finrank_ker_endGluing_le_of_small
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure)
    (hτ : ∀ᵐ ζ ∂stripMeasure, ‖Φ.transferCoeff (V := V) ρ β ζ‖ ≤ τ)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hχ : ∀ s, c < s → χ =ᶠ[𝓝 s] fun _ ↦ 1)
    (hχN : MemLp (Φ.restrictCoeff (V := V) ρ χ) ∞ stripMeasure) {K : ℝ} (hK0 : 0 ≤ K)
    (hχK : ∀ ζ, ‖Φ.restrictCoeff (V := V) ρ χ ζ‖ ≤ K)
    (hy₀ : ∀ x, (y₀ x : Lp (V × V × V) 2 stripMeasure) =
      Φ.restrict ρ χ (x : Lp (V × V × V) 2 (volume.restrict U)))
    (hy₀K : ∀ x, ‖y₀ x‖ ≤ K * ‖x‖)
    {R δ ε d B B' T : ℝ} (hR : 0 < R) (hRa : 2 * a ≤ R) (hRc : 2 * c < R)
    (hTR : 2 * T ≤ R) (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1)
    (hd : ∀ s, |deriv (slowCutoff R) s| ≤ d) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hB0 : 0 ≤ B) (hB'0 : 0 ≤ B')
    {M M' N : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict U))
    (hM' : MemLp M' ∞ (volume.restrict U)) (hN : MemLp N ∞ stripMeasure)
    (hMB : ∀ᵐ z ∂(volume.restrict U), ‖M z‖ ≤ B) (hNB : ∀ᵐ ζ ∂stripMeasure, ‖N ζ‖ ≤ B')
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)} {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict U), T < (Φ.bandCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    (hcore : ∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ)
    (hGN : ∀ᵐ ζ ∂stripMeasure, slowCutoff R ζ.1 ≠ 0 →
      ‖(M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ β ζ) - N (ζ + (-(2 * R), 0))‖ ≤ ε)
    {Q₁ : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ (((jetOperator 2 stripMeasure N).comp
      (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (hsmall : ‖Q₁‖ * (δ + d * (K * B)) + K * ((τ + 1) * ‖Q₂‖) * (ε + d * B') < 1) :
    FiniteDimensional ℝ (((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R)).ker ∧
    finrank ℝ (((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R)).ker ≤
      finrank ℝ (((jetOperator 2 (volume.restrict U) M).comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker +
        finrank ℝ (((jetOperator 2 stripMeasure N).comp
          (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker := by
  have hzero (v) := Φ.eq_zero_of_endCut hTr hβN hτ hβ1 hρ hχ hχN hK0 hχK hy₀ hy₀K hR hRa hRc hTR
    hβ hd hδ hε hB0 hB'0 hM hM' hN hMB hNB hι₁ hι₂ hcore hGN hsmall (v := v)
  -- The cut pieces.
  set y : ConformalSobolev.H1 V U ρ × (S₁ × S₂) →L[ℝ] CylinderSobolev.H1 V :=
    (cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ).comp
      (y₀.comp (ContinuousLinearMap.fst ℝ _ (S₁ × S₂))) with hydef
  refine LinearMap.finiteDimensional_and_finrank_ker_le_of_cut _ _ _
    ((ContinuousLinearMap.fst ℝ _ _ - Tr.comp y).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
    (((translate 2 (CylinderSobolev.testSection V)
      (2 * R)).toContinuousLinearEquiv.toContinuousLinearMap.comp y).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
    (ContinuousLinearMap.rightInverse_of_comp hQ₁) (ContinuousLinearMap.rightInverse_of_comp hQ₂)
    fun v hv h₁ h₂ ↦ hzero v hv (by simpa [hydef] using h₁) (by simpa [hydef] using h₂)

end Kernel

/-- The choice of `δ`, `ε₀` and of the neck length making the errors of the cut pieces small: with
`δ = 1 / (4 (K₁ + K₂ (τ + 1) + 1))`, `ε₀ = 1 / (8 (K₂ + 1))` and
`R ≥ 8 L (K K₁ B + K₂ B') + 1`, the combined error is at most `3 / 4`. -/
private theorem cut_arith {K K₁ K₂ τ L B B' R δ ε₀ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hτ : 0 ≤ τ) (hR : 0 < R) (hδ : δ = 1 / (4 * (K₁ + K₂ * (τ + 1) + 1)))
    (hε₀ : ε₀ = 1 / (8 * (K₂ + 1))) (hRB : 8 * L * (K * K₁ * B + K₂ * B') + 1 ≤ R) :
    K₁ * (δ + 2 / R * L * (K * B)) + K₂ * (δ * (τ + 1) + 2 * ε₀ + 2 / R * L * B') < 1 := by
  have h₁ : δ * (K₁ + K₂ * (τ + 1)) ≤ 1 / 4 := by
    rw [hδ, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have h₂ : K₂ * (2 * ε₀) ≤ 1 / 4 := by
    have h : K₂ * (2 * ε₀) = K₂ / (4 * (K₂ + 1)) := by
      rw [hε₀]
      field_simp
      ring
    rw [h, div_le_iff₀ (by positivity)]
    linarith
  have h₃ : 2 / R * L * (K * K₁ * B + K₂ * B') ≤ 1 / 4 := by
    rw [show 2 / R * L * (K * K₁ * B + K₂ * B') = 2 * (L * (K * K₁ * B + K₂ * B')) / R by ring,
      div_le_iff₀ hR]
    linarith
  have h : K₁ * (δ + 2 / R * L * (K * B)) + K₂ * (δ * (τ + 1) + 2 * ε₀ + 2 / R * L * B') =
      δ * (K₁ + K₂ * (τ + 1)) + K₂ * (2 * ε₀) + 2 / R * L * (K * K₁ * B + K₂ * B') := by ring
  rw [h]
  linarith

/-- **The cutoff of the reading along the chart.** For `c > 0`, the slow cutoff `β_{2c}` is
supported in `[c, ∞)` and is locally `1` beyond `2c`, with `|β_{2c}|, |β_{2c}'| ≤ max 1 (L / c)`
for a bound `L` of the derivative of the smooth transition. -/
private theorem slowCutoff_two_mul_props {c L : ℝ} (hc : 0 < c)
    (hL : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ L) :
    tsupport (slowCutoff (2 * c)) ⊆ Ici c ∧
      (∀ s, 2 * c < s → slowCutoff (2 * c) =ᶠ[𝓝 s] fun _ ↦ 1) ∧
      (∀ s, |slowCutoff (2 * c) s| ≤ max 1 (L / c)) ∧
      ∀ s, |deriv (slowCutoff (2 * c)) s| ≤ max 1 (L / c) := by
  have h2c : 0 < 2 * c := by linarith
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ slowCutoff_eventuallyEq_one h2c.le hs,
    fun s ↦ (abs_slowCutoff_le_one _ s).trans (le_max_left _ _), fun s ↦ ?_⟩
  · by_contra h
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hs
    exact slowCutoff_eventuallyEq_zero h2c (by rw [mem_Ici, not_le] at h; linarith)
  · refine (abs_deriv_slowCutoff_le h2c hL s).trans (le_of_eq_of_le ?_ (le_max_right _ _))
    field_simp

/-- **The reading along the chart.** If `r √ρ ≥ 1` beyond the height `a`, sections of `U` are
read along a `C²` chart leaving every compact subset of `U` with the cutoff `χ = β_{c}`, for
`c = 2 (|a| + 1)`, which vanishes below `c / 2 ≥ a`, where `r √ρ` may be small, and is locally `1`
beyond `c`. The reading is a bounded operator `y₀` whose jet coefficient and norm are bounded by
the same constant `K`. -/
private theorem exists_restrictH1_cutoff (hρm : Measurable ρ) (hφ : ContDiff ℝ 2 Φ.chart)
    (hφK : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → Φ.chart ζ ∉ K) {a : ℝ}
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) :
    ∃ c : ℝ, ∃ χ : ℝ → ℝ, 0 < c ∧ a ≤ c ∧ (∀ s, c < s → χ =ᶠ[𝓝 s] fun _ ↦ 1) ∧
      MemLp (Φ.restrictCoeff (V := V) ρ χ) ∞ stripMeasure ∧
      ∃ K, 0 ≤ K ∧ (∀ ζ, ‖Φ.restrictCoeff (V := V) ρ χ ζ‖ ≤ K) ∧
      ∃ y₀ : ConformalSobolev.H1 V U ρ →L[ℝ] CylinderSobolev.H1 V,
        (∀ x, (y₀ x : Lp (V × V × V) 2 stripMeasure) =
          Φ.restrict ρ χ (x : Lp (V × V × V) 2 (volume.restrict U))) ∧
        ∀ x, ‖y₀ x‖ ≤ K * ‖x‖ := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨c, hc⟩ : ∃ c, c = |a| + 1 := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ by positivity
  have hac : a ≤ c := hc ▸ by linarith [le_abs_self a]
  obtain ⟨hχs, hχ1, hχB, hχB'⟩ := slowCutoff_two_mul_props hc0 hL
  have hrc : ∀ ζ : ℝ × ℝ, ζ.1 ∈ tsupport (slowCutoff (2 * c)) →
      1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)) := fun ζ hζ ↦ hρ ζ (hac.trans (hχs hζ))
  have hend : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ |ζ.1| →
      slowCutoff (2 * c) ζ.1 = 0 ∨ Φ.chart ζ ∉ K := by
    intro K hKU hK
    obtain ⟨N₀, hN₀⟩ := hφK K hKU hK
    refine ⟨max N₀ 0, fun ζ hζ ↦ ?_⟩
    rcases le_or_gt 0 ζ.1 with h0 | h0
    · exact Or.inr (hN₀ ζ (by rw [abs_of_nonneg h0] at hζ; exact (le_max_left _ _).trans hζ))
    · exact Or.inl (slowCutoff_eq_zero (by linarith) (by linarith))
  exact ⟨2 * c, slowCutoff (2 * c), by linarith, by linarith, hχ1,
    Φ.memLp_restrictCoeff hρm ((contDiff_slowCutoff _).of_le one_le_two) one_pos hrc hχB hχB',
    max 1 (L / c) * (1⁻¹ + 2), by positivity, Φ.norm_restrictCoeff_le one_pos hrc hχB hχB',
    Φ.restrictH1 hρm hφ (contDiff_slowCutoff (2 * c)) hend one_pos hrc hχB hχB',
    fun x ↦ Φ.coe_restrictH1 hρm hφ _ hend one_pos hrc hχB hχB' x,
    Φ.norm_restrictH1_apply_le hρm hφ _ hend one_pos hrc hχB hχB'⟩

/-- **The kernel of a cylinder operator glued into the end of an operator on a band-chart domain is
at most as large as the kernels of the pieces.** Let `Φ` be a conformal band chart of a domain `U`
of the plane, whose chart `φ` is `C²` and leaves every compact subset of `U` as `s → +∞`, and let
`ρ` be a measurable weight on `U`. Let `Tr` be a far-end transfer of sections of the cylinder to
`U`: on `L²` jets the transfer along `φ` with a cutoff `β`, whose jet coefficient is bounded by `τ`
and, beyond the height `a`, is that of the cutoff `1`; beyond `a` let also `r √ρ ≥ 1` for the
conformal scale `r` of the chart. Let `D` be a first-order operator on `U`, realized from
`W^{1,2}_0(U, V)` to `L²(U, W)` through an essentially bounded coefficient field `M` on the
conformal jets of `ρ`, and let `D_N` be a first-order operator on the cylinder `ℝ × S¹` with an
essentially bounded coefficient field `N`. Suppose that their ends match: read along `φ`, the
coefficient field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as
`s → -∞`, uniformly in `t`. Let `ι₁ : S₁ → L²(U)` and `ι₂ : S₂ → L²` be bounded linear maps, the
sections `ι₁ σ₁` vanishing beyond the height `T` and the sections `ι₂ σ₂` for `s < -T`, such that
the stabilized operators `A₁ (ξ, σ) = D ξ + ι₁ σ` and `A₂ (ξ, σ) = D_N ξ + ι₂ σ` have bounded linear
right inverses and finite-dimensional kernels `E₁` and `E₂`.

Then there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every first-order operator `D'`
on `U` whose essentially bounded coefficient field `M'` is within `δ` of `M` where the height is
below `R` and, read along `φ`, within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost
everywhere, the kernel `E'` of the stabilized operator `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` with
the glued stabilizer `j_R (σ₁, σ₂) = ι₁ σ₁ + (ι₂ σ₂)(· - 2R, ·)`
(`TauCeti.ConformalBandChart.endGluedStabilizer`) is finite-dimensional, with
`dim E' ≤ dim E₁ + dim E₂`. -/
theorem exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le (hρm : Measurable ρ)
    (hφ : ContDiff ℝ 2 Φ.chart)
    (hφK : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → Φ.chart ζ ∉ K)
    {β : ℝ × ℝ → ℝ} {Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ} {a : ℝ}
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict U))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp
      (Φ.transferCoeff ρ (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict U), T < (Φ.bandCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ (((jetOperator 2 stripMeasure N).comp
      (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker] :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict U) →
      (∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ) - N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      FiniteDimensional ℝ (((jetOperator 2 (volume.restrict U) M').comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R)).ker ∧
      finrank ℝ (((jetOperator 2 (volume.restrict U) M').comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R)).ker ≤
        finrank ℝ (((jetOperator 2 (volume.restrict U) M).comp
          (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker +
          finrank ℝ (((jetOperator 2 stripMeasure N).comp
            (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨τ, hτ, hτ0⟩ : ∃ τ : ℝ,
      (∀ᵐ ζ ∂stripMeasure, ‖Φ.transferCoeff (V := V) ρ β ζ‖ ≤ τ) ∧ 0 ≤ τ :=
    ⟨_, ae_le_lpNorm_exponent_top hβN, lpNorm_nonneg⟩
  obtain ⟨c, χ, hc0, hac, hχ1, hχN, K, hK0, hχK, y₀, hy₀, hy₀K⟩ :=
    Φ.exists_restrictH1_cutoff (V := V) hρm hφ hφK hρ
  -- Opaque names for the constants keep the arithmetic away from the operator norms.
  obtain ⟨K₁, hK₁⟩ : ∃ K, K = ‖Q₁‖ := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K', K' = K * ((τ + 1) * ‖Q₂‖) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = lpNorm M ∞ (volume.restrict U) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B, B = lpNorm N ∞ stripMeasure := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := hK₁ ▸ Q₁.opNorm_nonneg
  have hK₂0 : 0 ≤ K₂ := hK₂ ▸ by have := Q₂.opNorm_nonneg; positivity
  have hB0 : 0 ≤ B := hB ▸ lpNorm_nonneg
  have hB'0 : 0 ≤ B' := hB' ▸ lpNorm_nonneg
  have hMB : ∀ᵐ z ∂(volume.restrict U), ‖M z‖ ≤ B := hB ▸ ae_le_lpNorm_exponent_top hM
  have hNB : ∀ᵐ ζ ∂stripMeasure, ‖N ζ‖ ≤ B' := hB' ▸ ae_le_lpNorm_exponent_top hN
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (4 * (K₁ + K₂ * (τ + 1) + 1)) := ⟨_, rfl⟩
  obtain ⟨ε₀, hε₀⟩ : ∃ ε : ℝ, ε = 1 / (8 * (K₂ + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ by positivity
  have hε₀0 : 0 < ε₀ := hε₀ ▸ by positivity
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hMG ε₀ hε₀0)
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 hNG ε₀ hε₀0)
  refine ⟨δ, hδ0, max (max (2 * c + 1) (2 * T)) (max (max (2 * T₁) (-T₂))
    (max (2 * L) (8 * L * (K * K₁ * B + K₂ * B') + 1))), fun R hR M' hM' hcore hend' ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  obtain ⟨⟨hRc, hRT⟩, ⟨hRT₁, hRT₂⟩, hRL, hRB⟩ := hR
  have hR0 : 0 < R := by linarith
  have hβ := abs_deriv_slowCutoff_le_one hR0 hL hRL
  have hGN := Φ.ae_norm_comp_sub_le Φ.quasiMeasurePreserving_chart hβ1 hτ (M := M) hR0
    (by linarith) hRT₁ hRT₂ hδ0.le hT₁ hT₂ hcore hend'
  refine Φ.finiteDimensional_and_finrank_ker_endGluing_le_of_small hTr hβN hτ hβ1 hρ hχ1 hχN hK0
    hχK hy₀ hy₀K hR0 (by linarith) (by linarith) hRT hβ (abs_deriv_slowCutoff_le hR0 hL) hδ0.le
    (by positivity) hB0 hB'0 hM hM' hN hMB hNB hι₁ hι₂ hcore hGN hQ₁ hQ₂ ?_
  rw [← hK₁, ← hK₂]
  exact cut_arith hK₁0 hK₂0 hτ0 hR0 hδ hε₀ hRB

end ConformalBandChart

end TauCeti
