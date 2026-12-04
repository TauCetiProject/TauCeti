/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing
import TauCeti.Analysis.Sobolev.Strip.Glued.Index
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Cutting the kernel of a cylinder operator glued into an end of a pair-of-pants operator

At the boundary of a one-dimensional moduli space of Floer pairs of pants, a pair of pants breaks
off a Floer cylinder at one of its three ends. The Fredholm index of the linearized operator is
additive under this degeneration, and the linear part of the argument compares the kernel of the
operator glued along a long neck with the kernels of the two pieces. This file proves the upper
bound: for long necks the kernel of the glued operator is at most as large as the kernels of the
pieces together.

The setting is that of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing`. The operator
`D` of the pair of pants `S = ℂ ∖ {0, 1}` acts from `W^{1,2}_0(S, V)` to `L²(S, W)` through an
essentially bounded coefficient field `M`, the operator `D_N` of the cylinder `ℝ × S¹` through an
essentially bounded coefficient field `N`, and their ends match at the end `q`. They are stabilized
by bounded linear maps `ι₁ : S₁ → L²(S)` and `ι₂ : S₂ → L²`, with kernels `E₁` and `E₂` of the
stabilized operators `A₁ (ξ, σ) = D ξ + ι₁ σ` and `A₂ (ξ, σ) = D_N ξ + ι₂ σ`. A first-order operator
`D'` on `S` whose coefficient field is close to `M` below the height `R` of the end `q` and to the
translated cylinder field `N(s - 2R, t)` beyond it is stabilized by the glued stabilizer `j_R`
(`TauCeti.Floer.endGluedStabilizer`), with kernel `E'` of `A' (ξ, σ₁, σ₂) = D' ξ + j_R (σ₁, σ₂)`.

**Cutting.** Let `β_R(s) = ψ(2 s / R - 1)` be the slowly varying cutoff, `0` below `R / 2` and `1`
beyond `R`. An element `(ξ, σ₁, σ₂)` of `E'` is cut into two pieces:

* the cylinder piece `(y(· + 2R, ·), σ₂)`, where `y = β_R (ξ ∘ φ'_q)` is `ξ` read along the end
  chart (`TauCeti.Floer.endRestrictL`) and cut off, translated back to the frame of `D_N`;
* the pair-of-pants piece `(ξ - transfer y, σ₁)`, where the transfer to `S` is
  `TauCeti.Floer.farEndTransfer`.

The two first components add up to `ξ` after transferring the cylinder piece back. Both pieces
nearly lie in the kernels of the pieces, provided the sections `ι₁ σ₁` vanish beyond the height `T`
of the end `q` and the sections `ι₂ σ₂` vanish for `s < -T`:

* Read along the end chart, `transfer y` is `β_R ξ` plus `β_R'` times a term of the size of `ξ`,
  since the transfer with the cutoff `1` inverts the restriction on jets
  (`TauCeti.Floer.endTransferCoeff_one_comp_endRestrictCoeff`). So the operator of `M` on the
  pair-of-pants piece is `(1 - β_R) D ξ` up to that term. By the supports of the stabilizers,
  `(1 - β_R) D' ξ = -ι₁ σ₁`, and `M'` is within `δ` of `M` on the support of `1 - β_R`, below
  `R`.
* The cylinder piece is `D_N` of a cut-off section on which, read along the end chart,
  `β_R D' ξ = -(ι₂ σ₂)(· - 2R, ·)`, and the strip estimate
  `TauCeti.StripSobolev.norm_coprod_translate_cutoffL_le` applies, with the closeness of the glued
  field to the translated cylinder field of `TauCeti.Floer.ae_norm_comp_endTransferCoeff_sub_le`.

Projecting the pieces to `E₁` and `E₂` along the ranges of right inverses `Q₁` and `Q₂` of `A₁` and
`A₂` is therefore injective on `E'` once the errors are small compared with `‖Q₁‖` and `‖Q₂‖`: an
element with both projections zero is bounded by a small multiple of itself. Hence `E'` is
finite-dimensional with `dim E' ≤ dim E₁ + dim E₂` for long necks
(`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`).

This is the analogue, for a cylinder glued into an end of the pair of pants, of the cutting half
of the kernel comparison for two cylinder operators glued along a long neck (in the namespace
`TauCeti.StripSobolev`,
`exists_forall_ge_finiteDimensional_and_finrank_ker_coprod_jetOperator_gluedCoeff_eq`).
The reverse inequality comes from pregluing the kernels of the pieces; together they make the index
additive when a cylinder is glued into an end.

## Main results

* `TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`: for long necks
  the kernel of the stabilized glued operator is finite-dimensional, of dimension at most
  `dim E₁ + dim E₂`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on linear gluing and the kernel of the glued operator through cutting.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture Module
open scoped ENNReal Topology

namespace TauCeti.Floer

open StripSobolev

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-! ### Jets cut off along the end chart -/

/-- The slow cutoff vanishes to first order below `R / 2`. -/
private theorem deriv_slowCutoff_eq_zero {R s : ℝ} (hR : 0 < R) (hs : s < R / 2) :
    deriv (fun s ↦ neckCutoff (2 / R) (s - R)) s = 0 := by
  have h : (fun s ↦ neckCutoff (2 / R) (s - R)) =ᶠ[𝓝 s] fun _ ↦ 0 :=
    Filter.eventually_of_mem (Iio_mem_nhds hs) fun s' hs' ↦ neckCutoff_two_div_eq_zero hR (by
      rw [mem_Iio] at hs'
      linarith)
  rw [h.deriv_eq, deriv_const]

/-- **A jet read along the end chart, cut off and transferred back.** For `R ≥ 4`, reading a
conformal jet `v` along the end chart, multiplying it by the slow cutoff `β_R` and transferring it
back with the far-end cutoff gives `β_R v + β_R' Φ v`, where `Φ v` is the transfer with the cutoff
`1` of the value of the read jet placed in the `s`-derivative slot. Beyond the height `2` this is
the inversion of the restriction by the transfer; below it both sides vanish. -/
private theorem endTransferCoeff_cutoffCoeff_endRestrictCoeff {q : Puncture} {R : ℝ} (hR : 4 ≤ R)
    (ζ : ℝ × ℝ) (v : V × V × V) :
    endTransferCoeff q (endCutoff q 1) ζ
        (cutoffCoeff V (fun s ↦ neckCutoff (2 / R) (s - R)) ζ (endRestrictCoeff q ζ v)) =
      neckCutoff (2 / R) (ζ.1 - R) • v + deriv (fun s ↦ neckCutoff (2 / R) (s - R)) ζ.1 •
        endTransferCoeff q (fun _ ↦ 1) ζ (0, (endRestrictCoeff q ζ v).1, 0) := by
  by_cases hζ : 2 ≤ ζ.1
  · rw [endTransferCoeff_endCutoff_of_add_one_le (by linarith),
      ContinuousLinearMap.apply_cutoffCoeff,
      ← ContinuousLinearMap.comp_apply (endTransferCoeff q (fun _ ↦ 1) ζ),
      endTransferCoeff_one_comp_endRestrictCoeff, ContinuousLinearMap.id_apply]
  · have hR0 : 0 < R := by linarith
    have h0 : neckCutoff (2 / R) (ζ.1 - R) = 0 := neckCutoff_two_div_eq_zero hR0 (by linarith)
    simp [cutoffCoeff_apply, h0, deriv_slowCutoff_eq_zero hR0 (by linarith : ζ.1 < R / 2),
      Prod.mk_zero_zero]

/-- The transfer with the cutoff `1` of a jet with only an `s`-derivative component `e` has norm at
most `‖e‖`: it is `(0, (a / r) e, (b / r) e)` for the unit vector `(a, b) / r`. -/
private theorem norm_endTransferCoeff_one_sSlot_le (q : Puncture) (ζ : ℝ × ℝ) (e : V) :
    ‖endTransferCoeff q (fun _ ↦ 1) ζ (0, e, 0)‖ ≤ ‖e‖ := by
  have hr := positiveEndChartScale_pos q ζ
  have hsm (c : ℝ) (hc : |c| ≤ positiveEndChartScale q ζ) :
      ‖(1 * c / positiveEndChartScale q ζ) • e‖ ≤ ‖e‖ := by
    rw [norm_smul, Real.norm_eq_abs, one_mul, abs_div, abs_of_pos hr]
    exact mul_le_of_le_one_left (norm_nonneg e) ((div_le_one hr).2 hc)
  rw [endTransferCoeff_apply]
  simp only [fderiv_const_apply, zero_apply, mul_zero, smul_zero, zero_add, sub_zero, add_zero]
  refine norm_prod_le_iff.2 ⟨by simp, norm_prod_le_iff.2 ⟨hsm _ ?_, hsm _ ?_⟩⟩
  · exact abs_fst_fderiv_positiveEndChart_le q ζ
  · exact abs_snd_fderiv_positiveEndChart_le q ζ

/-- `‖Φ v‖ ≤ 3 ‖v‖` for the term `Φ v` of the derivative of the slow cutoff in
`endTransferCoeff_cutoffCoeff_endRestrictCoeff`. -/
private theorem norm_endTransferCoeff_one_endRestrictCoeff_fst_le (q : Puncture) (ζ : ℝ × ℝ)
    (v : V × V × V) :
    ‖endTransferCoeff q (fun _ ↦ 1) ζ (0, (endRestrictCoeff q ζ v).1, 0)‖ ≤ 3 * ‖v‖ :=
  (norm_endTransferCoeff_one_sSlot_le q ζ _).trans ((norm_fst_le _).trans
    (((endRestrictCoeff q ζ).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_endRestrictCoeff_le q ζ) (norm_nonneg v))))

/-- **The pointwise estimate of the pair-of-pants piece.** At a point of height `s` of the end
chart, let `m` and `m'` be the coefficients of `D` and `D'`, `v` the jet of `ξ` and `i₁`, `i₂` the
values of `ι₁ σ₁` and of the translated `ι₂ σ₂`, with `m' v + i₁ + i₂ = 0`, `i₁ = 0` beyond the
height `T` and `i₂ = 0` below `2R - T`. Then `m (v - (β_R v + b' Φ)) + i₁` is
`(1 - β_R) (m - m') v - b' m Φ`, of norm at most `(δ + 3 d B) ‖v‖` when `‖m‖ ≤ B`, `|b'| ≤ d`,
`‖Φ‖ ≤ 3 ‖v‖` and `‖m' - m‖ ≤ δ` below `R`. -/
private theorem norm_apply_sub_slowCutoff_add_le {R δ d B T s b' : ℝ} (hR : 4 ≤ R)
    (hTR : 2 * T ≤ R) (hδ : 0 ≤ δ) (hd : |b'| ≤ d) {m m' : V × V × V →L[ℝ] W} (hB : ‖m‖ ≤ B)
    {v Φ : V × V × V} (hΦ : ‖Φ‖ ≤ 3 * ‖v‖) {i₁ i₂ : W} (hk : m' v + i₁ + i₂ = 0)
    (hi₁ : T < s → i₁ = 0) (hi₂ : s < -T - -(2 * R) → i₂ = 0) (hc : s < R → ‖m' - m‖ ≤ δ) :
    ‖m (v - (neckCutoff (2 / R) (s - R) • v + b' • Φ)) + i₁‖ ≤ (δ + d * (3 * B)) * ‖v‖ := by
  have hR0 : 0 < R := by linarith
  set b := neckCutoff (2 / R) (s - R)
  -- `i₁` vanishes where `β_R ≠ 0`, and `i₂` where `β_R ≠ 1`.
  have hb₁ : b • i₁ = 0 := by
    by_cases hTs : T < s
    · rw [hi₁ hTs, smul_zero]
    · rw [show b = 0 from neckCutoff_two_div_eq_zero hR0 (by linarith), zero_smul]
  have hb₂ : (1 - b) • i₂ = 0 := by
    by_cases hs : s < -T - -(2 * R)
    · rw [hi₂ hs, smul_zero]
    · rw [show b = 1 from neckCutoff_two_div_eq_one hR0.le (by linarith), sub_self, zero_smul]
  have key : m (v - (b • v + b' • Φ)) + i₁ = (1 - b) • (m - m') v - b' • m Φ := by
    have hk' : m' v = -(i₁ + i₂) := eq_neg_of_add_eq_zero_left (by rwa [← add_assoc])
    rw [map_sub, map_add, map_smul, map_smul, sub_apply, smul_sub, hk']
    linear_combination (norm := module) hb₁ - hb₂
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
  refine add_le_add ?_ ?_
  · by_cases hs : s < R
    · calc |1 - b| * ‖(m - m') v‖ ≤ 1 * (δ * ‖v‖) :=
            mul_le_mul (abs_one_sub_neckCutoff_le_one _ _) (((m - m').le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (by rw [norm_sub_rev]; exact hc hs) (norm_nonneg v)))
              (norm_nonneg _) zero_le_one
        _ = δ * ‖v‖ := one_mul _
    · rw [show b = 1 from neckCutoff_two_div_eq_one hR0.le (by linarith), sub_self, abs_zero,
        zero_mul]
      exact mul_nonneg hδ (norm_nonneg v)
  · calc |b'| * ‖m Φ‖ ≤ d * (B * (3 * ‖v‖)) :=
          mul_le_mul hd ((m.le_opNorm Φ).trans (mul_le_mul hB hΦ (norm_nonneg _)
            ((norm_nonneg _).trans hB))) (norm_nonneg _) ((abs_nonneg _).trans hd)
      _ = d * (3 * B) * ‖v‖ := by ring

/-! ### The two pieces nearly lie in the kernels of the pieces -/

/-- The kernel equation `D' ξ + ι₁ σ₁ + (ι₂ σ₂)(· - 2R, ·) = 0` of the stabilized glued operator,
read along the end chart, at almost every point. -/
private theorem ae_kernel_positiveEndChart {q : Puncture} {R : ℝ}
    {M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM' : MemLp M' ∞ (volume.restrict thricePuncturedSphereReal))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    {x : ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight} {σ : S₁ × S₂}
    (hx : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        (endGluedStabilizer q ι₁ ι₂ R)) (x, σ) = 0) :
    ∀ᵐ ζ ∂stripMeasure, M' (positiveEndChart q ζ)
        ((positiveEndChartLp q).symm (x : Lp (V × V × V) 2 _) ζ) +
      (positiveEndChartLp q).symm (ι₁ σ.1) ζ + translateLp (-(2 * R)) (ι₂ σ.2) ζ = 0 := by
  have hM'φ : MemLp (fun ζ ↦ M' (positiveEndChart q ζ)) ∞ stripMeasure :=
    hM'.comp_quasiMeasurePreserving_top (quasiMeasurePreserving_positiveEndChart q)
  set X : Lp (V × V × V) 2 stripMeasure := (positiveEndChartLp q).symm (x : Lp (V × V × V) 2 _)
  set I₁ : Lp W 2 stripMeasure := (positiveEndChartLp q).symm (ι₁ σ.1)
  set I₂ : Lp W 2 stripMeasure := translateLp (-(2 * R)) (ι₂ σ.2)
  have hker : jetOperator 2 stripMeasure (fun ζ ↦ M' (positiveEndChart q ζ)) X + I₁ + I₂ = 0 := by
    have h := congrArg (positiveEndChartLp q).symm hx
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, endGluedStabilizer_apply, map_add, map_zero,
      LinearIsometryEquiv.symm_apply_apply, positiveEndChartLp_symm_jetOperator q hM'] at h
    rwa [← add_assoc] at h
  filter_upwards [Lp.coeFn_add (jetOperator 2 stripMeasure (fun ζ ↦ M' (positiveEndChart q ζ)) X
      + I₁) I₂, Lp.coeFn_add (jetOperator 2 stripMeasure (fun ζ ↦ M' (positiveEndChart q ζ)) X) I₁,
    coeFn_jetOperator hM'φ X, Lp.coeFn_zero W 2 stripMeasure] with ζ h₁ h₂ h₃ h₄
  rw [hker, h₄, Pi.zero_apply, Pi.add_apply, h₂, Pi.add_apply, h₃] at h₁
  exact h₁.symm

/-- Read along the end chart, the sections `ι₁ σ` vanish beyond the height `T`. -/
private theorem ae_positiveEndChartLp_symm_eq_zero {q : Puncture} {T : ℝ}
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0) (σ : S₁) :
    ∀ᵐ ζ ∂stripMeasure, T < ζ.1 → (positiveEndChartLp q).symm (ι₁ σ) ζ = 0 := by
  filter_upwards [coeFn_positiveEndChartLp_symm q (ι₁ σ),
    (quasiMeasurePreserving_positiveEndChart q).ae (hι₁ σ)] with ζ h₁ h₂ hζ
  rw [h₁, h₂ (by rwa [fst_positiveEndCoord_positiveEndChart]), smul_zero]

/-- **The pair-of-pants piece nearly lies in the kernel.** Let `(ξ, σ₁, σ₂)` lie in the kernel of
the stabilized glued operator, with `ι₁ σ₁` vanishing beyond the height `T ≤ R / 2` and `ι₂ σ₂` for
`s < -T`, and `M'` within `δ` of `M` below the height `R`. Then the stabilized operator of the pair
of pants applied to the pair-of-pants piece `(ξ - transfer (β_R (ξ ∘ φ'_q)), σ₁)` has norm at most
`(δ + 3 d B) ‖ξ‖`, where `B` bounds `M` and `d` bounds the derivative of the slow cutoff. -/
private theorem norm_coprod_endCut_fst_le {q : Puncture} {R δ d B T : ℝ} (hR : 4 ≤ R)
    (hTR : 2 * T ≤ R) (hβ : ∀ s, |deriv (fun s ↦ neckCutoff (2 / R) (s - R)) s| ≤ 1)
    (hd : ∀ s, |deriv (fun s ↦ neckCutoff (2 / R) (s - R)) s| ≤ d) (hδ : 0 ≤ δ)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    (hM' : MemLp M' ∞ (volume.restrict thricePuncturedSphereReal))
    (hMB : ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M z‖ ≤ B)
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    (hcore : ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ)
    {x : ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight} {σ : S₁ × S₂}
    (hx : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        (endGluedStabilizer q ι₁ ι₂ R)) (x, σ) = 0) :
    ‖(((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁)
        (x - farEndTransfer q (cutoffL 2 (contDiff_slowCutoff R)
          (fun _ ↦ abs_neckCutoff_le_one _ _) hβ (endRestrictL q x)), σ.1)‖ ≤
      (δ + d * (3 * B)) * ‖x‖ := by
  have hMφ : MemLp (fun ζ ↦ M (positiveEndChart q ζ)) ∞ stripMeasure :=
    hM.comp_quasiMeasurePreserving_top (quasiMeasurePreserving_positiveEndChart q)
  have hT := memLp_endTransferCoeff_endCutoff (V := V) q le_rfl
  set y := cutoffL 2 (contDiff_slowCutoff R) (fun _ ↦ abs_neckCutoff_le_one _ _) hβ
    (endRestrictL q x)
  set X : Lp (V × V × V) 2 stripMeasure := (positiveEndChartLp q).symm (x : Lp (V × V × V) 2 _)
  set I₁ : Lp W 2 stripMeasure := (positiveEndChartLp q).symm (ι₁ σ.1)
  set I₂ : Lp W 2 stripMeasure := translateLp (-(2 * R)) (ι₂ σ.2)
  -- The stabilized operator applied to the pair-of-pants piece, read along the end chart.
  have hpiece : (positiveEndChartLp q).symm ((((jetOperator 2
      (volume.restrict thricePuncturedSphereReal) M).comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁)
          (x - farEndTransfer q y, σ.1)) =
      jetOperator 2 stripMeasure (fun ζ ↦ M (positiveEndChart q ζ))
        (X - jetOperator 2 stripMeasure (endTransferCoeff q (endCutoff q 1))
          (y : Lp (V × V × V) 2 stripMeasure)) + I₁ := by
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, map_add, coe_farEndTransfer,
      positiveEndChartLp_symm_jetOperator q hM, map_sub, endTransfer_apply,
      LinearIsometryEquiv.symm_apply_apply, X, I₁]
  have hy : (y : Lp (V × V × V) 2 stripMeasure) =ᵐ[stripMeasure] fun ζ ↦
      cutoffCoeff V (fun s ↦ neckCutoff (2 / R) (s - R)) ζ (endRestrictCoeff q ζ (X ζ)) := by
    filter_upwards [coeFn_cutoffL (contDiff_slowCutoff R) (fun _ ↦ abs_neckCutoff_le_one _ _) hβ
        (endRestrictL q x),
      coeFn_jetOperator (memLp_endRestrictCoeff (V := V) q) X] with ζ h₁ h₂
    rw [h₁, coe_endRestrictL, endRestrict_apply, h₂]
  rw [← LinearIsometryEquiv.norm_map (positiveEndChartLp q).symm, hpiece,
    ← Submodule.norm_coe x, ← LinearIsometryEquiv.norm_map (positiveEndChartLp q).symm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_add (jetOperator 2 stripMeasure (fun ζ ↦ M (positiveEndChart q ζ))
      (X - jetOperator 2 stripMeasure (endTransferCoeff q (endCutoff q 1))
        (y : Lp (V × V × V) 2 stripMeasure))) I₁,
    coeFn_jetOperator hMφ (X - jetOperator 2 stripMeasure (endTransferCoeff q (endCutoff q 1))
        (y : Lp (V × V × V) 2 stripMeasure)),
    Lp.coeFn_sub X (jetOperator 2 stripMeasure (endTransferCoeff q (endCutoff q 1))
        (y : Lp (V × V × V) 2 stripMeasure)),
    coeFn_jetOperator hT (y : Lp (V × V × V) 2 stripMeasure), hy, ae_kernel_positiveEndChart hM' hx,
    ae_positiveEndChartLp_symm_eq_zero hι₁ σ.1, ae_translateLp_eq_zero_of_lt_neg_sub hι₂
      (-(2 * R)) σ.2,
    (quasiMeasurePreserving_positiveEndChart q).ae hcore,
    (quasiMeasurePreserving_positiveEndChart q).ae hMB] with ζ h₁ h₂ h₃ h₄ h₅ hk hI₁ hI₂ hc hB
  rw [fst_positiveEndCoord_positiveEndChart] at hc
  rw [h₁, Pi.add_apply, h₂, h₃, Pi.sub_apply, h₄, h₅,
    endTransferCoeff_cutoffCoeff_endRestrictCoeff hR]
  exact norm_apply_sub_slowCutoff_add_le hR hTR hδ (hd _) hB
    (norm_endTransferCoeff_one_endRestrictCoeff_fst_le q ζ (X ζ)) hk hI₁ hI₂ hc

/-- **The cylinder piece nearly lies in the kernel.** Let `(ξ, σ₁, σ₂)` lie in the kernel of the
stabilized glued operator, with `ι₁ σ₁` vanishing beyond the height `T ≤ R / 2` and `ι₂ σ₂` for
`s < -T`, and let the coefficient field of `D'` read along the end chart be within `ε` of the
translated cylinder field where the slow cutoff is nonzero. Then the stabilized operator of the
cylinder applied to the cylinder piece `((β_R (ξ ∘ φ'_q))(· + 2R, ·), σ₂)` has norm at most
`(ε + d B) ‖ξ ∘ φ'_q‖`, where `B` bounds `N` and `d` bounds the derivative of the slow cutoff. -/
private theorem norm_coprod_endCut_snd_le {q : Puncture} {R ε d B T : ℝ} (hR : 4 ≤ R)
    (hTR : 2 * T ≤ R) (hβ : ∀ s, |deriv (fun s ↦ neckCutoff (2 / R) (s - R)) s| ≤ 1)
    (hd : ∀ s, |deriv (fun s ↦ neckCutoff (2 / R) (s - R)) s| ≤ d) (hε : 0 ≤ ε)
    {M' N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM' : MemLp M' ∞ (volume.restrict thricePuncturedSphereReal)) (hN : MemLp N ∞ stripMeasure)
    (hNB : ∀ᵐ ζ ∂stripMeasure, ‖N ζ‖ ≤ B)
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    (hGN : ∀ᵐ ζ ∂stripMeasure, neckCutoff (2 / R) (ζ.1 - R) ≠ 0 →
      ‖(M' (positiveEndChart q ζ)).comp (endTransferCoeff q (endCutoff q 1) ζ) -
        N (ζ + (-(2 * R), 0))‖ ≤ ε)
    {x : ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight} {σ : S₁ × S₂}
    (hx : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        (endGluedStabilizer q ι₁ ι₂ R)) (x, σ) = 0) :
    ‖(((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂)
        (translate 2 (CylinderSobolev.testSection V) (2 * R)
          (cutoffL 2 (contDiff_slowCutoff R) (fun _ ↦ abs_neckCutoff_le_one _ _) hβ
            (endRestrictL q x)), σ.2)‖ ≤ (ε + d * B) * ‖endRestrictL q x‖ := by
  have hR0 : 0 < R := by linarith
  have hT := memLp_endTransferCoeff_endCutoff (V := V) q le_rfl
  have hG : MemLp (fun ζ ↦ (M' (positiveEndChart q ζ)).comp (endTransferCoeff q (endCutoff q 1) ζ))
      ∞ stripMeasure :=
    (hM'.comp_quasiMeasurePreserving_top (quasiMeasurePreserving_positiveEndChart q)).clm_comp ∞ hT
  set X : Lp (V × V × V) 2 stripMeasure := (positiveEndChartLp q).symm (x : Lp (V × V × V) 2 _)
  -- Read along the end chart, `β_R D' ξ` is minus the translated cylinder stabilizer.
  have hζ : ∀ᵐ ζ ∂stripMeasure, (-translateLp (-(2 * R)) (ι₂ σ.2)) ζ =
      neckCutoff (2 / R) (ζ.1 - R) • jetOperator 2 stripMeasure
        (fun ζ ↦ (M' (positiveEndChart q ζ)).comp (endTransferCoeff q (endCutoff q 1) ζ))
          (endRestrictL q x : Lp (V × V × V) 2 stripMeasure) ζ := by
    filter_upwards [Lp.coeFn_neg (translateLp (-(2 * R)) (ι₂ σ.2)),
      coeFn_jetOperator hG (endRestrictL q x : Lp (V × V × V) 2 stripMeasure),
      coeFn_jetOperator (memLp_endRestrictCoeff (V := V) q) X, ae_kernel_positiveEndChart hM' hx,
      ae_positiveEndChartLp_symm_eq_zero hι₁ σ.1,
      ae_translateLp_eq_zero_of_lt_neg_sub hι₂ (-(2 * R)) σ.2] with ζ h₁ h₂ h₃ hk hI₁ hI₂
    rw [h₁, Pi.neg_apply, h₂, coe_endRestrictL, endRestrict_apply, h₃,
      ContinuousLinearMap.comp_apply]
    -- Wherever `β_R ≠ 0`, the height is at least `2`, where the transfer inverts the restriction.
    have hinv (h2 : 2 ≤ ζ.1) : endTransferCoeff q (endCutoff q 1) ζ (endRestrictCoeff q ζ (X ζ)) =
        X ζ := by
      rw [endTransferCoeff_endCutoff_of_add_one_le (by linarith),
        ← ContinuousLinearMap.comp_apply (endTransferCoeff q (fun _ ↦ 1) ζ),
        endTransferCoeff_one_comp_endRestrictCoeff, ContinuousLinearMap.id_apply]
    have hk' : M' (positiveEndChart q ζ) (X ζ) =
        -((positiveEndChartLp q).symm (ι₁ σ.1) ζ + translateLp (-(2 * R)) (ι₂ σ.2) ζ) :=
      eq_neg_of_add_eq_zero_left (by rwa [← add_assoc])
    by_cases hζ2 : ζ.1 < -T - -(2 * R)
    · rw [hI₂ hζ2, neg_zero]
      by_cases hζR : ζ.1 ≤ R / 2
      · rw [neckCutoff_two_div_eq_zero hR0 (by linarith), zero_smul]
      · rw [hinv (by linarith), hk', hI₁ (by linarith), hI₂ hζ2, add_zero, neg_zero, smul_zero]
    · rw [neckCutoff_two_div_eq_one hR0.le (by linarith), one_smul, hinv (by linarith), hk',
        hI₁ (by linarith), zero_add]
  have h := StripSobolev.norm_coprod_translate_cutoffL_le hN hG (-(2 * R)) (contDiff_slowCutoff R)
    (fun _ ↦ abs_neckCutoff_le_one _ _) hβ
    ((measurePreserving_add_strip (-(2 * R))).quasiMeasurePreserving.ae hNB) hd hε
    (hGN.mono fun ζ h hζ ↦ (norm_sub_rev _ _).trans_le (h hζ)) hζ
  rwa [neg_neg] at h

/-! ### The kernel of the glued operator -/

/-- An element of the kernel of the stabilized glued operator whose two cut pieces are fixed by the
projections `id - Qᵢ Aᵢ` vanishes, once the errors of the pieces are small compared with `‖Q₁‖`
and `‖Q₂‖`: each piece is then bounded by `‖Qᵢ‖` times its small error, and the pieces control the
element, since the pair-of-pants piece plus the transfer of the cylinder piece is `ξ`. -/
private theorem eq_zero_of_endCut {q : Puncture} {R δ ε d B B' T τ : ℝ} (hR : 4 ≤ R)
    (hTR : 2 * T ≤ R) (hβ : ∀ s, |deriv (fun s ↦ neckCutoff (2 / R) (s - R)) s| ≤ 1)
    (hd : ∀ s, |deriv (fun s ↦ neckCutoff (2 / R) (s - R)) s| ≤ d) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hB0 : 0 ≤ B) (hB'0 : 0 ≤ B') (hτ0 : 0 ≤ τ)
    (hτ : ∀ ζ, ‖endTransferCoeff (V := V) q (endCutoff q 1) ζ‖ ≤ τ)
    {M M' N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    (hM' : MemLp M' ∞ (volume.restrict thricePuncturedSphereReal)) (hN : MemLp N ∞ stripMeasure)
    (hMB : ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M z‖ ≤ B)
    (hNB : ∀ᵐ ζ ∂stripMeasure, ‖N ζ‖ ≤ B')
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    (hcore : ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ)
    (hGN : ∀ᵐ ζ ∂stripMeasure, neckCutoff (2 / R) (ζ.1 - R) ≠ 0 →
      ‖(M' (positiveEndChart q ζ)).comp (endTransferCoeff q (endCutoff q 1) ζ) -
        N (ζ + (-(2 * R), 0))‖ ≤ ε)
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hsmall : ‖Q₁‖ * (δ + d * (3 * B)) + 3 * ((τ + 1) * ‖Q₂‖) * (ε + d * B') < 1)
    {v : ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂)}
    (hv : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        (endGluedStabilizer q ι₁ ι₂ R)) v = 0)
    (h₁ : ((v.1 - farEndTransfer q (cutoffL 2 (contDiff_slowCutoff R)
        (fun _ ↦ abs_neckCutoff_le_one _ _) hβ (endRestrictL q v.1)), v.2.1) :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁) =
      Q₁ ((((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁)
          (v.1 - farEndTransfer q (cutoffL 2 (contDiff_slowCutoff R)
            (fun _ ↦ abs_neckCutoff_le_one _ _) hβ (endRestrictL q v.1)), v.2.1)))
    (h₂ : ((translate 2 (CylinderSobolev.testSection V) (2 * R) (cutoffL 2 (contDiff_slowCutoff R)
        (fun _ ↦ abs_neckCutoff_le_one _ _) hβ (endRestrictL q v.1)), v.2.2) :
          CylinderSobolev.H1 V × S₂) =
      Q₂ ((((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂)
        (translate 2 (CylinderSobolev.testSection V) (2 * R) (cutoffL 2 (contDiff_slowCutoff R)
          (fun _ ↦ abs_neckCutoff_le_one _ _) hβ (endRestrictL q v.1)), v.2.2))) :
    v = 0 := by
  have hv' : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        (endGluedStabilizer q ι₁ ι₂ R)) (v.1, v.2) = 0 := hv
  have e₁ := norm_coprod_endCut_fst_le hR hTR hβ hd hδ hM hM' hMB hι₁ hι₂ hcore hv'
  have e₂ := norm_coprod_endCut_snd_le hR hTR hβ hd hε hM' hN hNB hι₁ hι₂ hGN hv'
  set y := cutoffL 2 (contDiff_slowCutoff R) (fun _ ↦ abs_neckCutoff_le_one _ _) hβ
    (endRestrictL q v.1)
  set p₁ : ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁ :=
    (v.1 - farEndTransfer q y, v.2.1)
  set p₂ : CylinderSobolev.H1 V × S₂ :=
    (translate 2 (CylinderSobolev.testSection V) (2 * R) y, v.2.2)
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd 0)
  -- The pair-of-pants piece plus the transfer of the cylinder piece is `ξ`.
  have hξ : ‖v.1‖ ≤ ‖p₁.1‖ + τ * ‖p₂.1‖ :=
    calc ‖v.1‖ = ‖p₁.1 + farEndTransfer q y‖ := by rw [sub_add_cancel]
      _ ≤ ‖p₁.1‖ + τ * ‖y‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_farEndTransfer_apply_le hτ y) _)
      _ = ‖p₁.1‖ + τ * ‖p₂.1‖ := by rw [LinearIsometryEquiv.norm_map]
  have hvp : ‖v‖ ≤ ‖p₁‖ + (τ + 1) * ‖p₂‖ := by
    have h₁' : ‖p₂‖ ≤ (τ + 1) * ‖p₂‖ := le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    refine norm_prod_le_iff.2 ⟨hξ.trans (add_le_add (norm_fst_le p₁) ?_), norm_prod_le_iff.2
      ⟨(norm_snd_le p₁).trans (le_add_of_nonneg_right (by positivity)),
        ((norm_snd_le p₂).trans h₁').trans (le_add_of_nonneg_left (norm_nonneg _))⟩⟩
    exact (mul_le_mul_of_nonneg_left (norm_fst_le p₂) hτ0).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  -- Each piece is bounded by the right inverse applied to its small error.
  have hp₁ : ‖p₁‖ ≤ ‖Q₁‖ * ((δ + d * (3 * B)) * ‖v.1‖) :=
    ((congrArg norm h₁).trans_le (Q₁.le_opNorm _)).trans
      (mul_le_mul_of_nonneg_left e₁ (norm_nonneg _))
  have hp₂ : ‖p₂‖ ≤ ‖Q₂‖ * ((ε + d * B') * (3 * ‖v.1‖)) :=
    ((congrArg norm h₂).trans_le (Q₂.le_opNorm _)).trans (mul_le_mul_of_nonneg_left
      (e₂.trans (mul_le_mul_of_nonneg_left (norm_endRestrictL_apply_le q v.1) (by positivity)))
      (norm_nonneg _))
  have key : ‖v‖ ≤ (‖Q₁‖ * (δ + d * (3 * B)) + 3 * ((τ + 1) * ‖Q₂‖) * (ε + d * B')) * ‖v‖ :=
    calc ‖v‖ ≤ ‖Q₁‖ * ((δ + d * (3 * B)) * ‖v.1‖) +
          (τ + 1) * (‖Q₂‖ * ((ε + d * B') * (3 * ‖v.1‖))) :=
        hvp.trans (add_le_add hp₁ (mul_le_mul_of_nonneg_left hp₂ (by linarith)))
      _ = (‖Q₁‖ * (δ + d * (3 * B)) + 3 * ((τ + 1) * ‖Q₂‖) * (ε + d * B')) * ‖v.1‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_fst_le v) (by positivity)
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])

/-- **A dimension bound from cutting.** Let `A`, `A₁` and `A₂` be bounded operators, `A₁` and `A₂`
with right inverses `Q₁` and `Q₂` and finite-dimensional kernels, and let `c₁` and `c₂` be bounded
operators cutting the domain of `A` into the domains of `A₁` and `A₂`. If the only element of the
kernel of `A` whose two cut pieces are fixed by the projections `id - Qᵢ Aᵢ` is `0`, then the kernel
of `A` is finite-dimensional, of dimension at most `dim ker A₁ + dim ker A₂`: projecting the cut
pieces to the kernels of `A₁` and `A₂` along the ranges of `Q₁` and `Q₂` is injective on it. -/
private theorem finiteDimensional_and_finrank_ker_le_of_cut {X X₁ X₂ Y Y₁ Y₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (A : X →L[ℝ] Y) (A₁ : X₁ →L[ℝ] Y₁) (A₂ : X₂ →L[ℝ] Y₂) (c₁ : X →L[ℝ] X₁) (c₂ : X →L[ℝ] X₂)
    {Q₁ : Y₁ →L[ℝ] X₁} {Q₂ : Y₂ →L[ℝ] X₂} (hQ₁ : Function.RightInverse Q₁ A₁)
    (hQ₂ : Function.RightInverse Q₂ A₂) [FiniteDimensional ℝ A₁.ker] [FiniteDimensional ℝ A₂.ker]
    (h : ∀ v, A v = 0 → c₁ v = Q₁ (A₁ (c₁ v)) → c₂ v = Q₂ (A₂ (c₂ v)) → v = 0) :
    FiniteDimensional ℝ A.ker ∧ finrank ℝ A.ker ≤ finrank ℝ A₁.ker + finrank ℝ A₂.ker := by
  let Φ : A.ker →ₗ[ℝ] A₁.ker × A₂.ker :=
    (((A₁.projKerOfRightInverse Q₁ hQ₁).comp c₁ : _ →ₗ[ℝ] _) ∘ₗ A.ker.subtype).prod
      (((A₂.projKerOfRightInverse Q₂ hQ₂).comp c₂ : _ →ₗ[ℝ] _) ∘ₗ A.ker.subtype)
  have hinj : Function.Injective Φ := by
    intro x y hxy
    rw [← sub_eq_zero]
    have h0 : Φ (x - y) = 0 := (map_sub Φ x y).trans (by rw [hxy]; exact sub_self (Φ y))
    generalize x - y = w at h0 ⊢
    obtain ⟨v, hv⟩ := w
    have h₁ : c₁ v - Q₁ (A₁ (c₁ v)) = 0 := congrArg (fun y ↦ ((y.1 : A₁.ker) : X₁)) h0
    have h₂ : c₂ v - Q₂ (A₂ (c₂ v)) = 0 := congrArg (fun y ↦ ((y.2 : A₂.ker) : X₂)) h0
    exact Subtype.ext (h v hv (sub_eq_zero.1 h₁) (sub_eq_zero.1 h₂))
  have := Module.Free.of_divisionRing ℝ A₁.ker
  have := Module.Free.of_divisionRing ℝ A₂.ker
  have := isNoetherian_of_isNoetherianRing_of_finite ℝ (A₁.ker × A₂.ker)
  exact ⟨Module.Finite.of_injective Φ hinj,
    (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq Module.finrank_prod⟩

/-- **Cutting is injective on the kernel of the glued operator.** Cutting an element of the kernel
of the stabilized glued operator into the pair-of-pants piece and the cylinder piece and projecting
them to the kernels of the stabilized pieces along the ranges of the right inverses `Q₁` and `Q₂`
is injective once the errors of the pieces are small compared with `‖Q₁‖` and `‖Q₂‖`. So the
kernel of the glued operator is finite-dimensional, of dimension at most `dim E₁ + dim E₂`. -/
private theorem finiteDimensional_and_finrank_ker_endGluing_le_of_small {q : Puncture}
    {R δ ε d B B' T τ : ℝ} (hR : 4 ≤ R)
    (hTR : 2 * T ≤ R) (hβ : ∀ s, |deriv (fun s ↦ neckCutoff (2 / R) (s - R)) s| ≤ 1)
    (hd : ∀ s, |deriv (fun s ↦ neckCutoff (2 / R) (s - R)) s| ≤ d) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hB0 : 0 ≤ B) (hB'0 : 0 ≤ B') (hτ0 : 0 ≤ τ)
    (hτ : ∀ ζ, ‖endTransferCoeff (V := V) q (endCutoff q 1) ζ‖ ≤ τ)
    {M M' N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    (hM' : MemLp M' ∞ (volume.restrict thricePuncturedSphereReal)) (hN : MemLp N ∞ stripMeasure)
    (hMB : ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M z‖ ≤ B)
    (hNB : ∀ᵐ ζ ∂stripMeasure, ‖N ζ‖ ≤ B')
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    (hcore : ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ)
    (hGN : ∀ᵐ ζ ∂stripMeasure, neckCutoff (2 / R) (ζ.1 - R) ≠ 0 →
      ‖(M' (positiveEndChart q ζ)).comp (endTransferCoeff q (endCutoff q 1) ζ) -
        N (ζ + (-(2 * R), 0))‖ ≤ ε)
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (hsmall : ‖Q₁‖ * (δ + d * (3 * B)) + 3 * ((τ + 1) * ‖Q₂‖) * (ε + d * B') < 1) :
    FiniteDimensional ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        (endGluedStabilizer q ι₁ ι₂ R)).ker ∧
    finrank ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        (endGluedStabilizer q ι₁ ι₂ R)).ker ≤
      finrank ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          ι₁).ker +
        finrank ℝ (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
          ι₂).ker := by
  have hzero (v) := eq_zero_of_endCut hR hTR hβ hd hδ hε hB0 hB'0 hτ0 hτ hM hM' hN hMB hNB hι₁ hι₂
    hcore hGN hsmall (v := v)
  -- The cut pieces.
  set y : ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂) →L[ℝ]
      CylinderSobolev.H1 V :=
    (cutoffL 2 (contDiff_slowCutoff R) (fun _ ↦ abs_neckCutoff_le_one _ _) hβ).comp
      ((endRestrictL q).comp (ContinuousLinearMap.fst ℝ _ (S₁ × S₂))) with hydef
  refine finiteDimensional_and_finrank_ker_le_of_cut _ _ _
    ((ContinuousLinearMap.fst ℝ _ _ - (farEndTransfer q).comp y).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
    (((translate 2 (CylinderSobolev.testSection V)
      (2 * R)).toContinuousLinearEquiv.toContinuousLinearMap.comp y).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
    (ContinuousLinearMap.rightInverse_of_comp hQ₁) (ContinuousLinearMap.rightInverse_of_comp hQ₂)
    fun v hv h₁ h₂ ↦ hzero v hv (by simpa [hydef] using h₁) (by simpa [hydef] using h₂)

/-- The choice of `δ`, `ε₀` and of the neck length making the errors of the cut pieces small: with
`δ = 1 / (4 (K₁ + K₂ (τ + 1) + 1))`, `ε₀ = 1 / (8 (K₂ + 1))` and
`R ≥ 8 L (3 K₁ B + K₂ B') + 1`, the combined error is at most `3 / 4`. -/
private theorem cut_arith {K₁ K₂ τ L B B' R δ ε₀ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hτ : 0 ≤ τ)
    (hR : 0 < R) (hδ : δ = 1 / (4 * (K₁ + K₂ * (τ + 1) + 1))) (hε₀ : ε₀ = 1 / (8 * (K₂ + 1)))
    (hRB : 8 * L * (3 * K₁ * B + K₂ * B') + 1 ≤ R) :
    K₁ * (δ + 2 / R * L * (3 * B)) + K₂ * (δ * (τ + 1) + 2 * ε₀ + 2 / R * L * B') < 1 := by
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
  have h₃ : 2 / R * L * (3 * K₁ * B + K₂ * B') ≤ 1 / 4 := by
    rw [show 2 / R * L * (3 * K₁ * B + K₂ * B') = 2 * (L * (3 * K₁ * B + K₂ * B')) / R by ring,
      div_le_iff₀ hR]
    linarith
  have h : K₁ * (δ + 2 / R * L * (3 * B)) + K₂ * (δ * (τ + 1) + 2 * ε₀ + 2 / R * L * B') =
      δ * (K₁ + K₂ * (τ + 1)) + K₂ * (2 * ε₀) + 2 / R * L * (3 * K₁ * B + K₂ * B') := by ring
  rw [h]
  linarith

/-- **The kernel of a cylinder operator glued into an end of a pair-of-pants operator is at most as
large as the kernels of the pieces.** Let `D` be a first-order operator on the pair of pants
`S = ℂ ∖ {0, 1}`, realized from `W^{1,2}_0(S, V)` to `L²(S, W)` through an essentially bounded
coefficient field `M` on the conformal jets of the cylindrical weight, and let `D_N` be a
first-order operator on the cylinder `ℝ × S¹` with an essentially bounded coefficient field `N`.
Suppose that their ends match at the end `q` of `S`: read along the positive end chart `φ'_q`, the
coefficient field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as
`s → -∞`, uniformly in `t`. Let `ι₁ : S₁ → L²(S)` and `ι₂ : S₂ → L²` be bounded linear maps, the
sections `ι₁ σ₁` vanishing beyond the height `T` of the end `q` and the sections `ι₂ σ₂` for
`s < -T`, such that the stabilized operators `A₁ (ξ, σ) = D ξ + ι₁ σ` and `A₂ (ξ, σ) = D_N ξ + ι₂ σ`
have bounded linear right inverses and finite-dimensional kernels `E₁` and `E₂`.

Then there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every first-order operator `D'`
on `S` whose essentially bounded coefficient field `M'` is within `δ` of `M` where the height on
the end `q` is below `R` and, read along `φ'_q`, within `δ` of the translate `N(s - 2R, t)` where
`s ≥ R`, almost everywhere, the kernel `E'` of the stabilized operator
`(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` with the glued stabilizer
`j_R (σ₁, σ₂) = ι₁ σ₁ + (ι₂ σ₂)(· - 2R, ·)` (`TauCeti.Floer.endGluedStabilizer`) is
finite-dimensional, with `dim E' ≤ dim E₁ + dim E₂`. -/
theorem exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le (q : Puncture)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      (endTransferCoeff q (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker] :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp (endTransferCoeff q (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      FiniteDimensional ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          (endGluedStabilizer q ι₁ ι₂ R)).ker ∧
      finrank ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          (endGluedStabilizer q ι₁ ι₂ R)).ker ≤
        finrank ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
            ι₁).ker +
          finrank ℝ
            (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
              ι₂).ker := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨τ, hτ0, hτT⟩ := exists_forall_norm_endTransferCoeff_endCutoff_le (V := V) q
  have hτ := hτT 1 le_rfl
  -- Opaque names for the constants keep the arithmetic away from the operator norms.
  obtain ⟨K₁, hK₁⟩ : ∃ K, K = ‖Q₁‖ := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K, K = 3 * ((τ + 1) * ‖Q₂‖) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = lpNorm M ∞ (volume.restrict thricePuncturedSphereReal) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B, B = lpNorm N ∞ stripMeasure := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := hK₁ ▸ Q₁.opNorm_nonneg
  have hK₂0 : 0 ≤ K₂ := hK₂ ▸ by have := Q₂.opNorm_nonneg; positivity
  have hB0 : 0 ≤ B := hB ▸ lpNorm_nonneg
  have hB'0 : 0 ≤ B' := hB' ▸ lpNorm_nonneg
  have hMB : ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M z‖ ≤ B :=
    hB ▸ ae_le_lpNorm_exponent_top hM
  have hNB : ∀ᵐ ζ ∂stripMeasure, ‖N ζ‖ ≤ B' := hB' ▸ ae_le_lpNorm_exponent_top hN
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (4 * (K₁ + K₂ * (τ + 1) + 1)) := ⟨_, rfl⟩
  obtain ⟨ε₀, hε₀⟩ : ∃ ε : ℝ, ε = 1 / (8 * (K₂ + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ by positivity
  have hε₀0 : 0 < ε₀ := hε₀ ▸ by positivity
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hMG ε₀ hε₀0)
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 hNG ε₀ hε₀0)
  refine ⟨δ, hδ0, max (max 4 (2 * T)) (max (max (2 * T₁) (-T₂))
    (max (2 * L) (8 * L * (3 * K₁ * B + K₂ * B') + 1))), fun R hR M' hM' hcore hend ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  obtain ⟨⟨hR4, hRT⟩, ⟨hRT₁, hRT₂⟩, hRL, hRB⟩ := hR
  have hR0 : 0 < R := by linarith
  have hβ (s : ℝ) : |deriv (fun s ↦ neckCutoff (2 / R) (s - R)) s| ≤ 1 :=
    (abs_deriv_slowCutoff_le hR0 hL s).trans (by rw [div_mul_eq_mul_div, div_le_one hR0]; linarith)
  have hGN := ae_norm_comp_endTransferCoeff_sub_le (M := M) hR4 hRT₁ hRT₂ hδ0.le hτ hT₁ hT₂ hcore
    hend
  refine finiteDimensional_and_finrank_ker_endGluing_le_of_small hR4 hRT hβ
    (abs_deriv_slowCutoff_le hR0 hL) hδ0.le (by positivity) hB0 hB'0 hτ0 hτ hM hM' hN hMB hNB hι₁
    hι₂ hcore hGN hQ₁ hQ₂ ?_
  rw [← hK₁, ← hK₂]
  exact cut_arith hK₁0 hK₂0 hτ0 hR0 hδ hε₀ hRB

end TauCeti.Floer
