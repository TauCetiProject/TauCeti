/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Distribution.TestFunction.Divergence
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton

/-!
# Divergence identities for smooth symmetric slabs

Let `E` be a real inner product space, `e` a unit vector, `ψ : E → E` a vector field (or
`ψ₀ ∈ 𝓓^{n}(Ω, E)` a `C^n` test vector field), and `ℓ : (ℝ ∙ e)ᗮ → ℝ` a smooth signed thickness
profile (`ContDiff ℝ n ℓ` or `ContDiff ℝ 1 ℓ`). The pointwise definitions
(`TauCeti.slabHorizontalAvg`, `TauCeti.slabVerticalHalfDiff`) and pointwise bounds
(`TauCeti.norm_sq_slabHorizontalAvg_add_slabVerticalHalfDiff_sq_le_one_of_norm_le_one`,
`TauCeti.norm_sq_slabHorizontalAvg_add_slabVerticalHalfDiff_sq_le_one`,
`TauCeti.abs_slabVerticalHalfDiff_le`) hold in any real inner product space `E`.

Assuming in addition `FiniteDimensional ℝ E` (with Borel measurability and Lebesgue measure
`volume`), the iterated oriented interval integrals `∫ y, ∫ t in (-(ℓ y / 2))..(ℓ y / 2), ...`
of `tr (Dψ₀)` for `ψ₀ ∈ 𝓓^{1}(Ω, E)` (and of `div ψ₀` for `ψ₀ ∈ 𝓓(Ω, E)`) decompose into a
longitudinal boundary difference and a transverse divergence pairing against the horizontal
boundary average `TauCeti.slabHorizontalAvg e he ψ₀ hℓ ∈ 𝓓^{n}(⊤, (ℝ ∙ e)ᗮ)`. These general
identities hold for any `C¹` signed profile `ℓ : (ℝ ∙ e)ᗮ → ℝ` without a sign assumption on `ℓ`.

## Main definitions

* `TauCeti.slabHorizontalAvg`: the horizontal boundary-average test vector field
  `y ↦ (1 / 2) • (P_eᗮ (ψ₀ (y + (ℓ y / 2) • e)) + P_eᗮ (ψ₀ (y - (ℓ y / 2) • e)))` in
  `𝓓^{n}(⊤, (ℝ ∙ e)ᗮ)` for `ψ₀ ∈ 𝓓^{n}(Ω, E)` and `ContDiff ℝ n ℓ`.
* `TauCeti.slabVerticalHalfDiff`: the vertical boundary half-difference
  `(y, t) ↦ (1 / 2) * (⟪e, ψ (y + (t / 2) • e)⟫ - ⟪e, ψ (y - (t / 2) • e)⟫)`.

## Main results

* `TauCeti.slabHorizontalAvg_apply`, `TauCeti.slabVerticalHalfDiff_apply`: pointwise evaluations of
  `TauCeti.slabHorizontalAvg` and `TauCeti.slabVerticalHalfDiff`.
* `TauCeti.tsupport_slabHorizontalAvg_subset`: the support of `TauCeti.slabHorizontalAvg` is
  contained in the transverse projection of `tsupport ψ₀`.
* `TauCeti.continuous_slabVerticalHalfDiff`: joint continuity on `(ℝ ∙ e)ᗮ × ℝ` of
  `TauCeti.slabVerticalHalfDiff` when `ψ` is continuous.
* `TauCeti.integrable_and_integral_intervalIntegral_horizontal_divergence_eq`: for
  `ψ₀ ∈ 𝓓^{1}(Ω, E)` and `ContDiff ℝ 1 ℓ`, the iterated oriented interval integral of the
  horizontal divergence of `ψ₀` from `-(ℓ y / 2)` to `ℓ y / 2` equals
  `-∫ y, fderiv ℝ ℓ y (slabHorizontalAvg e he ψ₀ hℓ y)`.
* `TauCeti.continuous_and_integrable_slabVerticalHalfDiff`: continuity and integrability of the
  longitudinal boundary half-difference `y ↦ slabVerticalHalfDiff e ψ y (ℓ y)`.
* `TauCeti.integrable_and_integral_intervalIntegral_trace_fderiv_eq` and
  `TauCeti.integrable_and_integral_intervalIntegral_divergenceCLM_eq`: for `ContDiff ℝ 1 ℓ`, the
  iterated oriented interval integral of the divergence of `ψ₀ ∈ 𝓓^{1}(Ω, E)` (respectively of
  `divergenceCLM ψ₀` for `ψ₀ ∈ 𝓓(Ω, E)`) from `-(ℓ y / 2)` to `ℓ y / 2` splits into twice the
  integral of `y ↦ slabVerticalHalfDiff e ψ₀ y (ℓ y)` minus the pairing of `Dℓ` with
  `TauCeti.slabHorizontalAvg`.
* `TauCeti.norm_sq_slabHorizontalAvg_add_slabVerticalHalfDiff_sq_le_one_of_norm_le_one` and
  `TauCeti.norm_sq_slabHorizontalAvg_add_slabVerticalHalfDiff_sq_le_one`: pointwise Pythagorean
  bounds when `‖ψ (y ± (t / 2) • e)‖ ≤ 1`.
* `TauCeti.abs_slabVerticalHalfDiff_le`: pointwise cutoff bound `min 1 (Mψ * |t|)` for
  `slabVerticalHalfDiff e ψ y t` when `‖ψ‖ ≤ 1` and `z ↦ ⟪e, ψ z⟫` is `Mψ`-Lipschitz.
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory Set TestFunction TopologicalSpace
open scoped ContDiff Distributions NNReal RealInnerProductSpace

namespace TauCeti

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}

private theorem isCompact_and_eq_zero_of_notMem_slabBoundary
    (e : E) (he : ‖e‖ = 1) {ψ : E → E} (hψc : HasCompactSupport ψ) (ℓ : (ℝ ∙ e)ᗮ → ℝ) :
    IsCompact (Prod.fst '' ((orthogonalLineEquiv e he).symm '' tsupport ψ)) ∧
      ∀ {y : (ℝ ∙ e)ᗮ}, y ∉ Prod.fst '' ((orthogonalLineEquiv e he).symm '' tsupport ψ) →
        ψ ((y : E) + (ℓ y / 2) • e) = 0 ∧ ψ ((y : E) + (-(ℓ y / 2)) • e) = 0 := by
  obtain ⟨hK, h0⟩ :=
    hψc.isCompact_fst_image_tsupport_orthogonalLineEquiv_symm_and_eq_zero_of_notMem e he
  exact ⟨hK, fun hy => ⟨h0 hy _, h0 hy _⟩⟩

private def slabHorizontalAvgFun (e : E) (ψ : E → E) (ℓ : (ℝ ∙ e)ᗮ → ℝ)
    (y : (ℝ ∙ e)ᗮ) : (ℝ ∙ e)ᗮ :=
  (2 : ℝ)⁻¹ •
    ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ ((y : E) + (ℓ y / 2) • e)) +
      (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ ((y : E) + (-(ℓ y / 2)) • e)))

private theorem support_slabHorizontalAvgFun_subset (e : E) (he : ‖e‖ = 1) {ψ : E → E}
    (hψc : HasCompactSupport ψ) (ℓ : (ℝ ∙ e)ᗮ → ℝ) :
    IsCompact (Prod.fst '' ((orthogonalLineEquiv e he).symm '' tsupport ψ)) ∧
      Function.support (slabHorizontalAvgFun e ψ ℓ) ⊆
        Prod.fst '' ((orthogonalLineEquiv e he).symm '' tsupport ψ) := by
  obtain ⟨hK, h0⟩ := isCompact_and_eq_zero_of_notMem_slabBoundary e he hψc ℓ
  refine ⟨hK, fun y hy => by_contra fun hyK => ?_⟩
  obtain ⟨h1, h2⟩ := h0 hyK
  exact hy (by simp only [slabHorizontalAvgFun, h1, h2, map_zero, add_zero, smul_zero])

/-- The horizontal boundary-average test vector field in `𝓓^{n}(⊤, (ℝ ∙ e)ᗮ)` associated to `ψ₀`
and a `C^n` signed thickness profile `ℓ`. -/
def slabHorizontalAvg (e : E) (he : ‖e‖ = 1) {n : ℕ∞} (ψ₀ : 𝓓^{n}(Ω, E))
    {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : ContDiff ℝ n ℓ) :
    𝓓^{n}((⊤ : Opens (ℝ ∙ e)ᗮ), (ℝ ∙ e)ᗮ) where
  toFun := slabHorizontalAvgFun e ψ₀ ℓ
  contDiff' := by
    have h1 : ContDiff ℝ n (fun y : (ℝ ∙ e)ᗮ =>
        (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((y : E) + (ℓ y / 2) • e))) :=
      (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.contDiff.comp (ψ₀.contDiff.comp
        ((ℝ ∙ e)ᗮ.subtypeL.contDiff.add ((hℓ.div_const 2).smul (contDiff_const (c := e)))))
    have h2 : ContDiff ℝ n (fun y : (ℝ ∙ e)ᗮ =>
        (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((y : E) + (-(ℓ y / 2)) • e))) :=
      (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.contDiff.comp (ψ₀.contDiff.comp
        ((ℝ ∙ e)ᗮ.subtypeL.contDiff.add ((hℓ.div_const 2).neg.smul (contDiff_const (c := e)))))
    exact (h1.add h2).const_smul (2 : ℝ)⁻¹
  hasCompactSupport' :=
    let ⟨hK, hsub⟩ := support_slabHorizontalAvgFun_subset e he ψ₀.hasCompactSupport ℓ
    .of_support_subset_isCompact hK hsub
  tsupport_subset' := subset_univ _

/-- Pointwise evaluation of `TauCeti.slabHorizontalAvg`. -/
@[simp]
theorem slabHorizontalAvg_apply (e : E) (he : ‖e‖ = 1) {n : ℕ∞} (ψ₀ : 𝓓^{n}(Ω, E))
    {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : ContDiff ℝ n ℓ) (y : (ℝ ∙ e)ᗮ) :
    slabHorizontalAvg e he ψ₀ hℓ y = (2 : ℝ)⁻¹ •
      ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((y : E) + (ℓ y / 2) • e)) +
        (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((y : E) + (-(ℓ y / 2)) • e))) := (rfl)

/-- The vertical boundary half-difference `(1 / 2) * (⟪e, ψ (y + (t / 2) • e)⟫ -
⟪e, ψ (y - (t / 2) • e)⟫)` at transverse basepoint `y` and thickness `t`. -/
def slabVerticalHalfDiff (e : E) (ψ : E → E) (y : (ℝ ∙ e)ᗮ) (t : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * (⟪e, ψ ((y : E) + (t / 2) • e)⟫ - ⟪e, ψ ((y : E) + (-(t / 2)) • e)⟫)

/-- Pointwise evaluation of `TauCeti.slabVerticalHalfDiff`. -/
@[simp]
theorem slabVerticalHalfDiff_apply (e : E) (ψ : E → E) (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    slabVerticalHalfDiff e ψ y t =
      (2 : ℝ)⁻¹ * (⟪e, ψ ((y : E) + (t / 2) • e)⟫ -
        ⟪e, ψ ((y : E) + (-(t / 2)) • e)⟫) := (rfl)

/-- Joint continuity on `(ℝ ∙ e)ᗮ × ℝ` of the vertical boundary half-difference
`TauCeti.slabVerticalHalfDiff` for a continuous vector field `ψ`. -/
theorem continuous_slabVerticalHalfDiff (e : E) {ψ : E → E} (hψ : Continuous ψ) :
    Continuous (Function.uncurry (slabVerticalHalfDiff e ψ)) := by
  have hpos : Continuous fun p : (ℝ ∙ e)ᗮ × ℝ => ⟪e, ψ ((p.1 : E) + (p.2 / 2) • e)⟫ :=
    (innerSL ℝ e).continuous.comp (hψ.comp
      (((ℝ ∙ e)ᗮ.subtypeL.continuous.comp continuous_fst).add
        ((continuous_snd.div_const 2).smul continuous_const)))
  have hneg : Continuous fun p : (ℝ ∙ e)ᗮ × ℝ => ⟪e, ψ ((p.1 : E) + (-(p.2 / 2)) • e)⟫ :=
    (innerSL ℝ e).continuous.comp (hψ.comp
      (((ℝ ∙ e)ᗮ.subtypeL.continuous.comp continuous_fst).add
        ((continuous_snd.div_const 2).neg.smul continuous_const)))
  exact continuous_const.mul (hpos.sub hneg)

/-- The topological support of `TauCeti.slabHorizontalAvg` is contained in the transverse
projection of `tsupport ψ₀` under `TauCeti.orthogonalLineEquiv e he`. -/
theorem tsupport_slabHorizontalAvg_subset (e : E) (he : ‖e‖ = 1) {n : ℕ∞} (ψ₀ : 𝓓^{n}(Ω, E))
    {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : ContDiff ℝ n ℓ) :
    tsupport (slabHorizontalAvg e he ψ₀ hℓ) ⊆
      Prod.fst '' ((orthogonalLineEquiv e he).symm '' tsupport ψ₀) :=
  let ⟨hK, hsub⟩ := support_slabHorizontalAvgFun_subset e he ψ₀.hasCompactSupport ℓ
  closure_minimal hsub hK.isClosed

/-- Pointwise Pythagorean bound for the horizontal boundary average and vertical boundary
half-difference of an arbitrary vector field `ψ : E → E` satisfying `‖ψ (y ± (t / 2) • e)‖ ≤ 1`
at the two boundary points. -/
theorem norm_sq_slabHorizontalAvg_add_slabVerticalHalfDiff_sq_le_one_of_norm_le_one
    (e : E) (he : ‖e‖ = 1) {ψ : E → E} {y : (ℝ ∙ e)ᗮ} {t : ℝ}
    (hpos : ‖ψ ((y : E) + (t / 2) • e)‖ ≤ 1) (hneg : ‖ψ ((y : E) + (-(t / 2)) • e)‖ ≤ 1) :
    ‖(2 : ℝ)⁻¹ •
        ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ ((y : E) + (t / 2) • e)) +
          (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ ((y : E) + (-(t / 2)) • e)))‖ ^ 2 +
      slabVerticalHalfDiff e ψ y t ^ 2 ≤ 1 := by
  rw [slabVerticalHalfDiff_apply]
  set x1 := (y : E) + (t / 2) • e
  set x2 := (y : E) + (-(t / 2)) • e
  set u1 := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ x1)
  set u2 := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ x2)
  set v1 := ⟪e, ψ x1⟫
  set v2 := ⟪e, ψ x2⟫
  have hn1 : ‖(u1 : E) + v1 • e‖ ≤ 1 := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, add_comm,
      inner_smul_add_starProjection_eq ℝ he]
    exact hpos
  have hn2 : ‖(u2 : E) + (-v2) • e‖ ≤ 1 := by
    have hsq : ‖(u2 : E) + (-v2) • e‖ ^ 2 ≤ 1 := by
      rw [norm_add_smul_sq e he, neg_sq, ← norm_add_smul_sq e he,
        Submodule.coe_orthogonalProjectionOnto_apply, add_comm,
        inner_smul_add_starProjection_eq ℝ he]
      exact pow_le_one₀ (norm_nonneg _) hneg
    nlinarith [norm_nonneg ((u2 : E) + (-v2) • e)]
  set z : E := (((2 : ℝ)⁻¹ • (u1 + u2) : (ℝ ∙ e)ᗮ) : E) + ((2 : ℝ)⁻¹ * (v1 - v2)) • e
  have hz_eq : z = (2 : ℝ)⁻¹ • (((u1 : E) + v1 • e) + ((u2 : E) + (-v2) • e)) := by
    simp only [z, Submodule.coe_smul_of_tower, Submodule.coe_add]; module
  have hz1 : ‖z‖ ≤ 1 := by
    rw [hz_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [norm_add_le ((u1 : E) + v1 • e) ((u2 : E) + (-v2) • e)]
  rw [← norm_add_smul_sq e he]
  exact pow_le_one₀ (norm_nonneg z) hz1

/-- Pointwise Pythagorean bound for the horizontal average `TauCeti.slabHorizontalAvg` and vertical
half-difference `TauCeti.slabVerticalHalfDiff` of `ψ₀` with `‖ψ₀‖ ≤ 1` on the boundary of a smooth
symmetric slab. -/
theorem norm_sq_slabHorizontalAvg_add_slabVerticalHalfDiff_sq_le_one (e : E) (he : ‖e‖ = 1)
    {n : ℕ∞} (ψ₀ : 𝓓^{n}(Ω, E)) (hψ1 : ∀ x, ‖ψ₀ x‖ ≤ 1) {ℓ : (ℝ ∙ e)ᗮ → ℝ}
    (hℓ : ContDiff ℝ n ℓ) (y : (ℝ ∙ e)ᗮ) :
    ‖slabHorizontalAvg e he ψ₀ hℓ y‖ ^ 2 + slabVerticalHalfDiff e ψ₀ y (ℓ y) ^ 2 ≤ 1 :=
  norm_sq_slabHorizontalAvg_add_slabVerticalHalfDiff_sq_le_one_of_norm_le_one e he
    (hψ1 _) (hψ1 _)

/-- Pointwise bound `|slabVerticalHalfDiff e ψ y t| ≤ min 1 (Mψ * |t|)` for the vertical boundary
half-difference of a vector field `ψ : E → E` with `‖ψ‖ ≤ 1` and `z ↦ ⟪e, ψ z⟫`
`Mψ`-Lipschitz. -/
theorem abs_slabVerticalHalfDiff_le (e : E) (he : ‖e‖ = 1) {ψ : E → E}
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) {Mψ : ℝ≥0} (hMψ : LipschitzWith Mψ (fun z : E => ⟪e, ψ z⟫))
    (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
    |slabVerticalHalfDiff e ψ y t| ≤ min 1 ((Mψ : ℝ) * |t|) := by
  rw [slabVerticalHalfDiff_apply]
  set f : E → ℝ := fun z => ⟪e, ψ z⟫
  have hlip : |f ((y : E) + (t / 2) • e) - f ((y : E) + (-(t / 2)) • e)| ≤ (Mψ : ℝ) * |t| := by
    have hd := hMψ.dist_le_mul ((y : E) + (t / 2) • e) ((y : E) + (-(t / 2)) • e)
    have hdiff : ((y : E) + (t / 2) • e) - ((y : E) + (-(t / 2)) • e) = t • e := by
      simp only [neg_smul]; module
    rwa [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, he, mul_one,
      Real.norm_eq_abs] at hd
  have h1 : |(2 : ℝ)⁻¹ * (f ((y : E) + (t / 2) • e) - f ((y : E) + (-(t / 2)) • e))| ≤ 1 := by
    have ha (x : E) : |f x| ≤ 1 :=
      (abs_real_inner_le_norm e (ψ x)).trans (by rw [he, one_mul]; exact hψ1 x)
    rw [abs_mul, abs_of_pos (by positivity)]
    linarith [abs_sub (f ((y : E) + (t / 2) • e)) (f ((y : E) + (-(t / 2)) • e)),
      ha ((y : E) + (t / 2) • e), ha ((y : E) + (-(t / 2)) • e)]
  have h2 : |(2 : ℝ)⁻¹ * (f ((y : E) + (t / 2) • e) - f ((y : E) + (-(t / 2)) • e))| ≤
      (Mψ : ℝ) * |t| := by
    rw [abs_mul, abs_of_pos (by positivity)]
    linarith [mul_nonneg Mψ.coe_nonneg (abs_nonneg t)]
  exact le_min h1 h2

private def slabTransverseField (e : E) {n : ℕ∞} (ψ₀ : 𝓓^{n}(Ω, E))
    (y : (ℝ ∙ e)ᗮ) (t : ℝ) : (ℝ ∙ e)ᗮ :=
  (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((y : E) + t • e))

private theorem contDiff_slabTransverseField (e : E) {n : ℕ∞} (ψ₀ : 𝓓^{n}(Ω, E)) :
    ContDiff ℝ n (Function.uncurry (slabTransverseField e ψ₀)) :=
  (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.contDiff.comp (ψ₀.contDiff.comp
    (((ℝ ∙ e)ᗮ.subtypeL.contDiff.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)))

end

section Integral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise trace of the Fréchet derivative of the symmetric transverse primitive
`y ↦ ∫ t in (-(ℓ y / 2))..(ℓ y / 2), slabTransverseField e ψ₀ y t`. -/
private theorem trace_fderiv_slabTransverseIntegral (e : E) (he : ‖e‖ = 1)
    (ψ₀ : 𝓓^{1}(Ω, E)) {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : ContDiff ℝ 1 ℓ) (y : (ℝ ∙ e)ᗮ) :
    LinearMap.trace ℝ (ℝ ∙ e)ᗮ
        (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ =>
          ∫ t in (-(ℓ z / 2))..(ℓ z / 2), slabTransverseField e ψ₀ z t) y :
          (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ) =
      (∫ t in (-(ℓ y / 2))..(ℓ y / 2),
        LinearMap.trace ℝ (ℝ ∙ e)ᗮ
          (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ => slabTransverseField e ψ₀ z t) y :
            (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ)) +
      fderiv ℝ ℓ y (slabHorizontalAvg e he ψ₀ hℓ y) := by
  let A := slabTransverseField e ψ₀
  have hA : ContDiff ℝ 1 (Function.uncurry A) := contDiff_slabTransverseField e ψ₀
  let a : (ℝ ∙ e)ᗮ → ℝ := fun z => ℓ z / 2
  have ha_fd : HasFDerivAt a ((2 : ℝ)⁻¹ • fderiv ℝ ℓ y) y := by
    simpa only [a, div_eq_inv_mul] using (hℓ.differentiable one_ne_zero y).hasFDerivAt.const_mul _
  have ha_neg : HasFDerivAt (fun z => -a z) (-((2 : ℝ)⁻¹ • fderiv ℝ ℓ y)) y := ha_fd.neg
  have hA_diff (x : (ℝ ∙ e)ᗮ) (t : ℝ) : DifferentiableAt ℝ (fun z => A z t) x :=
    (hA.comp (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable one_ne_zero x
  have hA_swap : ContDiff ℝ 1 (fun p : ℝ × (ℝ ∙ e)ᗮ => A p.2 p.1) :=
    hA.comp (contDiff_snd.prodMk contDiff_fst)
  have hf'c : Continuous (Function.uncurry fun x t => fderiv ℝ (fun z => A z t) x) :=
    (continuous_fderiv_slice_right (f := fun t z => A z t) hA_swap).comp continuous_swap
  have hW_fd := (intervalIntegral.hasFDerivAt_parametric_intervalIntegral_comp hA.continuous
    (fun x t => (hA_diff x t).hasFDerivAt) hf'c ha_neg ha_fd).fderiv
  have hbdry : ((2 : ℝ)⁻¹ • fderiv ℝ ℓ y).smulRight (A y (a y)) -
      (-((2 : ℝ)⁻¹ • fderiv ℝ ℓ y)).smulRight (A y (-a y)) =
      (fderiv ℝ ℓ y).smulRight (slabHorizontalAvg e he ψ₀ hℓ y) := by
    ext v
    have havg : slabHorizontalAvg e he ψ₀ hℓ y = (2 : ℝ)⁻¹ • (A y (a y) + A y (-a y)) := by
      simp only [slabHorizontalAvg_apply, A, a, slabTransverseField]
    simp only [sub_apply, smulRight_apply, neg_apply, smul_apply, havg, smul_eq_mul, smul_add,
      neg_smul, sub_neg_eq_add, mul_smul]
    simp_rw [smul_comm (2 : ℝ)⁻¹ (fderiv ℝ ℓ y v)]
  have hGy : Continuous fun t : ℝ => fderiv ℝ (fun z => A z t) y :=
    hf'c.comp (continuous_const.prodMk continuous_id)
  have htr : LinearMap.trace ℝ (ℝ ∙ e)ᗮ
      ((∫ t in (-(ℓ y / 2))..(ℓ y / 2), fderiv ℝ (fun z => A z t) y :
          (ℝ ∙ e)ᗮ →L[ℝ] (ℝ ∙ e)ᗮ) :
        (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ) =
      ∫ t in (-(ℓ y / 2))..(ℓ y / 2),
        LinearMap.trace ℝ (ℝ ∙ e)ᗮ
          (fderiv ℝ (fun z => A z t) y : (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ) := by
    rw [← traceCLM_apply]
    simp_rw [← traceCLM_apply]
    exact ((traceCLM ℝ (ℝ ∙ e)ᗮ).intervalIntegral_comp_comm (𝕜 := ℝ)
      (Continuous.intervalIntegrable (μ := volume) (E := (ℝ ∙ e)ᗮ →L[ℝ] (ℝ ∙ e)ᗮ) hGy _ _)).symm
  simp only [a, A] at hW_fd hbdry htr
  rw [hW_fd, hbdry, ContinuousLinearMap.toLinearMap_add, map_add, htr,
    ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]
  simp only [ContinuousLinearMap.coe_coe]

/-- For any `C¹` signed thickness profile `ℓ : (ℝ ∙ e)ᗮ → ℝ` and `ψ₀ ∈ 𝓓^{1}(Ω, E)`, the iterated
oriented interval integral `∫ y, ∫ t in (-(ℓ y / 2))..(ℓ y / 2), ...` of the horizontal divergence
of `ψ₀` equals `-∫ y, Dℓ(y) (slabHorizontalAvg e he ψ₀ hℓ y)` and is `y`-integrable. -/
theorem integrable_and_integral_intervalIntegral_horizontal_divergence_eq (e : E) (he : ‖e‖ = 1)
    (ψ₀ : 𝓓^{1}(Ω, E)) {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : ContDiff ℝ 1 ℓ) :
    Integrable (fun y : (ℝ ∙ e)ᗮ => ∫ t in (-(ℓ y / 2))..(ℓ y / 2),
        LinearMap.trace ℝ (ℝ ∙ e)ᗮ
          (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ =>
            (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((z : E) + t • e))) y :
            (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ)) volume ∧
      (∫ y : (ℝ ∙ e)ᗮ, ∫ t in (-(ℓ y / 2))..(ℓ y / 2),
          LinearMap.trace ℝ (ℝ ∙ e)ᗮ
            (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ =>
              (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((z : E) + t • e))) y :
              (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ)) =
        -∫ y : (ℝ ∙ e)ᗮ, fderiv ℝ ℓ y (slabHorizontalAvg e he ψ₀ hℓ y) := by
  let A := slabTransverseField e ψ₀
  have hA : ContDiff ℝ 1 (Function.uncurry A) := contDiff_slabTransverseField e ψ₀
  let a : (ℝ ∙ e)ᗮ → ℝ := fun y => ℓ y / 2
  have ha : ContDiff ℝ 1 a := hℓ.div_const 2
  let W : (ℝ ∙ e)ᗮ → (ℝ ∙ e)ᗮ := fun y => ∫ t in (-(ℓ y / 2))..(ℓ y / 2), A y t
  have hW : ContDiff ℝ 1 W :=
    intervalIntegral.contDiff_parametric_intervalIntegral_comp hA ha.neg ha
  obtain ⟨hK, hψ0⟩ :=
    ψ₀.hasCompactSupport.isCompact_fst_image_tsupport_orthogonalLineEquiv_symm_and_eq_zero_of_notMem
      e he
  have hWc : HasCompactSupport W := .of_support_subset_isCompact hK fun y hy => by
    by_contra hyK
    have hW0 : W y = 0 := by
      simp only [W, A, slabTransverseField, fun t => hψ0 hyK t, map_zero,
        intervalIntegral.integral_zero]
    exact hy hW0
  -- The ambient trace of `DW` integrates to zero by compact support.
  obtain ⟨hW_tr_int, hW0⟩ := integrable_and_integral_trace_fderiv_eq_zero (μ := volume) hW hWc
  -- Subtract the boundary pairing to express the horizontal divergence via `W` and
  -- `slabHorizontalAvg`.
  have hpair_cont :
      Continuous (fun y : (ℝ ∙ e)ᗮ => fderiv ℝ ℓ y (slabHorizontalAvg e he ψ₀ hℓ y)) :=
    (hℓ.continuous_fderiv one_ne_zero).clm_apply (slabHorizontalAvg e he ψ₀ hℓ).continuous
  have hpair_cs :
      HasCompactSupport (fun y : (ℝ ∙ e)ᗮ => fderiv ℝ ℓ y (slabHorizontalAvg e he ψ₀ hℓ y)) :=
    .of_support_subset_isCompact hK fun y hy => by
      by_contra hyK
      have hsub := tsupport_slabHorizontalAvg_subset e he ψ₀ hℓ
      have hy0 : slabHorizontalAvg e he ψ₀ hℓ y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem => hyK (hsub hmem)
      exact hy (by simp [hy0])
  have hpair_int : Integrable (fun y : (ℝ ∙ e)ᗮ => fderiv ℝ ℓ y (slabHorizontalAvg e he ψ₀ hℓ y))
      volume := hpair_cont.integrable_of_hasCompactSupport hpair_cs
  have heq_sub (y : (ℝ ∙ e)ᗮ) :
      (∫ t in (-(ℓ y / 2))..(ℓ y / 2),
        LinearMap.trace ℝ (ℝ ∙ e)ᗮ
          (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ =>
            (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((z : E) + t • e))) y :
            (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ)) =
        LinearMap.trace ℝ (ℝ ∙ e)ᗮ (fderiv ℝ W y : (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ) -
          fderiv ℝ ℓ y (slabHorizontalAvg e he ψ₀ hℓ y) :=
    eq_sub_of_add_eq (trace_fderiv_slabTransverseIntegral e he ψ₀ hℓ y).symm
  refine ⟨(hW_tr_int.sub hpair_int).congr (.of_forall fun y => (heq_sub y).symm), ?_⟩
  rw [integral_congr_ae (.of_forall heq_sub), integral_sub hW_tr_int hpair_int, hW0, zero_sub]

/-- Continuity and integrability of the longitudinal boundary half-difference `slabVerticalHalfDiff`
at `ℓ y` for a continuous compactly supported vector field `ψ` and a continuous signed thickness
profile `ℓ`. -/
theorem continuous_and_integrable_slabVerticalHalfDiff (e : E) (he : ‖e‖ = 1)
    {ψ : E → E} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : Continuous ℓ) :
    Continuous (fun y : (ℝ ∙ e)ᗮ => slabVerticalHalfDiff e ψ y (ℓ y)) ∧
      Integrable (fun y : (ℝ ∙ e)ᗮ => slabVerticalHalfDiff e ψ y (ℓ y)) volume := by
  have hdc : Continuous fun y : (ℝ ∙ e)ᗮ => slabVerticalHalfDiff e ψ y (ℓ y) :=
    (continuous_slabVerticalHalfDiff e hψ).comp (continuous_id.prodMk hℓ)
  obtain ⟨hK, h0⟩ := isCompact_and_eq_zero_of_notMem_slabBoundary e he hψc ℓ
  refine ⟨hdc, hdc.integrable_of_hasCompactSupport (.of_support_subset_isCompact hK fun y hy => ?_)⟩
  by_contra hyK
  obtain ⟨h1, h2⟩ := h0 hyK
  exact hy (by simp only [slabVerticalHalfDiff_apply, h1, h2, inner_zero_right, sub_self, mul_zero])

/-- For any `C¹` signed thickness profile `ℓ : (ℝ ∙ e)ᗮ → ℝ` and `ψ₀ ∈ 𝓓^{1}(Ω, E)`, the iterated
oriented interval integral `∫ y, ∫ t in (-(ℓ y / 2))..(ℓ y / 2), tr (Dψ₀ ((y : E) + t • e))`
splits into twice the integral of `TauCeti.slabVerticalHalfDiff` minus the pairing of `Dℓ` with the
transverse boundary average `TauCeti.slabHorizontalAvg`. -/
theorem integrable_and_integral_intervalIntegral_trace_fderiv_eq (e : E) (he : ‖e‖ = 1)
    (ψ₀ : 𝓓^{1}(Ω, E)) {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : ContDiff ℝ 1 ℓ) :
    Integrable (fun y : (ℝ ∙ e)ᗮ =>
        ∫ t in (-(ℓ y / 2))..(ℓ y / 2),
          LinearMap.trace ℝ E (fderiv ℝ (ψ₀ : E → E) ((y : E) + t • e) : E →ₗ[ℝ] E)) volume ∧
      (∫ y : (ℝ ∙ e)ᗮ, ∫ t in (-(ℓ y / 2))..(ℓ y / 2),
          LinearMap.trace ℝ E (fderiv ℝ (ψ₀ : E → E) ((y : E) + t • e) : E →ₗ[ℝ] E)) =
        2 * (∫ y : (ℝ ∙ e)ᗮ, slabVerticalHalfDiff e ψ₀ y (ℓ y)) -
        ∫ y : (ℝ ∙ e)ᗮ, fderiv ℝ ℓ y (slabHorizontalAvg e he ψ₀ hℓ y) := by
  obtain ⟨hi1, heq1⟩ := integrable_and_integral_intervalIntegral_horizontal_divergence_eq e he ψ₀ hℓ
  obtain ⟨-, hdi⟩ :=
    continuous_and_integrable_slabVerticalHalfDiff e he ψ₀.continuous ψ₀.hasCompactSupport
      hℓ.continuous
  have hline (y : (ℝ ∙ e)ᗮ) :
      (∫ t in (-(ℓ y / 2))..(ℓ y / 2),
          LinearMap.trace ℝ E (fderiv ℝ (ψ₀ : E → E) ((y : E) + t • e) : E →ₗ[ℝ] E)) =
        (∫ t in (-(ℓ y / 2))..(ℓ y / 2), LinearMap.trace ℝ (ℝ ∙ e)ᗮ
          (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ =>
            (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((z : E) + t • e))) y :
            (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ)) +
        2 * slabVerticalHalfDiff e ψ₀ y (ℓ y) := by
    have hg : ContDiff ℝ 1 (fun s : ℝ => ⟪e, ψ₀ ((y : E) + s • e)⟫) :=
      (innerSL ℝ e).contDiff.comp (ψ₀.contDiff.comp
        (contDiff_const.add (contDiff_id.smul contDiff_const)))
    have htr (t : ℝ) :=
      trace_fderiv_orthogonalLine_eq e he
        (ψ₀.contDiff.differentiable one_ne_zero ((y : E) + t • e))
    have hi_div : IntervalIntegrable
        (fun t => LinearMap.trace ℝ E (fderiv ℝ (ψ₀ : E → E) ((y : E) + t • e) : E →ₗ[ℝ] E))
        volume (-(ℓ y / 2)) (ℓ y / 2) := by
      simp_rw [← traceCLM_apply]
      exact ((traceCLM ℝ E).continuous.comp ((ψ₀.contDiff.continuous_fderiv one_ne_zero).comp
        (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable _ _
    have hi_v : IntervalIntegrable (deriv fun s : ℝ => ⟪e, ψ₀ ((y : E) + s • e)⟫) volume
        (-(ℓ y / 2)) (ℓ y / 2) :=
      (hg.continuous_deriv le_rfl).intervalIntegrable _ _
    have hi_h : IntervalIntegrable (fun t => LinearMap.trace ℝ (ℝ ∙ e)ᗮ
        (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ =>
          (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (ψ₀ ((z : E) + t • e))) y :
          (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ))
        volume (-(ℓ y / 2)) (ℓ y / 2) := by
      convert hi_div.sub hi_v using 1
      ext t; linarith [htr t]
    simp_rw [htr]
    rw [intervalIntegral.integral_add hi_h hi_v,
      intervalIntegral.integral_deriv_eq_sub (fun s _ => hg.differentiable one_ne_zero s) hi_v,
      slabVerticalHalfDiff_apply]
    ring
  refine ⟨(hi1.add (hdi.const_mul 2)).congr (.of_forall fun y => (hline y).symm), ?_⟩
  simp_rw [hline]
  rw [integral_add hi1 (hdi.const_mul 2), heq1, integral_const_mul]
  ring

/-- For any `C¹` signed thickness profile `ℓ : (ℝ ∙ e)ᗮ → ℝ`, the iterated oriented interval
integral `∫ y, ∫ t in (-(ℓ y / 2))..(ℓ y / 2), divergenceCLM ψ₀ ((y : E) + t • e)` splits into
twice the integral of `TauCeti.slabVerticalHalfDiff` minus the pairing of `Dℓ` with the transverse
boundary average `TauCeti.slabHorizontalAvg`. -/
theorem integrable_and_integral_intervalIntegral_divergenceCLM_eq (e : E) (he : ‖e‖ = 1)
    (ψ₀ : 𝓓(Ω, E)) {ℓ : (ℝ ∙ e)ᗮ → ℝ} (hℓ : ContDiff ℝ 1 ℓ) :
    Integrable (fun y : (ℝ ∙ e)ᗮ =>
        ∫ t in (-(ℓ y / 2))..(ℓ y / 2), divergenceCLM ψ₀ ((y : E) + t • e)) volume ∧
      (∫ y : (ℝ ∙ e)ᗮ, ∫ t in (-(ℓ y / 2))..(ℓ y / 2), divergenceCLM ψ₀ ((y : E) + t • e)) =
        2 * (∫ y : (ℝ ∙ e)ᗮ, slabVerticalHalfDiff e ψ₀ y (ℓ y)) -
        ∫ y : (ℝ ∙ e)ᗮ, fderiv ℝ ℓ y
          (slabHorizontalAvg e he (monoCLM ℝ ψ₀ : 𝓓^{1}(Ω, E)) hℓ y) := by
  have h := integrable_and_integral_intervalIntegral_trace_fderiv_eq e he
    (monoCLM ℝ ψ₀ : 𝓓^{1}(Ω, E)) hℓ
  have hcoe : ⇑(monoCLM ℝ ψ₀ : 𝓓^{1}(Ω, E)) = ψ₀ :=
    coe_monoCLM_of_le (by simp) le_rfl ψ₀
  simpa only [divergenceCLM_apply, hcoe, slabVerticalHalfDiff_apply] using h

end Integral

end TauCeti
