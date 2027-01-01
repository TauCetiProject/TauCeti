/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.PowerBound
-- Continuity of preimage measures is used only in the proof of
-- `MeasureTheory.Measure.tendsto_addHaar_ball_symmDiff_ball`.
import Mathlib.MeasureTheory.Measure.ContinuousPreimage

/-!
# Haar measure under dilations and affine maps

The dimension root of outer volume scales by the absolute value of a real dilation
in a positive-dimensional real inner product space. The identity applies to arbitrary
sets and infinite outer volumes, and supplies the scaling law for volume inequalities.

An affine map of a finite-dimensional real normed space multiplies every additive Haar measure
by the absolute value of the determinant of its linear part
(`MeasureTheory.Measure.addHaar_image_affineMap`, and
`MeasureTheory.Measure.addHaar_image_affineEquiv` for affine equivalences), the affine form of
Mathlib's `MeasureTheory.Measure.addHaar_image_linearMap`. Hence the absolute value of that
determinant is the ratio of the measure of a set to the measure of its preimage, when the latter
is positive and finite
(`MeasureTheory.Measure.abs_det_linear_eq_measureReal_div_measureReal_preimage`), and an affine map
which preserves the measure of one set of positive finite measure has a linear part of determinant
`±1` (`AffineMap.abs_det_linear_eq_one_of_addHaar_image_eq`). The affine
dilation `y ↦ x + r • y`, `r ≠ 0`, is quasi-measure-preserving for every additive Haar
measure (`MeasureTheory.Measure.quasiMeasurePreserving_add_smul`, and
`MeasureTheory.Measure.quasiMeasurePreserving_sub_smul` for `y ↦ x - r • y`), and it scales
measures by the
inverse dimension power of `|r|` (`MeasureTheory.Measure.addHaar_preimage_add_smul`,
`MeasureTheory.Measure.ofReal_abs_pow_mul_addHaar_preimage_add_smul`), in particular the measure
of the part of a set in a ball or closed ball
(`MeasureTheory.Measure.addHaar_preimage_add_smul_inter_ball'`,
`MeasureTheory.Measure.addHaar_preimage_add_smul_inter_ball`,
`MeasureTheory.Measure.addHaar_preimage_add_smul_inter_closedBall`) and the corresponding
equivalences for rescaling lower volume bounds
(`MeasureTheory.Measure.le_mul_addHaar_preimage_add_smul_iff`,
`MeasureTheory.Measure.le_mul_addHaar_preimage_add_smul_inter_ball_iff`). Since a nonzero
dilation is quasi-measure-preserving, precomposition with it keeps a function almost everywhere
strongly measurable (`MeasureTheory.AEStronglyMeasurable.comp_smul`).

`MeasureTheory.Measure.addHaar_preimage_comp_sub_right_ball` gives the corresponding
translation-and-scaling formula for preimages of balls under linear maps.

A linear map into a finite-dimensional real normed space that is not surjective has almost every
fibre empty for every additive Haar measure on the codomain
(`LinearMap.ae_preimage_singleton_eq_empty`), since its range is a strict subspace. Likewise an
affine map sends a set whose vector span has dimension less than that of the codomain into a proper
affine subspace, so to a null set
(`MeasureTheory.Measure.addHaar_image_eq_zero_of_finrank_vectorSpan_lt`).

For an invertible real square matrix `A` and nonnegative bounds `a i`, the region
`{x | ∀ i, |(A *ᵥ x) i| ≤ a i}` cut out by the linear forms of `A` has volume
`2 ^ n * (∏ i, a i) / |det A|`, where `n` is the size of `A`
(`Matrix.volume_setOf_forall_abs_mulVec_le`). It is the preimage of a coordinate box under `A`;
this is the volume computation behind Minkowski's linear forms theorem. A real matrix
of determinant `±1` preserves every additive Haar measure
(`Matrix.measurePreserving_mulVecLin_iff_abs_det_eq_one`), in particular an orthogonal one
(`Matrix.measurePreserving_mulVecLin_of_mem_orthogonalGroup`).

An invertible complex matrix `u` rescales additive Haar measure on `ι → ℂ` by `‖u.det‖⁻²`
under pushforward (`TauCeti.map_mulVec_addHaar_eq_smul`). The corresponding change of
variables for nonnegative integrals is `TauCeti.lintegral_eq_norm_det_sq_mul_lintegral_mulVec`.
These formulas adapt the change of variables in grh-lean,
`src/Lib/General/Analysis/GaussianIntegral.lean`. If `‖u.det‖ = 1` and `f` is
measurable, then `(v, w) ↦ (u v + c, w + f v)` preserves the product of an additive Haar measure and
a right-invariant measure (`TauCeti.measurePreserving_mulVec_add_prod_add`).

More generally than these matrix formulas, a complex-linear map `L` of a finite-dimensional
complex normed space multiplies every additive Haar measure by `|det L|²`
(`MeasureTheory.Measure.addHaar_image_complexLinearMap`),
and if `det L ≠ 0` the pushforward of the measure under `L` is `|det L|⁻²` times the measure
(`MeasureTheory.Measure.map_complexLinearMap_addHaar_eq_smul_addHaar`).

An additive Haar measure on an `n`-dimensional real normed space has the power bound
`μ (closedBall x r) ≤ μ (ball 0 1) * r ^ n` on closed balls of every radius
(`MeasureTheory.Measure.addHaar_closedBall_le_mul_rpow`), in the form taken by the results on
measures with a power bound on closed balls in `TauCeti.MeasureTheory.Measure.PowerBound`. For
`r > 0` it is also stated with `r ^ n` inside `ENNReal.ofReal`
(`MeasureTheory.Measure.addHaar_closedBall_le_mul_ofReal_rpow`), the growth hypothesis of the
estimates for standard kernels. In particular the closure of a set has additive Haar measure at
most the measure of the unit ball times the dimension power of its diameter
(`MeasureTheory.Measure.addHaar_closure_le_mul_ediam_pow`).

In a nontrivial finite-dimensional real normed space, the additive Haar measure of the ball of
radius `r` about any point tends to `∞` as `r → ∞`
(`MeasureTheory.Measure.tendsto_addHaar_ball_atTop`). At a fixed radius, in any proper normed
additive group, the ball moves little in measure under small translations:
`μ (B(h, r) ∆ B(0, r)) → 0` as `h → 0` (`MeasureTheory.Measure.tendsto_addHaar_ball_symmDiff_ball`).

An element of finite order acting linearly on a finite-dimensional real space preserves every
additive Haar measure, because its determinant has finite order and so absolute value one
(`MeasureTheory.Measure.addHaar_preimage_smul_of_isOfFinOrder`). Hence a finite group acting
linearly preserves every additive Haar measure
(`MeasureTheory.Measure.smulInvariantMeasure_addHaar`).

For a continuous linear form `ψ` and `t ≥ 0`, the vectors `v` with `|ψ v| ≤ t ‖v‖` form a closed
cone about the kernel of `ψ`. Its part in the closed ball of radius `R > 0` has measure
`R ^ dim E` times that of its part in the closed unit ball
(`MeasureTheory.Measure.addHaar_closedBall_inter_setOf_abs_le_mul_norm`). For `ψ ≠ 0` the kernel
is a proper subspace, hence null, and the latter measure tends to zero as `t → 0⁺`
(`MeasureTheory.Measure.tendsto_addHaar_closedBall_inter_setOf_abs_le_mul_norm`).
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal Pointwise

namespace MeasureTheory.Measure

section ComplexLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A complex-linear map `L` multiplies additive Haar measure by `|det L|²`. -/
theorem addHaar_image_complexLinearMap (L : E →ₗ[ℂ] E) (s : Set E) :
    μ (L '' s) = ENNReal.ofReal (Complex.normSq L.det) * μ s := by
  have : FiniteDimensional ℝ E := .complexToReal E
  simpa only [LinearMap.coe_restrictScalars, LinearMap.abs_det_restrictScalars_eq_normSq] using
    addHaar_image_linearMap μ (L.restrictScalars ℝ) s

/-- The pushforward of additive Haar measure under a complex-linear map `L` with nonzero determinant
is `|det L|⁻² • μ`. -/
theorem map_complexLinearMap_addHaar_eq_smul_addHaar {L : E →ₗ[ℂ] E} (hL : L.det ≠ 0) :
    μ.map L = ENNReal.ofReal (Complex.normSq L.det)⁻¹ • μ := by
  have : FiniteDimensional ℝ E := .complexToReal E
  simpa only [LinearMap.coe_restrictScalars, abs_inv,
    LinearMap.abs_det_restrictScalars_eq_normSq] using
    map_linearMap_addHaar_eq_smul_addHaar μ (f := L.restrictScalars ℝ)
      (LinearMap.det_restrictScalars_pos hL).ne'

end ComplexLinear

end MeasureTheory.Measure

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Dimension-root volume scales linearly under every real dilation, including zero.
This identity holds for arbitrary sets and infinite outer volumes. -/
theorem volume_smul_rpow {A : Set E} (hn : Module.finrank ℝ E ≠ 0) (c : ℝ) :
    volume (c • A) ^ ((Module.finrank ℝ E : ℝ)⁻¹) =
      ENNReal.ofReal |c| * volume A ^ ((Module.finrank ℝ E : ℝ)⁻¹) := by
  rw [Measure.addHaar_smul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    abs_pow, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast (abs_nonneg c) hn]

section ComplexMatrix

open Matrix

variable {ι : Type*} [Fintype ι]

/-- The pushforward of an additive Haar measure `μ` on `ι → ℂ` under an invertible complex matrix
`u` is `‖u.det‖⁻² • μ`. -/
theorem map_mulVec_addHaar_eq_smul [DecidableEq ι] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {u : Matrix ι ι ℂ} (hu : u.det ≠ 0) :
    μ.map (fun x : ι → ℂ ↦ u *ᵥ x) = (ENNReal.ofReal (‖u.det‖ ^ 2))⁻¹ • μ := by
  have h := μ.map_complexLinearMap_addHaar_eq_smul_addHaar (L := u.mulVecLin)
    (by rwa [Matrix.det_mulVecLin])
  rwa [Matrix.coe_mulVecLin, Matrix.det_mulVecLin, Complex.normSq_eq_norm_sq,
    ENNReal.ofReal_inv_of_pos (by positivity)] at h

/-- Change of variables on `ι → ℂ` for any additive Haar measure `μ`: for an invertible complex
matrix `u` and any `g : (ι → ℂ) → ENNReal`,
`∫⁻ y, g y ∂μ = ‖u.det‖² * ∫⁻ y, g (u *ᵥ y) ∂μ`. -/
theorem lintegral_eq_norm_det_sq_mul_lintegral_mulVec [DecidableEq ι] {μ : Measure (ι → ℂ)}
    [μ.IsAddHaarMeasure] {u : Matrix ι ι ℂ} (hu : u.det ≠ 0) (g : (ι → ℂ) → ENNReal) :
    ∫⁻ y : ι → ℂ, g y ∂μ = ENNReal.ofReal (‖u.det‖ ^ 2) * ∫⁻ y : ι → ℂ, g (u *ᵥ y) ∂μ := by
  have h_emb : MeasurableEmbedding (fun y : ι → ℂ ↦ u *ᵥ y) :=
    Continuous.measurableEmbedding (by fun_prop) (mulVec_injective_of_det_ne_zero hu)
  rw [← h_emb.lintegral_map, map_mulVec_addHaar_eq_smul hu]
  simp [ENNReal.mul_inv_cancel_left, hu]

/-- Let `u` be a complex matrix with `‖u.det‖ = 1`, `c` a vector and `f` a measurable map from
`ι → ℂ` to a space `G` with a measurable addition. The map `(v, w) ↦ (u v + c, w + f v)` preserves
the product of an additive Haar measure on `ι → ℂ` and a right-invariant measure on `G`. -/
theorem measurePreserving_mulVec_add_prod_add [DecidableEq ι] {G : Type*} [Add G]
    [MeasurableSpace G] [MeasurableAdd₂ G] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {ν : Measure G} [SFinite ν] [ν.IsAddRightInvariant] {u : Matrix ι ι ℂ} (hu : ‖u.det‖ = 1)
    (c : ι → ℂ) {f : (ι → ℂ) → G} (hf : Measurable f) :
    MeasurePreserving (fun q : (ι → ℂ) × G ↦ (u *ᵥ q.1 + c, q.2 + f q.1)) (μ.prod ν)
      (μ.prod ν) := by
  have hdet : u.det ≠ 0 := norm_ne_zero_iff.1 (hu ▸ one_ne_zero)
  have h_lin : MeasurePreserving (fun v ↦ u *ᵥ v) μ μ :=
    ⟨by fun_prop, by simp [map_mulVec_addHaar_eq_smul hdet, hu]⟩
  exact ((measurePreserving_add_right μ c).comp h_lin).skew_product
    (g := fun v w ↦ w + f v) (by fun_prop) (.of_forall fun v ↦ map_add_right_eq_self ν (f v))

end ComplexMatrix

end TauCeti

namespace MeasureTheory.Measure

section Affine

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- For `s > 0`, the preimage `z₀ + A⁻¹(B_s)` of a ball under a linear map has
Haar measure `sⁿ μ(A⁻¹(B_1))`, where `n` is the dimension of the domain. -/
theorem addHaar_preimage_comp_sub_right_ball {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℝ G] (A : F →ₗ[ℝ] G) (z₀ : F) {s : ℝ} (hs : 0 < s) :
    μ ((fun z ↦ A (z - z₀)) ⁻¹' Metric.ball 0 s) =
      ENNReal.ofReal (s ^ Module.finrank ℝ F) * μ (A ⁻¹' Metric.ball 0 1) := by
  have hset : (fun z ↦ A (z - z₀)) ⁻¹' Metric.ball (0 : G) s =
      (fun z ↦ z + -z₀) ⁻¹' (s • (A ⁻¹' Metric.ball (0 : G) 1)) := by
    ext z
    simp only [mem_preimage, mem_ball_zero_iff, mem_smul_set_iff_inv_smul_mem₀ hs.ne',
      map_smul, norm_smul, sub_eq_add_neg, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    rw [inv_mul_lt_iff₀ hs, mul_one]
  rw [hset, measure_preimage_add_right, Measure.addHaar_smul, abs_of_nonneg (by positivity)]

/-- The image of a set under an affine map has Haar measure equal to the absolute value of the
determinant of the linear part times the measure of the set. -/
theorem addHaar_image_affineMap (f : F →ᵃ[ℝ] F) (s : Set F) :
    μ (f '' s) = ENNReal.ofReal |LinearMap.det f.linear| * μ s := by
  have hf : f '' s = (fun y ↦ y + f 0) '' (f.linear '' s) := by
    rw [image_image]
    exact image_congr fun x _ ↦ by simpa using f.map_vadd 0 x
  rw [hf, image_add_right, measure_preimage_add_right, addHaar_image_linearMap]

/-- The image of a set under an affine equivalence has Haar measure equal to the absolute value of
the determinant of the linear part times the measure of the set. -/
theorem addHaar_image_affineEquiv (f : F ≃ᵃ[ℝ] F) (s : Set F) :
    μ (f '' s) = ENNReal.ofReal |LinearMap.det (f.linear : F →ₗ[ℝ] F)| * μ s :=
  addHaar_image_affineMap μ (f : F →ᵃ[ℝ] F) s

variable {μ} in
/-- An affine map of a finite-dimensional real normed space to itself which preserves the additive
Haar measure of one set of positive finite measure has a linear part of determinant `±1`. -/
theorem _root_.AffineMap.abs_det_linear_eq_one_of_addHaar_image_eq (f : F →ᵃ[ℝ] F) {s : Set F}
    (h0 : μ s ≠ 0) (htop : μ s ≠ ∞) (hs : μ (f '' s) = μ s) : |LinearMap.det f.linear| = 1 := by
  rwa [addHaar_image_affineMap, ENNReal.mul_eq_right h0 htop, ENNReal.ofReal_eq_one] at hs

/-- The absolute value of the determinant of the linear part of an affine equivalence `f` is the
ratio of the Haar measure of a set `s` to that of its preimage `f ⁻¹' s`, when the latter is
positive and finite. -/
theorem abs_det_linear_eq_measureReal_div_measureReal_preimage (f : F ≃ᵃ[ℝ] F) {s : Set F}
    (h0 : μ (f ⁻¹' s) ≠ 0) (htop : μ (f ⁻¹' s) ≠ ∞) :
    |LinearMap.det (f.linear : F →ₗ[ℝ] F)| = μ.real s / μ.real (f ⁻¹' s) := by
  have h := addHaar_image_affineEquiv μ f (f ⁻¹' s)
  rw [image_preimage_eq s f.surjective] at h
  rw [measureReal_def, measureReal_def, eq_div_iff (ENNReal.toReal_pos h0 htop).ne', h,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The affine dilation `y ↦ x + r • y` with `r ≠ 0` is quasi-measure-preserving for an additive
Haar measure, so preimages under it of null-measurable sets are null-measurable. -/
theorem quasiMeasurePreserving_add_smul (x : F) {r : ℝ} (hr : r ≠ 0) :
    QuasiMeasurePreserving (fun y ↦ x + r • y) μ μ :=
  (measurePreserving_add_left μ x).quasiMeasurePreserving.comp (quasiMeasurePreserving_smul μ hr)

/-- The affine dilation `y ↦ x - r • y` with `r ≠ 0` is quasi-measure-preserving for an additive
Haar measure: it is `y ↦ x + (-r) • y`. -/
theorem quasiMeasurePreserving_sub_smul (x : F) {r : ℝ} (hr : r ≠ 0) :
    QuasiMeasurePreserving (fun y ↦ x - r • y) μ μ := by
  simpa only [neg_smul, ← sub_eq_add_neg] using
    quasiMeasurePreserving_add_smul μ x (neg_ne_zero.2 hr)

variable {μ} in
/-- Precomposition with a dilation by a nonzero factor keeps a function a.e. strongly measurable
for an additive Haar measure. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.comp_smul {G : Type*} [TopologicalSpace G]
    {f : F → G} (hf : AEStronglyMeasurable f μ) {r : ℝ} (hr : r ≠ 0) :
    AEStronglyMeasurable (fun x ↦ f (r • x)) μ :=
  hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_smul μ hr)

/-- **The volume of a blow-up.** For `r ≠ 0`, the preimage of `s` under the affine dilation
`y ↦ x + r • y` has measure `|r| ^ (-n) μ s`, where `n = dim F`. -/
theorem addHaar_preimage_add_smul (x : F) {r : ℝ} (hr : r ≠ 0) (s : Set F) :
    μ ((fun y ↦ x + r • y) ⁻¹' s) = ENNReal.ofReal |(r ^ Module.finrank ℝ F)⁻¹| * μ s := by
  have h : (fun y ↦ x + r • y) ⁻¹' s = (r • ·) ⁻¹' ((fun y ↦ x + y) ⁻¹' s) := rfl
  rw [h, addHaar_preimage_smul μ hr, measure_preimage_add]

/-- Multiplying the additive Haar measure of the blow-up preimage `(fun y ↦ x + r • y) ⁻¹' s`
(`r ≠ 0`) by `|r| ^ dim F` recovers `μ s`. -/
theorem ofReal_abs_pow_mul_addHaar_preimage_add_smul (x : F) {r : ℝ} (hr : r ≠ 0) (s : Set F) :
    ENNReal.ofReal (|r| ^ Module.finrank ℝ F) * μ ((fun y ↦ x + r • y) ⁻¹' s) = μ s := by
  rw [addHaar_preimage_add_smul μ x hr, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    abs_inv, abs_pow, mul_inv_cancel₀ (pow_ne_zero _ (abs_pos.2 hr).ne'), ENNReal.ofReal_one,
    one_mul]

/-- Scaling a lower bound on `c * μ s` under the affine dilation `y ↦ x + r • y` (`r ≠ 0`):
`a ≤ c * μ ((fun y ↦ x + r • y) ⁻¹' s)` holds if and only if `|r| ^ dim F * a ≤ c * μ s`. -/
theorem le_mul_addHaar_preimage_add_smul_iff (x : F) {r : ℝ} (hr : r ≠ 0) (a c : ℝ≥0∞)
    (s : Set F) :
    a ≤ c * μ ((fun y ↦ x + r • y) ⁻¹' s) ↔
      ENNReal.ofReal (|r| ^ Module.finrank ℝ F) * a ≤ c * μ s := by
  have hpos : ENNReal.ofReal (|r| ^ Module.finrank ℝ F) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (pow_pos (abs_pos.2 hr) _)).ne'
  rw [← ofReal_abs_pow_mul_addHaar_preimage_add_smul μ x hr s, mul_left_comm,
    ENNReal.mul_le_mul_iff_right hpos ENNReal.ofReal_ne_top]

/-- **The volume of a blow-up in a ball at an arbitrary center.** For `r ≠ 0`, the preimage of `s`
under the affine dilation `y ↦ x + r • y` satisfies
`μ(s_{x,r} ∩ ball w ρ) = |r| ^ (-n) μ(s ∩ ball (x + r • w) (|r| * ρ))`, where `n = dim F`. -/
theorem addHaar_preimage_add_smul_inter_ball' (x w : F) {r : ℝ} (hr : r ≠ 0) (s : Set F)
    (ρ : ℝ) :
    μ ((fun y ↦ x + r • y) ⁻¹' s ∩ Metric.ball w ρ) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ F)⁻¹| *
        μ (s ∩ Metric.ball (x + r • w) (|r| * ρ)) := by
  have hball : (fun y ↦ x + r • y) ⁻¹' Metric.ball (x + r • w) (|r| * ρ) = Metric.ball w ρ := by
    ext y
    simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub,
      norm_smul, Real.norm_eq_abs, mul_lt_mul_iff_right₀ (abs_pos.2 hr)]
  rw [← hball, ← preimage_inter, addHaar_preimage_add_smul μ x hr]

/-- **The volume of a blow-up in a ball.** For `r ≠ 0`, the preimage of `s` under the affine
dilation `y ↦ x + r • y` satisfies `μ(s_{x,r} ∩ ball 0 ρ) = |r| ^ (-n) μ(s ∩ ball x (|r| * ρ))`,
where `n = dim F`. -/
theorem addHaar_preimage_add_smul_inter_ball (x : F) {r : ℝ} (hr : r ≠ 0) (s : Set F) (ρ : ℝ) :
    μ ((fun y ↦ x + r • y) ⁻¹' s ∩ Metric.ball 0 ρ) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ F)⁻¹| * μ (s ∩ Metric.ball x (|r| * ρ)) := by
  simpa using addHaar_preimage_add_smul_inter_ball' μ x 0 hr s ρ

/-- Scaling a lower bound on `c * μ (s ∩ ball (x + r • w) (|r| * ρ))` under the affine dilation
`y ↦ x + r • y` (`r ≠ 0`): `a ≤ c * μ ((fun y ↦ x + r • y) ⁻¹' s ∩ ball w ρ)` holds if and only
if `|r| ^ dim F * a ≤ c * μ (s ∩ ball (x + r • w) (|r| * ρ))`. -/
theorem le_mul_addHaar_preimage_add_smul_inter_ball_iff (x w : F) {r : ℝ} (hr : r ≠ 0)
    (a c : ℝ≥0∞) (s : Set F) (ρ : ℝ) :
    a ≤ c * μ ((fun y ↦ x + r • y) ⁻¹' s ∩ Metric.ball w ρ) ↔
      ENNReal.ofReal (|r| ^ Module.finrank ℝ F) * a ≤
        c * μ (s ∩ Metric.ball (x + r • w) (|r| * ρ)) := by
  rw [← le_mul_addHaar_preimage_add_smul_iff μ x hr,
    addHaar_preimage_add_smul μ x hr, ← addHaar_preimage_add_smul_inter_ball' μ x w hr]

/-- **The volume of a blow-up in a closed ball.** For `r ≠ 0`, the preimage of `s` under the
affine dilation `y ↦ x + r • y` satisfies
`μ(s_{x,r} ∩ closedBall 0 ρ) = |r| ^ (-n) μ(s ∩ closedBall x (|r| * ρ))`, where `n = dim F`. -/
theorem addHaar_preimage_add_smul_inter_closedBall (x : F) {r : ℝ} (hr : r ≠ 0) (s : Set F)
    (ρ : ℝ) :
    μ ((fun y ↦ x + r • y) ⁻¹' s ∩ Metric.closedBall 0 ρ) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ F)⁻¹| * μ (s ∩ Metric.closedBall x (|r| * ρ)) := by
  rw [← TauCeti.preimage_add_smul_closedBall x hr ρ, ← preimage_inter,
    addHaar_preimage_add_smul μ x hr]

/-- Under an affine map `f : E → W` of finite-dimensional real vector spaces, a set whose vector
span has dimension less than that of `W` has an image of measure zero for every additive Haar
measure on `W`: the image lies in a proper affine subspace. -/
theorem addHaar_image_eq_zero_of_finrank_vectorSpan_lt {E W : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] (μ : Measure W)
    [μ.IsAddHaarMeasure] (f : E →ᵃ[ℝ] W) {S : Set E}
    (hS : Module.finrank ℝ (vectorSpan ℝ S) < Module.finrank ℝ W) : μ (f '' S) = 0 := by
  refine measure_mono_null (subset_affineSpan ℝ _) (addHaar_affineSubspace μ _ fun htop ↦ ?_)
  have hle : Module.finrank ℝ (vectorSpan ℝ (f '' S)) ≤ Module.finrank ℝ (vectorSpan ℝ S) := by
    rw [← AffineMap.map_vectorSpan]
    exact Submodule.finrank_map_le _ _
  rw [AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ W W htop, finrank_top] at hle
  exact (hle.trans_lt hS).false

end Affine

section Diameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An additive Haar measure on an `n`-dimensional real normed space has a power bound on closed
balls: `μ (closedBall x r) ≤ μ (ball 0 1) * r ^ n` for every center `x` and radius `r`. The
constant and exponent are stated in `ℝ≥0`, as in
`MeasureTheory.measure_closure_le_mul_ediam_rpow`. -/
theorem addHaar_closedBall_le_mul_rpow (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) (r : ℝ) :
    μ (Metric.closedBall x r) ≤ (μ (Metric.ball 0 1)).toNNReal *
      ENNReal.ofReal r ^ ((Module.finrank ℝ E : NNReal) : ℝ) := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [Metric.closedBall_eq_empty.2 hr]
  rw [addHaar_closedBall μ x hr, ENNReal.coe_toNNReal measure_ball_lt_top.ne,
    NNReal.coe_natCast, ENNReal.rpow_natCast, ENNReal.ofReal_pow hr, mul_comm]

/-- An additive Haar measure `μ` on a real normed space of finite dimension `n` satisfies
`μ (closedBall x r) ≤ μ (ball 0 1) * r ^ n` for every centre `x` and every `r > 0`, with `n` as a
real exponent and the power inside `ENNReal.ofReal`. See
`MeasureTheory.Measure.addHaar_closedBall_le_mul_rpow` for the form with `ENNReal.ofReal r ^ n`,
for all real `r`. -/
theorem addHaar_closedBall_le_mul_ofReal_rpow (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) (r : ℝ)
    (hr : 0 < r) : μ (Metric.closedBall x r) ≤
      (μ (Metric.ball 0 1)).toNNReal * ENNReal.ofReal (r ^ (Module.finrank ℝ E : ℝ)) := by
  refine (μ.addHaar_closedBall_le_mul_rpow x r).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos hr, NNReal.coe_natCast]

/-- The closure of a set of diameter `d` in an `n`-dimensional real normed space has additive
Haar measure at most `μ (ball 0 1) * d ^ n`, since it lies in a closed ball of radius `d`.
This holds for every set, including empty and unbounded ones. -/
theorem addHaar_closure_le_mul_ediam_pow (μ : Measure E) [μ.IsAddHaarMeasure] (s : Set E) :
    μ (closure s) ≤ μ (Metric.ball 0 1) * Metric.ediam s ^ Module.finrank ℝ E := by
  simpa [ENNReal.coe_toNNReal measure_ball_lt_top.ne] using
    measure_closure_le_mul_ediam_rpow (addHaar_closedBall_le_mul_rpow μ) s

end Diameter

section BallAtTop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

open Filter Topology in
/-- In a nontrivial finite-dimensional real normed space, the additive Haar measure `μ (ball x r)`
of a ball tends to `∞` as its radius `r` tends to `∞`. -/
theorem tendsto_addHaar_ball_atTop (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) :
    Tendsto (fun r : ℝ ↦ μ (ball x r)) atTop (𝓝 ∞) := by
  have h₁ : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ Module.finrank ℝ E)) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_pow_atTop Module.finrank_pos.ne')
  have h₂ := ENNReal.Tendsto.mul_const h₁ (b := μ (ball 0 1)) (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.top_mul (measure_ball_pos μ 0 one_pos).ne'] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [addHaar_ball_of_pos _ _ hr]

end BallAtTop

section BallSymmDiff

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]

open Filter Topology in
open scoped symmDiff in
/-- The ball of radius `r` moves little in additive Haar measure under small translations:
`μ (B(h, r) ∆ B(0, r)) → 0` as `h → 0`. This makes the `L¹` translation modulus of ball averages
at a fixed scale tend to zero. -/
theorem tendsto_addHaar_ball_symmDiff_ball (μ : Measure E) [μ.IsAddHaarMeasure] (r : ℝ) :
    Tendsto (fun h : E ↦ μ (ball h r ∆ ball (0 : E) r)) (𝓝 0) (𝓝 0) := by
  let T : E → C(E, E) := fun h ↦ ⟨(· + -h), by fun_prop⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T <| by
    dsimp only [T, Function.uncurry_apply_pair, ContinuousMap.coe_mk]
    fun_prop
  have hpre (h : E) : T h ⁻¹' ball (0 : E) r = ball h r := by
    ext x
    simp [T, dist_eq_norm, sub_eq_add_neg]
  have h := tendsto_measure_symmDiff_preimage_nhds_zero (hT.tendsto 0)
    (Eventually.of_forall fun h ↦ measurePreserving_add_right μ (-h))
    (measurePreserving_add_right μ (-0))
    (measurableSet_ball (x := (0 : E)) (ε := r)).nullMeasurableSet measure_ball_lt_top.ne
  simpa only [hpre] using h

end BallSymmDiff

section FiniteOrder

variable {G E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- An element of finite order acting linearly on a finite-dimensional real space preserves
every additive Haar measure. Its determinant has finite order in `ℝ`, hence absolute value
one. -/
theorem addHaar_preimage_smul_of_isOfFinOrder [Monoid G] [DistribMulAction G E]
    [SMulCommClass G ℝ E] {g : G} (hg : IsOfFinOrder g) (s : Set E) :
    μ ((g • ·) ⁻¹' s) = μ s := by
  set L := DistribMulAction.toModuleEnd ℝ E g
  have habs : |LinearMap.det L| = 1 :=
    ((((absHom (α := ℝ)).toMonoidHom).comp
      (LinearMap.det.comp (DistribMulAction.toModuleEnd ℝ E))).isOfFinOrder hg).eq_one
      (abs_nonneg _)
  have hdet : LinearMap.det L ≠ 0 := fun h => by simp [h] at habs
  have h := addHaar_preimage_linearMap μ hdet s
  rwa [abs_inv, habs, inv_one, ENNReal.ofReal_one, one_mul] at h

/-- A finite group acting linearly on a finite-dimensional real space preserves every additive
Haar measure. -/
theorem smulInvariantMeasure_addHaar [Group G] [Finite G] [DistribMulAction G E]
    [SMulCommClass G ℝ E] : SMulInvariantMeasure G E μ :=
  ⟨fun g s _ => addHaar_preimage_smul_of_isOfFinOrder μ (isOfFinOrder_of_finite g) s⟩

end FiniteOrder

section ThinCone

open Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The part of the cone `{v | |ψ v| ≤ t ‖v‖}` in the closed ball of radius `R > 0` is the
dilation by `R` of its part in the closed unit ball, so its measure is `R ^ dim E` times that
of the latter. -/
theorem addHaar_closedBall_inter_setOf_abs_le_mul_norm (ψ : E →L[ℝ] ℝ) (t : ℝ) {R : ℝ}
    (hR : 0 < R) :
    μ (closedBall (0 : E) R ∩ {v | |ψ v| ≤ t * ‖v‖}) =
      ENNReal.ofReal (R ^ Module.finrank ℝ E) *
        μ (closedBall (0 : E) 1 ∩ {v | |ψ v| ≤ t * ‖v‖}) := by
  have hset : closedBall (0 : E) R ∩ {v | |ψ v| ≤ t * ‖v‖} =
      R • (closedBall (0 : E) 1 ∩ {v | |ψ v| ≤ t * ‖v‖}) := by
    ext v
    rw [mem_smul_set_iff_inv_smul_mem₀ hR.ne']
    simp only [mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff, map_smul, smul_eq_mul,
      norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hR]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [inv_mul_le_iff₀ hR]; linarith, ?_⟩
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hR.le)
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [inv_mul_le_iff₀ hR] at h1; linarith, ?_⟩
      rw [mul_left_comm] at h2
      exact le_of_mul_le_mul_left h2 (inv_pos.mpr hR)
  rw [hset, Measure.addHaar_smul, abs_of_pos (pow_pos hR _)]

/-- For a nonzero linear form `ψ`, the part of the cone `{v | |ψ v| ≤ t ‖v‖}` in the closed unit
ball has measure tending to zero as `t → 0⁺`: the cones shrink to the kernel of `ψ`, a proper
subspace and hence a null set. -/
theorem tendsto_addHaar_closedBall_inter_setOf_abs_le_mul_norm {ψ : E →L[ℝ] ℝ} (hψ : ψ ≠ 0) :
    Tendsto (fun t : ℝ ↦ μ (closedBall (0 : E) 1 ∩ {v | |ψ v| ≤ t * ‖v‖})) (𝓝[>] 0) (𝓝 0) := by
  set C : ℝ → Set E := fun t ↦ closedBall (0 : E) 1 ∩ {v | |ψ v| ≤ t * ‖v‖}
  have hlim : Tendsto (μ ∘ C) (𝓝[>] 0) (𝓝 (μ (⋂ t > 0, C t))) :=
    tendsto_measure_biInter_gt
      (fun t _ ↦ (isClosed_closedBall.inter (isClosed_le (by fun_prop) (by fun_prop)))
        |>.measurableSet.nullMeasurableSet)
      (fun s t _ hst v hv ↦ ⟨hv.1, hv.2.trans (mul_le_mul_of_nonneg_right hst (norm_nonneg v))⟩)
      ⟨1, one_pos, (measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top |>.ne⟩
  set W := LinearMap.ker (ψ : E →ₗ[ℝ] ℝ)
  have hker : ⋂ t > 0, C t ⊆ (W : Set E) := by
    intro v hv
    simp only [mem_iInter] at hv
    simp only [SetLike.mem_coe, W, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (abs_nonneg _))
    calc |ψ v| ≤ δ * ‖v‖ := (hv δ hδ).2
      _ ≤ δ * 1 := by gcongr; exact mem_closedBall_zero_iff.mp (hv δ hδ).1
      _ = 0 + δ := by ring
  have hker0 : μ (W : Set E) = 0 := by
    refine Measure.addHaar_submodule _ _ fun htop ↦ hψ ?_
    ext v
    have hv : v ∈ W := htop ▸ Submodule.mem_top
    simpa [W] using hv
  rwa [measure_mono_null hker hker0] at hlim

end ThinCone

end MeasureTheory.Measure

namespace LinearMap

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A linear map that is not surjective has almost every fibre empty, for every additive Haar
measure on its finite-dimensional codomain. -/
theorem ae_preimage_singleton_eq_empty (μ : Measure F) [μ.IsAddHaarMeasure] (L : E →ₗ[ℝ] F)
    (hL : ¬Function.Surjective L) :
    ∀ᵐ y ∂μ, L ⁻¹' {y} = ∅ := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (Measure.addHaar_submodule μ _ (mt range_eq_top.mp hL))] with y hy
  exact eq_empty_of_forall_notMem fun x hx ↦ hy ⟨x, hx⟩

end LinearMap

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The region cut out by the linear forms of an invertible real square matrix `A`: for
nonnegative bounds `a i`, the set of `x : ι → ℝ` with `|(A *ᵥ x) i| ≤ a i` for every `i` has
volume `2 ^ n * (∏ i, a i) / |det A|`, where `n` is the cardinality of `ι`. This includes the case
of an empty `ι`, where both sides are `1`. -/
theorem volume_setOf_forall_abs_mulVec_le (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) {a : ι → ℝ}
    (ha : 0 ≤ a) :
    volume {x : ι → ℝ | ∀ i, |(A *ᵥ x) i| ≤ a i} =
      ENNReal.ofReal (2 ^ Fintype.card ι * (∏ i, a i) / |A.det|) := by
  have hS : {x : ι → ℝ | ∀ i, |(A *ᵥ x) i| ≤ a i} = toLin' A ⁻¹' Icc (-a) a := by
    ext x
    simp [abs_le, Pi.le_def, forall_and]
  rw [hS,
    Measure.addHaar_preimage_linearMap _ (by rwa [Matrix.toLin'_apply', Matrix.det_mulVecLin]),
    Matrix.toLin'_apply', Matrix.det_mulVecLin, Real.volume_Icc_pi]
  simp_rw [Pi.neg_apply, sub_neg_eq_add, ← two_mul]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ mul_nonneg zero_le_two (ha i),
    ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, inv_mul_eq_div]

/-- A real square matrix preserves an additive Haar measure iff its determinant is `1` or `-1`. -/
theorem measurePreserving_mulVecLin_iff_abs_det_eq_one (A : Matrix ι ι ℝ)
    (μ : Measure (ι → ℝ)) [μ.IsAddHaarMeasure] :
    MeasurePreserving A.mulVecLin μ μ ↔ |A.det| = 1 := by
  simpa only [ContinuousLinearMap.coe_toContinuousAffineMap, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.toContinuousAffineMap_contLinear,
    LinearMap.det_toContinuousLinearMap, Matrix.det_mulVecLin] using
    ContinuousAffineMap.measurePreserving_iff_abs_det_eq_one μ
      A.mulVecLin.toContinuousLinearMap.toContinuousAffineMap

/-- An orthogonal matrix preserves every additive Haar measure. -/
theorem measurePreserving_mulVecLin_of_mem_orthogonalGroup (U : Matrix ι ι ℝ)
    (μ : Measure (ι → ℝ)) [μ.IsAddHaarMeasure] (hU : U ∈ orthogonalGroup ι ℝ) :
    MeasurePreserving U.mulVecLin μ μ :=
  (U.measurePreserving_mulVecLin_iff_abs_det_eq_one μ).2 <| by
    rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hU with h | h <;> simp [h]

end Matrix
