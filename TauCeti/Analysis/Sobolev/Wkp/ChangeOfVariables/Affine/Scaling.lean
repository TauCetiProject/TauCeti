/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.BallBound
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Affine.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
-- Private: restricted Haar pushforward bounds, determinant factors, and interval `Opens.Ioo`
-- examples are used only inside proofs and concrete checks.
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Topology.Sets.Opens

/-!
# Order-by-order seminorm scaling under affine maps in `W^{k,p}`

Let `B : E ≃L[ℝ] E'` be a continuous linear equivalence between finite-dimensional real inner
product spaces carrying additive Haar measures `μ` and `ν`, let `b : E'`, and let `U ⊆ E`,
`W ⊆ E'` be open sets.

For arbitrary additive Haar measures `μ` on `E` and `ν` on `E'`, affine transport along
`x ↦ B x + b` (`TauCeti.Wkp.compAffineL` and `TauCeti.Wkp.compAffineEquiv` from
`TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Affine.Basic`) yields upper bounds under `MapsTo`
(by `(Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal` on `value`, times
`‖B‖ ^ (k + 1)` on `iteratedGradient k`), full Sobolev and operator-norm bounds
(`norm_compAffineL_le_of_isAddHaarMeasure`, `opNorm_compAffineL_le_of_isAddHaarMeasure`), exact
order-zero value scaling on full preimages (`norm_value_compAffineEquiv_of_isAddHaarMeasure`), and
Ciarlet ball-to-diameter geometric estimates. Specializing to `(E, μ)` turns the Haar pushforward
factor `Measure.addHaarScalarFactor (μ.map B) μ` into `|det B|⁻¹`, so the `Lᵖ` multiplier becomes
`|det B|⁻¹ ^ (1 / p).toReal` (`norm_compAffineL_le`, `opNorm_compAffineL_le`,
`norm_value_compAffineEquiv`), and homotheties `B = r • id` yield exact scaling identities at every
order and exponent (with `(1 / ⊤ : ℝ≥0∞).toReal = 0`).

## Main declarations

* `TauCeti.Wkp.norm_compAffineL_le_of_isAddHaarMeasure`,
  `TauCeti.Wkp.opNorm_compAffineL_le_of_isAddHaarMeasure`,
  `TauCeti.Wkp.seminorm_compAffineL_le_of_isAddHaarMeasure`,
  `TauCeti.Wkp.norm_value_compAffineEquiv_of_isAddHaarMeasure`, `TauCeti.Wkp.norm_compAffineL_le`,
  `TauCeti.Wkp.opNorm_compAffineL_le`, `TauCeti.Wkp.seminorm_compAffineL_le`,
  `TauCeti.Wkp.seminorm_compAffineEquiv_le`,
  `TauCeti.Wkp.seminorm_le_mul_seminorm_compAffineEquiv`, `TauCeti.Wkp.norm_value_compAffineEquiv`,
  `TauCeti.Wkp.norm_value_eq_mul_norm_value_compAffineEquiv`,
  `TauCeti.Wkp.norm_iteratedGradient_compAffineEquiv_le`,
  `TauCeti.Wkp.norm_iteratedGradient_le_mul_norm_iteratedGradient_compAffineEquiv`: two-space and
  same-space norm, operator norm, and order-by-order scaling.
* `TauCeti.Wkp.seminorm_compAffineEquiv_le_of_ball_subset_of_isAddHaarMeasure`,
  `TauCeti.Wkp.seminorm_le_mul_seminorm_compAffineEquiv_of_ball_subset_of_isAddHaarMeasure`,
  `TauCeti.Wkp.seminorm_compAffineEquiv_le_of_ball_subset`,
  `TauCeti.Wkp.seminorm_le_mul_seminorm_compAffineEquiv_of_ball_subset`,
  `TauCeti.Wkp.norm_iteratedGradient_compAffineEquiv_le_of_ball_subset`,
  `TauCeti.Wkp.norm_iteratedGradient_le_mul_norm_iteratedGradient_compAffineEquiv_of_ball_subset`:
  Ciarlet geometric bounds.
* `TauCeti.Wkp.seminorm_compAffineEquiv_smulLeft`,
  `TauCeti.Wkp.norm_value_compAffineEquiv_smulLeft`,
  `TauCeti.Wkp.norm_iteratedGradient_compAffineEquiv_smulLeft`: exact dilation identities.

## References

* P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, SIAM, 2002, §3.1,
  Theorem 3.1.3.
* S. C. Brenner, L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, §4.3.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti

section GeneralSpaces

variable {E E' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {ν : Measure E'} [ν.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Opens E} {W : Opens E'}

/-! ### Two-space order-by-order seminorm scaling and Ciarlet geometric bounds -/

namespace Wkp

/-- **Two-space order-zero upper bound under `MapsTo`.** For `x ↦ B x + b` mapping `U` into `W`,
the `Lᵖ` value norm of `compAffineL μ B b hUW k u` is bounded by
`(Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal * ‖value k u‖` (with exponent `0`,
hence factor `1`, at `p = ∞`). -/
theorem norm_value_compAffineL_le_of_isAddHaarMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : E ≃L[ℝ] E') (b : E') (hUW : MapsTo (fun x ↦ B x + b) U W) (k : ℕ)
    (u : Wkp ν W p k) :
    ‖value k (compAffineL μ B b hUW k u)‖ ≤
      (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal * ‖value k u‖ := by
  simpa only [one_mul] using
    Lp.norm_le_mul_addHaarScalarFactor_rpow_of_ae_le (value k (compAffineL μ B b hUW k u)) B b hUW
      zero_le_one ((value_compAffineL_ae μ B b hUW k u).mono fun x hx ↦ by rw [hx, one_mul])

/-- **Two-space order-`k + 1` upper bound under `MapsTo`.** For `x ↦ B x + b` mapping `U` into
`W`, the highest weak-derivative norm scales by at most
`‖B‖ ^ (k + 1) * (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal`, with zero
lower-order mixing and valid for every `1 ≤ p ≤ ∞`. -/
theorem norm_iteratedGradient_compAffineL_le_of_isAddHaarMeasure (μ : Measure E)
    [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E') (hUW : MapsTo (fun x ↦ B x + b) U W)
    (k : ℕ) (u : Wkp ν W p (k + 1)) :
    ‖iteratedGradient k (compAffineL μ B b hUW (k + 1) u)‖ ≤
      ‖(B : E →L[ℝ] E')‖ ^ (k + 1) *
        (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal *
        ‖iteratedGradient k u‖ :=
  Lp.norm_le_mul_addHaarScalarFactor_rpow_of_ae_le
    (iteratedGradient k (compAffineL μ B b hUW (k + 1) u)) B b hUW (by positivity)
    ((iteratedGradient_compAffineL_ae μ B b hUW k u).mono fun x hx ↦ by
      rw [hx]; exact (B : E →L[ℝ] E').norm_iteratedGradientPullback_apply_le k _)

/-- **Two-space seminorm upper bound under `MapsTo` (`1 ≤ p ≤ ∞`).** For any derivative order
`j ≤ k`, `|compAffineL μ B b hUW k u|_{j,p,U}` is bounded by
`‖B‖ ^ j * (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal * |u|_{j,p,W}`. -/
theorem seminorm_compAffineL_le_of_isAddHaarMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : E ≃L[ℝ] E') (b : E') (hUW : MapsTo (fun x ↦ B x + b) U W) {j k : ℕ} (hj : j ≤ k)
    (u : Wkp ν W p k) :
    seminorm k j hj (compAffineL μ B b hUW k u) ≤
      ‖(B : E →L[ℝ] E')‖ ^ j * (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal *
        seminorm k j hj u := by
  cases j with
  | zero =>
      simpa only [seminorm_zero_apply, pow_zero, one_mul] using
        norm_value_compAffineL_le_of_isAddHaarMeasure μ B b hUW k u
  | succ j =>
      rw [seminorm_succ_apply, seminorm_succ_apply, toOrderL_compAffineL]
      exact norm_iteratedGradient_compAffineL_le_of_isAddHaarMeasure μ B b hUW j (toOrderL hj u)

/-- **Two-space full Sobolev norm bound under `MapsTo` (`1 ≤ p ≤ ∞`).** For `x ↦ B x + b`
mapping `U` into `W`, `‖compAffineL μ B b hUW k u‖` is bounded by
`(Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal * (max 1 ‖B‖) ^ k * ‖u‖`. -/
theorem norm_compAffineL_le_of_isAddHaarMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : E ≃L[ℝ] E') (b : E') (hUW : MapsTo (fun x ↦ B x + b) U W) (k : ℕ)
    (u : Wkp ν W p k) :
    ‖compAffineL μ B b hUW k u‖ ≤
      (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal *
        max 1 ‖(B : E →L[ℝ] E')‖ ^ k * ‖u‖ :=
  norm_le_mul_pow_of_ae_le
    (Measure.quasiMeasurePreserving_continuousLinearEquiv_add_restrict μ ν B b hUW)
    (fun j w ↦ compAffineL μ B b hUW j w)
    (fun j w ↦ lowerOrder_compAffineL μ B b hUW j w)
    (by positivity) (le_max_left 1 ‖(B : E →L[ℝ] E')‖)
    (fun w ↦ by
      simpa only [value_zero] using norm_value_compAffineL_le_of_isAddHaarMeasure μ B b hUW 0 w)
    (fun f g hpt ↦ by
      rw [mul_comm (_ ^ _) (max _ _)]
      exact Lp.norm_le_mul_addHaarScalarFactor_rpow_of_ae_le f B b hUW
        (zero_le_one.trans (le_max_left _ _)) hpt)
    (fun w ↦ (value_compAffineL_ae μ B b hUW 1 w).mono fun _ hx ↦ by
      rw [hx]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    (fun w ↦ (iteratedGradient_compAffineL_ae μ B b hUW 0 w).mono fun _ hx ↦ by
      rw [hx, ContinuousLinearMap.iteratedGradientPullback_zero]
      refine ((B : E →L[ℝ] E').adjoint.le_opNorm _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    (fun j w ↦ (norm_iteratedGradient_compAffineL_le_of_isAddHaarMeasure μ B b hUW (j + 1) w).trans
      <| by
      rw [mul_comm (‖(B : E →L[ℝ] E')‖ ^ (j + 2)) _]
      gcongr
      exact le_max_right _ _)
    k u

/-- **Two-space operator-norm bound for `compAffineL` (`1 ≤ p ≤ ∞`).** For `x ↦ B x + b` mapping
`U` into `W`, `‖compAffineL (ν := ν) (p := p) μ B b hUW k‖` is bounded by
`(Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal * (max 1 ‖B‖) ^ k`. -/
theorem opNorm_compAffineL_le_of_isAddHaarMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : E ≃L[ℝ] E') (b : E') (hUW : MapsTo (fun x ↦ B x + b) U W) (k : ℕ) :
    ‖compAffineL (ν := ν) (p := p) μ B b hUW k‖ ≤
      (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal *
        max 1 ‖(B : E →L[ℝ] E')‖ ^ k :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_compAffineL_le_of_isAddHaarMeasure μ B b hUW k)

/-- **Two-space exact order-zero scaling on preimages.** When `U = (fun x ↦ B x + b) ⁻¹' W`, the
`Lᵖ` value norm of `compAffineEquiv μ B b hUW k u` equals
`(Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal * ‖value k u‖`. -/
theorem norm_value_compAffineEquiv_of_isAddHaarMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : E ≃L[ℝ] E') (b : E') (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ)
    (u : Wkp ν W p k) :
    ‖value k (compAffineEquiv μ B b hUW k u)‖ =
      (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal * ‖value k u‖ := by
  have hae : (value k (compAffineEquiv μ B b hUW k u) : E → ℝ) =ᵐ[μ.restrict U]
      fun x ↦ (1 : ℝ) • value k u (B x + b) := by
    simpa only [one_smul] using value_compAffineEquiv_ae μ B b hUW k u
  simpa only [norm_one, one_mul] using
    Lp.norm_eq_mul_addHaarScalarFactor_rpow_of_ae_eq (value k (compAffineEquiv μ B b hUW k u))
      B b hUW (1 : ℝ) hae

/-- **Two-space reverse exact order-zero scaling on preimages.** When
`U = (fun x ↦ B x + b) ⁻¹' W`, the `Lᵖ` value norm of `u` equals
`(Measure.addHaarScalarFactor (μ.map B) ν : ℝ)⁻¹ ^ (1 / p).toReal *`
`‖value k (compAffineEquiv μ B b hUW k u)‖`. -/
theorem norm_value_eq_mul_norm_value_compAffineEquiv_of_isAddHaarMeasure (μ : Measure E)
    [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (u : Wkp ν W p k) :
    ‖value k u‖ =
      (Measure.addHaarScalarFactor (μ.map B) ν : ℝ)⁻¹ ^ (1 / p).toReal *
        ‖value k (compAffineEquiv μ B b hUW k u)‖ := by
  have : (μ.map B).IsAddHaarMeasure := B.isAddHaarMeasure_map μ
  have hd : (0 : ℝ) < Measure.addHaarScalarFactor (μ.map B) ν :=
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map B) ν
  rw [norm_value_compAffineEquiv_of_isAddHaarMeasure, ← mul_assoc, Real.inv_rpow hd.le,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hd _).ne', one_mul]

/-- **Two-space forward order-by-order seminorm scaling (`1 ≤ p ≤ ∞`).** For `F x = B x + b` with
`U = F ⁻¹' W`,
`|u ∘ F|_{k+1,p,U} ≤ ‖B‖ ^ (k + 1) * (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal`
`* |u|_{k+1,p,W}`. -/
theorem norm_iteratedGradient_compAffineEquiv_le_of_isAddHaarMeasure (μ : Measure E)
    [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (u : Wkp ν W p (k + 1)) :
    ‖iteratedGradient k (compAffineEquiv μ B b hUW (k + 1) u)‖ ≤
      ‖(B : E →L[ℝ] E')‖ ^ (k + 1) *
        (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal *
        ‖iteratedGradient k u‖ := by
  rw [compAffineEquiv_apply]
  exact norm_iteratedGradient_compAffineL_le_of_isAddHaarMeasure μ B b (hUW ▸ mapsTo_preimage _ _)
    k u

/-- **Two-space forward `Wkp.seminorm` scaling on preimages (`1 ≤ p ≤ ∞`).** For `F x = B x + b`
with `U = F ⁻¹' W` and any derivative order `j ≤ k`,
`|u ∘ F|_{j,p,U} ≤ ‖B‖ ^ j * (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal`
`* |u|_{j,p,W}`. -/
theorem seminorm_compAffineEquiv_le_of_isAddHaarMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : E ≃L[ℝ] E') (b : E') (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) {j k : ℕ}
    (hj : j ≤ k) (u : Wkp ν W p k) :
    seminorm k j hj (compAffineEquiv μ B b hUW k u) ≤
      ‖(B : E →L[ℝ] E')‖ ^ j * (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal *
        seminorm k j hj u := by
  rw [compAffineEquiv_apply]
  exact seminorm_compAffineL_le_of_isAddHaarMeasure μ B b (hUW ▸ mapsTo_preimage _ _) hj u

/-- **Two-space reverse `Wkp.seminorm` scaling on preimages (`1 ≤ p ≤ ∞`).** For `F x = B x + b`
with `U = F ⁻¹' W` and any derivative order `j ≤ k`,
`|u|_{j,p,W} ≤ ‖B.symm‖ ^ j * (Measure.addHaarScalarFactor (μ.map B) ν : ℝ)⁻¹ ^ (1 / p).toReal`
`* |u ∘ F|_{j,p,U}`. -/
theorem seminorm_le_mul_seminorm_compAffineEquiv_of_isAddHaarMeasure (μ : Measure E)
    [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) {j k : ℕ} (hj : j ≤ k) (u : Wkp ν W p k) :
    seminorm k j hj u ≤
      ‖(B.symm : E' →L[ℝ] E)‖ ^ j *
        (Measure.addHaarScalarFactor (μ.map B) ν : ℝ)⁻¹ ^ (1 / p).toReal *
        seminorm k j hj (compAffineEquiv μ B b hUW k u) := by
  have h := seminorm_compAffineEquiv_le_of_isAddHaarMeasure (ν := μ) (p := p) ν B.symm (-B.symm b)
    (B.toLinearEquiv.eq_preimage_symm_add_neg b hUW) hj (compAffineEquiv μ B b hUW k u)
  rwa [← compAffineEquiv_symm μ B b hUW k, ContinuousLinearEquiv.symm_apply_apply,
    Measure.addHaarScalarFactor_map_continuousLinearEquiv_symm μ ν B, NNReal.coe_inv] at h

/-- **Two-space reverse order-by-order seminorm scaling (`1 ≤ p ≤ ∞`).** For `F x = B x + b` with
`U = F ⁻¹' W`,
`|u|_{k+1,p,W} ≤ ‖B.symm‖ ^ (k + 1) * (Measure.addHaarScalarFactor (μ.map B) ν : ℝ)⁻¹ ^`
`(1 / p).toReal * |u ∘ F|_{k+1,p,U}`. -/
theorem norm_iteratedGradient_le_mul_norm_iteratedGradient_compAffineEquiv_of_isAddHaarMeasure
    (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (u : Wkp ν W p (k + 1)) :
    ‖iteratedGradient k u‖ ≤
      ‖(B.symm : E' →L[ℝ] E)‖ ^ (k + 1) *
        (Measure.addHaarScalarFactor (μ.map B) ν : ℝ)⁻¹ ^ (1 / p).toReal *
        ‖iteratedGradient k (compAffineEquiv μ B b hUW (k + 1) u)‖ := by
  have h := seminorm_le_mul_seminorm_compAffineEquiv_of_isAddHaarMeasure μ B b hUW
    (le_refl (k + 1)) u
  rwa [seminorm_succ_self_apply, seminorm_succ_self_apply] at h

/-- **Two-space Ciarlet forward geometric `Wkp.seminorm` bound.** For any derivative order
`j ≤ k`, if `U = (fun x ↦ B x + b) ⁻¹' W`, `W` is bounded, and `U` contains a ball of positive
radius `ρ'`, then `seminorm k j hj (compAffineEquiv μ B b hUW k u)` is bounded by
`(diam W / (2 * ρ')) ^ j * (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal *`
`seminorm k j hj u`. -/
theorem seminorm_compAffineEquiv_le_of_ball_subset_of_isAddHaarMeasure (μ : Measure E)
    [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) {y : E} {ρ' : ℝ} (hρ' : 0 < ρ')
    (hbdd : Bornology.IsBounded (W : Set E')) (hball : Metric.ball y ρ' ⊆ (U : Set E))
    {j k : ℕ} (hj : j ≤ k) (u : Wkp ν W p k) :
    seminorm k j hj (compAffineEquiv μ B b hUW k u) ≤
      (Metric.diam (W : Set E') / (2 * ρ')) ^ j *
        (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal * seminorm k j hj u :=
  (seminorm_compAffineEquiv_le_of_isAddHaarMeasure μ B b hUW hj u).trans <| by
    gcongr; exact (B : E →L[ℝ] E').opNorm_le_diam_div_two_mul_of_mapsTo_add_ball hρ' hbdd
      (fun x hx ↦ hUW ▸ hball hx)

/-- **Two-space Ciarlet reverse geometric `Wkp.seminorm` bound.** For any derivative order
`j ≤ k`, if `U = (fun x ↦ B x + b) ⁻¹' W`, `U` is bounded, and `W` contains a ball of positive
radius `ρ`, then `seminorm k j hj u` is bounded by
`(diam U / (2 * ρ)) ^ j * (Measure.addHaarScalarFactor (μ.map B) ν : ℝ)⁻¹ ^ (1 / p).toReal *`
`seminorm k j hj (compAffineEquiv μ B b hUW k u)`. -/
theorem seminorm_le_mul_seminorm_compAffineEquiv_of_ball_subset_of_isAddHaarMeasure (μ : Measure E)
    [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E') (b : E')
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) {z : E'} {ρ : ℝ} (hρ : 0 < ρ)
    (hbdd : Bornology.IsBounded (U : Set E)) (hball : Metric.ball z ρ ⊆ (W : Set E'))
    {j k : ℕ} (hj : j ≤ k) (u : Wkp ν W p k) :
    seminorm k j hj u ≤
      (Metric.diam (U : Set E) / (2 * ρ)) ^ j *
        (Measure.addHaarScalarFactor (μ.map B) ν : ℝ)⁻¹ ^ (1 / p).toReal *
        seminorm k j hj (compAffineEquiv μ B b hUW k u) :=
  (seminorm_le_mul_seminorm_compAffineEquiv_of_isAddHaarMeasure μ B b hUW hj u).trans <| by
    gcongr; exact B.opNorm_symm_le_diam_div_two_mul_of_ball_subset hρ hbdd hUW.symm.subset hball

end Wkp

end GeneralSpaces

/-! ### Same-space order-by-order seminorm scaling, Ciarlet geometric bounds, and homotheties -/

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U W : Opens E}

namespace Wkp

/-- **Order-zero upper bound under `MapsTo`.** For `x ↦ B x + b` mapping `U` into `W`, the `Lᵖ`
value norm of `compAffineL μ B b hUW k u` is bounded by `|det B|⁻¹ ^ (1 / p).toReal * ‖value k u‖`
(with exponent `0`, hence factor `1`, at `p = ∞`). -/
theorem norm_value_compAffineL_le (B : E ≃L[ℝ] E) (b : E)
    (hUW : MapsTo (fun x ↦ B x + b) U W) (k : ℕ) (u : Wkp μ W p k) :
    ‖value k (compAffineL μ B b hUW k u)‖ ≤
      |LinearMap.det (B : E →ₗ[ℝ] E)|⁻¹ ^ (1 / p).toReal * ‖value k u‖ := by
  simpa only [Measure.addHaarScalarFactor_map_continuousLinearEquiv μ B] using
    norm_value_compAffineL_le_of_isAddHaarMeasure μ B b hUW k u

/-- **Order-`k + 1` upper bound under `MapsTo`.** For `x ↦ B x + b` mapping `U` into `W`, the
highest weak-derivative norm scales by at most `‖B‖ ^ (k + 1) * |det B|⁻¹ ^ (1 / p).toReal`, with
zero lower-order mixing and valid for every `1 ≤ p ≤ ∞`. -/
theorem norm_iteratedGradient_compAffineL_le (B : E ≃L[ℝ] E) (b : E)
    (hUW : MapsTo (fun x ↦ B x + b) U W) (k : ℕ) (u : Wkp μ W p (k + 1)) :
    ‖iteratedGradient k (compAffineL μ B b hUW (k + 1) u)‖ ≤
      ‖(B : E →L[ℝ] E)‖ ^ (k + 1) * |LinearMap.det (B : E →ₗ[ℝ] E)|⁻¹ ^ (1 / p).toReal *
        ‖iteratedGradient k u‖ := by
  simpa only [Measure.addHaarScalarFactor_map_continuousLinearEquiv μ B] using
    norm_iteratedGradient_compAffineL_le_of_isAddHaarMeasure μ B b hUW k u

/-- **Seminorm upper bound under `MapsTo` (`1 ≤ p ≤ ∞`).** For any derivative order `j ≤ k`,
`|compAffineL μ B b hUW k u|_{j,p,U} ≤ ‖B‖ ^ j * |det B|⁻¹ ^ (1 / p).toReal * |u|_{j,p,W}`. -/
theorem seminorm_compAffineL_le (B : E ≃L[ℝ] E) (b : E)
    (hUW : MapsTo (fun x ↦ B x + b) U W) {j k : ℕ} (hj : j ≤ k) (u : Wkp μ W p k) :
    seminorm k j hj (compAffineL μ B b hUW k u) ≤
      ‖(B : E →L[ℝ] E)‖ ^ j * |LinearMap.det (B : E →ₗ[ℝ] E)|⁻¹ ^ (1 / p).toReal *
        seminorm k j hj u := by
  simpa only [Measure.addHaarScalarFactor_map_continuousLinearEquiv μ B] using
    seminorm_compAffineL_le_of_isAddHaarMeasure μ B b hUW hj u

/-- **Full Sobolev norm bound under `MapsTo` (`1 ≤ p ≤ ∞`).** For `x ↦ B x + b` mapping `U` into
`W`, `‖compAffineL μ B b hUW k u‖ ≤ |det B|⁻¹ ^ (1 / p).toReal * (max 1 ‖B‖) ^ k * ‖u‖`. -/
theorem norm_compAffineL_le (B : E ≃L[ℝ] E) (b : E)
    (hUW : MapsTo (fun x ↦ B x + b) U W) (k : ℕ) (u : Wkp μ W p k) :
    ‖compAffineL μ B b hUW k u‖ ≤
      |LinearMap.det (B : E →ₗ[ℝ] E)|⁻¹ ^ (1 / p).toReal * max 1 ‖(B : E →L[ℝ] E)‖ ^ k * ‖u‖ := by
  simpa only [Measure.addHaarScalarFactor_map_continuousLinearEquiv μ B] using
    norm_compAffineL_le_of_isAddHaarMeasure μ B b hUW k u

/-- **Operator-norm bound for `compAffineL` (`1 ≤ p ≤ ∞`).** For `x ↦ B x + b` mapping `U` into
`W`, `‖compAffineL (ν := μ) (p := p) μ B b hUW k‖ ≤ |det B|⁻¹ ^ (1 / p).toReal * (max 1 ‖B‖) ^ k`.
-/
theorem opNorm_compAffineL_le (μ : Measure E) [μ.IsAddHaarMeasure] (B : E ≃L[ℝ] E) (b : E)
    (hUW : MapsTo (fun x ↦ B x + b) U W) (k : ℕ) :
    ‖compAffineL (ν := μ) (p := p) μ B b hUW k‖ ≤
      |LinearMap.det (B : E →ₗ[ℝ] E)|⁻¹ ^ (1 / p).toReal * max 1 ‖(B : E →L[ℝ] E)‖ ^ k := by
  simpa only [Measure.addHaarScalarFactor_map_continuousLinearEquiv μ B] using
    opNorm_compAffineL_le_of_isAddHaarMeasure (ν := μ) μ B b hUW k

/-- **Exact order-zero scaling on preimages.** When `U = (fun x ↦ B x + b) ⁻¹' W`, the `Lᵖ` value
norm of `compAffineEquiv μ B b hUW k u` equals `|det B|⁻¹ ^ (1 / p).toReal * ‖value k u‖`. -/
@[simp]
theorem norm_value_compAffineEquiv (B : E ≃L[ℝ] E) (b : E)
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (u : Wkp μ W p k) :
    ‖value k (compAffineEquiv μ B b hUW k u)‖ =
      |LinearMap.det (B : E →ₗ[ℝ] E)|⁻¹ ^ (1 / p).toReal * ‖value k u‖ := by
  simpa only [Measure.addHaarScalarFactor_map_continuousLinearEquiv μ B] using
    norm_value_compAffineEquiv_of_isAddHaarMeasure μ B b hUW k u

/-- **Reverse exact order-zero scaling on preimages.** When `U = (fun x ↦ B x + b) ⁻¹' W`, the
`Lᵖ` value norm of `u` equals
`|det B| ^ (1 / p).toReal * ‖value k (compAffineEquiv μ B b hUW k u)‖`. -/
theorem norm_value_eq_mul_norm_value_compAffineEquiv (B : E ≃L[ℝ] E) (b : E)
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (u : Wkp μ W p k) :
    ‖value k u‖ =
      |LinearMap.det (B : E →ₗ[ℝ] E)| ^ (1 / p).toReal *
        ‖value k (compAffineEquiv μ B b hUW k u)‖ := by
  simpa only [Measure.addHaarScalarFactor_map_continuousLinearEquiv μ B, inv_inv] using
    norm_value_eq_mul_norm_value_compAffineEquiv_of_isAddHaarMeasure μ B b hUW k u

/-- **Forward order-by-order seminorm scaling (`1 ≤ p ≤ ∞`).** For `F x = B x + b` with
`U = F ⁻¹' W`,
`|u ∘ F|_{k+1,p,U} ≤ ‖B‖ ^ (k + 1) * |det B|⁻¹ ^ (1 / p).toReal * |u|_{k+1,p,W}`. -/
theorem norm_iteratedGradient_compAffineEquiv_le (B : E ≃L[ℝ] E) (b : E)
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (u : Wkp μ W p (k + 1)) :
    ‖iteratedGradient k (compAffineEquiv μ B b hUW (k + 1) u)‖ ≤
      ‖(B : E →L[ℝ] E)‖ ^ (k + 1) * |LinearMap.det (B : E →ₗ[ℝ] E)|⁻¹ ^ (1 / p).toReal *
        ‖iteratedGradient k u‖ := by
  simpa only [Measure.addHaarScalarFactor_map_continuousLinearEquiv μ B] using
    norm_iteratedGradient_compAffineEquiv_le_of_isAddHaarMeasure μ B b hUW k u

/-- **Forward `Wkp.seminorm` scaling on preimages (`1 ≤ p ≤ ∞`).** For `F x = B x + b` with
`U = F ⁻¹' W` and any derivative order `j ≤ k`,
`|u ∘ F|_{j,p,U} ≤ ‖B‖ ^ j * |det B|⁻¹ ^ (1 / p).toReal * |u|_{j,p,W}`. -/
theorem seminorm_compAffineEquiv_le (B : E ≃L[ℝ] E) (b : E)
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) {j k : ℕ} (hj : j ≤ k) (u : Wkp μ W p k) :
    seminorm k j hj (compAffineEquiv μ B b hUW k u) ≤
      ‖(B : E →L[ℝ] E)‖ ^ j * |LinearMap.det (B : E →ₗ[ℝ] E)|⁻¹ ^ (1 / p).toReal *
        seminorm k j hj u := by
  simpa only [Measure.addHaarScalarFactor_map_continuousLinearEquiv μ B] using
    seminorm_compAffineEquiv_le_of_isAddHaarMeasure μ B b hUW hj u

/-- **Reverse `Wkp.seminorm` scaling on preimages (`1 ≤ p ≤ ∞`).** For `F x = B x + b` with
`U = F ⁻¹' W` and any derivative order `j ≤ k`,
`|u|_{j,p,W} ≤ ‖B.symm‖ ^ j * |det B| ^ (1 / p).toReal * |u ∘ F|_{j,p,U}`. -/
theorem seminorm_le_mul_seminorm_compAffineEquiv (B : E ≃L[ℝ] E) (b : E)
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) {j k : ℕ} (hj : j ≤ k) (u : Wkp μ W p k) :
    seminorm k j hj u ≤
      ‖(B.symm : E →L[ℝ] E)‖ ^ j * |LinearMap.det (B : E →ₗ[ℝ] E)| ^ (1 / p).toReal *
        seminorm k j hj (compAffineEquiv μ B b hUW k u) := by
  simpa only [Measure.addHaarScalarFactor_map_continuousLinearEquiv μ B, inv_inv] using
    seminorm_le_mul_seminorm_compAffineEquiv_of_isAddHaarMeasure μ B b hUW hj u

/-- **Reverse order-by-order seminorm scaling (`1 ≤ p ≤ ∞`).** For `F x = B x + b` with
`U = F ⁻¹' W`,
`|u|_{k+1,p,W} ≤ ‖B.symm‖ ^ (k + 1) * |det B| ^ (1 / p).toReal * |u ∘ F|_{k+1,p,U}`. -/
theorem norm_iteratedGradient_le_mul_norm_iteratedGradient_compAffineEquiv (B : E ≃L[ℝ] E) (b : E)
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) (k : ℕ) (u : Wkp μ W p (k + 1)) :
    ‖iteratedGradient k u‖ ≤
      ‖(B.symm : E →L[ℝ] E)‖ ^ (k + 1) * |LinearMap.det (B : E →ₗ[ℝ] E)| ^ (1 / p).toReal *
        ‖iteratedGradient k (compAffineEquiv μ B b hUW (k + 1) u)‖ := by
  have h := seminorm_le_mul_seminorm_compAffineEquiv B b hUW (le_refl (k + 1)) u
  rwa [seminorm_succ_self_apply, seminorm_succ_self_apply] at h

/-- **Ciarlet forward geometric `Wkp.seminorm` bound.** For `F x = B x + b` and any derivative
order `j ≤ k`, if `U = F ⁻¹' W`, `W` is bounded, and `U` contains a ball of positive radius `ρ'`,
then
`|u ∘ F|_{j,p,U} ≤ (diam W / (2 * ρ')) ^ j * |det B|⁻¹ ^ (1 / p).toReal * |u|_{j,p,W}`. -/
theorem seminorm_compAffineEquiv_le_of_ball_subset (B : E ≃L[ℝ] E) (b : E)
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) {y : E} {ρ' : ℝ} (hρ' : 0 < ρ')
    (hbdd : Bornology.IsBounded (W : Set E)) (hball : Metric.ball y ρ' ⊆ (U : Set E))
    {j k : ℕ} (hj : j ≤ k) (u : Wkp μ W p k) :
    seminorm k j hj (compAffineEquiv μ B b hUW k u) ≤
      (Metric.diam (W : Set E) / (2 * ρ')) ^ j *
        |LinearMap.det (B : E →ₗ[ℝ] E)|⁻¹ ^ (1 / p).toReal * seminorm k j hj u := by
  simpa only [Measure.addHaarScalarFactor_map_continuousLinearEquiv μ B] using
    seminorm_compAffineEquiv_le_of_ball_subset_of_isAddHaarMeasure μ B b hUW hρ' hbdd hball hj u

/-- **Ciarlet reverse geometric `Wkp.seminorm` bound.** For `F x = B x + b` and any derivative
order `j ≤ k`, if `U = F ⁻¹' W`, `U` is bounded, and `W` contains a ball of positive radius `ρ`,
then
`|u|_{j,p,W} ≤ (diam U / (2 * ρ)) ^ j * |det B| ^ (1 / p).toReal * |u ∘ F|_{j,p,U}`. -/
theorem seminorm_le_mul_seminorm_compAffineEquiv_of_ball_subset (B : E ≃L[ℝ] E) (b : E)
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) {z : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hbdd : Bornology.IsBounded (U : Set E)) (hball : Metric.ball z ρ ⊆ (W : Set E))
    {j k : ℕ} (hj : j ≤ k) (u : Wkp μ W p k) :
    seminorm k j hj u ≤
      (Metric.diam (U : Set E) / (2 * ρ)) ^ j *
        |LinearMap.det (B : E →ₗ[ℝ] E)| ^ (1 / p).toReal *
        seminorm k j hj (compAffineEquiv μ B b hUW k u) := by
  simpa only [Measure.addHaarScalarFactor_map_continuousLinearEquiv μ B, inv_inv] using
    seminorm_le_mul_seminorm_compAffineEquiv_of_ball_subset_of_isAddHaarMeasure μ B b hUW hρ hbdd
      hball hj u

/-- **Ciarlet forward geometric seminorm bound.** For `F x = B x + b`, if `U = F ⁻¹' W`, `W` is
bounded, and `U` contains a ball of positive radius `ρ'`, then the `Lᵖ` norm of the `(k + 1)`-st
weak derivative satisfies
`|u ∘ F|_{k+1,p,U} ≤`
`(diam W / (2 * ρ')) ^ (k + 1) * |det B|⁻¹ ^ (1 / p).toReal * |u|_{k+1,p,W}`. -/
theorem norm_iteratedGradient_compAffineEquiv_le_of_ball_subset (B : E ≃L[ℝ] E) (b : E)
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) {y : E} {ρ' : ℝ} (hρ' : 0 < ρ')
    (hbdd : Bornology.IsBounded (W : Set E)) (hball : Metric.ball y ρ' ⊆ (U : Set E))
    (k : ℕ) (u : Wkp μ W p (k + 1)) :
    ‖iteratedGradient k (compAffineEquiv μ B b hUW (k + 1) u)‖ ≤
      (Metric.diam (W : Set E) / (2 * ρ')) ^ (k + 1) *
        |LinearMap.det (B : E →ₗ[ℝ] E)|⁻¹ ^ (1 / p).toReal * ‖iteratedGradient k u‖ := by
  have h := seminorm_compAffineEquiv_le_of_ball_subset B b hUW hρ' hbdd hball (le_refl (k + 1)) u
  rwa [seminorm_succ_self_apply, seminorm_succ_self_apply] at h

/-- **Ciarlet reverse geometric seminorm bound.** For `F x = B x + b`, if `U = F ⁻¹' W`, `U` is
bounded, and `W` contains a ball of positive radius `ρ`, then the `Lᵖ` norm of the `(k + 1)`-st
weak derivative satisfies
`|u|_{k+1,p,W} ≤ (diam U / (2 * ρ)) ^ (k + 1) * |det B| ^ (1 / p).toReal * |u ∘ F|_{k+1,p,U}`. -/
theorem norm_iteratedGradient_le_mul_norm_iteratedGradient_compAffineEquiv_of_ball_subset
    (B : E ≃L[ℝ] E) (b : E)
    (hUW : (U : Set E) = (fun x ↦ B x + b) ⁻¹' W) {z : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hbdd : Bornology.IsBounded (U : Set E)) (hball : Metric.ball z ρ ⊆ (W : Set E))
    (k : ℕ) (u : Wkp μ W p (k + 1)) :
    ‖iteratedGradient k u‖ ≤
      (Metric.diam (U : Set E) / (2 * ρ)) ^ (k + 1) *
        |LinearMap.det (B : E →ₗ[ℝ] E)| ^ (1 / p).toReal *
        ‖iteratedGradient k (compAffineEquiv μ B b hUW (k + 1) u)‖ := by
  have h := seminorm_le_mul_seminorm_compAffineEquiv_of_ball_subset B b hUW hρ hbdd hball
    (le_refl (k + 1)) u
  rwa [seminorm_succ_self_apply, seminorm_succ_self_apply] at h

/-! ### Exact scaling for homotheties `x ↦ r • x + b` -/

/-- **Exact order-zero dilation identity** along `x ↦ r • x + b` (`r ≠ 0`):
`‖value k (compAffineEquiv ...)‖ = |r|⁻¹ ^ (finrank ℝ E / p.toReal) * ‖value k u‖`. -/
theorem norm_value_compAffineEquiv_smulLeft {r : ℝ} (hr : r ≠ 0) (b : E)
    (hUW : (U : Set E) = (fun x ↦ ContinuousLinearEquiv.smulLeft (Units.mk0 r hr) x + b) ⁻¹' W)
    (k : ℕ) (u : Wkp μ W p k) :
    ‖value k (compAffineEquiv μ (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)) b hUW k u)‖ =
      |r|⁻¹ ^ ((Module.finrank ℝ E : ℝ) / p.toReal) * ‖value k u‖ := by
  rw [norm_value_compAffineEquiv, ContinuousLinearEquiv.abs_det_smulLeft_inv_rpow E hr p]

/-- **Exact order-`k + 1` dilation identity** along `x ↦ r • x + b` (`r ≠ 0`), valid for every
order `k` and every exponent `1 ≤ p ≤ ∞`: the highest weak-derivative norm scales by
`|r| ^ (k + 1) * |r|⁻¹ ^ (finrank ℝ E / p.toReal)`. -/
theorem norm_iteratedGradient_compAffineEquiv_smulLeft {r : ℝ} (hr : r ≠ 0) (b : E)
    (hUW : (U : Set E) = (fun x ↦ ContinuousLinearEquiv.smulLeft (Units.mk0 r hr) x + b) ⁻¹' W)
    (k : ℕ) (u : Wkp μ W p (k + 1)) :
    ‖iteratedGradient k
        (compAffineEquiv μ (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)) b hUW (k + 1) u)‖ =
      |r| ^ (k + 1) * |r|⁻¹ ^ ((Module.finrank ℝ E : ℝ) / p.toReal) * ‖iteratedGradient k u‖ := by
  set B : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)
  have hclm : (B : E →L[ℝ] E) = r • ContinuousLinearMap.id ℝ E := by
    ext v; simp [B, Units.smul_def]
  have hae : (iteratedGradient k (compAffineEquiv μ B b hUW (k + 1) u) :
      E → IteratedGradient E k) =ᵐ[μ.restrict U]
      fun x ↦ r ^ (k + 1) • iteratedGradient k u (B x + b) := by
    filter_upwards [iteratedGradient_compAffineEquiv_ae μ B b hUW k u] with x hx
    rw [hx, hclm, ContinuousLinearMap.iteratedGradientPullback_smul,
      ContinuousLinearMap.iteratedGradientPullback_id, smul_apply,
      ContinuousLinearMap.id_apply]
  rw [Lp.norm_eq_mul_abs_det_inv_rpow_of_ae_eq
      (iteratedGradient k (compAffineEquiv μ B b hUW (k + 1) u)) B b hUW (r ^ (k + 1)) hae,
    ContinuousLinearEquiv.abs_det_smulLeft_inv_rpow E hr p, Real.norm_eq_abs, abs_pow]

/-- **Exact `Wkp.seminorm` dilation identity** along `x ↦ r • x + b` (`r ≠ 0`), valid for every
derivative order `j ≤ k` and every exponent `1 ≤ p ≤ ∞`:
`|u (r • · + b)|_{j,p,U} = |r| ^ j * |r|⁻¹ ^ (finrank ℝ E / p.toReal) * |u|_{j,p,W}`. -/
theorem seminorm_compAffineEquiv_smulLeft {r : ℝ} (hr : r ≠ 0) (b : E)
    (hUW : (U : Set E) = (fun x ↦ ContinuousLinearEquiv.smulLeft (Units.mk0 r hr) x + b) ⁻¹' W)
    {j k : ℕ} (hj : j ≤ k) (u : Wkp μ W p k) :
    seminorm k j hj
        (compAffineEquiv μ (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)) b hUW k u) =
      |r| ^ j * |r|⁻¹ ^ ((Module.finrank ℝ E : ℝ) / p.toReal) * seminorm k j hj u := by
  cases j with
  | zero => simpa only [seminorm_zero_apply, pow_zero, one_mul] using
      norm_value_compAffineEquiv_smulLeft hr b hUW k u
  | succ j => rw [seminorm_succ_apply, seminorm_succ_apply, toOrderL_compAffineEquiv]
              exact norm_iteratedGradient_compAffineEquiv_smulLeft hr b hUW j (toOrderL hj u)

end Wkp

end Scaling

/-! ### Concrete checks on intervals -/

section Examples

private theorem opensIoo_0_1_eq : (Opens.Ioo (0 : ℝ) 1 : Set ℝ) =
    (fun x : ℝ ↦ (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero) : ℝ ≃L[ℝ] ℝ)
      x + 1) ⁻¹' (Opens.Ioo (1 : ℝ) 3 : Set ℝ) := by
  ext x
  simp only [Opens.coe_Ioo, mem_preimage, mem_Ioo,
    ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
  exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩

example (u : Wkp volume (Opens.Ioo (1 : ℝ) 3) 2 1) :
    ‖Wkp.value 1 (Wkp.compAffineEquiv volume _ 1 opensIoo_0_1_eq 1 u)‖ =
        (2 : ℝ)⁻¹ ^ (1 / 2 : ℝ) * ‖Wkp.value 1 u‖ ∧
      ‖Wkp.iteratedGradient 0 (Wkp.compAffineEquiv volume _ 1 opensIoo_0_1_eq 1 u)‖ =
        2 * (2 : ℝ)⁻¹ ^ (1 / 2 : ℝ) * ‖Wkp.iteratedGradient 0 u‖ := by
  refine ⟨?_, ?_⟩
  · simpa [Module.finrank_self] using
      Wkp.norm_value_compAffineEquiv_smulLeft two_ne_zero (1 : ℝ) opensIoo_0_1_eq 1 u
  · simpa [Module.finrank_self] using
      Wkp.norm_iteratedGradient_compAffineEquiv_smulLeft two_ne_zero (1 : ℝ) opensIoo_0_1_eq 0 u

example (u : Wkp volume (Opens.Ioo (1 : ℝ) 3) ⊤ 2) :
    ‖Wkp.iteratedGradient 1 (Wkp.compAffineEquiv volume _ 1 opensIoo_0_1_eq 2 u)‖ =
      4 * ‖Wkp.iteratedGradient 1 u‖ := by
  have h := Wkp.norm_iteratedGradient_compAffineEquiv_smulLeft two_ne_zero (1 : ℝ)
    opensIoo_0_1_eq 1 u
  norm_num [ENNReal.toReal_top] at h
  exact h

end Examples

end TauCeti
