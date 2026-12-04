/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Bounds
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
public import TauCeti.Analysis.Calculus.IteratedGradient.Pullback
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Affine scaling of Sobolev seminorms

For an invertible affine map, the chain rule involves only the derivative of the same order.
This gives the order-dependent bound for precomposition, including the essential supremum
exponent.

## References

* P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, §3.1.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal

namespace TauCeti.Wkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {U V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An invertible affine map taking the source into the target is a change of variables
of every order, with constants given by its linear part. -/
theorem IsChangeOfVariables.continuousLinearEquiv_add (B : E ≃L[ℝ] E) (b : E)
    (hmaps : MapsTo (fun x => B x + b) U V) :
    IsChangeOfVariables k U V (fun x => B x + b) ‖(B : E →L[ℝ] E)‖ |(B : E →L[ℝ] E).det| where
  contDiffOn := (B.contDiff.add contDiff_const).contDiffOn
  differentiableOn := (B.differentiable.add_const b).differentiableOn
  injOn := ((add_left_injective b).comp B.injective).injOn
  mapsTo := hmaps
  norm_iteratedFDeriv_le i hi hik x hx := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [iteratedFDeriv_succ_add_const]
    exact (continuousLinearEquiv (k := k) B (V := ⊤) (fun _ _ => trivial)).norm_iteratedFDeriv_le
      (n + 1) (Nat.succ_pos _) hik x hx
  pos := abs_pos.2 (LinearEquiv.isUnit_det' B.toLinearEquiv).ne_zero
  le_abs_det x _ := by rw [fderiv_add_const, B.fderiv]

/-- Truncating a Sobolev function after precomposition is precomposition after truncation. -/
theorem toOrderL_compL {Φ : E → E} {L c : ℝ} (h : IsChangeOfVariables k U V Φ L c)
    {j : ℕ} (hj : j ≤ k) (u : Wkp mu V p k) :
    toOrderL hj (compL h u) = compL (h.mono hj) (toOrderL hj u) := by
  apply ext j
  apply Lp.ext
  rw [value_toOrderL]
  filter_upwards [value_compL_ae h u, value_compL_ae (h.mono hj) (toOrderL hj u)] with x hx hy
  rw [hx, hy, value_toOrderL]

/-- The highest weak derivative of a Sobolev function pulled back by an invertible affine map is
the pullback of the original derivative evaluated at that affine map, almost everywhere. -/
theorem iteratedGradient_compL_continuousLinearEquiv_add_ae
    (B : E ≃L[ℝ] E) (b : E) (hmaps : MapsTo (fun x => B x + b) U V)
    (j : ℕ) (u : Wkp mu V p (j + 1)) :
    iteratedGradient j
      (compL (IsChangeOfVariables.continuousLinearEquiv_add (k := j + 1) B b hmaps) u)
      =ᵐ[mu.restrict U] fun x =>
        (B : E →L[ℝ] E).iteratedGradientPullbackL j (iteratedGradient j u (B x + b)) := by
  induction j with
  | zero =>
    simpa only [firstOrder_zero, ← iteratedGradient_zero,
      ContinuousLinearMap.iteratedGradientPullbackL_zero,
      fderiv_add_const, B.fderiv] using
      gradient_firstOrder_compL_ae (k := 0)
        (IsChangeOfVariables.continuousLinearEquiv_add B b hmaps) u
  | succ j ih =>
    let h : IsChangeOfVariables (j + 2) U V (fun x => B x + b)
        ‖(B : E →L[ℝ] E)‖ |(B : E →L[ℝ] E).det| :=
      IsChangeOfVariables.continuousLinearEquiv_add B b hmaps
    have hlow := ih (lowerOrder (j + 1) u)
    have hw := hasWeakFDerivOn_iteratedGradient j (compL h u)
    rw [lowerOrder_compL] at hw
    have hu := ((hasWeakFDerivOn_iteratedGradient j u).comp_continuousLinearEquiv_add
      B b hmaps).clm_comp ((B : E →L[ℝ] E).iteratedGradientPullbackL j)
    exact (hw.congr_ae hlow).ae_eq (hu.congr_ae_deriv
      (Filter.Eventually.of_forall fun x =>
        (ContinuousLinearMap.iteratedGradientPullbackL_succ_apply (B : E →L[ℝ] E) j
          (iteratedGradient (j + 1) u (B x + b))).symm))

/-- Under an invertible affine change of variables with linear part B, the order-j
Sobolev seminorm increases by at most the jth power of the norm of B times the absolute
determinant to the power -1/p, for all j ≤ k and all exponents 1 ≤ p ≤ ∞.
The domain need only map into the target. -/
theorem seminorm_compL_continuousLinearEquiv_add_le
    (B : E ≃L[ℝ] E) (b : E) (hmaps : MapsTo (fun x => B x + b) U V)
    (j : ℕ) (hj : j ≤ k) (u : Wkp mu V p k) :
    seminorm k j hj (compL (IsChangeOfVariables.continuousLinearEquiv_add (k := k) B b hmaps) u) ≤
      ‖(B : E →L[ℝ] E)‖ ^ j * |(B : E →L[ℝ] E).det| ^ (-1 / p.toReal) * seminorm k j hj u := by
  let h : IsChangeOfVariables k U V (fun x => B x + b)
      ‖(B : E →L[ℝ] E)‖ |(B : E →L[ℝ] E).det| :=
    IsChangeOfVariables.continuousLinearEquiv_add B b hmaps
  have hexp : |(B : E →L[ℝ] E).det|⁻¹ ^ (1 / p).toReal =
      |(B : E →L[ℝ] E).det| ^ (-1 / p.toReal) := by
    rw [Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)]
    simp [neg_div]
  cases j with
  | zero =>
    simpa only [seminorm_zero_apply, pow_zero, one_mul, ← hexp] using norm_value_compL_le h u
  | succ j =>
    simp only [seminorm_succ_apply, ← hexp]
    rw [toOrderL_compL h hj u, mul_assoc]
    have hae := iteratedGradient_compL_continuousLinearEquiv_add_ae B b hmaps j (toOrderL hj u)
    have hbound := (h.mono hj).lpNorm_le_of_ae_le_mul_comp U.isOpen.measurableSet subset_rfl
      hmaps (K := ‖(B : E →L[ℝ] E)‖ ^ (j + 1)) (by positivity)
      (Lp.aestronglyMeasurable (iteratedGradient j (compL (h.mono hj) (toOrderL hj u))))
      (Lp.memLp (iteratedGradient j (toOrderL hj u))) (by
        filter_upwards [hae] with x hx
        rw [hx]
        exact ContinuousLinearMap.norm_iteratedGradientPullbackL_apply_le _ _ _)
    simpa only [Lp.norm_def, toReal_eLpNorm] using hbound

/-- Affine scaling of all Sobolev seminorms on the inverse image of an open set, including
the exponent infinity. Both the forward and inverse scaling inequalities hold. -/
theorem exists_affine_scaling (B : E ≃L[ℝ] E) (b : E)
    (hUV : (U : Set E) = (fun x => B x + b) ⁻¹' (V : Set E))
    (u : Wkp mu V p k) :
    ∃ v : Wkp mu U p k,
      (value k v : E → ℝ) =ᵐ[mu.restrict U] (fun x => value k u (B x + b)) ∧
      (∀ j (hj : j ≤ k), seminorm k j hj v ≤
        ‖(B : E →L[ℝ] E)‖ ^ j * |(B : E →L[ℝ] E).det| ^ (-1 / p.toReal) *
          seminorm k j hj u) ∧
      ∀ j (hj : j ≤ k), seminorm k j hj u ≤
        ‖(B.symm : E →L[ℝ] E)‖ ^ j * |(B : E →L[ℝ] E).det| ^ (1 / p.toReal) *
          seminorm k j hj v := by
  have hmaps : MapsTo (fun x => B x + b) U V := hUV ▸ mapsTo_preimage _ _
  let h := IsChangeOfVariables.continuousLinearEquiv_add (k := k) B b hmaps
  have hinv : RightInvOn (fun x => B.symm x + -(B.symm b)) (fun x => B x + b) V := by
    intro x _
    simp
  have hmaps' : MapsTo (fun x => B.symm x + -(B.symm b)) V U := by
    rw [hUV]
    intro x hx
    simpa only [mem_preimage, hinv hx] using hx
  let h' := IsChangeOfVariables.continuousLinearEquiv_add (k := k) B.symm (-(B.symm b)) hmaps'
  refine ⟨compL h u, value_compL_ae h u,
    fun j hj => seminorm_compL_continuousLinearEquiv_add_le B b hmaps j hj u, fun j hj => ?_⟩
  have he := compL_compL_of_rightInvOn h h' hinv u
  have hb := seminorm_compL_continuousLinearEquiv_add_le B.symm (-(B.symm b)) hmaps' j hj
    (compL h u)
  rw [he] at hb
  simpa [abs_inv, Real.inv_rpow, Real.rpow_neg, abs_nonneg, neg_div] using hb

end TauCeti.Wkp
