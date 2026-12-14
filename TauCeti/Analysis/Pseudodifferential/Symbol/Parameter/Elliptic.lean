/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Basic
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.IteratedFDeriv.ContinuousLinearMapInverse
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Parameter-elliptic symbols and their inverses

A strongly parameter-dependent symbol `a((x, ξ), z)` of order `m` (`TauCeti.ParameterSymbol`) is
*elliptic with parameter* (`TauCeti.ParameterSymbol.IsElliptic`) when its values are invertible on
`ℝⁿ × ℝⁿ × Λ` with `‖a((x, ξ), z)⁻¹‖ ≤ C (1 + ‖ξ‖ + ‖z‖ ^ (1 / 2)) ^ (-m)` locally uniformly in
the position `x`. Its pointwise inverse is then a parameter-dependent symbol of order `-m`
(`TauCeti.ParameterSymbol.inverse`).

## Main results

* `TauCeti.ParameterSymbol.IsElliptic`, `TauCeti.ParameterSymbol.inverse`: **uniform inverse
  estimates**. The pointwise inverse of a parameter-elliptic symbol of order `m` has order `-m`;
* `TauCeti.ParameterSymbol.parameterWeight_sq_le_mul_add_norm`,
  `TauCeti.ParameterSymbol.isInvertible_smul_id_and_norm_inverse_le`,
  `TauCeti.ParameterSymbol.isInvertible_ofReal_sub_smul_id_and_norm_inverse_le`: pointwise
  inverse estimates in a sector for scalar symbols `q • id - z` with real positive definite
  principal part `q ≥ μ ‖ξ‖²`;
* `TauCeti.ParameterSymbol.isElliptic_add`: adding a perturbation bounded by a multiple of
  `(1 + ‖ξ‖ + ‖z‖ ^ (1 / 2)) ^ (m - 1)` to a symbol of order `m` with inverse bounded by a
  multiple of `(1 + ‖ξ‖ + ‖z‖ ^ (1 / 2)) ^ (-m)`, both uniformly in the position, keeps it
  elliptic with parameter at spectral parameters of large modulus.

## Implementation notes

The inverse estimates come from `TauCeti.exists_norm_iteratedFDeriv_clm_inverse_le`, an induction
on the order from `∂ᵤ(a⁻¹) = -a⁻¹ (∂ᵤ a) a⁻¹`, applied to the dilated pullback at each point
`p = ((x, ξ), z)`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §9.
* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
-/

public section

noncomputable section

namespace TauCeti

namespace ParameterSymbol

variable {n : ℕ} {Λ : TopologicalSpace.Opens ℂ} {V W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

/-- A parameter-dependent symbol of order `m` is *elliptic with parameter* if its values are
invertible at every point with spectral parameter in `Λ`, and the inverse satisfies the bound of
order `-m`, locally uniformly in the position:
`‖a((x, ξ), z)⁻¹‖ ≤ C (1 + ‖ξ‖ + ‖z‖ ^ (1 / 2)) ^ (-m)`. -/
structure IsElliptic (a : ParameterSymbol n Λ V W m) : Prop where
  isInvertible : ∀ x ξ, ∀ z ∈ Λ, (a.coefficient ((x, ξ), z)).IsInvertible
  exists_bound : ∀ K : Set (CoordinateSpace n), IsCompact K → ∃ C : ℝ, ∀ x ∈ K, ∀ ξ, ∀ z ∈ Λ,
    ‖(a.coefficient ((x, ξ), z)).inverse‖ ≤ C * parameterWeight ξ z ^ (-m)

/-- **The inverse of a parameter-elliptic symbol.** The pointwise inverse
`((x, ξ), z) ↦ a((x, ξ), z)⁻¹` of a symbol of order `m` that is elliptic with parameter is a
parameter-dependent symbol of order `-m`. -/
def inverse [CompleteSpace V] (a : ParameterSymbol n Λ V W m) (ha : a.IsElliptic) :
    ParameterSymbol n Λ W V (-m) where
  coefficient p := (a.coefficient p).inverse
  contDiffOn_coefficient :=
    a.contDiffOn_coefficient.clm_inverse fun p hp => ha.isInvertible _ _ _ hp.2
  coefficient_of_notMem p hp := by
    rw [a.coefficient_of_notMem p hp, ContinuousLinearMap.inverse_zero]
  exists_bound K hK k := by
    obtain ⟨A, -, hA⟩ := a.exists_bound_le hK k
    obtain ⟨B, hB⟩ := ha.exists_bound K hK
    obtain ⟨c, hc⟩ := exists_norm_iteratedFDeriv_clm_inverse_le
      (𝕜 := ℂ) (E := (CoordinateSpace n × CoordinateSpace n) × ℂ) (V := V) (W := W) k A B
    refine ⟨max c 0, le_max_right _ _, fun x hx ξ z hz => ?_⟩
    have hs := Real.rpow_pos_of_pos (parameterWeight_pos ξ z) m
    obtain ⟨hU, h0, haT⟩ := contDiffOn_comp_parameterDilation Λ.isOpen a.contDiffOn_coefficient
      (p := ((x, ξ), z)) hz (parameterWeight ξ z)
    rw [parameterIteratedFDeriv_eq_iteratedFDeriv_comp]
    have hT := (haT.contDiffAt (hU.mem_nhds h0)).of_le (m := k) (by exact_mod_cast le_top)
    have h := hc _ 0 _ hs hT (by simpa using ha.isInvertible x ξ z hz)
      (fun j hj => ?_) ?_ k le_rfl
    · refine h.trans ?_
      rw [Real.rpow_neg (parameterWeight_pos ξ z).le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.2 hs.le)
    · rw [← parameterIteratedFDeriv_eq_iteratedFDeriv_comp]
      exact hA j hj x hx ξ z hz
    · simpa [Real.rpow_neg (parameterWeight_pos ξ z).le, div_eq_mul_inv] using hB x hx ξ z hz

@[simp]
theorem coefficient_inverse [CompleteSpace V] (a : ParameterSymbol n Λ V W m) (ha : a.IsElliptic)
    (p : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    (a.inverse ha).coefficient p = (a.coefficient p).inverse := (rfl)

theorem coefficient_comp_coefficient_inverse [CompleteSpace V] {a : ParameterSymbol n Λ V W m}
    (ha : a.IsElliptic) (x ξ : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :
    (a.coefficient ((x, ξ), z)).comp ((a.inverse ha).coefficient ((x, ξ), z)) =
      ContinuousLinearMap.id ℂ W :=
  (ha.isInvertible x ξ z hz).self_comp_inverse

theorem coefficient_inverse_comp_coefficient [CompleteSpace V] {a : ParameterSymbol n Λ V W m}
    (ha : a.IsElliptic) (x ξ : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :
    ((a.inverse ha).coefficient ((x, ξ), z)).comp (a.coefficient ((x, ξ), z)) =
      ContinuousLinearMap.id ℂ V :=
  (ha.isInvertible x ξ z hz).inverse_comp_self

/-! ### Scalar inverse estimates -/

/-- **The weight estimate.** If `μ ‖ξ‖² ≤ q` and `δ ≤ q + ‖z‖` with `μ, δ > 0`, then the squared
weight `(1 + ‖ξ‖ + ‖z‖ ^ (1 / 2))²` is at most `3 (1 + μ⁻¹ + δ⁻¹) (q + ‖z‖)`. This turns lower
bounds `‖q - z‖ ≥ c (q + ‖z‖)` into the inverse estimates of parameter-ellipticity. -/
theorem parameterWeight_sq_le_mul_add_norm {q μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ)
    {ξ : CoordinateSpace n} {z : ℂ} (hq : μ * ‖ξ‖ ^ 2 ≤ q) (hzδ : δ ≤ q + ‖z‖) :
    parameterWeight ξ z ^ 2 ≤ 3 * (1 + μ⁻¹ + δ⁻¹) * (q + ‖z‖) := by
  have hsqrt := Real.sq_sqrt (norm_nonneg z)
  have h3 : parameterWeight ξ z ^ 2 ≤ 3 * (1 + ‖ξ‖ ^ 2 + ‖z‖) := by
    rw [parameterWeight_def]
    nlinarith [sq_nonneg (1 - ‖ξ‖), sq_nonneg (1 - Real.sqrt ‖z‖),
      sq_nonneg (‖ξ‖ - Real.sqrt ‖z‖)]
  have h1 : 1 ≤ δ⁻¹ * (q + ‖z‖) := by
    rw [inv_mul_eq_div, one_le_div hδ]
    exact hzδ
  have hξ : ‖ξ‖ ^ 2 ≤ μ⁻¹ * (q + ‖z‖) := by
    rw [inv_mul_eq_div, le_div_iff₀ hμ]
    nlinarith [norm_nonneg z]
  nlinarith [norm_nonneg z, inv_pos.2 hμ, inv_pos.2 hδ]

variable (V) in
/-- If `κ w² ≤ ‖c‖` for the weight `w = 1 + ‖ξ‖ + ‖z‖ ^ (1 / 2)` and `κ > 0`, then `c • id` is
invertible, with inverse bounded by `κ⁻¹ w ^ (-2)`: the pointwise form of parameter-ellipticity of
order `2` for scalar symbols. -/
theorem isInvertible_smul_id_and_norm_inverse_le {c : ℂ} {κ : ℝ} (hκ : 0 < κ)
    {ξ : CoordinateSpace n} {z : ℂ} (h : κ * parameterWeight ξ z ^ 2 ≤ ‖c‖) :
    (c • ContinuousLinearMap.id ℂ V).IsInvertible ∧
      ‖(c • ContinuousLinearMap.id ℂ V).inverse‖ ≤ κ⁻¹ * parameterWeight ξ z ^ (-2 : ℝ) := by
  have hpos := mul_pos hκ (pow_pos (parameterWeight_pos ξ z) 2)
  have hne : c ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at h
    exact hpos.not_ge h
  refine ⟨(ContinuousLinearMap.isInvertible_smul_iff hne).2
    (ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℂ V)), ?_⟩
  rw [ContinuousLinearMap.inverse_smul, ContinuousLinearMap.inverse_id,
    Real.rpow_neg (parameterWeight_pos ξ z).le, Real.rpow_two, ← mul_inv]
  calc ‖c⁻¹ • ContinuousLinearMap.id ℂ V‖
      ≤ ‖c⁻¹‖ := (ContinuousLinearMap.opNorm_smul_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)
    _ = ‖c‖⁻¹ := norm_inv _
    _ ≤ _ := inv_anti₀ hpos h

variable (V) in
/-- **Inverse estimate in a sector.** Let `q ≥ μ ‖ξ‖²` be real, `μ > 0`, and let the spectral
parameter `z` lie in the sector `Re z ≤ c ‖z‖`, `c < 1`, with `δ ≤ q + ‖z‖`, `δ > 0`. Then
`(q - z) • id` is invertible, with inverse bounded by `κ⁻¹ w ^ (-2)` for
`κ = (1 - max c (-1)) / 2 / (3 (1 + μ⁻¹ + δ⁻¹))` and `w = 1 + ‖ξ‖ + ‖z‖ ^ (1 / 2)`. This is the
pointwise ellipticity estimate for symbols `q • id - z` with real scalar principal part, such as
`TauCeti.ParameterSymbol.shiftedLaplacian`. -/
theorem isInvertible_ofReal_sub_smul_id_and_norm_inverse_le {q μ c δ : ℝ} (hμ : 0 < μ)
    (hc : c < 1) (hδ : 0 < δ) {ξ : CoordinateSpace n} {z : ℂ} (hq : μ * ‖ξ‖ ^ 2 ≤ q)
    (hz : z.re ≤ c * ‖z‖) (hzδ : δ ≤ q + ‖z‖) :
    (((q : ℂ) - z) • ContinuousLinearMap.id ℂ V).IsInvertible ∧
      ‖(((q : ℂ) - z) • ContinuousLinearMap.id ℂ V).inverse‖ ≤
        ((1 - max c (-1)) / 2 / (3 * (1 + μ⁻¹ + δ⁻¹)))⁻¹ * parameterWeight ξ z ^ (-2 : ℝ) := by
  have hκ : 0 < 3 * (1 + μ⁻¹ + δ⁻¹) := by positivity
  have hq₀ : 0 ≤ q := (mul_nonneg hμ.le (sq_nonneg _)).trans hq
  refine isInvertible_smul_id_and_norm_inverse_le V
    (div_pos (by linarith [max_lt hc (by norm_num : (-1 : ℝ) < 1)]) hκ) ?_
  -- Sector estimate `‖q - z‖ ≥ (1 - max c (-1)) / 2 * (q + ‖z‖)`, then the weight estimate.
  calc (1 - max c (-1)) / 2 / (3 * (1 + μ⁻¹ + δ⁻¹)) * parameterWeight ξ z ^ 2
      ≤ (1 - max c (-1)) / 2 / (3 * (1 + μ⁻¹ + δ⁻¹)) * (3 * (1 + μ⁻¹ + δ⁻¹) * (q + ‖z‖)) :=
        mul_le_mul_of_nonneg_left (parameterWeight_sq_le_mul_add_norm hμ hδ hq hzδ)
          (div_nonneg (by linarith [max_lt hc (by norm_num : (-1 : ℝ) < 1)]) hκ.le)
    _ = (1 - max c (-1)) / 2 * (q + ‖z‖) := by field_simp
    _ ≤ _ := by simpa only [add_comm q] using Complex.mul_add_norm_le_norm_ofReal_sub hq₀ hz

/-! ### Lower-order perturbations -/

/-- **Lower-order perturbations of parameter-elliptic symbols.** Let `a` be a symbol of order `m`
that is invertible with `‖a((x, ξ), z)⁻¹‖ ≤ C w ^ (-m)`, and `r` a symbol with
`‖r((x, ξ), z)‖ ≤ D w ^ (m - 1)`, both uniformly in the position, where
`w = 1 + ‖ξ‖ + ‖z‖ ^ (1 / 2)`. If `2 C D ≤ 1 + ‖z‖ ^ (1 / 2)` for every `z ∈ Λ`, then `a + r` is
elliptic with parameter: the relative size `‖a⁻¹ r‖` of the perturbation is at most `C D / w`,
at most `1 / 2` at spectral parameters of large modulus. -/
theorem isElliptic_add [CompleteSpace V] {a r : ParameterSymbol n Λ V W m} {C D : ℝ}
    (ha : ∀ x ξ, ∀ z ∈ Λ, (a.coefficient ((x, ξ), z)).IsInvertible)
    (hC : ∀ x ξ, ∀ z ∈ Λ,
      ‖(a.coefficient ((x, ξ), z)).inverse‖ ≤ C * parameterWeight ξ z ^ (-m))
    (hD : ∀ x ξ, ∀ z ∈ Λ, ‖r.coefficient ((x, ξ), z)‖ ≤ D * parameterWeight ξ z ^ (m - 1))
    (hΛ : ∀ z ∈ Λ, 2 * C * D ≤ 1 + Real.sqrt ‖z‖) : (a + r).IsElliptic := by
  have key (x ξ : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :
      C * parameterWeight ξ z ^ (-m) *
        ‖(a + r).coefficient ((x, ξ), z) - a.coefficient ((x, ξ), z)‖ ≤ 1 / 2 := by
    have ht := parameterWeight_pos ξ z
    have hp (s : ℝ) := Real.rpow_pos_of_pos ht s
    have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC x ξ z hz)) (hp _)
    have hw : 1 + Real.sqrt ‖z‖ ≤ parameterWeight ξ z := by
      rw [parameterWeight_def]
      linarith [norm_nonneg ξ]
    rw [coefficient_add, Pi.add_apply, add_sub_cancel_left]
    calc C * parameterWeight ξ z ^ (-m) * ‖r.coefficient ((x, ξ), z)‖
        ≤ C * parameterWeight ξ z ^ (-m) * (D * parameterWeight ξ z ^ (m - 1)) := by
          gcongr
          exact hD x ξ z hz
      _ = C * D * parameterWeight ξ z ^ (-m + (m - 1)) := by
          rw [Real.rpow_add ht]
          ring
      _ = C * D / parameterWeight ξ z := by
          rw [show -m + (m - 1) = -1 by ring, Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ ht]
          linarith [hΛ z hz]
  refine ⟨fun x ξ z hz => (ha x ξ z hz).of_mul_norm_sub_lt (hC x ξ z hz)
    ((key x ξ hz).trans_lt (by norm_num)), fun K _ => ⟨2 * C, fun x _ ξ z hz => ?_⟩⟩
  refine ((ha x ξ z hz).norm_inverse_le_of_mul_norm_sub_lt (hC x ξ z hz)
    ((key x ξ hz).trans_lt (by norm_num))).trans ?_
  have hM : 0 ≤ C * parameterWeight ξ z ^ (-m) := (norm_nonneg _).trans (hC x ξ z hz)
  rw [div_le_iff₀ (by linarith [key x ξ hz])]
  nlinarith [key x ξ hz]

end ParameterSymbol

end TauCeti
