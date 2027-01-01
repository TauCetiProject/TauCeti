/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.PDE.Spectrum.Interval.SineBasis
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Cosine.Transfer
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Sine and cosine Hilbert bases on the unit interval

We pull back `TauCeti.PDE.sineHilbertBasis` along `TauCeti.PDE.lineEquiv`, indexing the
vectors by their positive frequencies. The cosine basis includes the constant mode.
Differentiation interchanges the two families up to a signed frequency factor.

`TauCeti.chebyshevCosineHilbertBasis` gives the cosine basis on `(0, π]`. Here we use its
orthogonality integral and the cosine completeness theorem on `(0, 1)` directly. This avoids
transporting the angular measure and rescaling the L² norm by `√π`.
-/

public section

noncomputable section

open MeasureTheory Real Set

namespace TauCeti

variable (c : Prop) [Decidable c]

/-- Normalized cosine (when `c` holds) or sine (otherwise) of frequency `m` on the unit
interval, extended to the real line. We retain the zero sine for derivative formulas. -/
def sineCosineMode (m : ℕ) (t : ℝ) : ℝ :=
  (if m = 0 then 1 else √2) * (if c then cos (m * π * t) else sin (m * π * t))

/-- The normalization is the same for sine and cosine at each positive frequency. -/
theorem sineCosineMode_def (m : ℕ) (t : ℝ) :
    sineCosineMode c m t =
      (if m = 0 then 1 else √2) * (if c then cos (m * π * t) else sin (m * π * t)) := (rfl)

/-- At zero frequency only the constant cosine survives. -/
@[simp]
theorem sineCosineMode_zero (t : ℝ) : sineCosineMode c 0 t = if c then 1 else 0 := by
  simp [sineCosineMode_def]

@[fun_prop]
theorem contDiff_sineCosineMode (m : ℕ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (sineCosineMode c m) := by
  unfold sineCosineMode
  split_ifs <;> fun_prop

/-- The interval modes switch between sine and cosine under differentiation. -/
theorem deriv_sineCosineMode (m : ℕ) (t : ℝ) :
    deriv (sineCosineMode c m) t =
      (if c then -(m * π) else m * π) * sineCosineMode (¬ c) m t := by
  have hd := (hasDerivAt_id' t).const_mul (m * π)
  unfold sineCosineMode
  by_cases hc : c
  · simp only [hc, not_true_eq_false, ite_false, ite_true]
    rw [(hd.cos.const_mul _).deriv]
    ring
  · simp only [hc, not_false_eq_true, ite_false, ite_true]
    rw [(hd.sin.const_mul _).deriv]
    ring

local notation "ν" => volume.restrict (Ioo (0 : ℝ) 1)

/-- Every interval mode is square integrable, including the zero-frequency sine. -/
theorem memLp_sineCosineMode (m : ℕ) : MemLp (sineCosineMode c m) 2 ν :=
  ((contDiff_sineCosineMode c m (r := 1)).continuous.continuousOn
    |>.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self).mono_exponent le_top

private theorem integral_mode_aux (m n : ℕ) (hm : ¬ c → 0 < m) :
    (∫ t in (0 : ℝ)..π, (if c then cos (m * t) else sin (m * t)) *
      (if c then cos (n * t) else sin (n * t))) =
      if m = n then (if m = 0 then π else π / 2) else 0 := by
  by_cases hc : c
  · have h := integral_chebyshevCosine_mul_chebyshevCosine_eq_ite m n
    simp only [chebyshevCosine_def] at h
    simp only [ite_eq_left hc, h]
    split_ifs with hmn hm
    · simp [← hmn, hm]
    · exact chebyshevTNormSq_of_ne_zero (hmn ▸ hm)
    · rfl
  · have h := integral_sin_int_mul_mul_sin_int_mul m n
    have hne : (m : ℤ) ≠ -n := by have := hm hc; omega
    rw [ite_eq_right hne, sub_zero] at h
    push_cast at h
    simp only [ite_eq_right hc, h, Int.ofNat_inj, ite_eq_right (hm hc).ne']

/-- Orthogonality on the unit interval, including the constant cosine. -/
theorem setIntegral_sineCosineMode_mul_sineCosineMode (m n : ℕ) (hm : ¬ c → 0 < m) :
    ∫ t in Ioo (0 : ℝ) 1, sineCosineMode c m t * sineCosineMode c n t =
      if m = n then 1 else 0 := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun t : ℝ ↦ (if c then cos (m * t) else sin (m * t)) *
      (if c then cos (n * t) else sin (n * t))) pi_ne_zero
  rw [mul_zero, mul_one, integral_mode_aux c m n hm, smul_eq_mul] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [sineCosineMode_def, mul_mul_mul_comm (if m = 0 then (1 : ℝ) else √2)
    _ (if n = 0 then (1 : ℝ) else √2), mul_assoc (m : ℝ) π, mul_assoc (n : ℝ) π]
  rw [intervalIntegral.integral_const_mul, h]
  by_cases hmn : m = n
  · subst n
    simp only [ite_true]
    split_ifs <;> simp [Real.mul_self_sqrt, pi_ne_zero]
    field_simp
  · simp [hmn]

private def cosineVector (m : ℕ) : Lp ℝ 2 ν :=
  (memLp_sineCosineMode True m).toLp _

private theorem coeFn_cosineVector (m : ℕ) :
    ⇑(cosineVector m) =ᵐ[ν] sineCosineMode True m :=
  MemLp.coeFn_toLp _

private theorem orthonormal_cosineVector : Orthonormal ℝ cosineVector := by
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  rw [L2.inner_eq_integral_mul (coeFn_cosineVector n),
    ← setIntegral_sineCosineMode_mul_sineCosineMode True m n (by simp)]
  exact integral_congr_ae ((coeFn_cosineVector m).mono fun t ht ↦
    congrArg (· * sineCosineMode True n t) ht)

private theorem orthogonal_span_cosineVector_eq_bot :
    (Submodule.span ℝ (range cosineVector))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun g hg ↦ ?_
  rw [Lp.ext_iff]
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 ν).symm
  apply ae_eq_zero_of_forall_setIntegral_mul_cos_eq_zero ((Lp.memLp g).integrable one_le_two)
  intro m
  have h := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (mem_range_self m)) hg
  rw [real_inner_comm, L2.inner_eq_integral_mul (coeFn_cosineVector m)] at h
  have hne : (if m = 0 then (1 : ℝ) else √2) ≠ 0 := by split <;> positivity
  simp only [sineCosineMode_def, ite_true, mul_left_comm _ (if m = 0 then (1 : ℝ) else √2),
    integral_const_mul, mul_eq_zero, hne, false_or] at h
  simpa using h

/-- The normalized cosine or sine Hilbert basis on the unit interval. Only the cosine
basis has a vector of frequency zero. -/
def sineCosineHilbertBasis : HilbertBasis {m : ℕ // ¬ c → 0 < m} ℝ (Lp ℝ 2 ν) :=
  if hc : c then
    (HilbertBasis.mkOfOrthogonalEqBot orthonormal_cosineVector
      orthogonal_span_cosineVector_eq_bot).reindex
        (Equiv.subtypeUnivEquiv fun _ ↦ by simp [hc]).symm
  else
    ((PDE.sineHilbertBasis (zero_lt_one : (0 : ℝ) < 1)).mapₗᵢ
      (Lp.compMeasurePreservingₗᵢEquiv ℝ PDE.measurePreserving_lineEquiv_restrict
        PDE.measurePreserving_lineEquiv_symm_restrict
        (Filter.Eventually.of_forall PDE.lineEquiv.apply_symm_apply))).reindex
      { toFun := fun k ↦ ⟨k + 1, fun _ ↦ k.succ_pos⟩
        invFun := fun m ↦ m.val.pred
        left_inv := Nat.pred_succ
        right_inv := fun m ↦ Subtype.ext (Nat.succ_pred_eq_of_pos (m.property hc)) }

/-- The trigonometric representative of an interval basis vector. -/
theorem coeFn_sineCosineHilbertBasis (m : {m : ℕ // ¬ c → 0 < m}) :
    ⇑(sineCosineHilbertBasis c m) =ᵐ[ν] sineCosineMode c m := by
  unfold sineCosineHilbertBasis
  split_ifs with hc
  · rw [HilbertBasis.reindex_apply, Equiv.symm_symm, Equiv.subtypeUnivEquiv_apply,
      HilbertBasis.coe_mkOfOrthogonalEqBot]
    filter_upwards [coeFn_cosineVector m] with t ht
    simp only [ht, sineCosineMode_def, ite_eq_left hc, ite_true]
  · rw [HilbertBasis.reindex_apply, HilbertBasis.mapₗᵢ_apply]
    refine (Lp.coeFn_compMeasurePreservingₗᵢEquiv ..).trans ?_
    have hm := m.property hc
    rw [Equiv.coe_fn_symm_mk]
    have h := PDE.measurePreserving_lineEquiv_restrict.quasiMeasurePreserving.ae_eq_comp
      (PDE.sineHilbertBasis_ae_eq (zero_lt_one : (0 : ℝ) < 1) m.val.pred)
    filter_upwards [h] with t ht
    rw [ht]
    simp only [Function.comp_apply, PDE.lineEquiv_apply_zero, sub_zero, div_one,
      ← Nat.cast_succ, Nat.succ_pred_eq_of_pos hm, sineCosineMode_def, ite_eq_right hc,
      ite_eq_right hm.ne']

/-- The Fourier coefficient of a function on the interval is its integral against the mode. -/
theorem sineCosineHilbertBasis_repr_apply (f : Lp ℝ 2 ν) (m : {m : ℕ // ¬ c → 0 < m}) :
    (sineCosineHilbertBasis c).repr f m =
      ∫ t in Ioo (0 : ℝ) 1, sineCosineMode c m t * f t := by
  rw [HilbertBasis.repr_apply_apply, real_inner_comm,
    L2.inner_eq_integral_mul (coeFn_sineCosineHilbertBasis c m)]
  simp_rw [mul_comm (f _)]

end TauCeti
