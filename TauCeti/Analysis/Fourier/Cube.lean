/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Box
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.InnerProductSpace.L2.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Analysis.Calculus.FDeriv.Pi.SeparatedProduct

/-!
# Mixed sine and cosine bases on the unit cube

Choose the cosine series in the coordinates in a set `I` and the sine series in the others.
The frequency zero is allowed exactly on the cosine axes. The resulting normalized products
are the scalar modes for the coefficient of a differential form in the directions `I` with
relative boundary conditions. Differentiation switches the choice on one axis.

We use the interval completeness theorems in `TauCeti.Analysis.Fourier.SineCosineSeries`
and tensor the bases using `TauCeti.piHilbertBasis`. The coordinate calculation follows
`TauCeti.PDE.laplacian_boxSineMode` using the first derivative of a separated product.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped RealInnerProductSpace

namespace TauCeti

section Interval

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

private theorem sineCosineMode_memLp (m : ℕ) : MemLp (sineCosineMode c m) 2 ν :=
  ((contDiff_sineCosineMode c m (r := 1)).continuous.continuousOn
    |>.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self).mono_exponent le_top

private theorem integral_mode_aux (m n : ℕ) (hm : ¬ c → 0 < m) :
    (∫ t in (0 : ℝ)..π, (if c then cos (m * t) else sin (m * t)) *
      (if c then cos (n * t) else sin (n * t))) =
      if m = n then (if m = 0 then π else π / 2) else 0 := by
  by_cases hc : c
  · have h := integral_cos_int_mul_mul_cos_int_mul_neg_pi_pi m n
    rw [intervalIntegral.integral_eq_two_smul_of_even
      (.of_forall fun t ↦ by simp only [mul_neg, cos_neg]), smul_eq_mul] at h
    push_cast at h
    simp only [ite_eq_left hc]
    have hneg : ((m : ℤ) = -(n : ℤ)) ↔ m = n ∧ m = 0 := by omega
    simp only [Int.ofNat_inj, hneg] at h
    by_cases hmn : m = n
    · subst n
      by_cases hm0 : m = 0 <;> simp [hm0] at h ⊢
      linarith only [h]
    · simp [hmn] at h ⊢
      linarith only [h]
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

private def sineCosineVector (m : {m : ℕ // ¬ c → 0 < m}) : Lp ℝ 2 ν :=
  (sineCosineMode_memLp c m).toLp _

private theorem coeFn_sineCosineVector (m : {m : ℕ // ¬ c → 0 < m}) :
    ⇑(sineCosineVector c m) =ᵐ[ν] sineCosineMode c m :=
  MemLp.coeFn_toLp _

private theorem orthonormal_sineCosineVector : Orthonormal ℝ (sineCosineVector c) := by
  classical
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  rw [L2.inner_def]
  have h := setIntegral_sineCosineMode_mul_sineCosineMode c m n m.property
  simp only [Subtype.val_inj] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [coeFn_sineCosineVector c m, coeFn_sineCosineVector c n] with t ht ht'
  simp [ht, ht', mul_comm]

private theorem orthogonal_span_sineCosineVector_eq_bot :
    (Submodule.span ℝ (range (sineCosineVector c)))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun g hg ↦ ?_
  have hi := (Lp.memLp g).integrable one_le_two
  have hz (m : ℕ) (hm : ¬ c → 0 < m) :
      ∫ t in Ioo (0 : ℝ) 1, g t * (if c then cos (m * π * t) else sin (m * π * t)) = 0 := by
    have h := (Submodule.mem_orthogonal _ _).mp hg _
      (Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩)
    rw [L2.inner_def] at h
    have hne : (if m = 0 then (1 : ℝ) else √2) ≠ 0 := by split <;> positivity
    rw [← mul_right_inj' hne, mul_zero, ← integral_const_mul]
    refine Eq.trans ?_ h
    apply integral_congr_ae
    filter_upwards [coeFn_sineCosineVector c ⟨m, hm⟩] with t ht
    rw [ht, Real.inner_apply, sineCosineMode_def, mul_left_comm, mul_comm (g t)]
  rw [Lp.ext_iff]
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 ν).symm
  by_cases hc : c
  · apply ae_eq_zero_of_forall_setIntegral_mul_cos_eq_zero hi
    intro m
    simpa [hc] using hz m (by simp [hc])
  · apply ae_eq_zero_of_forall_setIntegral_mul_sin_eq_zero hi
    intro m hm
    simpa [hc] using hz m (fun _ ↦ hm)

/-- The normalized cosine or sine Hilbert basis on the unit interval. Only the cosine
basis has a vector of frequency zero. -/
def sineCosineHilbertBasis : HilbertBasis {m : ℕ // ¬ c → 0 < m} ℝ (Lp ℝ 2 ν) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_sineCosineVector c)
    (orthogonal_span_sineCosineVector_eq_bot c)

/-- The trigonometric representative of an interval basis vector. -/
theorem coeFn_sineCosineHilbertBasis (m : {m : ℕ // ¬ c → 0 < m}) :
    ⇑(sineCosineHilbertBasis c m) =ᵐ[ν] sineCosineMode c m := by
  rw [sineCosineHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact coeFn_sineCosineVector c m

end Interval

section Cube

open PDE
open scoped symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normalized mixed mode, with cosine directions `I` and sine directions `Iᶜ`.
It vanishes identically if a sine frequency is zero. -/
def cubeMixedMode (I : Finset ι) (m : ι → ℕ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∏ i, sineCosineMode (i ∈ I) (m i) (x i)

/-- Product formula for the mixed mode. -/
theorem cubeMixedMode_def (I : Finset ι) (m : ι → ℕ) (x : EuclideanSpace ℝ ι) :
    cubeMixedMode I m x = ∏ i, sineCosineMode (i ∈ I) (m i) (x i) := (rfl)

@[fun_prop]
theorem contDiff_cubeMixedMode (I : Finset ι) (m : ι → ℕ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (cubeMixedMode I m) := by
  have _ : ContDiff ℝ r (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) :=
    PiLp.contDiff_ofLp
  unfold cubeMixedMode
  fun_prop

/-- A zero sine frequency kills the entire product. -/
theorem cubeMixedMode_eq_zero_of_frequency_eq_zero {I : Finset ι} {m : ι → ℕ} {i : ι}
    (hi : i ∉ I) (hm : m i = 0) : cubeMixedMode I m = 0 := by
  funext x
  rw [cubeMixedMode_def, Pi.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hm, hi])

/-- The mixed mode vanishes on both faces normal to a sine direction. -/
theorem cubeMixedMode_eq_zero_of_face {I : Finset ι} (m : ι → ℕ) {i : ι}
    (hi : i ∉ I) {x : EuclideanSpace ℝ ι} (hx : x i = 0 ∨ x i = 1) :
    cubeMixedMode I m x = 0 := by
  rw [cubeMixedMode_def]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases hx with h | h <;> simp [sineCosineMode_def, hi, h]

/-- Differentiating in direction `i` toggles the trigonometric factor on that axis,
preserving the frequency vector. -/
theorem fderiv_cubeMixedMode_apply_basisFun (I : Finset ι) (m : ι → ℕ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    fderiv ℝ (cubeMixedMode I m) x (EuclideanSpace.basisFun ι ℝ i) =
      (if i ∈ I then -(m i * π) else m i * π) * cubeMixedMode (I ∆ {i}) m x := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  let φ := fun j ↦ sineCosineMode (j ∈ I) (m j)
  let f := fun y : ι → ℝ ↦ ∏ j, φ j (y j)
  have he : cubeMixedMode I m = f ∘ e := by
    funext y
    simp only [cubeMixedMode_def, Function.comp_apply, f, φ, e, PiLp.continuousLinearEquiv_apply]
  have hb : e (EuclideanSpace.basisFun ι ℝ i) = Pi.single i 1 := by
    rw [EuclideanSpace.basisFun_apply, PiLp.coe_continuousLinearEquiv]
    exact PiLp.ofLp_single 2 i 1
  have hd (j : ι) : DifferentiableAt ℝ (φ j) (e x j) :=
    (contDiff_sineCosineMode _ _ (r := 1)).differentiable one_ne_zero _
  rw [he, e.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, hb]
  rw [fderiv_prod_comp_eval_apply_single_eq_mul_prod_erase hd, fderiv_apply_one_eq_deriv]
  rw [cubeMixedMode_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
  simp only [φ, deriv_sineCosineMode, e, PiLp.continuousLinearEquiv_apply,
    Finset.mem_symmDiff, Finset.mem_singleton, not_true_eq_false, and_false, true_and, false_or]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]

open InnerProductSpace Laplacian in
/-- The classical Laplacian is diagonal on mixed modes. Its eigenvalue is independent
of which axes carry cosines. -/
theorem laplacian_cubeMixedMode (I : Finset ι) (m : ι → ℕ) (x : EuclideanSpace ℝ ι) :
    Δ (cubeMixedMode I m) x = -(∑ i, (m i * π) ^ 2) * cubeMixedMode I m x := by
  have hd := (contDiff_cubeMixedMode I m (r := 2)).fderiv_right (m := 1) (by norm_num)
  rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun ι ℝ)
    (hd.differentiable one_ne_zero x), ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [fderiv_cubeMixedMode_apply_basisFun]
  rw [fderiv_const_mul ((contDiff_cubeMixedMode _ _ (r := 1)).differentiable one_ne_zero x),
    smul_apply, smul_eq_mul, fderiv_cubeMixedMode_apply_basisFun,
    symmDiff_symmDiff_cancel_right]
  by_cases hi : i ∈ I <;> simp [Finset.mem_symmDiff, hi, sq, mul_assoc]

omit [DecidableEq ι] in
private theorem measurePreserving_cube :
    MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
      (volume.restrict (boxDomain (ι := ι) 0 1 : Set (EuclideanSpace ℝ ι)))
      (Measure.pi fun _ : ι ↦ volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [coe_boxDomain, ← Measure.restrict_pi_pi, ← volume_pi]
  exact (PiLp.volume_preserving_ofLp ι).restrict_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)

/-- All frequency vectors on the cube with positive frequencies off the cosine axes. -/
abbrev CubeFrequency (I : Finset ι) := ∀ i : ι, {m : ℕ // i ∉ I → 0 < m}

/-- The mixed Fourier basis in `L²` of the unit cube with cosine axes `I`. -/
def cubeMixedHilbertBasis (I : Finset ι) :
    HilbertBasis (CubeFrequency I) ℝ
      (Lp ℝ 2 (volume.restrict (boxDomain (ι := ι) 0 1 : Set (EuclideanSpace ℝ ι)))) :=
  (piHilbertBasis fun i ↦ sineCosineHilbertBasis (i ∈ I)).mapₗᵢ
    (Lp.compMeasurePreservingₗᵢEquiv ℝ measurePreserving_cube
      measurePreserving_cube.symm (Filter.Eventually.of_forall fun _ ↦
        (MeasurableEquiv.toLp 2 (ι → ℝ)).symm_apply_apply _))

/-- A basis vector is represented by the smooth product with its prescribed frequencies. -/
theorem coeFn_cubeMixedHilbertBasis (I : Finset ι) (m : CubeFrequency I) :
    ⇑(cubeMixedHilbertBasis I m) =ᵐ[volume.restrict (boxDomain (ι := ι) 0 1)]
      cubeMixedMode I (fun i ↦ m i) := by
  rw [cubeMixedHilbertBasis, HilbertBasis.mapₗᵢ_apply]
  refine (Lp.coeFn_compMeasurePreservingₗᵢEquiv ..).trans ?_
  have h := coeFn_piHilbertBasis_of_ae_eq (fun i ↦ sineCosineHilbertBasis (i ∈ I))
    (k := m) (f := fun i ↦ sineCosineMode (i ∈ I) (m i))
    (fun i ↦ coeFn_sineCosineHilbertBasis _ _)
  filter_upwards [measurePreserving_cube.quasiMeasurePreserving.ae h] with x hx
  rw [cubeMixedMode_def, Function.comp_apply, hx]
  simp

end Cube

end TauCeti
