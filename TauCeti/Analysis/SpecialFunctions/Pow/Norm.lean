/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Mixed derivatives of complex powers of the norm

The homogeneous symbol `x ↦ ‖x‖ ^ z` is smooth away from zero. On pairwise orthogonal
directions its iterated derivative has a single term: the coefficient is
`∏ j < k, (z - 2j)`, the radial factor is `‖x‖ ^ (z - 2k)`, and the remaining factor is the
product of the inner products with the directions. In particular this computes mixed
coordinate derivatives with no repeated coordinate.

These formulas give the scale invariant derivative estimates for homogeneous imaginary
powers in Fourier multiplier theorems. All derivatives are taken over the real scalars.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.5, Corollary 5.5.11.
-/

public noncomputable section

open Complex Filter
open scoped Topology RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]

/-- The complex power of the norm, with Mathlib's convention for powers at zero. -/
def normCpow (z : ℂ) (x : E) : ℂ := (‖x‖ : ℂ) ^ z

/-- The defining formula for the complex power of the norm. -/
theorem normCpow_def (z : ℂ) (x : E) : normCpow z x = (‖x‖ : ℂ) ^ z := (rfl)

/-- At natural exponents, the complex norm power is the usual natural power. -/
@[simp]
theorem normCpow_natCast (n : ℕ) (x : E) :
    normCpow (n : ℂ) x = (‖x‖ : ℂ) ^ n := by
  rw [normCpow_def, cpow_natCast]

/-- For real exponents, the complex norm power is the real norm power. -/
theorem normCpow_ofReal (r : ℝ) (x : E) :
    normCpow (r : ℂ) x = ((‖x‖ ^ r : ℝ) : ℂ) := by
  rw [normCpow_def, ← ofReal_cpow (norm_nonneg x)]

/-- Conjugating a complex norm power conjugates its exponent. -/
@[simp]
theorem normCpow_conj (z : ℂ) (x : E) :
    starRingEnd ℂ (normCpow z x) = normCpow (starRingEnd ℂ z) x := by
  simp only [normCpow_def, cpow_conj (‖x‖ : ℂ) z
    (by simp [arg_ofReal_of_nonneg (norm_nonneg x), Real.pi_pos.ne]), conj_ofReal]

/-- The power of order zero is one, including at the origin. -/
@[simp]
theorem normCpow_zero (x : E) : normCpow 0 x = 1 := by simp [normCpow_def]

/-- The power of order one is the norm. -/
@[simp]
theorem normCpow_one (x : E) : normCpow 1 x = (‖x‖ : ℂ) := by
  rw [normCpow_def, cpow_one]

/-- At the origin, a complex norm power with nonzero exponent vanishes. -/
@[simp]
theorem normCpow_zero_right {z : ℂ} (hz : z ≠ 0) : normCpow z (0 : E) = 0 := by
  simp [normCpow_def, zero_cpow hz]

/-- Adding exponents multiplies the complex norm powers away from the origin. -/
theorem normCpow_add (z w : ℂ) {x : E} (hx : x ≠ 0) :
    normCpow (z + w) x = normCpow z x * normCpow w x := by
  simp only [normCpow_def, cpow_add _ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))]

/-- A complex norm power scales by the same complex power of the scalar's norm. -/
theorem normCpow_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (z : ℂ) (c : 𝕜) (x : E) :
    normCpow z (c • x) = (‖c‖ : ℂ) ^ z * normCpow z x := by
  simp only [normCpow_def, norm_smul, ofReal_mul, ofReal_mul_cpow (norm_nonneg c)]

/-- Complex powers of the norm are even. -/
@[simp]
theorem normCpow_neg_right (z : ℂ) (x : E) : normCpow z (-x) = normCpow z x := by
  simp [normCpow_def]

/-- Away from zero, the modulus of a complex norm power is the real norm power. -/
@[simp]
theorem norm_normCpow (z : ℂ) {x : E} (hx : x ≠ 0) :
    ‖normCpow z x‖ = ‖x‖ ^ z.re :=
  norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hx) _

/-- Using the squared norm as the base halves the exponent. -/
theorem normCpow_eq_norm_sq_cpow (z : ℂ) (x : E) :
    normCpow z x = ((‖x‖ ^ 2 : ℝ) : ℂ) ^ (z / 2) := by
  rw [normCpow_def, ← Real.rpow_two, ← cpow_mul_ofReal_nonneg (norm_nonneg x)]
  congr 1
  push_cast
  ring

variable [InnerProductSpace ℝ E]

/-- A complex power of the norm is smooth at every nonzero point. -/
theorem contDiffAt_normCpow (z : ℂ) {x : E} (hx : x ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (normCpow z : E → ℂ) x := by
  have hg : ContDiffOn ℝ n (fun w : ℂ ↦ w ^ (z / 2)) slitPlane :=
    ((analyticOnNhd_id.cpow analyticOnNhd_const fun _ hw ↦ hw).restrictScalars).contDiffOn
      isOpen_slitPlane.uniqueDiffOn
  rw [funext (normCpow_eq_norm_sq_cpow z)]
  exact hg.contDiffAt (isOpen_slitPlane.mem_nhds
    (ofReal_mem_slitPlane.mpr (pow_pos (norm_pos_iff.mpr hx) 2))) |>.comp x
      (ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)).contDiffAt

/-- The derivative of the complex norm power is
`‖x‖ ^ (z - 2) z ⟪x, ·⟫`, away from zero. -/
theorem hasFDerivAt_normCpow (z : ℂ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (normCpow z)
      (normCpow (z - 2) x • z • ofRealCLM.comp (innerSL ℝ x)) x := by
  have hq := ofRealCLM.hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hmem : ((‖x‖ ^ 2 : ℝ) : ℂ) ∈ slitPlane :=
    ofReal_mem_slitPlane.mpr (pow_pos (norm_pos_iff.mpr hx) 2)
  have hg := ((hasStrictDerivAt_cpow_const (c := z / 2) hmem).hasDerivAt.hasFDerivAt.restrictScalars
    ℝ).comp x hq
  rw [funext (normCpow_eq_norm_sq_cpow z)]
  refine hg.congr_fderiv ?_
  ext v
  have hz : (z - 2) / 2 = z / 2 - 1 := by ring
  simp only [ofReal_pow, ContinuousLinearMap.comp_smul, smul_apply,
    ContinuousLinearMap.comp_apply, coe_innerSL_apply, ofRealCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, normCpow_eq_norm_sq_cpow, hz]
  ring

private theorem fderiv_normCpow_mul_prod_inner_apply {k : ℕ} (c z : ℂ)
    (v : Fin k → E) {x : E} (hx : x ≠ 0) (w : E)
    (hw : ∀ i, ⟪w, v i⟫ = 0) :
    fderiv ℝ (fun y ↦ c * normCpow z y * ∏ i, (⟪y, v i⟫ : ℂ)) x w =
      c * normCpow (z - 2) x * z * (⟪x, w⟫ : ℂ) * ∏ i, (⟪x, v i⟫ : ℂ) := by
  have hi (i : Fin k) : HasFDerivAt (fun y : E ↦ (⟪y, v i⟫ : ℂ))
      (ofRealCLM.comp (innerSL ℝ (v i))) x := by
    simpa only [Function.comp_def, innerSL_apply_apply, ofRealCLM_apply, real_inner_comm] using
      ofRealCLM.hasFDerivAt.comp x (innerSL ℝ (v i)).hasFDerivAt
  have hp := HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ ↦ hi i)
  have hd := (((hasFDerivAt_normCpow z hx).const_mul c).mul hp).fderiv
  simp only [Pi.mul_def] at hd
  rw [hd]
  have hw' (i : Fin k) : ⟪v i, w⟫ = 0 := by rw [real_inner_comm]; exact hw i
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, hw', ofRealCLM_apply, ofReal_zero, smul_eq_mul, mul_zero,
    Finset.sum_const_zero, zero_add]
  ring

/-- In pairwise orthogonal directions, the iterated derivative of a complex norm power
has just the radial term. The directions need not be unit vectors or nonzero. -/
theorem iteratedFDeriv_normCpow_apply_orthogonal (z : ℂ) {k : ℕ} (v : Fin k → E)
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫ = 0) {x : E} (hx : x ≠ 0) :
    iteratedFDeriv ℝ k (normCpow z : E → ℂ) x v =
      (∏ j : Fin k, (z - 2 * (j : ℕ))) * normCpow (z - 2 * k) x *
        ∏ j, (⟪x, v j⟫ : ℂ) := by
  induction k generalizing z x with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    have htail : Pairwise fun i j ↦ ⟪Fin.tail v i, Fin.tail v j⟫ = 0 :=
      fun i j hij ↦ hv (fun he ↦ hij (Fin.succ_inj.mp he))
    have heq : (fun y ↦ iteratedFDeriv ℝ k (normCpow z : E → ℂ) y (Fin.tail v)) =ᶠ[𝓝 x]
        fun y ↦ (∏ j : Fin k, (z - 2 * (j : ℕ))) * normCpow (z - 2 * k) y *
          ∏ j, (⟪y, Fin.tail v j⟫ : ℂ) := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      exact ih z (Fin.tail v) htail hy
    rw [((contDiffAt_normCpow z hx (n := ⊤)).differentiableAt_iteratedFDeriv
      (by simp)).iteratedFDeriv_succ_apply_left', heq.fderiv_eq]
    have hw (i : Fin k) : ⟪v 0, Fin.tail v i⟫ = 0 :=
      hv (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm
    rw [fderiv_normCpow_mul_prod_inner_apply _ _ (Fin.tail v) hx (v 0)
      hw]
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.tail, Nat.cast_add, Nat.cast_one]
    have hz : z - 2 * (k : ℂ) - 2 = z - 2 * ((k : ℂ) + 1) := by ring
    rw [hz]
    ring

/-- A mixed derivative in orthogonal directions satisfies the homogeneous symbol bound.
The coefficient retains its exact dependence on the exponent and derivative order. -/
theorem norm_iteratedFDeriv_normCpow_apply_orthogonal_le (z : ℂ) {k : ℕ} (v : Fin k → E)
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫ = 0) {x : E} (hx : x ≠ 0) :
    ‖iteratedFDeriv ℝ k (normCpow z : E → ℂ) x v‖ ≤
      (∏ j : Fin k, ‖z - 2 * (j : ℕ)‖) * ‖x‖ ^ (z.re - k) * ∏ j, ‖v j‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [iteratedFDeriv_normCpow_apply_orthogonal z v hv hx, norm_mul, norm_mul,
    norm_prod, norm_prod, norm_normCpow _ hx]
  simp only [sub_re, mul_re, natCast_re, natCast_im, mul_zero,
    sub_zero, Complex.norm_real, Complex.re_ofNat]
  have hp : (∏ j, ‖⟪x, v j⟫‖) ≤ ‖x‖ ^ k * ∏ j, ‖v j‖ := by
    calc
      _ ≤ ∏ j, (‖x‖ * ‖v j‖) := Finset.prod_le_prod₀
        (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ norm_inner_le_norm x (v j))
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  calc
    _ ≤ (∏ j : Fin k, ‖z - 2 * (j : ℕ)‖) * ‖x‖ ^ (z.re - 2 * k) *
        (‖x‖ ^ k * ∏ j, ‖v j‖) := by gcongr
    _ = _ := by
      have he : ‖x‖ ^ (z.re - 2 * k) * ‖x‖ ^ k = ‖x‖ ^ (z.re - k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hr]
        congr 1
        ring
      calc
        _ = (∏ j : Fin k, ‖z - 2 * (j : ℕ)‖) *
            (‖x‖ ^ (z.re - 2 * k) * ‖x‖ ^ k) * ∏ j, ‖v j‖ := by ring
        _ = _ := by rw [he]

/-- Orthogonal mixed derivatives of a homogeneous imaginary power have a scale invariant
bound, including derivative order zero and zero directions. -/
theorem norm_pow_mul_norm_iteratedFDeriv_normCpow_mul_I_apply_le (s : ℝ) {k : ℕ}
    (v : Fin k → E) (hv : Pairwise fun i j ↦ ⟪v i, v j⟫ = 0)
    {x : E} (hx : x ≠ 0) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ k (normCpow (s * I) : E → ℂ) x v‖ ≤
      (∏ j : Fin k, ‖(s : ℂ) * I - 2 * (j : ℕ)‖) * ∏ j, ‖v j‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_normCpow_apply_orthogonal_le (s * I) v hv hx) (pow_nonneg hr.le k)
  have he : ‖x‖ ^ k * ‖x‖ ^ ((s * I).re - k) = 1 := by
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, zero_sub]
    rw [Real.rpow_neg hr.le, Real.rpow_natCast, mul_inv_cancel₀ (pow_ne_zero k hr.ne')]
  calc
    _ ≤ ‖x‖ ^ k * ((∏ j : Fin k, ‖(s : ℂ) * I - 2 * (j : ℕ)‖) *
        ‖x‖ ^ ((s * I).re - k) * ∏ j, ‖v j‖) := h
    _ = (∏ j : Fin k, ‖(s : ℂ) * I - 2 * (j : ℕ)‖) *
        (‖x‖ ^ k * ‖x‖ ^ ((s * I).re - k)) * ∏ j, ‖v j‖ := by ring
    _ = _ := by rw [he, mul_one]

/-- The product of the complex-power derivative coefficients has a polynomial bound. -/
theorem prod_norm_sub_two_mul_natCast_le (z : ℂ) (k : ℕ) :
    (∏ j : Fin k, ‖z - 2 * (j : ℕ)‖) ≤ (‖z‖ + k - 1) ^ k := by
  by_cases hk0 : k = 0
  · simp [hk0]
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hsum : (∑ j : Fin k, (‖z‖ + 2 * (j : ℕ))) = k * (‖z‖ + k - 1) := by
    have hgauss := congrArg (fun n : ℕ ↦ (n : ℝ)) (Finset.sum_range_id_mul_two k)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk0), Nat.cast_one] at hgauss
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ‖z‖ + 2 * (j : ℝ)) k]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    nlinarith
  have hg := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin k ↦ (1 : ℝ))
    (fun j ↦ ‖z‖ + 2 * (j : ℕ)) (by simp) (by simpa using hk)
    (fun j _ ↦ by positivity)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, one_mul] at hg
  rw [hsum, mul_div_cancel_left₀ _ hk.ne'] at hg
  have hb := Real.rpow_le_rpow (by positivity) hg hk.le
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hk.ne', Real.rpow_one,
    Real.rpow_natCast] at hb
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_) hb
  calc
    _ ≤ ‖z‖ + ‖(2 : ℂ) * (j : ℕ)‖ := norm_sub_le _ _
    _ = _ := by simp

/-- The coefficient bound `TauCeti.prod_norm_sub_two_mul_natCast_le` with the order replaced
by any upper bound `d`; this is the form used when the order is the size of a subset of a
`d`-element set. -/
theorem prod_norm_sub_two_mul_natCast_le_of_le (z : ℂ) {k d : ℕ} (hkd : k ≤ d) :
    (∏ j : Fin k, ‖z - 2 * (j : ℕ)‖) ≤ (‖z‖ + d - 1) ^ k := by
  refine (prod_norm_sub_two_mul_natCast_le z k).trans ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkd' : (k : ℝ) ≤ d := by exact_mod_cast hkd
  gcongr
  linarith [norm_nonneg z]

/-- The coefficient bounds `TauCeti.prod_norm_sub_two_mul_natCast_le`, summed over all subsets
of a finite type of size `d`, are at most `(‖z‖ + d) ^ d`: each set's product is at most
`(‖z‖ + d - 1) ^ |A|`, and the binomial theorem sums these bounds. -/
theorem sum_prod_range_norm_sub_two_mul_le {ι : Type*} [Fintype ι] (z : ℂ) :
    ∑ A : Finset ι, ∏ k ∈ Finset.range A.card, ‖z - 2 * k‖ ≤
      (‖z‖ + Fintype.card ι) ^ Fintype.card ι := by
  classical
  calc ∑ A : Finset ι, ∏ k ∈ Finset.range A.card, ‖z - 2 * k‖
      ≤ ∑ A : Finset ι, (‖z‖ + Fintype.card ι - 1) ^ A.card := by
        gcongr with A
        rw [← Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ ‖z - 2 * k‖)]
        exact prod_norm_sub_two_mul_natCast_le_of_le z A.card_le_univ
    _ = (‖z‖ + Fintype.card ι) ^ Fintype.card ι := by
        simpa using Finset.sum_pow_mul_eq_add_pow (‖z‖ + Fintype.card ι - 1) (1 : ℝ)
          (Finset.univ : Finset ι)

/-- A polynomial bound for each orthogonal mixed derivative of a homogeneous imaginary
power, for any order `k ≤ d`. Summing this bound over coordinate subsets gives the
dimension-dependent Mihlin constant. -/
theorem norm_pow_mul_norm_iteratedFDeriv_normCpow_mul_I_apply_le_pow (s : ℝ) {k d : ℕ}
    (hkd : k ≤ d) (v : Fin k → E) (hv : Pairwise fun i j ↦ ⟪v i, v j⟫ = 0)
    {x : E} (hx : x ≠ 0) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ k (normCpow (s * I) : E → ℂ) x v‖ ≤
      (|s| + d - 1) ^ k * ∏ j, ‖v j‖ := by
  have hb : (∏ j : Fin k, ‖(s : ℂ) * I - 2 * (j : ℕ)‖) ≤ (|s| + d - 1) ^ k := by
    simpa only [norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs] using
      prod_norm_sub_two_mul_natCast_le_of_le ((s : ℂ) * I) hkd
  exact (norm_pow_mul_norm_iteratedFDeriv_normCpow_mul_I_apply_le s v hv hx).trans
    (mul_le_mul_of_nonneg_right hb (by positivity))

/-- The homogeneous mixed-derivative bound for any injective enumeration of coordinates
in a finite orthonormal family. -/
theorem norm_pow_mul_norm_iteratedFDeriv_normCpow_mul_I_apply_comp_le
    {ι : Type*} [Fintype ι] (s : ℝ) (e : ι → E) (he : Orthonormal ℝ e)
    {k : ℕ} (f : Fin k → ι) (hf : Function.Injective f) {x : E} (hx : x ≠ 0) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ k (normCpow (s * I) : E → ℂ) x (e ∘ f)‖ ≤
      (|s| + Fintype.card ι - 1) ^ k := by
  have hv : Pairwise fun i j : Fin k ↦ ⟪e (f i), e (f j)⟫ = 0 :=
    fun i j hij ↦ he.inner_eq_zero (fun h ↦ hij (hf h))
  have h := norm_pow_mul_norm_iteratedFDeriv_normCpow_mul_I_apply_le_pow s
    (Fintype.card_fin k ▸ Fintype.card_le_of_injective f hf) (e ∘ f) hv hx
  simpa only [Function.comp_apply, he.norm_eq_one, Finset.prod_const_one, mul_one] using h

/-- The sum of the homogeneous mixed-derivative bounds over a finite orthonormal family
is at most `(|s| + d)^d`, where `d` is the size of that family. Each subset is enumerated
by `Finset.equivFin`; each summand is bounded by its coefficient product, and
`TauCeti.sum_prod_range_norm_sub_two_mul_le` sums these products. The empty subset
contributes the modulus of the symbol itself. -/
theorem sum_norm_pow_mul_norm_iteratedFDeriv_normCpow_mul_I_apply_le
    {ι : Type*} [Fintype ι]
    (s : ℝ) (e : ι → E) (he : Orthonormal ℝ e) {x : E} (hx : x ≠ 0) :
    ∑ A : Finset ι, ‖x‖ ^ A.card *
      ‖iteratedFDeriv ℝ A.card (normCpow (s * I) : E → ℂ) x
        (fun j ↦ e (A.equivFin.symm j))‖ ≤
      (|s| + Fintype.card ι) ^ Fintype.card ι := by
  classical
  have hb (A : Finset ι) : ‖x‖ ^ A.card *
      ‖iteratedFDeriv ℝ A.card (normCpow (s * I) : E → ℂ) x
        (fun j ↦ e (A.equivFin.symm j))‖ ≤
      ∏ k ∈ Finset.range A.card, ‖(s : ℂ) * I - 2 * k‖ := by
    have hv : Pairwise fun i j : Fin A.card ↦
        ⟪e (A.equivFin.symm i), e (A.equivFin.symm j)⟫ = 0 := fun i j hij ↦
      he.inner_eq_zero fun h ↦ hij (A.equivFin.symm.injective (Subtype.val_injective h))
    have h := norm_pow_mul_norm_iteratedFDeriv_normCpow_mul_I_apply_le s _ hv hx
    simp only [he.norm_eq_one, Finset.prod_const_one, mul_one] at h
    rwa [Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ ‖(s : ℂ) * I - 2 * k‖)] at h
  refine (Finset.sum_le_sum fun A _ ↦ hb A).trans ?_
  simpa using sum_prod_range_norm_sub_two_mul_le (ι := ι) ((s : ℂ) * I)

/-- Euler's homogeneity identity for a complex norm power. -/
theorem fderiv_normCpow_apply_self (z : ℂ) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (normCpow z) x x = z * normCpow z x := by
  have hp : normCpow (z - 2) x * (‖x‖ : ℂ) ^ 2 = normCpow z x := by
    rw [← normCpow_natCast 2 x, Nat.cast_ofNat, ← normCpow_add _ _ hx, sub_add_cancel]
  rw [(hasFDerivAt_normCpow z hx).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, coe_innerSL_apply,
    ofRealCLM_apply, smul_eq_mul, real_inner_self_eq_norm_sq, ofReal_pow]
  calc
    _ = z * (normCpow (z - 2) x * (‖x‖ : ℂ) ^ 2) := by ring
    _ = _ := by rw [hp]

/-- Euler's homogeneity identity for a complex norm power on the real line. -/
theorem mul_deriv_normCpow (z : ℂ) {x : ℝ} (hx : x ≠ 0) :
    (x : ℂ) * deriv (normCpow z : ℝ → ℂ) x = z * normCpow z x := by
  simpa only [fderiv_eq_smul_deriv, real_smul] using fderiv_normCpow_apply_self z hx

/-- On the line, the homogeneous imaginary power has the exact Mihlin derivative size
`|x m'(x)| = |s|` at every nonzero frequency. -/
theorem norm_mul_deriv_normCpow_mul_I (s : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ‖(x : ℂ) * deriv (normCpow (s * I) : ℝ → ℂ) x‖ = |s| := by
  rw [mul_deriv_normCpow _ hx, norm_mul, norm_normCpow _ hx]
  simp

end TauCeti
