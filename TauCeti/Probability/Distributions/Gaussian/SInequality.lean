/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Strip
public import TauCeti.Probability.Distributions.Gaussian.MinkowskiContent
import TauCeti.Probability.Distributions.Gaussian.NullSets
import TauCeti.Probability.Distributions.Gaussian.Scaling

/-!
# An integral criterion for the Gaussian S-inequality

Write `γ` for standard Gaussian measure, `φ` for its one-dimensional density, and
`Ψ(a) = 2 Φ(a) - 1` for the mass of a centered strip of half-width `a ≥ 0`.

On any interval of positive scales, compare a set with strips matched in mass
at any scale in the interval. The set gains at least as much mass under expansion and
loses at least as much under contraction exactly when every interior dilate `K` of mass
`Ψ(a)` satisfies `2 a φ(a) ≤ ∫ x in K, (dim E - ‖x‖²) dγ`. This equivalence does not
require convexity or symmetry.

For a closed symmetric convex set, the mean value theorem bounds the product of inradius
and perimeter at an intermediate scale by the change of normalized strip width between the
endpoints. In particular, if the product is at least that of the equal-mass strip at every
intermediate scale, the normalized width cannot decrease. This gives both directions of
strip comparison by matching at the smaller or the larger scale.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. **27** (1999), 1922–1938, proof of Theorem 1.
-/

public section

open MeasureTheory ProbabilityTheory Set Metric
open scoped Pointwise RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {C : Set E} {D : Set ℝ}

namespace TauCeti.Probability

/-- Gaussian mass of a nonnegative dilate of the strip cut out by a nonzero functional.
For positive `t` its half-width is `t / ‖f‖`. At zero the dilate has measure zero. -/
theorem measureReal_stdGaussian_smul_setOf_abs_le {f : StrongDual ℝ E} (hf : f ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real (t • {x | |f x| ≤ 1}) =
      2 * cdf (gaussianReal 0 1) (t / ‖f‖) - 1 := by
  let v := (InnerProductSpace.toDual ℝ E).symm f
  have hv : ‖v‖ = ‖f‖ := LinearIsometryEquiv.norm_map _ _
  have hn := norm_pos_iff.mpr hf
  have hu : ‖‖f‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hv, inv_mul_cancel₀ hn.ne']
  rw [← measureReal_stdGaussian_setOf_abs_inner_le hu (div_nonneg ht hn.le)]
  rcases ht.eq_or_lt with rfl | ht
  · have hz := measureReal_stdGaussian_setOf_abs_inner_le hu (le_refl (0 : ℝ))
    rw [cdf_gaussianReal_self 0 one_ne_zero] at hz
    norm_num only at hz
    rw [zero_div, hz]
    refine measureReal_mono_null ?_ hz
    rintro _ ⟨x, _, rfl⟩
    simp
  congr 1
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_ofPred, mem_ofPred]
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ht),
    inv_mul_le_iff₀ ht, mul_one]
  rw [real_inner_smul_right, real_inner_comm v,
    InnerProductSpace.toDual_symm_apply, abs_mul, abs_of_pos (inv_pos.mpr hn),
    inv_mul_eq_div, div_le_div_iff_of_pos_right hn]

-- At a zero-mass dilate the mass function is at a minimum, so no test is needed.
private theorem strip_deriv_iff_integral {r : ℝ} (hr : 0 < r) {a : ℝ}
    (ha : (stdGaussian E).real (r • C) = 2 * cdf (gaussianReal 0 1) a - 1) :
    2 * a * gaussianPDFReal 0 1 a ≤
        r * deriv (fun t : ℝ ↦ (stdGaussian E).real (t • C)) r ↔
      ∀ b : ℝ, 0 < b → (stdGaussian E).real (r • C) = 2 * cdf (gaussianReal 0 1) b - 1 →
        2 * b * gaussianPDFReal 0 1 b ≤
          ∫ x in r • C, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂stdGaussian E := by
  have hd := (hasDerivAt_measureReal_smul_set_stdGaussian hr C).deriv
  constructor
  · intro h b _ hb
    have hab := (strictMono_cdf_gaussianReal 0 one_ne_zero).injective
      (show cdf (gaussianReal 0 1) a = cdf (gaussianReal 0 1) b by linarith)
    rwa [hd, mul_inv_cancel_left₀ hr.ne', hab] at h
  · intro h
    rcases lt_or_ge 0 a with hp | hp
    · rw [hd, mul_inv_cancel_left₀ hr.ne']
      exact h a hp ha
    have hle := (monotone_cdf (gaussianReal 0 1)) hp
    rw [cdf_gaussianReal_self 0 one_ne_zero] at hle
    have hmin : IsLocalMin (fun t : ℝ ↦ (stdGaussian E).real (t • C)) r :=
      Filter.Eventually.of_forall fun x ↦ le_trans (by linarith) measureReal_nonneg
    rw [hmin.deriv_eq_zero, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hp)
      (gaussianPDFReal_pos 0 1 a one_ne_zero).le

end TauCeti.Probability

open TauCeti.Probability

/-- For any set, the two strip comparisons on an interval of positive scales are
equivalent to a lower bound on the integral of `dim E - ‖x‖²` over each interior dilate.
Only dilates of positive mass strictly below one need to be tested. The matching condition
on the left determines the half-width `s * b` at the reference scale `s`. -/
theorem Set.stdGaussian_smul_strip_comparison_iff_integral (C : Set E)
    (hD : Convex ℝ D) (hpos : ∀ t ∈ D, 0 < t) :
    (∀ s ∈ D, ∀ t ∈ D, ∀ b : ℝ,
      (stdGaussian E).real (s • C) = 2 * cdf (gaussianReal 0 1) (s * b) - 1 →
      (s ≤ t → 2 * cdf (gaussianReal 0 1) (t * b) - 1 ≤ (stdGaussian E).real (t • C)) ∧
      (t ≤ s → (stdGaussian E).real (t • C) ≤ 2 * cdf (gaussianReal 0 1) (t * b) - 1)) ↔
    ∀ r ∈ interior D, ∀ a : ℝ, 0 < a →
      (stdGaussian E).real (r • C) = 2 * cdf (gaussianReal 0 1) a - 1 →
      2 * a * gaussianPDFReal 0 1 a ≤
        ∫ x in r • C, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂stdGaussian E := by
  have hfull (t : ℝ) (ht : t ∈ D) :
      (stdGaussian E).real (t • C) = 1 ↔ stdGaussian E C = 1 := by
    rw [measureReal_def, ENNReal.toReal_eq_one_iff, stdGaussian_smul_eq_one_iff (hpos t ht).ne']
  by_cases hC : stdGaussian E C = 1
  · have hne (r : ℝ) (hr : r ∈ D) (a : ℝ) :
        (stdGaussian E).real (r • C) ≠ 2 * cdf (gaussianReal 0 1) a - 1 := by
      rw [(hfull r hr).2 hC]
      linarith [cdf_gaussianReal_lt_one 0 one_ne_zero a]
    exact ⟨fun _ r hr a _ h ↦ (hne r (interior_subset hr) a h).elim,
      fun _ s hs _ _ b h ↦ (hne s hs (s * b) h).elim⟩
  let F (t : ℝ) := (stdGaussian E).real (t • C)
  let A (t : ℝ) := (gaussianReal 0 1).quantile ((1 + F t) / 2)
  have rangeF (t) (ht : t ∈ D) : F t ∈ Ioo (-1) 1 :=
    ⟨(neg_one_lt_zero.trans_le measureReal_nonneg),
      lt_of_le_of_ne measureReal_le_one (mt (hfull t ht).mp hC)⟩
  have hd : DifferentiableOn ℝ F D := fun t ht ↦
    (hasDerivAt_measureReal_smul_set_stdGaussian (hpos t ht) C).differentiableAt
      |>.differentiableWithinAt
  have hA (t) (ht : t ∈ D) :
      (stdGaussian E).real (t • C) = 2 * cdf (gaussianReal 0 1) (A t) - 1 := by
    have h := rangeF t ht
    unfold A
    rw [cdf_quantile_gaussianReal 0 one_ne_zero (by constructor <;> linarith [h.1, h.2])]
    ring
  have hmono : StrictMono fun x ↦ 2 * cdf (gaussianReal 0 1) x - 1 := by
    intro x y h
    dsimp
    linarith [strictMono_cdf_gaussianReal 0 one_ne_zero h]
  trans MonotoneOn (fun t ↦ A t / t) D
  · constructor
    · intro h s hs t ht hst
      have he := (h s hs t ht (A s / s) (by
        rw [mul_div_cancel₀ _ (hpos s hs).ne']; exact hA s hs)).1 hst
      rw [hA t ht] at he
      exact (le_div_iff₀' (hpos t ht)).2 (hmono.le_iff_le.mp he)
    · intro hm s hs t ht b h
      have he : A s / s = b := (div_eq_iff (hpos s hs).ne').2 (by
        rw [mul_comm]; exact hmono.injective ((hA s hs).symm.trans h))
      rw [hA t ht, ← he]
      exact ⟨fun hst ↦ hmono.monotone ((le_div_iff₀' (hpos t ht)).1 (hm hs ht hst)),
        fun hts ↦ hmono.monotone ((div_le_iff₀' (hpos t ht)).1 (hm ht hs hts))⟩
  · refine Iff.trans ((hd.mono interior_subset).monotoneOn_quantile_gaussianReal_div_iff hD hpos
      hd.continuousOn rangeF) ?_
    exact forall_congr' fun r ↦ forall_congr' fun hr ↦
      strip_deriv_iff_integral (hpos r (interior_subset hr)) (hA r (interior_subset hr))

namespace TauCeti.Probability

-- A positive finite matching width at one scale rules out both endpoint masses at all scales.
private theorem mass_mem_Ioo_of_strip_match {s a r : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hsa : (stdGaussian E).real (s • C) = 2 * cdf (gaussianReal 0 1) a - 1) (hr : 0 < r) :
    (stdGaussian E).real (r • C) ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · have hpos := strictMono_cdf_gaussianReal 0 one_ne_zero ha
    rw [cdf_gaussianReal_self 0 one_ne_zero] at hpos
    have hz (u : ℝ) (hu : 0 < u) : (stdGaussian E).real (u • C) = 0 ↔ stdGaussian E C = 0 := by
      rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem,
        ← ae_add_smul_stdGaussian_iff 0 hu.ne', measure_eq_zero_iff_ae_notMem]
      simp only [zero_add, smul_mem_smul_set_iff₀ hu.ne']
    refine lt_of_le_of_ne measureReal_nonneg fun h ↦ ?_
    linarith [(hz s hs).2 ((hz r hr).1 h.symm)]
  · refine lt_of_le_of_ne measureReal_le_one fun h ↦ ?_
    rw [measureReal_def, ENNReal.toReal_eq_one_iff, stdGaussian_smul_eq_one_iff hr.ne'] at h
    rw [measureReal_def, (stdGaussian_smul_eq_one_iff hs.ne' C).2 h, ENNReal.toReal_one] at hsa
    linarith [cdf_gaussianReal_lt_one 0 one_ne_zero a]

/-- **Mean value formula for normalized Gaussian strip widths.** Suppose the dilates
at scales `s < t` of a set have the masses of centered strips
of half-widths `a` and `b`. At some intermediate scale `r`, the integral of `dim E - ‖x‖²`
over the dilate is determined by the matched half-width `c` there and the secant slope
of the normalized half-width. -/
theorem exists_integral_stdGaussian_smul_eq_of_measureReal_eq
    {s t a b : ℝ} (hs : 0 < s) (hst : s < t) (ha : 0 < a)
    (hsa : (stdGaussian E).real (s • C) = 2 * cdf (gaussianReal 0 1) a - 1)
    (htb : (stdGaussian E).real (t • C) = 2 * cdf (gaussianReal 0 1) b - 1) :
    ∃ r ∈ Ioo s t, ∃ c : ℝ, 0 < c ∧
      (stdGaussian E).real (r • C) = 2 * cdf (gaussianReal 0 1) c - 1 ∧
      (∫ x in r • C, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂stdGaussian E) =
        2 * gaussianPDFReal 0 1 c * (c + r ^ 2 * ((b / t - a / s) / (t - s))) := by
  let F (r : ℝ) := (stdGaussian E).real (r • C)
  let A (r : ℝ) := (gaussianReal 0 1).quantile ((1 + F r) / 2)
  let J (r : ℝ) := ∫ x in r • C, ((Module.finrank ℝ E : ℝ) - ‖x‖ ^ 2) ∂stdGaussian E
  have hp (r) (hr : r ∈ Icc s t) : 0 < r := hs.trans_le hr.1
  have hF (r) (hr : r ∈ Icc s t) : F r ∈ Ioo (0 : ℝ) 1 :=
    mass_mem_Ioo_of_strip_match hs ha hsa (hp r hr)
  have hlevel (r) (hr : r ∈ Icc s t) : (1 + F r) / 2 ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [(hF r hr).1, (hF r hr).2]
  have hA (r) (hr : r ∈ Icc s t) : cdf (gaussianReal 0 1) (A r) = (1 + F r) / 2 :=
    cdf_quantile_gaussianReal 0 one_ne_zero (hlevel r hr)
  have he {r x : ℝ} (hr : r ∈ Icc s t) (hx : F r = 2 * cdf (gaussianReal 0 1) x - 1) :
      A r = x := (strictMono_cdf_gaussianReal 0 one_ne_zero).injective (by linarith [hA r hr])
  let g (r : ℝ) := A r / r
  let g' (r : ℝ) := ((gaussianPDFReal 0 1 (A r))⁻¹ * (r⁻¹ * J r / 2) * r - A r * 1) / r ^ 2
  have hd (r) (hr : r ∈ Icc s t) : HasDerivAt g (g' r) r := by
    have hf := hasDerivAt_measureReal_smul_set_stdGaussian (hp r hr) C
    have hq := (hasDerivAt_quantile_gaussianReal 0 1 (hlevel r hr)).comp r
      ((hf.const_add 1).div_const 2)
    exact hq.fun_div (hasDerivAt_id' r) (hp r hr).ne'
  obtain ⟨r, hr, hder⟩ := exists_hasDerivAt_eq_slope g g' hst
    (fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ hd r (Ioo_subset_Icc_self hr))
  have hr' := Ioo_subset_Icc_self hr
  have hr0 := hp r hr'
  have hc : 0 < A r := by
    apply (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp
    rw [cdf_gaussianReal_self 0 one_ne_zero, hA r hr']
    linarith [(hF r hr').1]
  refine ⟨r, hr, A r, hc, ?_, ?_⟩
  · rw [hA r hr']
    unfold F
    ring
  · unfold g at hder
    rw [he (left_mem_Icc.mpr hst.le) hsa, he (right_mem_Icc.mpr hst.le) htb] at hder
    rw [← hder]
    have hφ := gaussianPDFReal_pos 0 1 (A r) one_ne_zero
    unfold g' J
    field_simp
    ring

end TauCeti.Probability

/-- At some intermediate scale the centered inradius times the outer Gaussian Minkowski
content is at most `2 φ(c) (c + r² m)`, where `c` is the matched strip half-width and `m`
is the secant slope of normalized half-width. In particular, a decrease `b/t < a/s`
would force this product strictly below `2 c φ(c)`. -/
theorem Convex.exists_mul_le_of_measureReal_stdGaussian_smul_eq
    (hC : Convex ℝ C) (hc : IsClosed C) (hsymm : ∀ x ∈ C, -x ∈ C)
    {s t a b : ℝ} (hs : 0 < s) (hst : s < t) (ha : 0 < a)
    (hsa : (stdGaussian E).real (s • C) = 2 * cdf (gaussianReal 0 1) a - 1)
    (htb : (stdGaussian E).real (t • C) = 2 * cdf (gaussianReal 0 1) b - 1) :
    ∃ r ∈ Ioo s t, ∃ c w d : ℝ, 0 < c ∧ c ≤ w ∧
      (stdGaussian E).real (r • C) = 2 * cdf (gaussianReal 0 1) c - 1 ∧
      IsGreatest {u : ℝ | closedBall (0 : E) u ⊆ r • C} w ∧
      HasDerivWithinAt (fun h ↦ (stdGaussian E).real (Metric.cthickening h (r • C))) d (Ici 0) 0 ∧
      w * d ≤ 2 * gaussianPDFReal 0 1 c * (c + r ^ 2 * ((b / t - a / s) / (t - s))) := by
  obtain ⟨r, hr, c, hc0, heq, hint⟩ :=
    exists_integral_stdGaussian_smul_eq_of_measureReal_eq hs hst ha hsa htb
  have hr0 := hs.trans hr.1
  have hproper : r • C ≠ univ := by
    intro hu
    rw [hu, probReal_univ] at heq
    linarith [cdf_gaussianReal_lt_one 0 one_ne_zero c]
  have hneg : ∀ x ∈ r • C, -x ∈ r • C := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hsymm x hx, smul_neg r x⟩
  have hw := (hC.smul r).le_infDist_compl_of_two_mul_cdf_sub_one_le_measureReal_stdGaussian
    hneg hproper heq.ge
  have hw0 := hc0.trans_le hw
  have hd := ((hC.smul r).differentiableWithinAt_measureReal_stdGaussian_cthickening
    hw0 ball_infDist_compl_subset).hasDerivWithinAt
  refine ⟨r, hr, c, _, _, hc0, hw, heq, ⟨?_, ?_⟩, hd,
    ((hC.smul r).mul_le_integral_of_hasDerivWithinAt_stdGaussian_cthickening
      hw0 ball_infDist_compl_subset hd).trans_eq hint⟩
  · have hzero : (0 : E) ∈ r • C := ball_infDist_compl_subset (mem_ball_self hw0)
    exact (closedBall_infDist_compl_subset_closure hzero).trans
      (hc.smul_of_ne_zero hr0.ne').closure_eq.subset
  · intro u hu
    exact (le_infDist (nonempty_compl.mpr hproper)).2 fun y hy ↦
      le_of_not_gt fun huy ↦ hy (hu (mem_closedBall'.2 huy.le))
