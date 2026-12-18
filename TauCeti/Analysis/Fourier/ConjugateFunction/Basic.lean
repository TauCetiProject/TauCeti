/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Sign
import TauCeti.Analysis.SpecialFunctions.Trigonometric.DirichletKernel
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# The conjugate function on the circle

For a function `f` on the circle `ℝ / ℤ` (`AddCircle 1`) with values in a real normed space, the
conjugate function is the principal value
`f~ (x) = p.v. ∫_{-1/2}^{1/2} f (x - t) cot (π t) dt`.
Its truncations `TauCeti.circleConjugateTruncated f ε x` integrate over `ε < |t| ≤ 1/2`, where
`cot (π t)` is bounded; `TauCeti.HasCircleConjugateAt f L x` says that they tend to `L` as
`ε → 0⁺`, and `TauCeti.circleConjugate f x` is that limit where it exists and `0` where it does
not.

For integrable `f` and `ε > 0` the substitution `t ↦ -t` folds a truncation onto `(ε, 1/2]`,
with the odd difference `f (x - t) - f (x + t)` against `cot (π t)`. Hence the principal value
exists, and equals `∫_0^{1/2} cot (π t) (f (x - t) - f (x + t)) dt`, as soon as this folded
integrand is integrable on `(0, 1/2]`. This is the case at every point near which `f` is Hölder
continuous of positive order, since `|cot (π t)| ≤ (2t)⁻¹`, and for the characters
`e_m (x) = e^{2πimx}`, for which `cot (π t) sin (2πmt)` is bounded. The character
`e_m` has conjugate `-i sign m · e_m` at every point; taking real and imaginary parts, the
conjugate of `cos (2πm·)` is `sin (2πm·)`, that of `sin (2πm·)` is `-cos (2πm·)` for `m ≥ 1`, and
that of a constant is `0`, every truncation of a constant being `0`.

## Main definitions

* `TauCeti.circleConjugateTruncated`: `∫_{ε < |t| ≤ 1/2} cot (π t) • f (x - t) dt`.
* `TauCeti.HasCircleConjugateAt`: the truncations tend to `L` as `ε → 0⁺`.
* `TauCeti.circleConjugate`: the principal value, `0` where it does not exist.

## Main results

* `TauCeti.circleConjugateTruncated_eq_integral_Ioc`: the folded form of a truncation.
* `TauCeti.hasCircleConjugateAt_of_integrableOn`: the principal value exists when the folded
  integrand is integrable on `(0, 1/2]`.
* `TauCeti.hasCircleConjugateAt_of_holderOnWith`: existence at points of Hölder continuity.
* `TauCeti.hasCircleConjugateAt_fourier`: `(e_m)~ = -i sign m · e_m`.
* `TauCeti.HasCircleConjugateAt.mapL`: continuous linear maps commute with the principal value.
* `TauCeti.hasCircleConjugateAt_re_fourier`, `TauCeti.hasCircleConjugateAt_im_fourier`: the
  real forms `cos ↦ sin` and `sin ↦ -cos`.
* `TauCeti.circleConjugateTruncated_const`, `TauCeti.hasCircleConjugateAt_const`: constants have
  conjugate `0`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, Definition 4.1.5,
  p. 245, and Exercise 4.1.5, p. 254.
* F. W. King, *Hilbert Transforms*, Vol. 1, Cambridge University Press, 2009, (6.78)–(6.80),
  p. 302.

The folding argument at Hölder points follows the proof of the pointwise existence of the
Hilbert transform on the line in B. Braams, `lean-SFIT`, `SFIT/Hilbert/Pointwise.lean`
(<https://github.com/bjbraams/lean-SFIT>).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real NNReal Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The truncated conjugate function**
`f~_ε (x) = ∫_{ε < |t| ≤ 1/2} cot (π t) • f (x - t) dt` on the circle `ℝ / ℤ`. For integrable
`f` and `ε > 0` the integrand is integrable (`TauCeti.integrableOn_cot_smul_comp_sub`). -/
def circleConjugateTruncated (f : AddCircle (1 : ℝ) → E) (ε : ℝ) (x : AddCircle (1 : ℝ)) : E :=
  ∫ t in {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2}, Real.cot (π * t) • f (x - (t : AddCircle (1 : ℝ)))

/-- The defining formula of `TauCeti.circleConjugateTruncated`. -/
theorem circleConjugateTruncated_def (f : AddCircle (1 : ℝ) → E) (ε : ℝ)
    (x : AddCircle (1 : ℝ)) :
    circleConjugateTruncated f ε x =
      ∫ t in {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2}, Real.cot (π * t) • f (x - (t : AddCircle (1 : ℝ))) :=
  (rfl)

/-- The principal value of the conjugate function of `f` at `x` exists and equals `L`: the
truncations tend to `L` as `ε → 0⁺`. -/
def HasCircleConjugateAt (f : AddCircle (1 : ℝ) → E) (L : E) (x : AddCircle (1 : ℝ)) : Prop :=
  Tendsto (fun ε ↦ circleConjugateTruncated f ε x) (𝓝[>] 0) (𝓝 L)

/-- The defining property of `TauCeti.HasCircleConjugateAt`. -/
theorem hasCircleConjugateAt_iff {f : AddCircle (1 : ℝ) → E} {L : E} {x : AddCircle (1 : ℝ)} :
    HasCircleConjugateAt f L x ↔
      Tendsto (fun ε ↦ circleConjugateTruncated f ε x) (𝓝[>] 0) (𝓝 L) :=
  Iff.rfl

open Classical in
/-- **The conjugate function** `f~ (x)`: the principal value where it exists, and `0` where it
does not. Pointwise values are stated with `TauCeti.HasCircleConjugateAt`. -/
def circleConjugate (f : AddCircle (1 : ℝ) → E) (x : AddCircle (1 : ℝ)) : E :=
  if h : ∃ L, HasCircleConjugateAt f L x then h.choose else 0

variable {f : AddCircle (1 : ℝ) → E} {L : E} {x : AddCircle (1 : ℝ)}

/-- The principal value of the conjugate function is unique. -/
theorem HasCircleConjugateAt.unique {M : E} (hL : HasCircleConjugateAt f L x)
    (hM : HasCircleConjugateAt f M x) : L = M :=
  tendsto_nhds_unique hL hM

/-- Where the principal value exists, `TauCeti.circleConjugate` is its value. -/
theorem HasCircleConjugateAt.circleConjugate_eq (h : HasCircleConjugateAt f L x) :
    circleConjugate f x = L := by
  have hex : ∃ L, HasCircleConjugateAt f L x := ⟨L, h⟩
  rw [circleConjugate, dite_eq_left hex]
  exact hex.choose_spec.unique h

/-- Where the principal value does not exist, `TauCeti.circleConjugate` is `0`. -/
theorem circleConjugate_eq_zero_of_not_exists (h : ¬∃ L, HasCircleConjugateAt f L x) :
    circleConjugate f x = 0 :=
  dite_eq_right h

/-- The principal value exists at `x` if and only if it is `TauCeti.circleConjugate f x`. -/
theorem hasCircleConjugateAt_circleConjugate_iff :
    HasCircleConjugateAt f (circleConjugate f x) x ↔ ∃ L, HasCircleConjugateAt f L x :=
  ⟨fun h ↦ ⟨_, h⟩, fun ⟨_, h⟩ ↦ h.circleConjugate_eq.symm ▸ h⟩

/-- For `ε ≥ 0` the truncation domain `ε < |t| ≤ 1/2` is `(ε, 1/2]` and its reflection. -/
private theorem setOf_lt_abs_and_abs_le_eq {ε : ℝ} (hε : 0 ≤ ε) :
    {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} = Ioc ε (1 / 2) ∪ -Ioc ε (1 / 2) := by
  ext t
  simp only [mem_ofPred_eq, mem_union, mem_Ioc, Set.mem_neg]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    constructor
    · exact Or.inl
    · rintro (h | h) <;> first | exact h | constructor <;> linarith [h.1, h.2]
  · rw [abs_of_neg ht]
    constructor
    · exact Or.inr
    · rintro (h | h) <;> first | exact h | constructor <;> linarith [h.1, h.2]

/-- The truncation domain `ε < |t| ≤ 1/2` is measurable. -/
private theorem measurableSet_setOf_lt_abs_and_abs_le (ε : ℝ) :
    MeasurableSet {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} :=
  (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)

/-- For `ε > 0`, a function `h` integrable on `[-1/2, 1/2]` stays integrable against the kernel
`cot (π t)` on `ε < |t| ≤ 1/2`, where `|cot (π t)| ≤ (2ε)⁻¹`. -/
private theorem integrableOn_cot_smul {h : ℝ → E} (hh : IntegrableOn h (Icc (-(1 / 2)) (1 / 2)))
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t ↦ Real.cot (π * t) • h t) {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} := by
  have hcot : Measurable fun t : ℝ ↦ Real.cot (π * t) := by
    simp_rw [Real.cot_eq_cos_div_sin]
    fun_prop
  refine (hh.mono_set fun t (ht : t ∈ {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2}) ↦ abs_le.1 ht.2).bdd_smul
    (2 * ε)⁻¹ hcot.aestronglyMeasurable
    (ae_restrict_of_forall_mem (measurableSet_setOf_lt_abs_and_abs_le ε) fun t ht ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (Real.abs_cot_pi_mul_le ht.2).trans (by gcongr; exact ht.1.le)

omit [NormedSpace ℝ E] in
/-- For `f` integrable on the circle, `t ↦ f (x + t)` is integrable on `[-1/2, 1/2]`. -/
private theorem integrableOn_comp_add_coe (hf : Integrable f AddCircle.haarAddCircle)
    (x : AddCircle (1 : ℝ)) :
    IntegrableOn (fun t : ℝ ↦ f (x + t)) (Icc (-(1 / 2)) (1 / 2)) := by
  have := AddCircle.integrableOn_comp_coe_Icc (hf.comp_add_left x) (-(1 / 2))
  norm_num at this
  exact this

omit [NormedSpace ℝ E] in
/-- For `f` integrable on the circle, `t ↦ f (x - t)` is integrable on `[-1/2, 1/2]`. -/
private theorem integrableOn_comp_sub_coe (hf : Integrable f AddCircle.haarAddCircle)
    (x : AddCircle (1 : ℝ)) :
    IntegrableOn (fun t : ℝ ↦ f (x - t)) (Icc (-(1 / 2)) (1 / 2)) := by
  have := AddCircle.integrableOn_comp_coe_Icc (hf.comp_sub_left x) (-(1 / 2))
  norm_num at this
  exact this

/-- For integrable `f` and `ε > 0`, the integrand `t ↦ cot (π t) • f (x - t)` of the truncated
conjugate function is integrable on the truncation domain `ε < |t| ≤ 1/2`. -/
theorem integrableOn_cot_smul_comp_sub (hf : Integrable f AddCircle.haarAddCircle)
    (x : AddCircle (1 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦ Real.cot (π * t) • f (x - (t : AddCircle (1 : ℝ))))
      {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} :=
  integrableOn_cot_smul (integrableOn_comp_sub_coe hf x) hε

/-- **The folded truncation**: for integrable `f` and `ε > 0`,
`f~_ε (x) = ∫_{ε < t ≤ 1/2} cot (π t) • (f (x - t) - f (x + t)) dt`, since `cot (π t)` is
odd. -/
theorem circleConjugateTruncated_eq_integral_Ioc (hf : Integrable f AddCircle.haarAddCircle)
    (x : AddCircle (1 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    circleConjugateTruncated f ε x = ∫ t in Ioc ε (1 / 2),
      Real.cot (π * t) • (f (x - (t : AddCircle (1 : ℝ))) - f (x + (t : AddCircle (1 : ℝ)))) := by
  have hint := integrableOn_cot_smul_comp_sub hf x hε
  rw [setOf_lt_abs_and_abs_le_eq hε.le] at hint
  rw [circleConjugateTruncated_def, setOf_lt_abs_and_abs_le_eq hε.le,
    setIntegral_union_neg_eq_setIntegral_add_comp_neg measurableSet_Ioc ?_ hint]
  · refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    simp only [mul_neg, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg,
      AddCircle.coe_neg, neg_neg, neg_smul, smul_add, smul_neg, sub_eq_add_neg]
  · refine Set.disjoint_left.2 fun t h₁ h₂ ↦ ?_
    rw [Set.mem_neg, mem_Ioc] at h₂
    linarith [h₁.1, h₂.1]

/-- **Existence from the folded integrand**: if `f` is integrable and
`t ↦ cot (π t) • (f (x - t) - f (x + t))` is integrable on `(0, 1/2]`, the principal value of the
conjugate function exists at `x` and is the integral of this folded integrand. -/
theorem hasCircleConjugateAt_of_integrableOn (hf : Integrable f AddCircle.haarAddCircle)
    (hg : IntegrableOn (fun t : ℝ ↦ Real.cot (π * t) •
      (f (x - (t : AddCircle (1 : ℝ))) - f (x + (t : AddCircle (1 : ℝ))))) (Ioc 0 (1 / 2))) :
    HasCircleConjugateAt f (∫ t in Ioc (0 : ℝ) (1 / 2), Real.cot (π * t) •
      (f (x - (t : AddCircle (1 : ℝ))) - f (x + (t : AddCircle (1 : ℝ))))) x := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hg' := hg
  rw [← integrableOn_Icc_iff_integrableOn_Ioc, ← uIcc_of_le hhalf.le] at hg'
  have hc := intervalIntegral.continuousOn_primitive_interval_left hg' 0 left_mem_uIcc
  rw [uIcc_of_le hhalf.le] at hc
  have hlim := hc.mono Ioc_subset_Icc_self
  rw [ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsGT hhalf,
    intervalIntegral.integral_of_le hhalf.le] at hlim
  refine hasCircleConjugateAt_iff.2 (hlim.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε
  rw [circleConjugateTruncated_eq_integral_Ioc hf x hε.1, intervalIntegral.integral_of_le hε.2.le]

/-- On `(0, δ)`, with `t ≤ 1/2`, a Hölder bound of order `r` for `t ↦ f (x + t)` on `ball 0 δ`
bounds the folded integrand by `C 2^(r - 1) t^(r - 1)`. -/
private theorem norm_cot_smul_sub_le_of_holderOnWith {δ : ℝ} {C r : ℝ≥0}
    (hH : HolderOnWith C r (fun t : ℝ ↦ f (x + t)) (Metric.ball 0 δ)) {t : ℝ}
    (ht : t ∈ Ioo 0 δ) (ht' : t ≤ 1 / 2) :
    ‖Real.cot (π * t) • (f (x - (t : AddCircle (1 : ℝ))) - f (x + (t : AddCircle (1 : ℝ))))‖ ≤
      C * 2 ^ ((r : ℝ) - 1) * t ^ ((r : ℝ) - 1) := by
  have hball (s : ℝ) (hs : |s| = t) : s ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, hs]
    exact ht.2
  have hd := hH.dist_le (hball (-t) (by rw [abs_neg, abs_of_pos ht.1]))
    (hball t (abs_of_pos ht.1))
  have h2t : dist (-t) t = 2 * t := by
    rw [Real.dist_eq, abs_of_neg (by linarith [ht.1])]
    ring
  rw [h2t, AddCircle.coe_neg, ← sub_eq_add_neg, dist_eq_norm] at hd
  have hcot := Real.abs_cot_pi_mul_le (t := t) (by rwa [abs_of_pos ht.1])
  rw [abs_of_pos ht.1] at hcot
  rw [norm_smul, Real.norm_eq_abs]
  calc |Real.cot (π * t)| * ‖f (x - t) - f (x + t)‖ ≤ (2 * t)⁻¹ * (C * (2 * t) ^ (r : ℝ)) :=
        mul_le_mul hcot hd (norm_nonneg _) (inv_nonneg.2 (by linarith [ht.1]))
    _ = C * 2 ^ ((r : ℝ) - 1) * t ^ ((r : ℝ) - 1) := by
      rw [Real.mul_rpow (by norm_num) ht.1.le, Real.rpow_sub_one (by norm_num),
        Real.rpow_sub_one ht.1.ne']
      field_simp

/-- **Existence at points of Hölder continuity**: if `f` is integrable on the circle and
`t ↦ f (x + t)` is Hölder continuous of positive order on a ball `|t| < δ`, the principal value
of the conjugate function exists at `x` and equals
`∫_0^{1/2} cot (π t) • (f (x - t) - f (x + t)) dt`. -/
theorem hasCircleConjugateAt_of_holderOnWith (hf : Integrable f AddCircle.haarAddCircle)
    {δ : ℝ} (hδ : 0 < δ) {C r : ℝ≥0} (hr : 0 < r)
    (hH : HolderOnWith C r (fun t : ℝ ↦ f (x + (t : AddCircle (1 : ℝ)))) (Metric.ball 0 δ)) :
    HasCircleConjugateAt f (∫ t in Ioc (0 : ℝ) (1 / 2), Real.cot (π * t) •
      (f (x - (t : AddCircle (1 : ℝ))) - f (x + (t : AddCircle (1 : ℝ))))) x := by
  refine hasCircleConjugateAt_of_integrableOn hf ?_
  have hδ₀ : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hsub := (integrableOn_comp_sub_coe hf x).sub (integrableOn_comp_add_coe hf x)
  rw [← Ioo_union_Icc_eq_Ioc hδ₀ (min_le_right _ _)]
  refine IntegrableOn.union ?_ ((integrableOn_cot_smul hsub (half_pos hδ₀)).mono_set
    fun t ht ↦ ?_)
  · have hpow : IntegrableOn (fun t : ℝ ↦ t ^ ((r : ℝ) - 1)) (Ioo 0 (min δ (1 / 2))) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hδ₀).2 (by simpa using hr)
    have hcot : Measurable fun t : ℝ ↦ Real.cot (π * t) := by
      simp_rw [Real.cot_eq_cos_div_sin]
      fun_prop
    refine (hpow.const_mul ((C : ℝ) * 2 ^ ((r : ℝ) - 1))).mono' (hcot.aestronglyMeasurable.smul
      (hsub.mono_set fun t ht ↦ ⟨by linarith [ht.1], ?_⟩).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
    · linarith [ht.2, min_le_right δ (1 / 2)]
    · exact norm_cot_smul_sub_le_of_holderOnWith hH ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
        (ht.2.le.trans (min_le_right _ _))
  · have h0 : 0 ≤ t := hδ₀.le.trans ht.1
    rw [mem_ofPred_eq, abs_of_nonneg h0]
    exact ⟨by linarith [ht.1], ht.2⟩

/-- The folded integrand of a character `e_m`: `cot (π t) • (e_m (x - t) - e_m (x + t))` is
`-2i e_m (x) cot (π t) sin (2π m t)`, written in the variable `2π t`. -/
private theorem cot_smul_fourier_sub (m : ℤ) (x : AddCircle (1 : ℝ)) (t : ℝ) :
    Real.cot (π * t) • (AddCircle.fourier m (x - (t : AddCircle (1 : ℝ))) -
      AddCircle.fourier m (x + (t : AddCircle (1 : ℝ)))) =
      -2 * Complex.I * AddCircle.fourier m x *
        ((Real.cot (2 * π * t / 2) * Real.sin (m * (2 * π * t)) : ℝ) : ℂ) := by
  rw [fourier_apply_sub, fourier_apply_add, fourier_neg_coe_apply_eq_cos_sub_sin,
    fourier_coe_apply_eq_cos_add_sin, Complex.real_smul,
    show 2 * π * m * t / 1 = m * (2 * π * t) by ring, show 2 * π * t / 2 = π * t by ring]
  push_cast
  ring

/-- `∫_0^{1/2} cot (π t) sin (2π m t) dt = sign m / 2`, written in the variable `2π t`, and the
integrand is integrable on `(0, 1/2]`. -/
private theorem integrableOn_cot_mul_sin_and_integral_eq (m : ℤ) :
    IntegrableOn (fun t : ℝ ↦ Real.cot (2 * π * t / 2) * Real.sin (m * (2 * π * t)))
      (Ioc 0 (1 / 2)) ∧
    ∫ t in Ioc (0 : ℝ) (1 / 2), Real.cot (2 * π * t / 2) * Real.sin (m * (2 * π * t)) =
      m.sign / 2 := by
  have hπ : π / (2 * π) = 1 / 2 := by field_simp
  have hk := (intervalIntegrable_cot_half_mul_sin_intCast_mul m).comp_mul_left (c := 2 * π)
  rw [zero_div, hπ] at hk
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 hk, ?_⟩
  rw [← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_comp_mul_left (fun s ↦ Real.cot (s / 2) * Real.sin (m * s))
      (by positivity), mul_zero, show 2 * π * (1 / 2) = π by ring,
    integral_cot_half_mul_sin_intCast_mul, smul_eq_mul]
  field_simp

/-- **The conjugate function of a character**: `(e_m)~ (x) = -i sign m · e_m (x)` at every point
`x`, for every `m : ℤ`. -/
theorem hasCircleConjugateAt_fourier (m : ℤ) (x : AddCircle (1 : ℝ)) :
    HasCircleConjugateAt (fun y ↦ AddCircle.fourier (T := 1) m y)
      (-Complex.I * (m.sign : ℂ) * AddCircle.fourier (T := 1) m x) x := by
  obtain ⟨hk, hint⟩ := integrableOn_cot_mul_sin_and_integral_eq m
  convert hasCircleConjugateAt_of_integrableOn
    ((AddCircle.fourier m).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (IntegrableOn.congr_fun (hk.ofReal.const_mul (-2 * Complex.I * AddCircle.fourier m x))
      (fun t _ ↦ (cot_smul_fourier_sub m x t).symm) measurableSet_Ioc) using 1
  rw [setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ cot_smul_fourier_sub m x t,
    integral_const_mul, integral_complex_ofReal, hint]
  push_cast
  ring

/-- **The conjugate function of `e_m`**, value form: `circleConjugate e_m = -i sign m · e_m`. -/
theorem circleConjugate_fourier (m : ℤ) (x : AddCircle (1 : ℝ)) :
    circleConjugate (fun y ↦ AddCircle.fourier (T := 1) m y) x =
      -Complex.I * (m.sign : ℂ) * AddCircle.fourier (T := 1) m x :=
  (hasCircleConjugateAt_fourier m x).circleConjugate_eq

/-- A continuous linear map commutes with the principal value of the conjugate function of an
integrable function. -/
theorem HasCircleConjugateAt.mapL [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    (h : HasCircleConjugateAt f L x) (hf : Integrable f AddCircle.haarAddCircle)
    (T : E →L[ℝ] F) : HasCircleConjugateAt (fun y ↦ T (f y)) (T L) x := by
  refine hasCircleConjugateAt_iff.2 (((T.continuous.tendsto L).comp h).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Function.comp_apply, circleConjugateTruncated_def, circleConjugateTruncated_def,
    ← T.integral_comp_comm (integrableOn_cot_smul_comp_sub hf x hε)]
  simp only [map_smul]

/-- **The conjugate of `cos (2π m ·)`**: the real part `y ↦ Re e_m (y)`, which is `cos (2π m s)` at
the point `s : ℝ` of the circle, has conjugate `sign m · Im e_m (x)`, that is `sin (2π m s)` for
`m ≥ 1`; for `m = 0` the function is the constant `1` and its conjugate is `0`. -/
theorem hasCircleConjugateAt_re_fourier (m : ℤ) (x : AddCircle (1 : ℝ)) :
    HasCircleConjugateAt (fun y ↦ (AddCircle.fourier (T := 1) m y).re)
      ((m.sign : ℝ) * (AddCircle.fourier (T := 1) m x).im) x := by
  simpa using (hasCircleConjugateAt_fourier m x).mapL
    ((AddCircle.fourier m).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    Complex.reCLM

/-- **The conjugate of `sin (2π m ·)`**: the imaginary part `y ↦ Im e_m (y)`, which is
`sin (2π m s)` at the point `s : ℝ` of the circle, has conjugate `-(sign m · Re e_m (x))`, that is
`-cos (2π m s)` for `m ≥ 1`. -/
theorem hasCircleConjugateAt_im_fourier (m : ℤ) (x : AddCircle (1 : ℝ)) :
    HasCircleConjugateAt (fun y ↦ (AddCircle.fourier (T := 1) m y).im)
      (-((m.sign : ℝ) * (AddCircle.fourier (T := 1) m x).re)) x := by
  simpa using (hasCircleConjugateAt_fourier m x).mapL
    ((AddCircle.fourier m).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    Complex.imCLM

/-- **Every truncation of a constant vanishes**, since the kernel `cot (π t)` is odd and the
truncation domain is symmetric; this holds for every `ε`. -/
@[simp]
theorem circleConjugateTruncated_const (c : E) (ε : ℝ) (x : AddCircle (1 : ℝ)) :
    circleConjugateTruncated (fun _ ↦ c) ε x = 0 := by
  rw [circleConjugateTruncated_def]
  refine setIntegral_eq_zero_of_odd ?_ (ae_of_all _ fun t ↦ ?_)
  · ext t
    simp
  · simp [Real.cot_eq_cos_div_sin, div_neg, neg_smul]

/-- **The conjugate function of a constant is `0`**, at every point. -/
theorem hasCircleConjugateAt_const (c : E) (x : AddCircle (1 : ℝ)) :
    HasCircleConjugateAt (fun _ ↦ c) 0 x := by
  simp only [hasCircleConjugateAt_iff, circleConjugateTruncated_const]
  exact tendsto_const_nhds

end TauCeti
