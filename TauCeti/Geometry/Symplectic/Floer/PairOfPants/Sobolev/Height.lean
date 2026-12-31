/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
import TauCeti.MeasureTheory.Integral.Radial.LogPolar
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The height function of the pair of pants, and the Fredholm index on `W^{1,p}`

On the pair of pants `S = ℂ ∖ {0, 1}` with the metric `ρ |dw|²` of the cylindrical weight
`ρ(w) = |w|⁻² + |w - 1|⁻²` (`TauCeti.Floer.cylindricalWeight`), this file studies the function

`τ(w) = log (1 + |w|²) + ½ log ρ(w)`

(`TauCeti.Floer.cylindricalHeight`). It is `|log |w||` near the punctures `0` and `∞` and
`|log |w - 1||` near the puncture `1`, up to a bounded function: up to the factor `2π` it is the
coordinate `s ≥ 0` along the three positive ends. It is a height function for the metric
(`TauCeti.Floer.isHeight_cylindricalHeight`): its gradient in the metric is at most `3`, its
sublevel sets are compact, and its bands of width `2` have uniformly bounded area.

**The area of the bands.** Where `|w| ≤ |w - 1|` the density `ρ` is at most `2 |w|⁻²` and `τ` is
within `3` of `|log |w||`. So the part of a band there lies over two intervals of `log |w|` of
length `8`, and `|w|⁻² ds dt` pushes forward under `w ↦ log |w|` to `2π` times Lebesgue measure.
The other half of `S` is the same with `w - 1` in place of `w`.

With a height function, the Fredholm index of a Cauchy–Riemann operator does not depend on the
exponent of the Sobolev space
(`TauCeti.ConformalSobolev.IsCauchyRiemannField.isFredholm_and_index_eq_of_H1`). On the pair of
pants this reads: for a first-order operator with bounded coefficients and principal part
`∂s + J ∂t`, where `J` is a bounded field of complex structures with bounded gradient in the metric,
if `W^{1,2}_0(S) → L²(S)` is Fredholm, then so is `W^{1,p}_0(S) → Lᵖ(S)`, with the same index, for
`2 ≤ p < ∞`.

## Main definitions

* `TauCeti.Floer.cylindricalHeight`: the height function `τ`.

## Main results

* `TauCeti.Floer.isHeight_cylindricalHeight`: `τ` is a height function.
* `TauCeti.Floer.isFredholm_and_index_eq_of_isCauchyRiemannField_pairOfPants`: the Fredholm index
  on `W^{1,p}` of the pair of pants is the index on `W^{1,2}`.
* `TauCeti.Floer.isFredholm_and_index_eq_of_ae_apply_eq_pairOfPants`: the same for a constant
  complex structure.

## References

* R. Lockhart and R. McOwen, *Elliptic differential operators on noncompact manifolds*, Ann. Scuola
  Norm. Sup. Pisa Cl. Sci. (4) 12 (1985), 409-447.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of surfaces with cylindrical ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix C.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open scoped ENNReal

namespace TauCeti.Floer

/-- The **height function of the pair of pants** `S = ℂ ∖ {0, 1}`, in the real coordinates
`ℝ × ℝ ≃ ℂ`: `τ(w) = log (1 + |w|²) + ½ log ρ(w)` for the cylindrical weight `ρ`. Up to a bounded
function it is `2π` times the coordinate `s ≥ 0` along each of the three positive ends. -/
def cylindricalHeight (z : ℝ × ℝ) : ℝ :=
  Real.log (1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2) + Real.log (cylindricalWeight z) / 2

theorem cylindricalHeight_apply (z : ℝ × ℝ) :
    cylindricalHeight z = Real.log (1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2) +
      Real.log (cylindricalWeight z) / 2 :=
  (rfl)

/-- The height function is measurable on all of `ℝ × ℝ`, including the punctures. -/
@[fun_prop]
theorem measurable_cylindricalHeight : Measurable cylindricalHeight := by
  have h := Complex.equivRealProdCLM.symm.continuous.measurable
  rw [funext cylindricalHeight_apply]
  fun_prop

/-! ### Comparison with the logarithm of the distance to the punctures -/

/-- The height is at least `-log |w - c_q|` for the center `c_q` of every end. -/
theorem neg_log_norm_sub_endCenter_le_cylindricalHeight (q : Puncture) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    -Real.log ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ≤ cylindricalHeight z := by
  have hd := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have h₁ := Real.log_le_log (by positivity) (inv_norm_sub_endCenter_sq_le_cylindricalWeight q z)
  have h₂ : 0 ≤ Real.log (1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  rw [Real.log_inv, Real.log_pow, Nat.cast_two] at h₁
  rw [cylindricalHeight_apply]
  linarith

/-- The height is at least `log |w|`. -/
theorem log_norm_le_cylindricalHeight {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ 0) :
    Real.log ‖Complex.equivRealProdCLM.symm z‖ ≤ cylindricalHeight z := by
  have h₁ := Real.log_le_log (inv_pos.2 (pow_pos (by simpa using hz) 2))
    (inv_norm_sub_endCenter_sq_le_cylindricalWeight .zero z)
  have h₂ := Real.log_le_log (by positivity)
    (le_add_of_nonneg_left zero_le_one : ‖Complex.equivRealProdCLM.symm z‖ ^ 2 ≤ 1 + _)
  rw [endCenter_zero, sub_zero, Real.log_inv, Real.log_pow, Nat.cast_two] at h₁
  rw [Real.log_pow, Nat.cast_two] at h₂
  rw [cylindricalHeight_apply]
  linarith

/-- The arithmetic of the height: if `(1 + c²) ≤ s ≤ 4 (1 + c²)` and `c⁻² ≤ r ≤ 2 c⁻²`, then
`log s + ½ log r` is within `3` of `|log c|`. -/
private theorem abs_log_add_log_div_two_sub_abs_log_le {c s r : ℝ} (hc : 0 < c)
    (hs : 1 + c ^ 2 ≤ s) (hs' : s ≤ 4 * (1 + c ^ 2)) (hr : (c ^ 2)⁻¹ ≤ r)
    (hr' : r ≤ 2 * (c ^ 2)⁻¹) :
    |Real.log s + Real.log r / 2 - (|Real.log c|)| ≤ 3 := by
  have hc2 : (0 : ℝ) < c ^ 2 := by positivity
  have hl2 : Real.log 2 < 0.7 := Real.log_two_lt_d9.trans (by norm_num)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_two]
  have hlc : Real.log (c ^ 2) = 2 * Real.log c := by rw [Real.log_pow, Nat.cast_two]
  have h₁ := Real.log_le_log (by positivity) hr
  have h₂ := Real.log_le_log ((inv_pos.2 hc2).trans_le hr) hr'
  have h₃ := Real.log_le_log (by positivity) hs
  have h₄ := Real.log_le_log (by linarith : 0 < s) hs'
  rw [Real.log_inv, hlc] at h₁
  rw [Real.log_mul two_ne_zero (inv_ne_zero hc2.ne'), Real.log_inv, hlc] at h₂
  rw [Real.log_mul four_ne_zero (by positivity), hl4] at h₄
  have h₅ : 0 ≤ Real.log (1 + c ^ 2) := Real.log_nonneg (by linarith)
  have h₆ : 2 * Real.log c ≤ Real.log (1 + c ^ 2) :=
    hlc ▸ Real.log_le_log hc2 (by linarith)
  -- `log (1 + c²)` is at most `log 2 + max 0 (2 log c)`.
  have h₇ : Real.log (1 + c ^ 2) ≤ Real.log 2 + (Real.log c + |Real.log c|) := by
    rcases le_total c 1 with h | h
    · rw [abs_of_nonpos (Real.log_nonpos hc.le h), add_neg_cancel, add_zero]
      exact Real.log_le_log (by positivity) (by nlinarith)
    · rw [abs_of_nonneg (Real.log_nonneg h), ← two_mul, ← hlc, ← Real.log_mul two_ne_zero hc2.ne']
      exact Real.log_le_log (by positivity) (by nlinarith)
  have h₈ : |Real.log c| ≤ Real.log (1 + c ^ 2) - Real.log c :=
    abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_le]
  constructor <;> linarith

/-- On the half `|w| ≤ |w - 1|` of the pair of pants the weight is at most `2 |w|⁻²` and the height
is within `3` of `|log |w||`. -/
theorem cylindricalWeight_le_and_abs_cylindricalHeight_sub_le_of_norm_le {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ 0)
    (h : ‖Complex.equivRealProdCLM.symm z‖ ≤ ‖Complex.equivRealProdCLM.symm z - 1‖) :
    cylindricalWeight z ≤ 2 * (‖Complex.equivRealProdCLM.symm z‖ ^ 2)⁻¹ ∧
      |cylindricalHeight z - (|Real.log ‖Complex.equivRealProdCLM.symm z‖|)| ≤ 3 := by
  have hd := norm_pos_iff.2 hz
  have hρ : cylindricalWeight z ≤ 2 * (‖Complex.equivRealProdCLM.symm z‖ ^ 2)⁻¹ := by
    rw [cylindricalWeight_apply, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, two_mul]
    gcongr
  have hρ' := inv_norm_sub_endCenter_sq_le_cylindricalWeight .zero z
  rw [endCenter_zero, sub_zero] at hρ'
  exact ⟨hρ, abs_log_add_log_div_two_sub_abs_log_le hd le_rfl (by nlinarith) hρ' hρ⟩

/-- On the half `|w - 1| ≤ |w|` of the pair of pants the weight is at most `2 |w - 1|⁻²` and the
height is within `3` of `|log |w - 1||`. -/
theorem cylindricalWeight_le_and_abs_cylindricalHeight_sub_le_of_norm_sub_one_le {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ 1)
    (h : ‖Complex.equivRealProdCLM.symm z - 1‖ ≤ ‖Complex.equivRealProdCLM.symm z‖) :
    cylindricalWeight z ≤ 2 * (‖Complex.equivRealProdCLM.symm z - 1‖ ^ 2)⁻¹ ∧
      |cylindricalHeight z - (|Real.log ‖Complex.equivRealProdCLM.symm z - 1‖|)| ≤ 3 := by
  have hd := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hρ : cylindricalWeight z ≤ 2 * (‖Complex.equivRealProdCLM.symm z - 1‖ ^ 2)⁻¹ := by
    rw [cylindricalWeight_apply, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, two_mul]
    gcongr
  have hρ' := inv_norm_sub_endCenter_sq_le_cylindricalWeight .one z
  rw [endCenter_one] at hρ'
  have h₁ : ‖Complex.equivRealProdCLM.symm z‖ ≤ ‖Complex.equivRealProdCLM.symm z - 1‖ + 1 := by
    simpa using norm_add_le (Complex.equivRealProdCLM.symm z - 1) 1
  exact ⟨hρ, abs_log_add_log_div_two_sub_abs_log_le hd (by gcongr)
    (by nlinarith [sq_nonneg (‖Complex.equivRealProdCLM.symm z - 1‖ - 1)]) hρ' hρ⟩

/-! ### The gradient of the height -/

/-- If `|v|⁻¹ ≤ s`, the derivative of `|·|⁻²` at `v` has norm at most `2 s |v|⁻²`. -/
private theorem norm_neg_inv_smul_innerSL_le {v : ℂ} {s : ℝ} (hv : 0 < ‖v‖) (hs : ‖v‖⁻¹ ≤ s) :
    ‖-((‖v‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ v : ℂ →L[ℝ] ℝ)‖ ≤ 2 * s * (‖v‖ ^ 2)⁻¹ := by
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
  calc ((‖v‖ ^ 2) ^ 2)⁻¹ * ‖(2 • innerSL ℝ v : ℂ →L[ℝ] ℝ)‖
      ≤ ((‖v‖ ^ 2) ^ 2)⁻¹ * (2 * ‖v‖) := by
        gcongr
        exact (norm_nsmul_le ..).trans_eq (by rw [innerSL_apply_norm, Nat.cast_two])
    _ = 2 * ‖v‖⁻¹ * (‖v‖ ^ 2)⁻¹ := by field_simp
    _ ≤ _ := by gcongr

/-- The height read in the complex coordinate has gradient at most `3 √ρ`. -/
private theorem exists_hasFDerivAt_norm_le {w : ℂ} (h₀ : w ≠ 0) (h₁ : w ≠ 1) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2) +
        Real.log ((‖w‖ ^ 2)⁻¹ + (‖w - 1‖ ^ 2)⁻¹) / 2) L w ∧
      ‖L‖ ≤ 3 * √((‖w‖ ^ 2)⁻¹ + (‖w - 1‖ ^ 2)⁻¹) := by
  have ha := norm_pos_iff.2 h₀
  have hb := norm_pos_iff.2 (sub_ne_zero.2 h₁)
  have hA : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hB : HasFDerivAt (fun w : ℂ ↦ ‖w - 1‖ ^ 2) (2 • innerSL ℝ (w - 1)) w :=
    hasFDerivAt_norm_sq_sub 1 w
  set a := ‖w‖
  set b := ‖w - 1‖
  set r := (a ^ 2)⁻¹ + (b ^ 2)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hAB : HasFDerivAt (fun w : ℂ ↦ (‖w‖ ^ 2)⁻¹ + (‖w - 1‖ ^ 2)⁻¹)
      (-((a ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ w) + -((b ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ (w - 1))) w :=
    ((hasDerivAt_inv (pow_pos ha 2).ne').comp_hasFDerivAt w hA).add
      ((hasDerivAt_inv (pow_pos hb 2).ne').comp_hasFDerivAt w hB)
  have h := ((hA.const_add 1).log (by positivity)).add ((hAB.log hr0.ne').mul_const (2 : ℝ)⁻¹)
  refine ⟨_, h.congr_of_eventuallyEq (.of_forall fun y ↦ by simp [div_eq_mul_inv]), ?_⟩
  have hsa : a⁻¹ ≤ √r := Real.le_sqrt_of_sq_le <| by
    rw [inv_pow]
    exact le_add_of_nonneg_right (by positivity)
  have hsb : b⁻¹ ≤ √r := Real.le_sqrt_of_sq_le <| by
    rw [inv_pow]
    exact le_add_of_nonneg_left (by positivity)
  have e₁ : ‖(1 + a ^ 2)⁻¹ • (2 • innerSL ℝ w : ℂ →L[ℝ] ℝ)‖ ≤ 2 * √r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (1 + a ^ 2)⁻¹ * ‖(2 • innerSL ℝ w : ℂ →L[ℝ] ℝ)‖ ≤ (a ^ 2)⁻¹ * (2 * a) := by
          gcongr
          · linarith
          · exact (norm_nsmul_le ..).trans_eq (by rw [innerSL_apply_norm, Nat.cast_two])
      _ = 2 * a⁻¹ := by field_simp
      _ ≤ 2 * √r := by gcongr
  refine (norm_add_le_of_le e₁ (r₂ := √r) ?_).trans_eq (by ring)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (inv_nonneg.2 hr0.le)]
  calc 2⁻¹ * (r⁻¹ * _) ≤ 2⁻¹ * (r⁻¹ * (2 * √r * (a ^ 2)⁻¹ + 2 * √r * (b ^ 2)⁻¹)) := by
        gcongr
        exact norm_add_le_of_le (norm_neg_inv_smul_innerSL_le ha hsa)
          (norm_neg_inv_smul_innerSL_le hb hsb)
    _ = r⁻¹ * r * √r := by rw [hr]; ring
    _ = √r := by rw [inv_mul_cancel₀ hr0.ne', one_mul]

/-- The height is the function `log (1 + |w|²) + ½ log (|w|⁻² + |w - 1|⁻²)` of the complex
coordinate `w`. -/
private theorem cylindricalHeight_eq_comp :
    cylindricalHeight = (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2) +
      Real.log ((‖w‖ ^ 2)⁻¹ + (‖w - 1‖ ^ 2)⁻¹) / 2) ∘ Complex.equivRealProdCLM.symm := by
  ext z
  simp only [cylindricalHeight_apply, cylindricalWeight_apply, Complex.normSq_eq_norm_sq,
    Function.comp_apply]

/-- The height function is smooth on the pair of pants. -/
theorem contDiffOn_cylindricalHeight {n : WithTop ℕ∞} :
    ContDiffOn ℝ n cylindricalHeight thricePuncturedSphereReal := by
  intro z hz
  obtain ⟨h₀, h₁⟩ := mem_thricePuncturedSphereReal_iff.1 hz
  have ha := norm_pos_iff.2 h₀
  have hb := norm_pos_iff.2 (sub_ne_zero.2 h₁)
  have hA : ContDiffAt ℝ n (fun w : ℂ ↦ ‖w‖ ^ 2) (Complex.equivRealProdCLM.symm z) :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hB : ContDiffAt ℝ n (fun w : ℂ ↦ ‖w - 1‖ ^ 2) (Complex.equivRealProdCLM.symm z) :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
  rw [cylindricalHeight_eq_comp]
  exact ((((contDiffAt_const.add hA).log (by positivity)).add
    (((hA.inv (pow_pos ha 2).ne').add (hB.inv (pow_pos hb 2).ne')).log
      (add_pos (inv_pos.2 (pow_pos ha 2)) (inv_pos.2 (pow_pos hb 2))).ne'
      |>.div_const 2)).comp z Complex.equivRealProdCLM.symm.contDiff.contDiffAt).contDiffWithinAt

/-- The gradient of the height function in the cylindrical metric is bounded: at the points of the
pair of pants `‖dτ‖ ≤ 6 √ρ`, for the sup norm on `ℝ × ℝ`. -/
theorem norm_fderiv_cylindricalHeight_le {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    ‖fderiv ℝ cylindricalHeight z‖ ≤ 6 * √(cylindricalWeight z) := by
  obtain ⟨h₀, h₁⟩ := mem_thricePuncturedSphereReal_iff.1 hz
  obtain ⟨L, hL, hLn⟩ := exists_hasFDerivAt_norm_le h₀ h₁
  have he : ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_two
      norm_equivRealProdCLM_symm_le_two_mul
  have h := hL.comp z Complex.equivRealProdCLM.symm.hasFDerivAt
  rw [← cylindricalHeight_eq_comp] at h
  rw [h.fderiv, cylindricalWeight_apply, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  exact ((L.opNorm_comp_le _).trans (mul_le_mul hLn he (norm_nonneg _) (by positivity))).trans_eq
    (by ring)

/-! ### Compact sublevel sets -/

/-- The sublevel sets of the height function are compact subsets of the pair of pants. -/
theorem isCompact_abs_cylindricalHeight_le (r : ℝ) :
    IsCompact {z ∈ thricePuncturedSphereReal | |cylindricalHeight z| ≤ r} := by
  have he := Complex.equivRealProdCLM.symm.continuous
  -- The sublevel set lies in the compact set `e^{-r} ≤ |w|, |w - 1|` and `|w| ≤ e^r`.
  set K : Set (ℝ × ℝ) := {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp r} ∩
    ({z | Real.exp (-r) ≤ ‖Complex.equivRealProdCLM.symm z‖} ∩
      {z | Real.exp (-r) ≤ ‖Complex.equivRealProdCLM.symm z - 1‖})
  have hK : IsCompact K := (isCompact_setOf_norm_equivRealProdCLM_symm_le _).inter_right
    ((isClosed_le continuous_const he.norm).inter
      (isClosed_le continuous_const (he.sub continuous_const).norm))
  have hKS : K ⊆ thricePuncturedSphereReal := fun z hz ↦ mem_thricePuncturedSphereReal_iff.2
    ⟨norm_pos_iff.1 ((Real.exp_pos _).trans_le hz.2.1),
      sub_ne_zero.1 (norm_pos_iff.1 ((Real.exp_pos _).trans_le hz.2.2))⟩
  have hsub : {z ∈ thricePuncturedSphereReal | |cylindricalHeight z| ≤ r} =
      K ∩ cylindricalHeight ⁻¹' Icc (-r) r := by
    ext z
    refine ⟨fun ⟨hz, hr⟩ ↦ ⟨?_, abs_le.1 hr⟩, fun ⟨hz, hr⟩ ↦ ⟨hKS hz, abs_le.2 hr⟩⟩
    obtain ⟨h₀, h₁⟩ := mem_thricePuncturedSphereReal_iff.1 hz
    have hr' := (abs_le.1 hr).2
    have h₂ := neg_log_norm_sub_endCenter_le_cylindricalHeight .zero (z := z) (by simpa using h₀)
    have h₃ := neg_log_norm_sub_endCenter_le_cylindricalHeight .one (z := z) (by simpa using h₁)
    have h₄ := log_norm_le_cylindricalHeight h₀
    rw [endCenter_zero, sub_zero] at h₂
    rw [endCenter_one] at h₃
    exact ⟨(Real.log_le_iff_le_exp (norm_pos_iff.2 h₀)).1 (h₄.trans hr'),
      (Real.le_log_iff_exp_le (norm_pos_iff.2 h₀)).1 (by linarith),
      (Real.le_log_iff_exp_le (norm_pos_iff.2 (sub_ne_zero.2 h₁))).1 (by linarith)⟩
  rw [hsub]
  exact hK.of_isClosed_subset
    ((contDiffOn_cylindricalHeight (n := 0)).continuousOn.mono hKS |>.preimage_isClosed_of_isClosed
      hK.isClosed isClosed_Icc) inter_subset_left

/-! ### The area of the bands -/

/-- The density `2 |w|⁻²` over the part of the plane where `|log |w||` is within `4` of `x`. -/
private def bandDensity (x : ℝ) (w : ℂ) : ℝ≥0∞ :=
  2 * (ENNReal.ofReal (‖w‖ ^ (-(Module.finrank ℝ ℂ : ℝ))) *
    (closedBall x 4 ∪ closedBall (-x) 4).indicator 1 (Real.log ‖w‖))

private theorem measurable_bandDensity (x : ℝ) : Measurable (bandDensity x) := by
  have h : Measurable ((closedBall x 4 ∪ closedBall (-x) 4).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_closedBall.union measurableSet_closedBall)
  unfold bandDensity
  fun_prop

/-- Where `log |w|` is within `4` of `±x`, the band density is `2 |w|⁻²`. -/
private theorem bandDensity_of_mem {x : ℝ} {w : ℂ}
    (h : Real.log ‖w‖ ∈ closedBall x 4 ∪ closedBall (-x) 4) :
    bandDensity x w = ENNReal.ofReal (2 * (‖w‖ ^ 2)⁻¹) := by
  simp [bandDensity, indicator_of_mem h, ENNReal.ofReal_mul]

/-- The integral of the band density over the plane is bounded independently of `x`. -/
private theorem lintegral_bandDensity_le (x : ℝ) :
    ∫⁻ w, bandDensity x w ≤ 2 * (2 * volume (ball (0 : ℂ) 1) * 16) := by
  have hm : MeasurableSet (closedBall x 4 ∪ closedBall (-x) 4) :=
    measurableSet_closedBall.union measurableSet_closedBall
  simp only [bandDensity]
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    lintegral_norm_rpow_neg_finrank_mul_comp_log_norm volume
      (measurable_one.indicator hm).aemeasurable,
    lintegral_indicator_one hm, Complex.finrank_real_complex, Nat.cast_two]
  gcongr
  refine (measure_union_le _ _).trans_eq ?_
  rw [Real.volume_closedBall, Real.volume_closedBall, ← ENNReal.ofReal_add] <;> norm_num

/-- If the weight at `z` is at most `2 |w|⁻²` and the height there is within `3` of `|log |w||` and
within `1` of `x`, then the weight is at most the band density at `w`. -/
private theorem ofReal_cylindricalWeight_le_bandDensity {x : ℝ} {z : ℝ × ℝ} {w : ℂ}
    (h : cylindricalWeight z ≤ 2 * (‖w‖ ^ 2)⁻¹ ∧ |cylindricalHeight z - (|Real.log ‖w‖|)| ≤ 3)
    (hx : |cylindricalHeight z - x| ≤ 1) :
    ENNReal.ofReal (cylindricalWeight z) ≤ bandDensity x w := by
  have hmem : Real.log ‖w‖ ∈ closedBall x 4 ∪ closedBall (-x) 4 := by
    simp only [mem_union, mem_closedBall, Real.dist_eq, abs_le] at h hx ⊢
    obtain ⟨-, h₁, h₂⟩ := h
    rcases abs_cases (Real.log ‖w‖) with ⟨ha, -⟩ | ⟨ha, -⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  rw [bandDensity_of_mem hmem]
  exact ENNReal.ofReal_le_ofReal h.1

/-- The bands `|τ - x| ≤ 1` of the height function have area bounded independently of `x`. -/
theorem areaMeasure_abs_cylindricalHeight_sub_le (x : ℝ) :
    areaMeasure thricePuncturedSphereReal cylindricalWeight
        {z ∈ thricePuncturedSphereReal | |cylindricalHeight z - x| ≤ 1} ≤
      2 * (2 * (2 * volume (ball (0 : ℂ) 1) * 16)) := by
  have hS := isOpen_thricePuncturedSphereReal.measurableSet
  have hm : MeasurableSet {z ∈ thricePuncturedSphereReal | |cylindricalHeight z - x| ≤ 1} :=
    hS.inter (measurableSet_le (f := fun z ↦ |cylindricalHeight z - x|)
      (continuous_abs.measurable.comp (measurable_cylindricalHeight.sub_const x)) measurable_const)
  have he := Complex.measurePreserving_equivRealProdCLM_symm
  have hb := measurable_bandDensity x
  rw [areaMeasure_apply hm]
  calc ∫⁻ z in {z ∈ thricePuncturedSphereReal | |cylindricalHeight z - x| ≤ 1} ∩
          thricePuncturedSphereReal, ENNReal.ofReal (cylindricalWeight z)
      ≤ ∫⁻ z in {z ∈ thricePuncturedSphereReal | |cylindricalHeight z - x| ≤ 1} ∩
          thricePuncturedSphereReal, (bandDensity x (Complex.equivRealProdCLM.symm z) +
            bandDensity x (Complex.equivRealProdCLM.symm z - 1)) := by
        refine setLIntegral_mono' (hm.inter hS) fun z ⟨⟨hz, hx⟩, _⟩ ↦ ?_
        obtain ⟨h₀, h₁⟩ := mem_thricePuncturedSphereReal_iff.1 hz
        rcases le_total ‖Complex.equivRealProdCLM.symm z‖ ‖Complex.equivRealProdCLM.symm z - 1‖
          with h | h
        · exact (ofReal_cylindricalWeight_le_bandDensity
            (cylindricalWeight_le_and_abs_cylindricalHeight_sub_le_of_norm_le h₀ h) hx).trans
              le_self_add
        · exact (ofReal_cylindricalWeight_le_bandDensity
            (cylindricalWeight_le_and_abs_cylindricalHeight_sub_le_of_norm_sub_one_le h₁ h)
              hx).trans le_add_self
    _ ≤ ∫⁻ z, (bandDensity x (Complex.equivRealProdCLM.symm z) +
          bandDensity x (Complex.equivRealProdCLM.symm z - 1)) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ w, (bandDensity x w + bandDensity x (w - 1)) :=
        he.lintegral_comp (hb.add (hb.comp (measurable_id.sub_const 1)))
    _ = 2 * ∫⁻ w, bandDensity x w := by
        rw [lintegral_add_left hb, lintegral_sub_right_eq_self (bandDensity x), two_mul]
    _ ≤ _ := by gcongr; exact lintegral_bandDensity_le x

/-- **The pair of pants has a height function.** The function
`τ(w) = log (1 + |w|²) + ½ log (|w|⁻² + |w - 1|⁻²)` is a height function for the cylindrical metric
of `S = ℂ ∖ {0, 1}`: it is `C¹` with bounded gradient in the metric, its sublevel sets are compact,
and its bands of width `2` have uniformly bounded area. -/
theorem isHeight_cylindricalHeight :
    IsHeight thricePuncturedSphereReal cylindricalWeight cylindricalHeight where
  contDiffOn := contDiffOn_cylindricalHeight
  exists_norm_fderiv_le := ⟨6, fun _ ↦ norm_fderiv_cylindricalHeight_le⟩
  isCompact_abs_le := isCompact_abs_cylindricalHeight_le
  exists_areaMeasure_le := ⟨_, by finiteness, areaMeasure_abs_cylindricalHeight_sub_le⟩

/-! ### The Fredholm index on `W^{1,p}` -/

section Fredholm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} {M : ℝ × ℝ → V × V × V →L[ℝ] V}

/-- **The Fredholm index on the pair of pants does not depend on the exponent.** Let `M` be a
Cauchy–Riemann field on the pair of pants `S` for the cylindrical metric
(`TauCeti.ConformalSobolev.IsCauchyRiemannField`), and `2 ≤ p < ∞`. If the first-order operator of
`M` is Fredholm from `W^{1,2}_0(S, V)` to `L²(S, V)`, in the realization by conformal jets, then it
is Fredholm from `W^{1,p}_0(S, V)` to `Lᵖ(S, V)`, for the norms of the cylindrical metric, with the
same index. -/
theorem isFredholm_and_index_eq_of_isCauchyRiemannField_pairOfPants {J : ℝ × ℝ → V →L[ℝ] V}
    (hM : IsCauchyRiemannField thricePuncturedSphereReal cylindricalWeight J M)
    (hp : 2 ≤ p) (hpt : p ≠ ∞) [Fact (1 ≤ p)]
    (hF : ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).IsFredholm) :
    ((jetOperator p (areaMeasure thricePuncturedSphereReal cylindricalWeight) M).comp
        (W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).IsFredholm ∧
      ((jetOperator p (areaMeasure thricePuncturedSphereReal cylindricalWeight) M).comp
        (W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).index =
        ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
          (H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).index :=
  hM.isFredholm_and_index_eq_of_H1 hasBoundedGeometry_cylindricalWeight isHeight_cylindricalHeight
    hp hpt hF

/-- **The Fredholm index on the pair of pants does not depend on the exponent**, for a constant
complex structure `J₀`. Let `M` be an essentially bounded field of operators on jets over the pair
of pants `S` with principal part `∂s + J₀ ∂t`, and `2 ≤ p < ∞`. If its first-order operator is
Fredholm from `W^{1,2}_0(S, V)` to `L²(S, V)`, then it is Fredholm from `W^{1,p}_0(S, V)` to
`Lᵖ(S, V)`, with the same index. -/
theorem isFredholm_and_index_eq_of_ae_apply_eq_pairOfPants {J₀ : V →L[ℝ] V} (hJ₀ : J₀ * J₀ = -1)
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    (hprin : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, ∀ b d, M z (0, b, d) = b + J₀ d)
    (hp : 2 ≤ p) (hpt : p ≠ ∞) [Fact (1 ≤ p)]
    (hF : ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).IsFredholm) :
    ((jetOperator p (areaMeasure thricePuncturedSphereReal cylindricalWeight) M).comp
        (W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).IsFredholm ∧
      ((jetOperator p (areaMeasure thricePuncturedSphereReal cylindricalWeight) M).comp
        (W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).index =
        ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
          (H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).index :=
  isFredholm_and_index_eq_of_isCauchyRiemannField_pairOfPants
    (isCauchyRiemannField_const hJ₀ hM hprin) hp hpt hF

end Fredholm

end TauCeti.Floer
