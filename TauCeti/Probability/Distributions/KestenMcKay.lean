/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.TreeWalkCount
public import TauCeti.Probability.Distributions.Arcsine.Basic
public import TauCeti.Probability.Distributions.Semicircle.LocationScale
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Arcsine.PDF
import TauCeti.Probability.Distributions.Semicircle.InverseMoment
import TauCeti.Probability.Distributions.Semicircle.Moments

/-!
# The Kesten–McKay law

For `d ≥ 2` the Kesten–McKay law is the probability measure on `ℝ` with density
`d √(4(d - 1) - x²) / (2π (d² - x²))`. It is carried by `[-2√(d - 1), 2√(d - 1)]`, the spectrum of
the `d`-regular tree, and its `n`-th moment is the number `treeWalkCount d n 0` of closed walks of
length `n` at the root of that tree.

As context, not formalized in this file: since the law has compact support, these moments determine
it, and identify it as the spectral measure of the `d`-regular tree at a vertex. McKay's theorem
states that it is the limit of the eigenvalue distributions of finite `d`-regular graphs with few
short cycles.

## Main definitions

* `TauCeti.Probability.kestenMcKay`: the Kesten–McKay law of degree `d`.

## Main results

* `TauCeti.Probability.kestenMcKay_eq_withDensity_semicircleReal`: it is
  `d (d - 1) / (d² - x²)` times the centred semicircle law of variance `d - 1`.
* `TauCeti.Probability.isProbabilityMeasure_kestenMcKay`: it is a probability measure for `d ≥ 2`.
* `TauCeti.Probability.kestenMcKay_compl_Icc`, `TauCeti.Probability.support_kestenMcKay`: it is
  carried by `[-2√(d - 1), 2√(d - 1)]`, which is its exact topological support for `d ≥ 2`.
* `TauCeti.Probability.integral_pow_kestenMcKay`: for `d ≥ 2` its moments are the closed-walk
  numbers of the `d`-regular tree.
* `TauCeti.Probability.kestenMcKay_two`: for `d = 2` it is the arcsine law on `[-2, 2]`.

## Implementation notes

For `d ≤ 1` the density formula vanishes identically, so `kestenMcKay d` is the zero measure. The
results on its mass, support and moments therefore assume `2 ≤ d`.

McKay computes the moments through the polynomials counting non-backtracking walks. Here they come
from the comparison with the semicircle law `σ` of variance `d - 1`. By partial fractions the total
mass is an inverse moment of a semicircle law centred at `d`, whose support touches `0` when
`d = 2`. Integrating `(d² - x²) xⁿ` gives `m_{n+2} = d² m_n - d (d - 1) ∫ xⁿ dσ`, and the even
moments of `σ` are `(d - 1)ˡ C_l`, so the moments `m_n` obey the recurrence
`TauCeti.treeWalkCount_two_mul_add_two_zero` of the closed-walk numbers.

## References

* H. Kesten, *Symmetric random walks on groups*, Trans. Amer. Math. Soc. 92 (1959), 336–354.
* B. D. McKay, *The expected eigenvalue distribution of a large regular graph*, Linear Algebra
  and its Applications 40 (1981), 203–216, Theorem 1.1 and §3.
* S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their applications*, Bull. AMS 43 (2006),
  439–561, §7.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- The Kesten–McKay law of degree `d`, with density `d √(4(d - 1) - x²) / (2π (d² - x²))`. The real
square root makes the density zero outside `[-2√(d - 1), 2√(d - 1)]`. For `d ≤ 1` the density
vanishes identically and this is the zero measure (`kestenMcKay_of_le_one`). -/
def kestenMcKay (d : ℕ) : Measure ℝ :=
  volume.withDensity fun x ↦
    ENNReal.ofReal (d * √(4 * ((d : ℝ) - 1) - x ^ 2) / (2 * π * ((d : ℝ) ^ 2 - x ^ 2)))

/-- The Kesten–McKay law is Lebesgue measure weighted by its explicit density. -/
theorem kestenMcKay_def (d : ℕ) :
    kestenMcKay d = volume.withDensity fun x ↦
      ENNReal.ofReal (d * √(4 * ((d : ℝ) - 1) - x ^ 2) / (2 * π * ((d : ℝ) ^ 2 - x ^ 2))) :=
  (rfl)

/-- For `d ≤ 1` the Kesten–McKay density vanishes identically. -/
theorem kestenMcKay_of_le_one {d : ℕ} (hd : d ≤ 1) : kestenMcKay d = 0 := by
  have hd' : (d : ℝ) ≤ 1 := mod_cast hd
  have h (x : ℝ) : √(4 * ((d : ℝ) - 1) - x ^ 2) = 0 :=
    sqrt_eq_zero_of_nonpos (by nlinarith [sq_nonneg x])
  simp [kestenMcKay_def, h]

/-- The Kesten–McKay law has a density, hence is absolutely continuous. -/
theorem kestenMcKay_absolutelyContinuous (d : ℕ) : kestenMcKay d ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- The Kesten–McKay law has no atoms. -/
instance nullSingletonClass_kestenMcKay (d : ℕ) : NullSingletonClass (kestenMcKay d) := by
  rw [kestenMcKay_def]
  infer_instance

/-- The Kesten–McKay law is invariant under `x ↦ -x`, since its density is even. -/
instance isNegInvariant_kestenMcKay (d : ℕ) : (kestenMcKay d).IsNegInvariant where
  neg_eq_self := by simp [kestenMcKay_def, Measure.neg_eq_self]

/-- The Kesten–McKay law of degree `d` gives no mass to the complement of
`[-2√(d - 1), 2√(d - 1)]`. -/
@[simp]
theorem kestenMcKay_compl_Icc (d : ℕ) :
    kestenMcKay d (Icc (-(2 * √((d : ℝ) - 1))) (2 * √((d : ℝ) - 1)))ᶜ = 0 := by
  rw [kestenMcKay_def, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl fun x hx ↦ ?_
  have h : 4 * ((d : ℝ) - 1) - x ^ 2 ≤ 0 := by
    by_contra! h
    refine hx (abs_le.1 ((abs_le_sqrt (y := 4 * ((d : ℝ) - 1)) (by linarith)).trans_eq ?_))
    rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  simp [sqrt_eq_zero_of_nonpos h]

/-- A Kesten–McKay variable lies almost everywhere in `[-2√(d - 1), 2√(d - 1)]`. -/
theorem ae_mem_Icc_kestenMcKay (d : ℕ) :
    ∀ᵐ x ∂kestenMcKay d, x ∈ Icc (-(2 * √((d : ℝ) - 1))) (2 * √((d : ℝ) - 1)) :=
  kestenMcKay_compl_Icc d

/-! ### Comparison with the semicircle law -/

/-- The Kesten–McKay law is `d (d - 1) / (d² - x²)` times the centred semicircle law of variance
`d - 1`. For `d ≤ 1` both sides are zero. -/
theorem kestenMcKay_eq_withDensity_semicircleReal (d : ℕ) :
    kestenMcKay d = (semicircleReal 0 (d - 1 : ℕ)).withDensity fun x ↦
      ENNReal.ofReal (d * (d - 1) / ((d : ℝ) ^ 2 - x ^ 2)) := by
  rcases le_or_gt d 1 with hd | hd
  · rw [kestenMcKay_of_le_one hd]
    interval_cases d <;> simp
  have hd' : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := mod_cast hd
    linarith
  have hv : (0 : ℝ≥0) < (d - 1 : ℕ) := mod_cast (by omega : 0 < d - 1)
  rw [kestenMcKay_def, semicircleReal_eq_withDensity 0 hv,
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), NNReal.coe_natCast,
    Nat.cast_pred (by omega), sub_zero]
  congr 1
  field_simp

/-- For `c = ±1`, the inverse of `x ↦ d + c x` is integrable against the semicircle law of variance
`d - 1`, with integral `(d - 1)⁻¹`. For `d = 2` it is unbounded near an edge of the support. -/
private lemma integral_inv_add_mul_semicircleReal {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : c ^ 2 = 1) :
    (∀ᵐ x ∂semicircleReal 0 (d - 1 : ℕ), 0 < d + c * x) ∧
      Integrable (fun x ↦ (d + c * x)⁻¹) (semicircleReal 0 (d - 1 : ℕ)) ∧
        ∫ x, (d + c * x)⁻¹ ∂semicircleReal 0 (d - 1 : ℕ) = ((d : ℝ) - 1)⁻¹ := by
  have hd' : (2 : ℝ) ≤ d := mod_cast hd
  have hv : (0 : ℝ≥0) < (d - 1 : ℕ) := mod_cast (by omega : 0 < d - 1)
  have hm : AEMeasurable (fun x : ℝ ↦ d + c * x) (semicircleReal 0 (d - 1 : ℕ)) := by fun_prop
  have hmap : (semicircleReal 0 (d - 1 : ℕ)).map (fun x ↦ d + c * x) =
      semicircleReal d (d - 1 : ℕ) := by
    simpa [hc] using map_affine_semicircleReal 0 d c (d - 1 : ℕ)
  have hedge : 2 * √((d - 1 : ℕ) : ℝ≥0) ≤ (d : ℝ) := by
    rw [NNReal.coe_natCast, Nat.cast_pred (by omega)]
    nlinarith [sq_nonneg (√((d : ℝ) - 1) - 1), sq_sqrt (show (0 : ℝ) ≤ d - 1 by linarith)]
  refine ⟨ae_of_ae_map hm (hmap ▸ ae_pos_semicircleReal hedge (by linarith)),
    (hmap ▸ integrable_inv_semicircleReal hedge).comp_aemeasurable hm, ?_⟩
  rw [← integral_map (f := fun y ↦ y⁻¹) hm (by fun_prop), hmap,
    integral_inv_semicircleReal hv hedge]
  rw [NNReal.coe_natCast, Nat.cast_pred (by omega),
    show (d : ℝ) ^ 2 - 4 * (d - 1) = (d - 2) ^ 2 by ring, sqrt_sq (by linarith)]
  have : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The denominator `d² - x²` of the Kesten–McKay density is almost everywhere positive on the
spectrum of the `d`-regular tree. -/
private lemma ae_sq_sub_sq_pos_semicircleReal {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ x ∂semicircleReal 0 (d - 1 : ℕ), 0 < (d : ℝ) ^ 2 - x ^ 2 := by
  filter_upwards [(integral_inv_add_mul_semicircleReal hd (c := 1) (by norm_num)).1,
    (integral_inv_add_mul_semicircleReal hd (c := -1) (by norm_num)).1] with x h₁ h₂
  linear_combination mul_pos h₁ h₂

/-- **The Kesten–McKay law is a probability measure** for `d ≥ 2`. -/
theorem isProbabilityMeasure_kestenMcKay {d : ℕ} (hd : 2 ≤ d) :
    IsProbabilityMeasure (kestenMcKay d) := by
  have hd' : (2 : ℝ) ≤ d := mod_cast hd
  obtain ⟨hpos₁, hint₁, h₁⟩ := integral_inv_add_mul_semicircleReal hd (c := 1) (by norm_num)
  obtain ⟨hpos₂, hint₂, h₂⟩ := integral_inv_add_mul_semicircleReal hd (c := -1) (by norm_num)
  -- Partial fractions reduce the density to the two inverse moments.
  have hdens : (fun x : ℝ ↦ (d * (d - 1) / ((d : ℝ) ^ 2 - x ^ 2))) =ᵐ[semicircleReal 0 (d - 1 : ℕ)]
      fun x ↦ (d - 1) / 2 * ((d + 1 * x)⁻¹ + (d + -1 * x)⁻¹) := by
    filter_upwards [hpos₁, hpos₂] with x h h'
    rw [show (d : ℝ) ^ 2 - x ^ 2 = (d + 1 * x) * (d + -1 * x) by ring, inv_add_inv h.ne' h'.ne']
    ring
  constructor
  rw [kestenMcKay_eq_withDensity_semicircleReal d, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (((hint₁.add hint₂).const_mul _).congr hdens.symm), integral_congr_ae hdens,
    integral_const_mul, integral_add hint₁ hint₂, h₁, h₂, ← ENNReal.ofReal_one]
  · congr 1
    have : (d : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  · filter_upwards [ae_sq_sub_sq_pos_semicircleReal hd] with x hx
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hx.le

/-- The Kesten–McKay law is a finite measure for every `d`. -/
instance isFiniteMeasure_kestenMcKay (d : ℕ) : IsFiniteMeasure (kestenMcKay d) := by
  rcases le_or_gt d 1 with hd | hd
  · rw [kestenMcKay_of_le_one hd]
    infer_instance
  · have := isProbabilityMeasure_kestenMcKay hd
    infer_instance

/-- For `d ≥ 2`, the topological support of the Kesten–McKay law is `[-2√(d - 1), 2√(d - 1)]`, the
spectrum of the `d`-regular tree. -/
theorem support_kestenMcKay {d : ℕ} (hd : 2 ≤ d) :
    (kestenMcKay d).support = Icc (-(2 * √((d : ℝ) - 1))) (2 * √((d : ℝ) - 1)) := by
  have hd' : (2 : ℝ) ≤ d := mod_cast hd
  rw [kestenMcKay_eq_withDensity_semicircleReal d, Measure.support_withDensity_eq (by fun_prop),
    support_semicircleReal, NNReal.coe_natCast, Nat.cast_pred (by omega), zero_sub, zero_add]
  filter_upwards [ae_sq_sub_sq_pos_semicircleReal hd] with x hx
  exact (ENNReal.ofReal_pos.2 (div_pos (mul_pos (by linarith) (by linarith)) hx)).ne'

/-- Integrating `(d² - x²) • f x` against the Kesten–McKay law is, up to the factor `d (d - 1)`,
integrating `f` against the centred semicircle law of variance `d - 1`. -/
theorem integral_sq_sub_sq_smul_kestenMcKay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (f : ℝ → E) :
    ∫ x, ((d : ℝ) ^ 2 - x ^ 2) • f x ∂kestenMcKay d =
      ((d : ℝ) * (d - 1)) • ∫ x, f x ∂semicircleReal 0 (d - 1 : ℕ) := by
  rcases le_or_gt d 1 with hd | hd
  · rw [kestenMcKay_of_le_one hd]
    interval_cases d <;> simp
  have hd' : (2 : ℝ) ≤ d := mod_cast hd
  rw [kestenMcKay_eq_withDensity_semicircleReal d, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [ae_sq_sub_sq_pos_semicircleReal hd] with x hx
  rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (by linarith) (by linarith)) hx.le), smul_smul,
    div_mul_cancel₀ _ hx.ne']

/-! ### Moments -/

/-- Every natural power is integrable against the Kesten–McKay law. -/
theorem integrable_pow_kestenMcKay (d n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (kestenMcKay d) :=
  integrable_pow_of_ae_abs_le ((ae_mem_Icc_kestenMcKay d).mono fun _ hx ↦ abs_le.2 hx) n

/-- The odd moments of the Kesten–McKay law vanish. -/
theorem integral_pow_kestenMcKay_of_odd (d : ℕ) {n : ℕ} (hn : Odd n) :
    ∫ x, x ^ n ∂kestenMcKay d = 0 :=
  integral_eq_zero_of_odd (.of_forall fun x ↦ hn.neg_pow x)

/-- The moments of the Kesten–McKay law satisfy `m_{n+2} = d² m_n - d (d - 1) s_n`, where `s_n` is
the `n`-th moment of the centred semicircle law of variance `d - 1`. -/
theorem integral_pow_add_two_kestenMcKay (d n : ℕ) :
    ∫ x, x ^ (n + 2) ∂kestenMcKay d = (d : ℝ) ^ 2 * ∫ x, x ^ n ∂kestenMcKay d -
      d * (d - 1) * ∫ x, x ^ n ∂semicircleReal 0 (d - 1 : ℕ) := by
  have h := integral_sq_sub_sq_smul_kestenMcKay d fun x ↦ x ^ n
  simp only [smul_eq_mul, sub_mul, ← pow_add, add_comm 2 n] at h
  rw [integral_sub ((integrable_pow_kestenMcKay d n).const_mul _) (integrable_pow_kestenMcKay d _),
    integral_const_mul] at h
  linear_combination -h

/-- **The moments of the Kesten–McKay law** of degree `d ≥ 2` are the numbers of closed walks at the
root of the `d`-regular tree. -/
theorem integral_pow_kestenMcKay {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ∫ x, x ^ n ∂kestenMcKay d = treeWalkCount d n 0 := by
  rcases n.even_or_odd' with ⟨l, rfl | rfl⟩
  · induction l with
    | zero =>
      have := isProbabilityMeasure_kestenMcKay hd
      simp
    | succ l ih =>
      have h : (treeWalkCount d (2 * l + 2) 0 + d * ((d - 1 : ℕ) : ℝ) ^ (l + 1) * catalan l : ℝ) =
          d ^ 2 * treeWalkCount d (2 * l) 0 := mod_cast treeWalkCount_two_mul_add_two_zero d l
      rw [show 2 * (l + 1) = 2 * l + 2 by ring, integral_pow_add_two_kestenMcKay d, ih,
        integral_pow_two_mul_semicircleReal_zero, NNReal.coe_natCast]
      rw [Nat.cast_pred (by omega)] at h ⊢
      linear_combination -h
  · rw [integral_pow_kestenMcKay_of_odd d (odd_two_mul_add_one l),
      treeWalkCount_eq_zero_of_not_modEq d (by simp [Nat.ModEq]), Nat.cast_zero]

/-! ### The case of degree two -/

/-- For `d = 2` the regular tree is the two-way infinite path, and the Kesten–McKay law is the
arcsine law on `[-2, 2]`, of density `π⁻¹ (4 - x²)^(-1/2)`. -/
theorem kestenMcKay_two : kestenMcKay 2 = arcsineMeasure.map fun t ↦ 4 * t - 2 := by
  rw [arcsineMeasure_map_four_mul_sub_two_eq_withDensity, ← withDensity_indicator measurableSet_Ioo,
    kestenMcKay_def]
  congr 1
  funext x
  by_cases hx : x ∈ Ioo (-2 : ℝ) 2
  · have h : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [indicator_of_mem hx, sqrt_inv, Nat.cast_ofNat,
      show (4 : ℝ) * (2 - 1) - x ^ 2 = 4 - x ^ 2 by ring,
      show (2 : ℝ) ^ 2 - x ^ 2 = √(4 - x ^ 2) ^ 2 by rw [sq_sqrt h.le]; ring]
    congr 1
    field_simp
  · have h : 4 - x ^ 2 ≤ 0 := by
      by_contra! h
      exact hx (abs_lt.1 (abs_lt_of_sq_lt_sq (by linarith) zero_le_two))
    rw [indicator_of_notMem hx]
    norm_num [sqrt_eq_zero_of_nonpos h]

end TauCeti.Probability
