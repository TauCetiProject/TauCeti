/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Changing the period and exponent of a Laurent expansion

To compare expansions at different widths or exponent lifts, suppose that
`exponentGauge h r f` is periodic of positive period `h` and meromorphic at the cusp.
If the multiplier `exp (2πi s)` is the `t`-th power of `exp (2πi r)`, then
`d = t * r - s` is an integer.

* `periodic_exponentGauge_comp_ofComplex_iff` characterizes periodicity at nonzero width
  by the translation multiplier of `f`. The gauge preserves linear combinations, and
  `exp_mul_exponentGauge` recovers the original function pointwise.
* `exponentGauge_pnat_mul` identifies the new gauge with the old one times the
  `d`-th power of the new q-parameter. Periodicity and meromorphy pass to the new gauge.
* `laurentQExpansion_pnat_mul_exponentGauge` gives the width-`t * h` expansion as
  `X ^ d` times the old expansion with `X ↦ X ^ t`.
* `laurentQExpansion_coeff_pnat_mul_exponentGauge` and its `_mul_add` form move the coefficient
  at `n` to `t * n + d` and give zero outside this residue class.
  `exists_int_laurentQExpansion_coeff_pnat_mul_exponentGauge` obtains the shift from the
  multiplier equation.
* `image_support_laurentQExpansion_pnat_mul_exponentGauge` preserves the nonzero
  coefficients paired with their actual exponents `(n + r) / h`.
* `exponentGauge_mul` gauges a product at the sum of the exponents, so by
  `orderTop_laurentQExpansion_exponentGauge_mul` the orders at the cusp add.
  `exponentGauge_mul_left` and `orderTop_laurentQExpansion_exponentGauge_mul_left` keep the
  exponent when the first factor is expanded without a gauge, as for multiplication by a scalar
  modular form.
-/

public section

open UpperHalfPlane Complex Real Function

namespace TauCeti.UpperHalfPlane

/-- Remove the exponential factor of exponent `r` at width `h` from `f`. -/
noncomputable def exponentGauge (h : ℝ) (r : ℂ) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  Complex.exp (-(2 * π * I * r * τ / h)) * f τ

@[simp] theorem exponentGauge_apply (h : ℝ) (r : ℂ) (f : ℍ → ℂ) (τ : ℍ) :
    exponentGauge h r f τ = Complex.exp (-(2 * π * I * r * τ / h)) * f τ := by
  unfold exponentGauge
  rfl

/-- Restoring the exponential factor recovers the original value. -/
@[simp↓] theorem exp_mul_exponentGauge (h : ℝ) (r : ℂ) (f : ℍ → ℂ) (τ : ℍ) :
    Complex.exp (2 * π * I * r * τ / h) * exponentGauge h r f τ = f τ := by
  rw [exponentGauge_apply, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    one_mul]

@[simp] theorem exponentGauge_zero (h : ℝ) (r : ℂ) : exponentGauge h r 0 = 0 := by
  funext τ
  simp

/-- The gauge with exponent zero leaves the function unchanged. -/
@[simp] theorem exponentGauge_zero_exponent (h : ℝ) (f : ℍ → ℂ) :
    exponentGauge h 0 f = f := by
  funext τ
  simp

/-- Successive gauges at the same width add their exponents. -/
@[simp] theorem exponentGauge_exponentGauge (h : ℝ) (r s : ℂ) (f : ℍ → ℂ) :
    exponentGauge h r (exponentGauge h s f) = exponentGauge h (r + s) f := by
  funext τ
  simp only [exponentGauge_apply, mul_add, add_mul, add_div, neg_add, Complex.exp_add, mul_assoc]

@[simp] theorem exponentGauge_add (h : ℝ) (r : ℂ) (f g : ℍ → ℂ) :
    exponentGauge h r (f + g) = exponentGauge h r f + exponentGauge h r g := by
  funext τ
  simp [mul_add]

@[simp] theorem exponentGauge_smul {R : Type*} [SMul R ℂ] [SMulCommClass R ℂ ℂ]
    (h : ℝ) (r : ℂ) (c : R) (f : ℍ → ℂ) :
    exponentGauge h r (c • f) = c • exponentGauge h r f := by
  funext τ
  simp only [exponentGauge_apply, Pi.smul_apply, mul_smul_comm]

@[simp] theorem exponentGauge_sum {ι : Type*} (h : ℝ) (r : ℂ) (s : Finset ι) (f : ι → ℍ → ℂ) :
    exponentGauge h r (∑ i ∈ s, f i) = ∑ i ∈ s, exponentGauge h r (f i) := by
  funext τ
  simp only [exponentGauge_apply, Finset.sum_apply, Finset.mul_sum]

/-- Gauging a product at the sum of two exponents gives the product of the two gauges. -/
theorem exponentGauge_mul (h : ℝ) (r s : ℂ) (f g : ℍ → ℂ) :
    exponentGauge h (r + s) (f * g) = exponentGauge h r f * exponentGauge h s g := by
  funext τ
  simp only [exponentGauge_apply, Pi.mul_apply, mul_add, add_mul, add_div, neg_add,
    Complex.exp_add]
  ring

/-- A factor that is not gauged passes through the gauge. -/
theorem exponentGauge_mul_left (h : ℝ) (r : ℂ) (g f : ℍ → ℂ) :
    exponentGauge h r (g * f) = g * exponentGauge h r f := by
  funext τ
  simp only [exponentGauge_apply, Pi.mul_apply, mul_left_comm]

variable {h : ℝ} {r s : ℂ} {t : ℕ+} {d : ℤ} {f g : ℍ → ℂ}

/-- At nonzero width, the gauge is periodic exactly when translation by `h`
multiplies `f` by `exp (2πi r)`. -/
theorem periodic_exponentGauge_comp_ofComplex_iff (hh : h ≠ 0) :
    Periodic (exponentGauge h r f ∘ ofComplex) h ↔
      ∀ τ : ℍ, f (h +ᵥ τ) = Complex.exp (2 * π * I * r) * f τ := by
  rw [periodic_comp_ofComplex_iff]
  refine forall_congr' fun τ ↦ ?_
  have hτ : 2 * π * I * r * (h +ᵥ τ : ℍ) / h =
      2 * π * I * r + 2 * π * I * r * τ / h := by
    rw [coe_vadd, mul_add, add_div, mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hh)]
  rw [exponentGauge_apply, hτ, Complex.exp_neg,
    inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _),
    Complex.exp_add, mul_assoc, exp_mul_exponentGauge]

/-- Changing width and lift multiplies the gauge by an integral power of the new
q-parameter. -/
theorem exponentGauge_pnat_mul (hd : (t : ℂ) * r - s = d) :
    exponentGauge ((t : ℕ) * h) s f =
      fun τ : ℍ ↦ Function.Periodic.qParam ((t : ℕ) * h) τ ^ d * exponentGauge h r f τ := by
  funext τ
  rw [exponentGauge_apply, exponentGauge_apply, ← mul_assoc, TauCeti.Periodic.qParam_zpow,
    ← Complex.exp_add, ← hd]
  apply congrArg (· * f τ)
  apply congrArg Complex.exp
  push_cast
  have ht : (t : ℂ) ≠ 0 := by positivity
  rw [← mul_div_mul_left (2 * π * I * r * τ) (h : ℂ) ht]
  ring

/-- The gauge at the enlarged width has period `t * h`. -/
theorem periodic_pnat_mul_exponentGauge (hp : Periodic (exponentGauge h r f ∘ ofComplex) h)
    (hd : (t : ℂ) * r - s = d) :
    Periodic (exponentGauge ((t : ℕ) * h) s f ∘ ofComplex) (((t : ℕ) * h : ℝ) : ℂ) := by
  rw [exponentGauge_pnat_mul hd]
  intro z
  simpa using congrArg₂ (fun a b ↦ a ^ d * b)
    (periodic_qParam_comp_ofComplex (h := (t : ℕ) * h) z) (hp.nat_mul (t : ℕ) z)

/-- Meromorphy at the cusp passes to the gauge at the enlarged width. -/
theorem meromorphicAt_cuspFunction_pnat_mul_exponentGauge (hh : 0 < h)
    (hp : Periodic (exponentGauge h r f ∘ ofComplex) h)
    (hm : MeromorphicAt (cuspFunction h (exponentGauge h r f)) 0)
    (hd : (t : ℂ) * r - s = d) :
    MeromorphicAt (cuspFunction ((t : ℕ) * h) (exponentGauge ((t : ℕ) * h) s f)) 0 := by
  rw [exponentGauge_pnat_mul hd]
  have hq := analyticAt_cuspFunction_qParam ((t : ℕ) * h)
  exact meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_zpow hq.meromorphicAt d)
    (meromorphicAt_cuspFunction_pnat_mul hh hp hm t)

/-- The Laurent series after changing width and exponent is obtained by substitution
`X ↦ X ^ t` followed by multiplication by `X ^ d`. -/
theorem laurentQExpansion_pnat_mul_exponentGauge (hh : 0 < h)
    (hp : Periodic (exponentGauge h r f ∘ ofComplex) h)
    (hm : MeromorphicAt (cuspFunction h (exponentGauge h r f)) 0) (hd : (t : ℂ) * r - s = d) :
    laurentQExpansion ((t : ℕ) * h) (exponentGauge ((t : ℕ) * h) s f) =
      HahnSeries.single d 1 *
        LaurentSeries.expand ℂ t (laurentQExpansion h (exponentGauge h r f)) := by
  rw [exponentGauge_pnat_mul hd, laurentQExpansion_qParam_zpow_mul_pnat_mul hh hp hm]

/-- For a chosen integer shift, only indices congruent to `d` modulo `t` can contribute. -/
theorem laurentQExpansion_coeff_pnat_mul_exponentGauge (hh : 0 < h)
    (hp : Periodic (exponentGauge h r f ∘ ofComplex) h)
    (hm : MeromorphicAt (cuspFunction h (exponentGauge h r f)) 0)
    (hd : (t : ℂ) * r - s = d) (l : ℤ) :
    (laurentQExpansion ((t : ℕ) * h) (exponentGauge ((t : ℕ) * h) s f)).coeff l =
      if (t : ℤ) ∣ l - d then (laurentQExpansion h (exponentGauge h r f)).coeff ((l - d) / t)
      else 0 := by
  rw [laurentQExpansion_pnat_mul_exponentGauge hh hp hm hd, LaurentSeries.coeff_single_mul_expand]

/-- The coefficient at `n` moves to `t * n + d` under the change of width and lift. -/
theorem laurentQExpansion_coeff_pnat_mul_exponentGauge_mul_add (hh : 0 < h)
    (hp : Periodic (exponentGauge h r f ∘ ofComplex) h)
    (hm : MeromorphicAt (cuspFunction h (exponentGauge h r f)) 0)
    (hd : (t : ℂ) * r - s = d) (n : ℤ) :
    (laurentQExpansion ((t : ℕ) * h) (exponentGauge ((t : ℕ) * h) s f)).coeff ((t : ℤ) * n + d) =
      (laurentQExpansion h (exponentGauge h r f)).coeff n := by
  rw [laurentQExpansion_pnat_mul_exponentGauge hh hp hm hd,
    LaurentSeries.coeff_single_mul_expand_mul_add]

/-- Suppose the gauge at positive width `h` is `h`-periodic and meromorphic at the cusp.
If `exp (2πi r) ^ t = exp (2πi s)`, then `d = t * r - s` is an integer. The coefficient
at `l` at width `t * h` is the old coefficient at `(l - d) / t` when `t ∣ l - d`,
and zero otherwise. -/
theorem exists_int_laurentQExpansion_coeff_pnat_mul_exponentGauge (hh : 0 < h)
    (hp : Periodic (exponentGauge h r f ∘ ofComplex) h)
    (hm : MeromorphicAt (cuspFunction h (exponentGauge h r f)) 0)
    (hs : exp (2 * π * I * r) ^ (t : ℕ) = exp (2 * π * I * s)) :
    ∃ d : ℤ, (t : ℂ) * r - s = d ∧ ∀ l : ℤ,
      (laurentQExpansion ((t : ℕ) * h) (exponentGauge ((t : ℕ) * h) s f)).coeff l =
        if (t : ℤ) ∣ l - d then (laurentQExpansion h (exponentGauge h r f)).coeff ((l - d) / t)
        else 0 := by
  rw [exp_two_pi_mul_I_mul_pow, mul_assoc (2 * π * I),
    exp_two_pi_mul_I_mul_eq_exp_two_pi_mul_I_mul_iff] at hs
  obtain ⟨d, hd⟩ := hs
  have he : (t : ℂ) * r - s = d := by rw [hd, add_sub_cancel_left]
  exact ⟨d, he, laurentQExpansion_coeff_pnat_mul_exponentGauge hh hp hm he⟩

/-- The nonzero terms, labelled by their actual complex exponents, are unchanged.
In particular the real-part cutoff for a principal part and the actual zero term
are independent of both choices. -/
theorem image_support_laurentQExpansion_pnat_mul_exponentGauge (hh : 0 < h)
    (hp : Periodic (exponentGauge h r f ∘ ofComplex) h)
    (hm : MeromorphicAt (cuspFunction h (exponentGauge h r f)) 0) (hd : (t : ℂ) * r - s = d) :
    (fun l : ℤ ↦ (((l : ℂ) + s) / ((t : ℂ) * h),
      (laurentQExpansion ((t : ℕ) * h) (exponentGauge ((t : ℕ) * h) s f)).coeff l)) ''
        (laurentQExpansion ((t : ℕ) * h) (exponentGauge ((t : ℕ) * h) s f)).support =
      (fun n : ℤ ↦ (((n : ℂ) + r) / h, (laurentQExpansion h (exponentGauge h r f)).coeff n)) ''
        (laurentQExpansion h (exponentGauge h r f)).support := by
  rw [laurentQExpansion_pnat_mul_exponentGauge hh hp hm hd, LaurentSeries.support_single_mul_expand,
    Set.image_image]
  apply Set.image_congr
  intro n _
  rw [LaurentSeries.coeff_single_mul_expand_mul_add]
  congr 1
  push_cast
  rw [← hd, ← mul_div_mul_left ((n : ℂ) + r) (h : ℂ) (by positivity : (t : ℂ) ≠ 0)]
  ring

/-! ### Products -/

/-- **Cusp orders add.** If the gauges of `f` and `g` with exponents `r` and `s` are meromorphic
at the cusp, the order of the gauge of `f * g` with exponent `r + s` is the sum of the orders.
Thus the leading actual exponents `(n + r) / h` add under multiplication. -/
theorem orderTop_laurentQExpansion_exponentGauge_mul
    (hf : MeromorphicAt (cuspFunction h (exponentGauge h r f)) 0)
    (hg : MeromorphicAt (cuspFunction h (exponentGauge h s g)) 0) :
    (laurentQExpansion h (exponentGauge h (r + s) (f * g))).orderTop =
      (laurentQExpansion h (exponentGauge h r f)).orderTop +
        (laurentQExpansion h (exponentGauge h s g)).orderTop := by
  rw [exponentGauge_mul, laurentQExpansion_mul hf hg, HahnSeries.orderTop_mul]

/-- Multiplying by a function `g` meromorphic at the cusp keeps the exponent `r` and adds the
order of `g` to the order of the gauge of `f`. -/
theorem orderTop_laurentQExpansion_exponentGauge_mul_left
    (hg : MeromorphicAt (cuspFunction h g) 0)
    (hf : MeromorphicAt (cuspFunction h (exponentGauge h r f)) 0) :
    (laurentQExpansion h (exponentGauge h r (g * f))).orderTop =
      (laurentQExpansion h g).orderTop + (laurentQExpansion h (exponentGauge h r f)).orderTop := by
  rw [exponentGauge_mul_left, laurentQExpansion_mul hg hf, HahnSeries.orderTop_mul]

end TauCeti.UpperHalfPlane
