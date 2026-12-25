/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.NumberTheory.ModularForms.QExpansion.PolynomialRelation

/-!
# Changing the period and exponent of a Laurent expansion

To compare expansions at different widths or exponent lifts, suppose that
`exponentGauge h r f` is periodic of positive period `h` and meromorphic at the cusp.
If the multiplier `exp (2πi s)` is the `t`-th power of `exp (2πi r)`, then
`d = t * r - s` is an integer.

* `periodic_exponentGauge_comp_ofComplex_iff` characterizes periodicity at nonzero width
  by the translation multiplier of `f`. The gauge preserves linear combinations, and
  `exp_mul_exponentGauge` recovers the original function pointwise.
* The exponent gauge preserves holomorphy and adjusts strip growth by the real part of the
  exponent. An eventually convergent shifted Laurent series with lower-bounded support has the
  Laurent coefficients of the gauge.
* `laurentQExpansion_exponentGauge_intCast` multiplies the expansion by `X ^ (-m)` for a gauge
  with integral exponent `m`, so `laurentQExpansion_coeff_exponentGauge_intCast` moves the
  coefficient at `n + m` to `n`. Only meromorphy at the cusp is needed.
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
* `laurentQExpansion_exponentGauge_sum_smul` expands a finite linear combination `∑ c_j f_j` at the
  exponent `s`, when each `f_j` with `c_j ≠ 0` has an exponent `e_j = s + m_j` with `m_j` an
  integer and its gauge at `e_j` is meromorphic at the cusp. Its coefficient at `n` is
  `∑ c_j a_j(n - m_j)`, where `a_j` are the coefficients of `f_j` at the exponent `e_j`.
-/

public section

open Asymptotics UpperHalfPlane Complex Real Function Filter Set
open scoped Manifold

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

/-- Removing the exponential factor preserves holomorphy at each point. -/
theorem mdifferentiableAt_exponentGauge (h : ℝ) (r : ℂ) {f : ℍ → ℂ} {τ : ℍ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f τ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (exponentGauge h r f) τ := by
  let a : ℂ := -(2 * (Real.pi : ℂ) * Complex.I * r / h)
  have hinner : MDiff (fun z : ℍ ↦ a * (z : ℂ)) :=
    mdifferentiable_const.mul UpperHalfPlane.mdifferentiable_coe
  have hg : exponentGauge h r f = (Complex.exp ∘ fun z : ℍ ↦ a * (z : ℂ)) * f := by
    funext z
    rw [exponentGauge_apply]
    simp only [Pi.mul_apply, Function.comp_apply]
    congr 2
    dsimp [a]
    ring
  rw [hg]
  exact ((Complex.differentiable_exp.comp_mdifferentiable hinner) τ).mul hf

/-- On the standard strip, the exponent gauge changes an exponential growth rate `C` to
`C + 2π Re(r) / w`. -/
theorem isBigO_exponentGauge_strip {w C : ℝ} (r : ℂ) {f : ℍ → ℂ}
    (hf : f =O[atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Ico 0 w}] fun τ ↦ Real.exp (C * τ.im)) :
    exponentGauge w r f =O[atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Ico 0 w}]
      fun τ ↦ Real.exp ((C + 2 * π * r.re / w) * τ.im) := by
  have hexp : (fun τ : ℍ ↦ Complex.exp (-(2 * π * I * r * (τ : ℂ) / w))) =O[
      atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Ico 0 w}] fun τ ↦ Real.exp ((2 * π * r.re / w) * τ.im) := by
    refine IsBigO.of_bound (Real.exp (2 * π * |r.im|)) ?_
    filter_upwards [mem_inf_of_right (mem_principal_self {τ : ℍ | τ.re ∈ Ico 0 w})]
      with τ hτ
    have hw : 0 < w := hτ.1.trans_lt hτ.2
    have hx0 := div_nonneg hτ.1 hw.le
    have hx1 := (div_le_one hw).mpr hτ.2.le
    have him : r.im * (τ.re / w) ≤ |r.im| :=
      (mul_le_mul_of_nonneg_right (le_abs_self r.im) hx0).trans
        (mul_le_of_le_one_right (abs_nonneg _) hx1)
    have hre : (-(2 * (π : ℂ) * I * r * (τ : ℂ) / w)).re =
        2 * π * (r.im * (τ.re / w)) + 2 * π * r.re / w * τ.im := by
      simp only [Complex.neg_re, Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, zero_add, mul_one]
      norm_num
      ring
    rw [Complex.norm_exp, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add, Real.exp_le_exp,
      hre]
    exact add_le_add (mul_le_mul_of_nonneg_left him (by positivity : 0 ≤ 2 * π)) le_rfl
  refine ((hexp.mul hf).congr_left fun τ ↦ (exponentGauge_apply w r f τ).symm).congr_right ?_
  intro τ
  rw [← Real.exp_add]
  congr 1
  ring

/-- A lower-supported shifted series representing a function at sufficiently large heights
has the Laurent coefficients of its exponent gauge. -/
theorem laurentQExpansion_exponentGauge_coeff_unique_of_eventually {h : ℝ} (hh : 0 < h)
    (r : ℂ) {f : ℍ → ℂ} {k : ℕ} {c : ℤ → ℂ} (hc : ∀ n < -(k : ℤ), c n = 0)
    (hsum : ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * r * (τ : ℂ) / h) *
        (c n * Function.Periodic.qParam h τ ^ n)) (f τ))
    (n : ℤ) : c n = (laurentQExpansion h (exponentGauge h r f)).coeff n := by
  apply laurentQExpansion_coeff_unique_of_eventually hh hc _ n
  filter_upwards [hsum] with τ hτ
  rw [← exp_mul_exponentGauge h r f τ] at hτ
  exact (hasSum_mul_left_iff (Complex.exp_ne_zero _)).mp hτ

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

variable {h : ℝ} {r s : ℂ} {t : ℕ+} {d : ℤ} {f : ℍ → ℂ}

/-- The gauge of a holomorphic function is holomorphic. -/
theorem mdifferentiable_exponentGauge (hf : MDiff f) : MDiff (exponentGauge h r f) := by
  have he : Differentiable ℂ fun z : ℂ ↦ Complex.exp (-(2 * π * I * r * z / h)) := by fun_prop
  exact (he.mdifferentiable.comp mdifferentiable_coe).mul hf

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

/-- A gauge with integral exponent `m` is multiplication by `q ^ (-m)`. -/
theorem exponentGauge_intCast (h : ℝ) (m : ℤ) (f : ℍ → ℂ) :
    exponentGauge h m f = (fun τ : ℍ ↦ Function.Periodic.qParam h τ) ^ (-m) * f := by
  funext τ
  simpa only [PNat.one_coe, Nat.cast_one, one_mul, exponentGauge_zero_exponent, Pi.mul_apply,
    Pi.pow_apply] using congrFun
      (exponentGauge_pnat_mul (t := 1) (h := h) (r := 0) (s := m) (d := -m) (f := f) (by simp)) τ

/-- A gauge with integral exponent preserves meromorphy at the cusp. -/
theorem meromorphicAt_cuspFunction_exponentGauge_intCast
    (hf : MeromorphicAt (cuspFunction h f) 0) (m : ℤ) :
    MeromorphicAt (cuspFunction h (exponentGauge h m f)) 0 := by
  rw [exponentGauge_intCast]
  exact meromorphicAt_cuspFunction_mul
    (meromorphicAt_cuspFunction_zpow (analyticAt_cuspFunction_qParam h).meromorphicAt _) hf

/-- The Laurent expansion of a gauge with integral exponent `m` is the original expansion
multiplied by `X ^ (-m)`. No periodicity is needed. -/
theorem laurentQExpansion_exponentGauge_intCast (hh : 0 < h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (m : ℤ) :
    laurentQExpansion h (exponentGauge h m f) =
      HahnSeries.single (-m) 1 * laurentQExpansion h f := by
  have hq := analyticAt_cuspFunction_qParam h
  rw [exponentGauge_intCast,
    laurentQExpansion_mul (meromorphicAt_cuspFunction_zpow hq.meromorphicAt _) hf,
    laurentQExpansion_zpow hq.meromorphicAt, laurentQExpansion_of_analyticAt hq,
    qExpansion_qParam hh, HahnSeries.ofPowerSeries_X, ← RatFunc.single_zpow]

/-- A gauge with integral exponent `m` moves the coefficient at `n + m` to `n`. -/
theorem laurentQExpansion_coeff_exponentGauge_intCast (hh : 0 < h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (m n : ℤ) :
    (laurentQExpansion h (exponentGauge h m f)).coeff n =
      (laurentQExpansion h f).coeff (n + m) := by
  rw [laurentQExpansion_exponentGauge_intCast hh hf, HahnSeries.coeff_single_mul, one_mul,
    sub_neg_eq_add]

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
  exact meromorphicAt_cuspFunction_qParam_zpow_mul
    (meromorphicAt_cuspFunction_pnat_mul hh hp hm t) d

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

/-! ### Linear combinations whose exponents differ by integers -/

section LinearCombination

variable {ι : Type*} {S : Finset ι} {c : ι → ℂ} {e : ι → ℂ} {m : ι → ℤ} {F : ι → ℍ → ℂ}

/-- At a fixed width, raising the exponent by the integer `d` divides the gauge by the `d`-th
power of the q-parameter. -/
theorem exponentGauge_eq_qParam_zpow_mul (hd : r = s + d) :
    exponentGauge h s f =
      fun τ : ℍ ↦ Function.Periodic.qParam h τ ^ d * exponentGauge h r f τ := by
  simpa using exponentGauge_pnat_mul (h := h) (f := f) (t := 1) (r := r) (s := s) (d := d)
    (by simp [hd])

/-- The gauge at `s` of a linear combination `∑ c_j f_j`, in terms of the gauges of the `f_j` at
exponents `e_j = s + m_j`. Only the terms with `c_j ≠ 0` need such an exponent. -/
theorem exponentGauge_sum_smul (hd : ∀ j ∈ S, c j ≠ 0 → e j = s + m j) :
    exponentGauge h s (∑ j ∈ S, c j • F j) =
      ∑ j ∈ S, c j • fun τ : ℍ ↦
        Function.Periodic.qParam h τ ^ m j * exponentGauge h (e j) (F j) τ := by
  rw [exponentGauge_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [exponentGauge_smul]
  by_cases hc : c j = 0
  · rw [hc, zero_smul, zero_smul]
  · rw [exponentGauge_eq_qParam_zpow_mul (hd j hj hc)]

/-- A scalar multiple of `q ^ n * g` is meromorphic at the cusp if `g` is or the scalar is zero. -/
private theorem smul_qParam_zpow_mul_mem_cuspMeromorphicSubalgebra {a : ℂ} {g : ℍ → ℂ}
    (hg : a ≠ 0 → MeromorphicAt (cuspFunction h g) 0) (n : ℤ) :
    (a • fun τ : ℍ ↦ Function.Periodic.qParam h τ ^ n * g τ) ∈ cuspMeromorphicSubalgebra h := by
  by_cases ha : a = 0
  · rw [ha, zero_smul]
    exact zero_mem _
  · exact Subalgebra.smul_mem _ (mem_cuspMeromorphicSubalgebra.2
      (meromorphicAt_cuspFunction_qParam_zpow_mul (hg ha) n)) a

/-- The gauge at `s` of a linear combination `∑ c_j f_j` is meromorphic at the cusp when the
gauges of the `f_j` with `c_j ≠ 0` at exponents `e_j ∈ s + ℤ` are. -/
theorem meromorphicAt_cuspFunction_exponentGauge_sum_smul
    (hF : ∀ j ∈ S, c j ≠ 0 → MeromorphicAt (cuspFunction h (exponentGauge h (e j) (F j))) 0)
    (hd : ∀ j ∈ S, c j ≠ 0 → e j = s + m j) :
    MeromorphicAt (cuspFunction h (exponentGauge h s (∑ j ∈ S, c j • F j))) 0 := by
  rw [exponentGauge_sum_smul hd]
  exact mem_cuspMeromorphicSubalgebra.1 <| sum_mem fun j hj ↦
    smul_qParam_zpow_mul_mem_cuspMeromorphicSubalgebra (hF j hj) (m j)

/-- **Expansion of a linear combination with exponents in one class modulo `ℤ`.** If the gauges of
the `f_j` with `c_j ≠ 0` at the exponents `e_j` are meromorphic at the cusp, and `e_j = s + m_j`
with `m_j ∈ ℤ` for these `j`, the Laurent series of `∑ c_j f_j` at the exponent `s` is
`∑ c_j X ^ m_j h_j`, where `h_j` is the Laurent series of `f_j` at the exponent `e_j`. -/
theorem laurentQExpansion_exponentGauge_sum_smul (hh : 0 < h)
    (hF : ∀ j ∈ S, c j ≠ 0 → MeromorphicAt (cuspFunction h (exponentGauge h (e j) (F j))) 0)
    (hd : ∀ j ∈ S, c j ≠ 0 → e j = s + m j) :
    laurentQExpansion h (exponentGauge h s (∑ j ∈ S, c j • F j)) =
      ∑ j ∈ S, c j •
        (HahnSeries.single (m j) 1 * laurentQExpansion h (exponentGauge h (e j) (F j))) := by
  have hsum := map_sum (laurentQExpansionAlgHom h) (fun j : S ↦
    ⟨_, smul_qParam_zpow_mul_mem_cuspMeromorphicSubalgebra (hF j j.property) (m j)⟩) Finset.univ
  simp only [laurentQExpansionAlgHom_apply, AddSubmonoidClass.coe_finsetSum] at hsum
  rw [exponentGauge_sum_smul hd, ← Finset.sum_coe_sort, hsum, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hc : c j = 0
  · rw [hc, zero_smul, zero_smul ℂ (_ : LaurentSeries ℂ), laurentQExpansion_zero]
  · have hj := hF j j.property hc
    rw [laurentQExpansion_smul (meromorphicAt_cuspFunction_qParam_zpow_mul hj (m j)),
      laurentQExpansion_qParam_zpow_mul hh hj]

/-- If the gauges of the `f_j` with `c_j ≠ 0` at the exponents `e_j` are meromorphic at the cusp,
and `e_j = s + m_j` with `m_j ∈ ℤ` for these `j`, the coefficient at `n` of `∑ c_j f_j` at the
exponent `s` is `∑ c_j a_j(n - m_j)`, where `a_j` are the coefficients of `f_j` at the exponent
`e_j`. -/
theorem laurentQExpansion_coeff_exponentGauge_sum_smul (hh : 0 < h)
    (hF : ∀ j ∈ S, c j ≠ 0 → MeromorphicAt (cuspFunction h (exponentGauge h (e j) (F j))) 0)
    (hd : ∀ j ∈ S, c j ≠ 0 → e j = s + m j) (n : ℤ) :
    (laurentQExpansion h (exponentGauge h s (∑ j ∈ S, c j • F j))).coeff n =
      ∑ j ∈ S, c j * (laurentQExpansion h (exponentGauge h (e j) (F j))).coeff (n - m j) := by
  rw [laurentQExpansion_exponentGauge_sum_smul hh hF hd, HahnSeries.coeff_sum]
  simp [HahnSeries.coeff_single_mul]

end LinearCombination

end TauCeti.UpperHalfPlane
