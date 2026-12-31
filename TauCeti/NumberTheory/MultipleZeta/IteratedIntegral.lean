/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Iterated

/-!
# Iterated integrals for multiple zeta values

Multiple zeta values are iterated integrals of the two one-forms `dt / t` and `dt / (1 - t)` on
`(0, 1)`. Words in these forms are lists of booleans, the letter `false` standing for `0`, with
kernel `κ₀(t) = 1 / t`, and `true` for `1`, with kernel `κ₁(t) = 1 / (1 - t)`. For
`0 < a, b < 1` the compact-interval iterated integral of a word `c₁ ⋯ c_n` is
```text
I_{a,b}(c₁ ⋯ c_n) = ∫_a^b κ_{c₁}(t₁) I_{a,t₁}(c₂ ⋯ c_n) dt₁
                  = ∫_{b > t₁ > ⋯ > t_n > a} κ_{c₁}(t₁) ⋯ κ_{c_n}(t_n) dt,
```
the head letter carrying the largest integration variable (`TauCeti.iteratedIntegral`). An
index `k = (k₁, …, k_r)` corresponds to the word `0^(k₁-1) 1 ⋯ 0^(k_r-1) 1`, and for admissible
`k` the limit of `I_{a,b}` of that word as `a → 0⁺` and `b → 1⁻` is the multiple zeta value
`ζ(k)` in the descending convention; that limit is proved in
`TauCeti.NumberTheory.MultipleZeta.EndpointLimit`, while this file works on subintervals of
`[0, 1)`, and proves the shuffle formula on compact subintervals of `(0, 1)`. Brown writes the
integration variables in increasing order, so his word is the reverse of ours.

This file records the kernels, the singleton integrals
`I_{a,b}(0) = log (b / a)` and `I_{a,b}(1) = log ((1 - a) / (1 - b))`, the nonnegativity of the
iterated integrals over `0 ≤ a ≤ b < 1`, and the shuffle product formula
`I_{a,b}(u) I_{a,b}(v) = ∑_{w ∈ u sh v} I_{a,b}(w)`. Combined with the endpoint limit, the
shuffle formula yields the shuffle relation between multiple zeta values, the second half of the
double shuffle relations of Ihara, Kaneko and Zagier.

## Main definitions

* `TauCeti.MultipleZeta.kernel`: the kernels `κ₀(t) = 1 / t` and `κ₁(t) = 1 / (1 - t)`.

## Main statements

* `TauCeti.MultipleZeta.iteratedIntegral_kernel_false`,
  `TauCeti.MultipleZeta.iteratedIntegral_kernel_true`: the iterated integrals of the one-letter
  words.
* `TauCeti.MultipleZeta.iteratedIntegral_kernel_nonneg`: the iterated integrals are nonnegative for
  `0 ≤ a ≤ b < 1`.
* `TauCeti.MultipleZeta.iteratedIntegral_kernel_mul`: the shuffle product formula.

## References

* K. Ihara, M. Kaneko, D. Zagier, *Derivation and double shuffle relations for multiple zeta
  values*, Compositio Math. 142 (2006), §1.
* P. Deligne, A. B. Goncharov, *Groupes fondamentaux motiviques de Tate mixte*, Ann. Sci. École
  Norm. Sup. 38 (2005), §§3.11–3.13.
* F. Brown, *Mixed Tate motives over ℤ*, Ann. of Math. 175 (2012), §2.
-/

public section

noncomputable section

open Set

namespace TauCeti

namespace MultipleZeta

variable {a b t : ℝ}

/-- The kernels of the two one-forms of multiple zeta values: `κ₀(t) = 1 / t` for the letter
`false` and `κ₁(t) = 1 / (1 - t)` for the letter `true`. -/
def kernel : Bool → ℝ → ℝ
  | false, t => t⁻¹
  | true, t => (1 - t)⁻¹

@[simp]
theorem kernel_false (t : ℝ) : kernel false t = t⁻¹ := by
  simp [kernel]

@[simp]
theorem kernel_true (t : ℝ) : kernel true t = (1 - t)⁻¹ := by
  simp [kernel]

theorem continuousOn_kernel (c : Bool) : ContinuousOn (kernel c) (Ioo 0 1) := by
  cases c
  · exact continuousOn_inv₀.mono fun t ht ↦ ht.1.ne'
  · exact (continuousOn_const.sub continuousOn_id).inv₀ fun t ht ↦ (sub_pos.2 ht.2).ne'

theorem kernel_pos (c : Bool) (ht : t ∈ Ioo 0 1) : 0 < kernel c t := by
  cases c
  · simpa using ht.1
  · simpa using ht.2

/-- The kernels are nonnegative on `[0, 1)`; at `0` the kernel `κ₀(0) = 0⁻¹` takes the junk value
`0`. -/
theorem kernel_nonneg (c : Bool) (ht₀ : 0 ≤ t) (ht₁ : t < 1) : 0 ≤ kernel c t := by
  cases c
  · simpa using ht₀
  · simpa using ht₁.le

/-- The iterated integral of the one-letter word `0` is `∫_a^b dt / t = log (b / a)`. -/
theorem iteratedIntegral_kernel_false (ha : 0 < a) (hb : 0 < b) :
    iteratedIntegral kernel a b [false] = Real.log (b / a) := by
  simp [iteratedIntegral_singleton, integral_inv_of_pos ha hb]

/-- The iterated integral of the one-letter word `1` is
`∫_a^b dt / (1 - t) = log ((1 - a) / (1 - b))`. -/
theorem iteratedIntegral_kernel_true (ha : a < 1) (hb : b < 1) :
    iteratedIntegral kernel a b [true] = Real.log ((1 - a) / (1 - b)) := by
  simp only [iteratedIntegral_singleton, kernel_true]
  rw [intervalIntegral.integral_comp_sub_left (fun x ↦ x⁻¹) 1,
    integral_inv_of_pos (sub_pos.2 hb) (sub_pos.2 ha)]

/-- The iterated integrals of multiple zeta values are nonnegative for `0 ≤ a ≤ b < 1`. -/
theorem iteratedIntegral_kernel_nonneg (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) (w : List Bool) :
    0 ≤ iteratedIntegral kernel a b w :=
  iteratedIntegral_nonneg hab (fun c _ ht ↦ kernel_nonneg c (ha.trans ht.1) (ht.2.trans_lt hb)) w

/-- The *shuffle product formula* for the iterated integrals of multiple zeta values: for
`a, b ∈ (0, 1)`, `I_{a,b}(u) I_{a,b}(v) = ∑_{w ∈ u sh v} I_{a,b}(w)`, the shuffles counted with
multiplicity. For instance `I(01) ^ 2 = 4 I(0011) + 2 I(0101)`. -/
theorem iteratedIntegral_kernel_mul (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) (u v : List Bool) :
    iteratedIntegral kernel a b u * iteratedIntegral kernel a b v =
      ((List.shuffles u v).map (iteratedIntegral kernel a b)).sum :=
  iteratedIntegral_mul (fun c ↦ (continuousOn_kernel c).mono (ordConnected_Ioo.uIcc_subset ha hb))
    u v

end MultipleZeta

end TauCeti
