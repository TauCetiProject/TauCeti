/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Analysis.Calculus.EulerDeriv.ThetaShift.Basic
import TauCeti.Analysis.Calculus.EulerDeriv.Stirling
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Products of shifted Euler operators

Let `ϑ = z d/dz`. Differential equations with a regular singular point at `0`, such as the
generalized hypergeometric equation, are written with products `(ϑ + s₁) ⋯ (ϑ + s_n)`, which are the
folds `l.foldr Complex.thetaShift` over the list `l` of the shifts `sᵢ`. This file rewrites such
products in two ways.

* In powers of `d/dz`: on functions analytic at `z`,
  `(ϑ + s₁) ⋯ (ϑ + s_n) f(z) = ∑_{j ≤ n} cⱼ zʲ f⁽ʲ⁾(z)`. Expanding the product in powers of `ϑ`
  gives the elementary symmetric functions of the `sᵢ`, and `ϑᵏ = ∑ⱼ S(k, j) zʲ (d/dz)ʲ` with the
  Stirling numbers of the second kind, so `cⱼ = ∑ₖ e_{n-k}(s₁, …, s_n) S(k, j)`. This number is
  `Multiset.thetaCoeff`, defined for `sᵢ` in any commutative semiring. It is symmetric in the `sᵢ`,
  so on analytic functions the order of the factors does not matter.
* Under conjugation by a power: `(ϑ + s) (z^γ f) = z^γ (ϑ + s + γ) f` on the slit plane, which moves
  the exponent of a local solution `z^γ f(z)` into the parameters of the equation.

## Main definitions

* `Multiset.thetaCoeff`: the coefficient `cⱼ` of `zʲ (d/dz)ʲ` in `(ϑ + s₁) ⋯ (ϑ + s_n)`.

## Main results

* `AnalyticAt.foldr_thetaShift_eq_sum_eulerDeriv`: the expansion in powers of `ϑ`, with the
  elementary symmetric functions of the `sᵢ` as coefficients.
* `AnalyticAt.foldr_thetaShift_eq_sum`: the expansion in powers of `d/dz`.
* `Multiset.thetaCoeff_zero_right`, `Multiset.thetaCoeff_card`,
  `Multiset.thetaCoeff_of_card_eq_succ`: the coefficients `c₀ = s₁ ⋯ s_n`, `c_n = 1` and
  `c_{n-1} = s₁ + ⋯ + s_n + n(n - 1)/2`.
* `List.Perm.foldr_thetaShift`: the factors `ϑ + sᵢ` may be reordered.
* `AnalyticAt.foldr_thetaShift_cpow_mul`: conjugation of a product by `z^γ`.

## References

* NIST Digital Library of Mathematical Functions, §16.8(ii), equations 16.8.3–16.8.5,
  <https://dlmf.nist.gov/16.8.ii>.
-/

public section

noncomputable section

open Filter Finset
open scoped Topology

namespace Multiset

variable {R : Type*} [CommSemiring R]

/-! ### The coefficients in powers of `d/dz` -/

/-- The coefficient of `zʲ (d/dz)ʲ` in the product `(ϑ + s₁) ⋯ (ϑ + s_n)` of shifted Euler
operators, `ϑ = z d/dz`: the sum `∑_{k ≤ n} e_{n-k}(s₁, …, s_n) S(k, j)`, with `e` the elementary
symmetric functions and `S` the Stirling numbers of the second kind. -/
def thetaCoeff (s : Multiset R) (j : ℕ) : R :=
  ∑ k ∈ Finset.range (s.card + 1), s.esymm (s.card - k) * (k.stirlingSecond j : R)

/-- The defining formula of `Multiset.thetaCoeff`. -/
theorem thetaCoeff_def (s : Multiset R) (j : ℕ) :
    thetaCoeff s j =
      ∑ k ∈ Finset.range (s.card + 1), s.esymm (s.card - k) * (k.stirlingSecond j : R) :=
  (rfl)

/-- The product `(ϑ + s₁) ⋯ (ϑ + s_n)` has order at most `n`. -/
theorem thetaCoeff_of_card_lt {s : Multiset R} {j : ℕ} (h : s.card < j) : thetaCoeff s j = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Nat.stirlingSecond_eq_zero_of_lt (by grind), Nat.cast_zero, mul_zero]

/-- The product `(ϑ + s₁) ⋯ (ϑ + s_n)` has leading coefficient `1`. -/
@[simp]
theorem thetaCoeff_card (s : Multiset R) : thetaCoeff s s.card = 1 := by
  rw [thetaCoeff_def, sum_range_succ, Finset.sum_eq_zero fun k hk => ?_]
  · simp [Nat.stirlingSecond_self]
  · rw [Nat.stirlingSecond_eq_zero_of_lt (mem_range.1 hk), Nat.cast_zero, mul_zero]

/-- For `n ≤ j`, the coefficient of `zʲ (d/dz)ʲ` in `(ϑ + s₁) ⋯ (ϑ + s_n)` is `1` if `n = j` and `0`
otherwise. -/
theorem thetaCoeff_of_card_le {s : Multiset R} {j : ℕ} (h : s.card ≤ j) :
    thetaCoeff s j = if s.card = j then 1 else 0 := by
  split_ifs with h'
  · rw [← h', thetaCoeff_card]
  · exact thetaCoeff_of_card_lt (lt_of_le_of_ne h h')

/-- The coefficient of order `0` of `(ϑ + s₁) ⋯ (ϑ + s_n)` is `s₁ ⋯ s_n`. -/
@[simp]
theorem thetaCoeff_zero_right (s : Multiset R) : thetaCoeff s 0 = s.prod := by
  rw [thetaCoeff_def, sum_range_succ']
  simp

/-- The next-to-leading coefficient of `(ϑ + s₁) ⋯ (ϑ + s_n)`, that of `zⁿ⁻¹ (d/dz)ⁿ⁻¹`, is
`s₁ + ⋯ + s_n + n(n - 1)/2`, with `n(n - 1)/2` written as a binomial coefficient. Here
`n = m + 1`. -/
theorem thetaCoeff_of_card_eq_succ {s : Multiset R} {m : ℕ} (h : s.card = m + 1) :
    thetaCoeff s m = s.sum + ((m + 1).choose 2 : R) := by
  rw [thetaCoeff_def, h, sum_range_succ, sum_range_succ, Finset.sum_eq_zero fun k hk => ?_]
  · simp [Nat.stirlingSecond_self, Nat.stirlingSecond_succ_self_left, esymm_one]
  · rw [Nat.stirlingSecond_eq_zero_of_lt (mem_range.1 hk), Nat.cast_zero, mul_zero]

end Multiset

open Complex
open Multiset (thetaCoeff thetaCoeff_def)

/-! ### Expansion in powers of `ϑ` and of `d/dz` -/

/-- **A product of shifted Euler operators in powers of `ϑ`**: for `f` analytic at `z`,
`(ϑ + s₁) ⋯ (ϑ + s_n) f(z) = ∑_{k ≤ n} e_{n-k}(s₁, …, s_n) ϑᵏ f(z)`, with `e` the elementary
symmetric functions and `ϑ` the Euler derivative `TauCeti.eulerDeriv`. -/
theorem AnalyticAt.foldr_thetaShift_eq_sum_eulerDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (l : List ℂ) :
    l.foldr thetaShift f z = ∑ k ∈ range (l.length + 1),
      (l : Multiset ℂ).esymm (l.length - k) * TauCeti.eulerDeriv^[k] f z := by
  induction l generalizing z with
  | nil => simp
  | cons c l ih =>
    have hev : l.foldr thetaShift f =ᶠ[𝓝 z] fun w => ∑ k ∈ range (l.length + 1),
        (l : Multiset ℂ).esymm (l.length - k) * TauCeti.eulerDeriv^[k] f w :=
      hf.eventually_analyticAt.mono fun w hw => ih hw
    have hd : TauCeti.eulerDeriv (l.foldr thetaShift f) z = ∑ k ∈ range (l.length + 1),
        (l : Multiset ℂ).esymm (l.length - k) * TauCeti.eulerDeriv^[k + 1] f z := by
      rw [hev.eulerDeriv_eq, TauCeti.eulerDeriv_fun_sum _ _ fun k _ =>
        (hf.eulerDeriv_iterate k).differentiableAt.const_mul _]
      refine sum_congr rfl fun k _ => ?_
      rw [Function.iterate_succ_apply']
      exact congrFun (TauCeti.eulerDeriv_const_smul _ _) z
    -- The recursion `e_{m+1}(c, s) = e_{m+1}(s) + c e_m(s)` splits every term but the last.
    have hterm (k : ℕ) (hk : k ∈ range (l.length + 1)) :
        (c ::ₘ (l : Multiset ℂ)).esymm (l.length + 1 - k) * TauCeti.eulerDeriv^[k] f z =
          (l : Multiset ℂ).esymm (l.length + 1 - k) * TauCeti.eulerDeriv^[k] f z +
            c * ((l : Multiset ℂ).esymm (l.length - k) * TauCeti.eulerDeriv^[k] f z) := by
      rw [Nat.succ_sub (Nat.lt_succ_iff.1 (mem_range.1 hk)), Multiset.esymm_cons]
      ring
    -- Shifting the index moves the extra factor `ϑ` into the summation range.
    have hshift : ∑ k ∈ range (l.length + 1),
        (l : Multiset ℂ).esymm (l.length - k) * TauCeti.eulerDeriv^[k + 1] f z =
          ∑ k ∈ range (l.length + 1),
            (l : Multiset ℂ).esymm (l.length + 1 - k) * TauCeti.eulerDeriv^[k] f z +
          TauCeti.eulerDeriv^[l.length + 1] f z := by
      have h₁ := sum_range_succ' (fun k => (l : Multiset ℂ).esymm (l.length + 1 - k) *
        TauCeti.eulerDeriv^[k] f z) (l.length + 1)
      have h₂ := sum_range_succ (fun k => (l : Multiset ℂ).esymm (l.length + 1 - k) *
        TauCeti.eulerDeriv^[k] f z) (l.length + 1)
      have htop : (l : Multiset ℂ).esymm (l.length + 1) = 0 :=
        Multiset.esymm_of_card_lt (by simp)
      simp only [Nat.add_sub_add_right, Nat.sub_zero, htop, zero_mul, add_zero] at h₁
      rw [← h₁, h₂, Nat.sub_self, Multiset.esymm_zero, one_mul]
    have hsplit : ∑ k ∈ range (l.length + 1 + 1),
        (c ::ₘ (l : Multiset ℂ)).esymm (l.length + 1 - k) * TauCeti.eulerDeriv^[k] f z =
          ∑ k ∈ range (l.length + 1),
            (l : Multiset ℂ).esymm (l.length + 1 - k) * TauCeti.eulerDeriv^[k] f z +
          c * ∑ k ∈ range (l.length + 1),
            (l : Multiset ℂ).esymm (l.length - k) * TauCeti.eulerDeriv^[k] f z +
          TauCeti.eulerDeriv^[l.length + 1] f z := by
      rw [sum_range_succ, sum_congr rfl hterm, sum_add_distrib, ← mul_sum]
      simp
    simp only [List.foldr_cons, thetaShift_eq_eulerDeriv_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, List.length_cons, ← Multiset.cons_coe]
    rw [hd, ih hf, hshift, hsplit]
    ring

/-- **A product of shifted Euler operators in powers of `d/dz`**: for `f` analytic at `z`,
`(ϑ + s₁) ⋯ (ϑ + s_n) f(z) = ∑_{j ≤ n} cⱼ zʲ f⁽ʲ⁾(z)` with `cⱼ` the number `Multiset.thetaCoeff`. -/
theorem AnalyticAt.foldr_thetaShift_eq_sum {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (l : List ℂ) :
    l.foldr thetaShift f z =
      ∑ j ∈ range (l.length + 1), thetaCoeff l j * z ^ j * iteratedDeriv j f z := by
  have hexp (k : ℕ) (hk : k ∈ range (l.length + 1)) : TauCeti.eulerDeriv^[k] f z =
      ∑ j ∈ range (l.length + 1), (k.stirlingSecond j : ℂ) * (z ^ j * iteratedDeriv j f z) := by
    rw [TauCeti.eulerDeriv_iterate_eq_sum_stirlingSecond_smul_pow_smul_iteratedDeriv k
      hf.contDiffAt]
    refine (sum_subset (range_subset_range.2 (by grind)) fun j _ hj => ?_).trans
      (sum_congr rfl fun j _ => ?_)
    · rw [Nat.stirlingSecond_eq_zero_of_lt (by grind), zero_smul]
    · rw [nsmul_eq_mul, smul_eq_mul]
  rw [hf.foldr_thetaShift_eq_sum_eulerDeriv, sum_congr rfl fun k hk => by rw [hexp k hk, mul_sum],
    sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [thetaCoeff_def, Multiset.coe_card, mul_assoc, sum_mul]
  exact sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

/-- The factors of a product `(ϑ + s₁) ⋯ (ϑ + s_n)` may be reordered, on functions analytic at the
point. -/
theorem List.Perm.foldr_thetaShift {l₁ l₂ : List ℂ} (h : l₁.Perm l₂) {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) : l₁.foldr thetaShift f z = l₂.foldr thetaShift f z := by
  rw [hf.foldr_thetaShift_eq_sum, hf.foldr_thetaShift_eq_sum, h.length_eq, Multiset.coe_eq_coe.2 h]

/-! ### Conjugation by a power -/

/-- Conjugation of `ϑ + s` by a power: `(ϑ + s) (z^γ f) = z^γ (ϑ + s + γ) f` on the slit plane. -/
theorem DifferentiableAt.thetaShift_cpow_mul {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hz : z ∈ slitPlane) (s γ : ℂ) :
    thetaShift s (fun w => w ^ γ * f w) z = z ^ γ * thetaShift (s + γ) f z := by
  have hd := ((hasDerivAt_id' z).cpow_const (c := γ) hz).fun_mul hf.hasDerivAt
  rw [thetaShift_apply, thetaShift_apply, hd.deriv]
  linear_combination γ * f z * mul_cpow_sub_one (slitPlane_ne_zero hz) γ

/-- Conjugation of `(ϑ + s₁) ⋯ (ϑ + s_n)` by a power: applied to `z^γ f`, it is `z^γ` times
`(ϑ + s₁ + γ) ⋯ (ϑ + s_n + γ) f` on the slit plane, for `f` analytic at the point. -/
theorem AnalyticAt.foldr_thetaShift_cpow_mul {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hz : z ∈ slitPlane) (γ : ℂ) (l : List ℂ) :
    l.foldr thetaShift (fun w => w ^ γ * f w) z =
      z ^ γ * (l.map (· + γ)).foldr thetaShift f z := by
  induction l generalizing z with
  | nil => rfl
  | cons s l ih =>
    have hev : l.foldr thetaShift (fun w => w ^ γ * f w) =ᶠ[𝓝 z]
        fun w => w ^ γ * (l.map (· + γ)).foldr thetaShift f w := by
      filter_upwards [hf.eventually_analyticAt, isOpen_slitPlane.mem_nhds hz] with w hw hw'
      exact ih hw hw'
    obtain ⟨U, hU, hfU⟩ := hf.exists_mem_nhds_analyticOnNhd
    have hg := (hfU.foldr_thetaShift (l.map (· + γ))) z (mem_of_mem_nhds hU)
    rw [List.foldr_cons, List.map_cons, List.foldr_cons,
      ← hg.differentiableAt.thetaShift_cpow_mul hz]
    simp only [thetaShift_apply, hev.deriv_eq, hev.eq_of_nhds]
