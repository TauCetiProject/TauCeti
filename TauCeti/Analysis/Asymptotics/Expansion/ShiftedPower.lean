/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Group.Order
import TauCeti.Analysis.Asymptotics.Expansion.ComplexPowerLog
import TauCeti.Analysis.Asymptotics.Expansion.PowerSeries
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.NhdsZero
import TauCeti.Topology.Algebra.Order.Group

/-!
# Expansions in shifted powers at a right endpoint

A function `g : ℝ → ℂ` has an *expansion in shifted powers* of exponent `κ` at `a` if, as `t → a+`,

`g(t) ∼ ∑ c_s (t - a)^{s + κ}`,

that is, if `g(a + u) u^{-κ}` is an asymptotic power series in `u` as `u → 0+`. This file proves
that such functions are closed under sums, products and reciprocals.

An asymptotic expansion may not be differentiated termwise in general. The functions whose first `n`
derivatives also have expansions in shifted powers, that of order `k` with exponent `κ - k`, are
again closed under sums, products and reciprocals.

## Main definitions

* `Asymptotics.HasShiftedPowerExpansion a κ g`: `g` has an expansion in the powers `(t - a)^{s+κ}`.
* `Asymptotics.HasShiftedPowerJetExpansion a n κ g`: so have the derivatives of `g` of order
  `k ≤ n`, with exponents `κ - k`.

## Main results

* `Asymptotics.hasShiftedPowerExpansion_iff_exists_isBigO`: the definition in terms of the
  remainders `g(t) - ∑_{s<N} c_s (t - a)^{s+κ}`.
* `Asymptotics.HasShiftedPowerExpansion.exists_tendsto`, `Asymptotics.tendsto_div_cpow_of_isBigO`:
  `g(a + u) / u^κ` has a limit as `u → 0+`, the leading coefficient.
* `Asymptotics.HasShiftedPowerExpansion.mul`, `Asymptotics.HasShiftedPowerExpansion.inv`,
  `Asymptotics.HasShiftedPowerJetExpansion.mul`, `Asymptotics.HasShiftedPowerJetExpansion.inv`:
  products and reciprocals.
* `Asymptotics.HasShiftedPowerJetExpansion.of_forall_hasDerivAt`: a family of successive derivatives
  with expansions in the right powers.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.1(ii)–(iii),
  <https://dlmf.nist.gov/2.1>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 1, §8.
-/

public section

open Filter Finset PowerSeries Set
open scoped Topology

namespace Asymptotics

variable {a : ℝ} {κ κ' : ℂ} {g h : ℝ → ℂ} {n : ℕ}

/-- The right neighbourhoods of `a` are the translates of those of `0`. -/
private lemma nhdsGT_eq_map_const_add (a : ℝ) : 𝓝[>] a = map (a + ·) (𝓝[>] 0) := by
  rw [map_add_left_nhdsGT, add_zero]

/-! ### Expansions of a function -/

/-- As `t → a+`, the function `g` has an expansion in the powers `(t - a)^{s+κ}`, `s ≥ 0`: the
quotient `g(a + u) / u^κ` is an asymptotic power series in `u` as `u → 0+`. -/
def HasShiftedPowerExpansion (a : ℝ) (κ : ℂ) (g : ℝ → ℂ) : Prop :=
  ∃ P : ℂ⟦X⟧, HasAsymptoticExpansion (𝓝[>] 0) (fun n (u : ℝ) => (u : ℂ) ^ n)
    (fun n => coeff n P) fun u => g (a + u) / (u : ℂ) ^ κ

/-- The definition of an expansion in shifted powers, as an asymptotic power series. -/
theorem hasShiftedPowerExpansion_def :
    HasShiftedPowerExpansion a κ g ↔ ∃ P : ℂ⟦X⟧,
      HasAsymptoticExpansion (𝓝[>] 0) (fun n (u : ℝ) => (u : ℂ) ^ n) (fun n => coeff n P)
        fun u => g (a + u) / (u : ℂ) ^ κ :=
  (Iff.rfl)

/-- The definition of an expansion in shifted powers by its remainders. -/
theorem hasShiftedPowerExpansion_iff_exists_isBigO :
    HasShiftedPowerExpansion a κ g ↔ ∃ c : ℕ → ℂ, ∀ N : ℕ,
      (fun t => g t - ∑ s ∈ range N, c s * ((t - a : ℝ) : ℂ) ^ ((s : ℂ) + κ))
        =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + κ.re) := by
  refine ⟨?_, fun ⟨c, hc⟩ => ⟨_, hasAsymptoticExpansion_div_cpow hc⟩⟩
  rintro ⟨P, hP⟩
  refine ⟨fun s => coeff s P, fun N => ?_⟩
  have hpos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  rw [nhdsGT_eq_map_const_add, isBigO_map]
  simp only [Function.comp_def, add_sub_cancel_left]
  refine IsBigO.trans_ofReal_cpow_rpow (w := (N : ℂ) + κ)
    (((isBigO_refl (fun u : ℝ => (u : ℂ) ^ κ) _).mul (hP.isBigO N)).congr' ?_ ?_) hpos
    (by rw [Complex.add_re, Complex.natCast_re])
  · filter_upwards [hpos] with u hu
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu.ne'
    rw [mul_sub, mul_div_cancel₀ _ (Complex.cpow_ne_zero_iff.2 (.inl hu0)), Finset.mul_sum]
    refine congrArg (g (a + u) - ·) (sum_congr rfl fun s _ => ?_)
    rw [Complex.cpow_add _ _ hu0, Complex.cpow_natCast, smul_eq_mul]
    ring
  · filter_upwards [hpos] with u hu
    rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hu.ne'), Complex.cpow_natCast, mul_comm]

/-- If `g(t) = L (t - a)^κ + O((t - a)^e)` as `t → a+`, where `e > Re κ`, then
`g(a + u) / u^κ → L` as `u → 0+`. In particular the limit is the leading coefficient `c 0` for the
coefficients `c` of `hasShiftedPowerExpansion_iff_exists_isBigO`. -/
theorem tendsto_div_cpow_of_isBigO {L : ℂ} {e : ℝ} (he : κ.re < e)
    (hg : (fun t => g t - L * ((t - a : ℝ) : ℂ) ^ κ) =O[𝓝[>] a] fun t => (t - a) ^ e) :
    Tendsto (fun u : ℝ => g (a + u) / (u : ℂ) ^ κ) (𝓝[>] 0) (𝓝 L) := by
  rw [nhdsGT_eq_map_const_add, isBigO_map] at hg
  simp only [Function.comp_def, add_sub_cancel_left] at hg
  have hO : (fun u : ℝ => g (a + u) - L * (u : ℂ) ^ κ) =O[𝓝[>] 0] fun u => (u : ℂ) ^ (e : ℂ) := by
    refine (Complex.isBigO_ofReal_right.2 hg).congr' .rfl ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact Complex.ofReal_cpow (le_of_lt hu) e
  have h := (tendsto_cpow_smul_of_isBigO (z := -κ) hO (by simpa using he)).add_const L
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : (u : ℂ) ^ κ ≠ 0 :=
    Complex.cpow_ne_zero_iff.2 (.inl (Complex.ofReal_ne_zero.2 (ne_of_gt hu)))
  rw [smul_eq_mul, Complex.cpow_neg]
  field_simp
  ring

namespace HasShiftedPowerExpansion

/-- If `g` has an expansion in shifted powers of exponent `κ`, then `g(a + u) / u^κ` has a limit as
`u → 0+`. By `tendsto_div_cpow_of_isBigO` the limit is the leading coefficient. -/
theorem exists_tendsto (hg : HasShiftedPowerExpansion a κ g) :
    ∃ L, Tendsto (fun u : ℝ => g (a + u) / (u : ℂ) ^ κ) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨P, hP⟩ := hg
  exact ⟨_, hP.tendsto_constantCoeff Complex.tendsto_ofReal_nhdsGT_zero⟩

/-- An expansion of a real function in real powers of `t - a`. -/
theorem of_isBigO_rpow {g : ℝ → ℝ} {c : ℕ → ℝ} {κ : ℝ}
    (hg : ∀ N : ℕ, (fun t => g t - ∑ s ∈ range N, c s * (t - a) ^ ((s : ℝ) + κ))
      =O[𝓝[>] a] fun t => (t - a) ^ ((N : ℝ) + κ)) :
    HasShiftedPowerExpansion a κ fun t => (g t : ℂ) := by
  refine ⟨_, (hasAsymptoticExpansion_div_rpow hg).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Complex.ofReal_div, Complex.ofReal_cpow (le_of_lt hu)]

/-- An expansion at `a` depends only on the values of the function to the right of `a`. -/
theorem congr (hg : HasShiftedPowerExpansion a κ g) (hgh : g =ᶠ[𝓝[>] a] h) :
    HasShiftedPowerExpansion a κ h := by
  obtain ⟨P, hP⟩ := hg
  refine ⟨P, hP.congr' ?_⟩
  filter_upwards [(TauCeti.tendsto_const_add_nhdsGT_zero a).eventually hgh] with u hu
  exact congrArg (· / (u : ℂ) ^ κ) hu

/-- Sums of expansions in shifted powers. -/
theorem add (hg : HasShiftedPowerExpansion a κ g) (hh : HasShiftedPowerExpansion a κ h) :
    HasShiftedPowerExpansion a κ fun t => g t + h t := by
  obtain ⟨P, hP⟩ := hg
  obtain ⟨Q, hQ⟩ := hh
  refine ⟨P + Q, (hasAsymptoticExpansion_pow_add hP hQ).congr' ?_⟩
  filter_upwards with u
  simp only [Pi.add_apply, add_div]

/-- Negatives of expansions in shifted powers. -/
theorem neg (hg : HasShiftedPowerExpansion a κ g) :
    HasShiftedPowerExpansion a κ fun t => -g t := by
  obtain ⟨P, hP⟩ := hg
  refine ⟨-P, (hasAsymptoticExpansion_pow_neg hP).congr' ?_⟩
  filter_upwards with u
  simp only [Pi.neg_apply, neg_div]

/-- Products of expansions in shifted powers; the exponents add. -/
theorem mul (hg : HasShiftedPowerExpansion a κ g) (hh : HasShiftedPowerExpansion a κ' h) :
    HasShiftedPowerExpansion a (κ + κ') fun t => g t * h t := by
  obtain ⟨P, hP⟩ := hg
  obtain ⟨Q, hQ⟩ := hh
  refine ⟨P * Q,
    (hasAsymptoticExpansion_pow_mul Complex.tendsto_ofReal_nhdsGT_zero hP hQ).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [Pi.mul_apply, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (ne_of_gt hu)),
    div_mul_div_comm]

/-- The reciprocal of an expansion in shifted powers whose leading coefficient `L` is not zero. -/
theorem inv (hg : HasShiftedPowerExpansion a κ g) {L : ℂ} (hL : L ≠ 0)
    (hlim : Tendsto (fun u : ℝ => g (a + u) / (u : ℂ) ^ κ) (𝓝[>] 0) (𝓝 L)) :
    HasShiftedPowerExpansion a (-κ) fun t => (g t)⁻¹ := by
  obtain ⟨P, hP⟩ := hg
  have hP0 : constantCoeff P = L :=
    tendsto_nhds_unique (hP.tendsto_constantCoeff Complex.tendsto_ofReal_nhdsGT_zero) hlim
  refine ⟨P⁻¹, (hasAsymptoticExpansion_pow_inv Complex.tendsto_ofReal_nhdsGT_zero (hP0 ▸ hL)
    hP).congr' ?_⟩
  filter_upwards with u
  simp only [Pi.inv_apply, inv_div, Complex.cpow_neg, div_inv_eq_mul]
  rw [div_eq_mul_inv, mul_comm]

end HasShiftedPowerExpansion

/-! ### Expansions of a function and its derivatives -/

/-- As `t → a+`, the function `g` and its derivatives `g^{(k)}`, `k ≤ n`, have expansions in shifted
powers, that of `g^{(k)}` with exponent `κ - k`. -/
def HasShiftedPowerJetExpansion (a : ℝ) : ℕ → ℂ → (ℝ → ℂ) → Prop
  | 0, κ, g => HasShiftedPowerExpansion a κ g
  | n + 1, κ, g => HasShiftedPowerExpansion a κ g ∧
      ∃ g' : ℝ → ℂ, (∀ᶠ t in 𝓝[>] a, HasDerivAt g (g' t) t) ∧
        HasShiftedPowerJetExpansion a n (κ - 1) g'

@[simp]
theorem hasShiftedPowerJetExpansion_zero :
    HasShiftedPowerJetExpansion a 0 κ g ↔ HasShiftedPowerExpansion a κ g :=
  (Iff.rfl)

theorem hasShiftedPowerJetExpansion_succ :
    HasShiftedPowerJetExpansion a (n + 1) κ g ↔ HasShiftedPowerExpansion a κ g ∧
      ∃ g' : ℝ → ℂ, (∀ᶠ t in 𝓝[>] a, HasDerivAt g (g' t) t) ∧
        HasShiftedPowerJetExpansion a n (κ - 1) g' :=
  (Iff.rfl)

namespace HasShiftedPowerJetExpansion

/-- The expansion of the function itself. -/
theorem hasShiftedPowerExpansion (hg : HasShiftedPowerJetExpansion a n κ g) :
    HasShiftedPowerExpansion a κ g := by
  cases n with
  | zero => exact hg
  | succ n => exact hg.1

/-- Forget the derivative of the highest order. -/
theorem of_succ (hg : HasShiftedPowerJetExpansion a (n + 1) κ g) :
    HasShiftedPowerJetExpansion a n κ g := by
  induction n generalizing κ g with
  | zero => exact hg.1
  | succ n ih =>
    obtain ⟨h0, g', hd, hg'⟩ := hg
    exact ⟨h0, g', hd, ih hg'⟩

/-- The expansions at `a` depend only on the values of the function to the right of `a`. -/
theorem congr (hg : HasShiftedPowerJetExpansion a n κ g) (hgh : g =ᶠ[𝓝[>] a] h) :
    HasShiftedPowerJetExpansion a n κ h := by
  cases n with
  | zero => exact HasShiftedPowerExpansion.congr hg hgh
  | succ n =>
    obtain ⟨h0, g', hd, hg'⟩ := hg
    refine ⟨h0.congr hgh, g', ?_, hg'⟩
    -- `g = h` on some `(a, u)`, which is a neighbourhood of each of its points.
    obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hgh
    filter_upwards [hd, Ioo_mem_nhdsGT (mem_Ioi.1 hu)] with t ht htu
    refine ht.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds htu.1 htu.2] with r hr
    have hghr : g r = h r := hs hr
    exact hghr.symm

/-- Sums of differentiable expansions in shifted powers. -/
theorem add (hg : HasShiftedPowerJetExpansion a n κ g) (hh : HasShiftedPowerJetExpansion a n κ h) :
    HasShiftedPowerJetExpansion a n κ fun t => g t + h t := by
  induction n generalizing κ g h with
  | zero => exact HasShiftedPowerExpansion.add hg hh
  | succ n ih =>
    obtain ⟨hg0, g', hgd, hg'⟩ := hg
    obtain ⟨hh0, h', hhd, hh'⟩ := hh
    refine ⟨hg0.add hh0, fun t => g' t + h' t, ?_, ih hg' hh'⟩
    filter_upwards [hgd, hhd] with t h1 h2
    exact h1.add h2

/-- Negatives of differentiable expansions in shifted powers. -/
theorem neg (hg : HasShiftedPowerJetExpansion a n κ g) :
    HasShiftedPowerJetExpansion a n κ fun t => -g t := by
  induction n generalizing κ g with
  | zero => exact HasShiftedPowerExpansion.neg hg
  | succ n ih =>
    obtain ⟨hg0, g', hgd, hg'⟩ := hg
    refine ⟨hg0.neg, fun t => -g' t, ?_, ih hg'⟩
    filter_upwards [hgd] with t h1
    exact h1.neg

/-- Products of differentiable expansions in shifted powers; the exponents add. -/
theorem mul (hg : HasShiftedPowerJetExpansion a n κ g)
    (hh : HasShiftedPowerJetExpansion a n κ' h) :
    HasShiftedPowerJetExpansion a n (κ + κ') fun t => g t * h t := by
  induction n generalizing κ κ' g h with
  | zero => exact HasShiftedPowerExpansion.mul hg hh
  | succ n ih =>
    have hgn := hg.of_succ
    have hhn := hh.of_succ
    obtain ⟨hg0, g', hgd, hg'⟩ := hg
    obtain ⟨hh0, h', hhd, hh'⟩ := hh
    refine ⟨hg0.mul hh0, fun t => g' t * h t + g t * h' t, ?_, ?_⟩
    · filter_upwards [hgd, hhd] with t h1 h2
      exact h1.mul h2
    · have h1 : HasShiftedPowerJetExpansion a n (κ + κ' - 1) fun t => g' t * h t := by
        rw [show κ + κ' - 1 = κ - 1 + κ' by ring]
        exact ih hg' hhn
      have h2 : HasShiftedPowerJetExpansion a n (κ + κ' - 1) fun t => g t * h' t := by
        rw [show κ + κ' - 1 = κ + (κ' - 1) by ring]
        exact ih hgn hh'
      exact h1.add h2

/-- The reciprocal of a differentiable expansion in shifted powers whose leading coefficient `L` is
not zero. -/
theorem inv (hg : HasShiftedPowerJetExpansion a n κ g) {L : ℂ} (hL : L ≠ 0)
    (hlim : Tendsto (fun u : ℝ => g (a + u) / (u : ℂ) ^ κ) (𝓝[>] 0) (𝓝 L)) :
    HasShiftedPowerJetExpansion a n (-κ) fun t => (g t)⁻¹ := by
  have hne : ∀ᶠ t in 𝓝[>] a, g t ≠ 0 := by
    rw [nhdsGT_eq_map_const_add, eventually_map]
    filter_upwards [hlim.eventually_ne hL] with u hu h0
    exact hu (by rw [h0, zero_div])
  induction n with
  | zero => exact HasShiftedPowerExpansion.inv hg hL hlim
  | succ n ih =>
    have hi := ih hg.of_succ
    obtain ⟨hg0, g', hgd, hg'⟩ := hg
    refine ⟨hg0.inv hL hlim, fun t => -(g' t * ((g t)⁻¹ * (g t)⁻¹)), ?_, ?_⟩
    · filter_upwards [hgd, hne] with t h1 h2
      refine (h1.inv h2).congr_deriv ?_
      field_simp
    · rw [show -κ - 1 = κ - 1 + (-κ + -κ) by ring]
      exact (hg'.mul (hi.mul hi)).neg

/-- If `G (k + 1)` is the derivative of `G k` to the right of `a` for every `k`, and every `G k` has
an expansion in shifted powers with exponent `κ - k`, then these are differentiable expansions of
every order. -/
theorem of_forall_hasDerivAt {G : ℕ → ℝ → ℂ}
    (h0 : ∀ k : ℕ, HasShiftedPowerExpansion a (κ - k) (G k))
    (hd : ∀ k, ∀ᶠ t in 𝓝[>] a, HasDerivAt (G k) (G (k + 1) t) t) (n k : ℕ) :
    HasShiftedPowerJetExpansion a n (κ - k) (G k) := by
  induction n generalizing k with
  | zero => exact h0 k
  | succ n ih =>
    refine ⟨h0 k, G (k + 1), hd k, ?_⟩
    rw [show κ - k - 1 = κ - ((k + 1 : ℕ) : ℂ) by push_cast; ring]
    exact ih (k + 1)

end HasShiftedPowerJetExpansion

end Asymptotics
