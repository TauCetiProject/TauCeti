/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Zeros.Basic
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.ContDiff.DerivTendsto
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Zeros
import TauCeti.Analysis.SpecialFunctions.Jacobi.MehlerHeine
import TauCeti.Analysis.SpecialFunctions.Jacobi.Zeros
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Data.Finset.SortIndex
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

/-!
# The largest zeros of the Jacobi polynomials

Let `α > -1` and let `cos θ_{n,k}`, with `θ_{n,k} ∈ [0, π]`, be the `k`th largest real zero of the
Jacobi polynomial `Pₙ^{(α,β)}`. This file proves that `n θ_{n,k} → j_{α,k}` as `n → ∞`, where
`j_{α,k} = Real.besselJZero α k` is the `k`th positive zero of the Bessel function `J_α`. The
limit does not depend on `β`, which can be any real number.

By the Mehler–Heine formula, `n^{-α} Pₙ^{(α,β)}(cos (z / n))` converges locally uniformly on `ℂ` to
`(z / 2)^{-α} J_α(z)`. The derivatives then converge as well, so on the real line the convergence
is in `C¹`. The limit is nonzero at `0` and its positive zeros are simple, so the `k`th positive
zero of the `n`th function converges to the `k`th positive zero of the limit. Finally
`t ↦ cos (t / n)` carries the zeros in `(0, n π]` to the zeros of `Pₙ^{(α,β)}` in `[-1, 1)`, in
reverse order, and `Pₙ^{(α,β)}` has no zeros in `[1, ∞)` for large `n`.

## Main results

* `Polynomial.eval_jacobi_pos`: `Pₙ^{(α,β)}` is positive on `[1, ∞)` if `α > -1` and
  `n + α + β + 1 ≥ 0`.
* `TauCeti.tendsto_mul_arccos_sort_toFinset_roots_jacobi`: the limit for `α > -1` and every real
  `β`, with the distinct real zeros listed in decreasing order.
* `TauCeti.tendsto_mul_arccos_jacobi_root`: the limit for `α, β > -1`, with the `n` simple real
  zeros listed in increasing order.

## References

* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorem 4.8.4, (4.8.8), p. 117.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 4.14.1, p. 226.

A formalization of the limit by complex zero counting (Hurwitz's theorem) is in B. Braams,
`lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, module
`DLMF.OrthogonalPolynomials.JacobiBesselZeroLimit`. The proof here counts real zeros instead.
-/

public section

open Filter Set Topology
open scoped Finset

namespace Polynomial

/-- For `α > -1` and `n + α + β + 1 ≥ 0`, the Jacobi polynomial `Pₙ^{(α,β)}` is positive on
`[1, ∞)`. -/
theorem eval_jacobi_pos {α β x : ℝ} {n : ℕ} (hα : -1 < α) (hn : 0 ≤ n + α + β + 1) (hx : 1 ≤ x) :
    0 < (jacobi α β n).eval x := by
  induction n generalizing α β x with
  | zero => simp
  | succ n ih =>
    have h1 : 0 < (jacobi α β (n + 1)).eval 1 := by
      rw [eval_one_jacobi_real]
      exact div_pos (ascPochhammer_pos _ _ (by linarith)) (by positivity)
    refine h1.trans_le (monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (Polynomial.differentiable _).continuous.continuousOn
      (Polynomial.differentiable _).differentiableOn (fun y hy => ?_) Set.self_mem_Ici hx hx)
    push_cast at hn
    rw [Polynomial.deriv, derivative_jacobi, eval_smul, eval_C_mul]
    have hy' : (1 : ℝ) ≤ y := interior_subset hy
    have := ih (α := α + 1) (β := β + 1) (by linarith) (by linarith) hy'
    exact smul_nonneg (by norm_num) (mul_nonneg (by linarith) this.le)

end Polynomial

namespace TauCeti

open Polynomial

/-- The function `n^{-α} Pₙ^{(α,β)}(cos (z / n))` of the Mehler–Heine limit. -/
private noncomputable def mhFun (α β : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (n : ℂ) ^ (-(α : ℂ)) * (jacobi (α : ℂ) (β : ℂ) n).eval (Complex.cos (z / n))

/-- The Mehler–Heine limit `₀𝐅₁(; α + 1; -z² / 4)`. -/
private noncomputable def mhLim (α : ℝ) (z : ℂ) : ℂ :=
  Complex.regularizedHGFun 0 {(α : ℂ) + 1} (-(z / 2) ^ 2)

private theorem differentiable_mhFun (α β : ℝ) (n : ℕ) : Differentiable ℂ (mhFun α β n) := by
  unfold mhFun
  exact ((jacobi (α : ℂ) (β : ℂ) n).differentiable.comp (by fun_prop)).const_mul _

private theorem differentiable_mhLim (α : ℝ) : Differentiable ℂ (mhLim α) := by
  unfold mhLim
  exact (differentiableOn_univ.1
    Complex.analyticOnNhd_regularizedHGFun_zero.differentiableOn).comp (by fun_prop)

private theorem tendstoLocallyUniformly_mhFun (α β : ℝ) :
    TendstoLocallyUniformly (mhFun α β) (mhLim α) atTop :=
  tendstoLocallyUniformly_jacobi_mehlerHeine α β

/-- On the real line `mhFun` is `n^{-α} Pₙ^{(α,β)}(cos (x / n))`. -/
private theorem mhFun_ofReal_re (α β : ℝ) (n : ℕ) (x : ℝ) :
    (mhFun α β n x).re = (n : ℝ) ^ (-α) * (jacobi α β n).eval (Real.cos (x / n)) := by
  have h : mhFun α β n x =
      (((n : ℝ) ^ (-α) * (jacobi α β n).eval (Real.cos (x / n)) : ℝ) : ℂ) := by
    have hJ := map_jacobi Complex.ofRealHom α β n
    simp only [Complex.ofRealHom_eq_coe] at hJ
    rw [mhFun, ← hJ, Complex.ofReal_mul, Complex.ofReal_cpow n.cast_nonneg]
    push_cast
    rw [← Complex.ofRealHom_eq_coe (eval _ _), ← eval₂_hom, eval_map]
    simp
  rw [h, Complex.ofReal_re]

private theorem mhFun_ofReal_re_eq_zero_iff (α β : ℝ) {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    (mhFun α β n x).re = 0 ↔ (jacobi α β n).eval (Real.cos (x / n)) = 0 := by
  rw [mhFun_ofReal_re, mul_eq_zero, or_iff_right (Real.rpow_pos_of_pos (by positivity) _).ne']

/-- `J_α(x) = (x / 2)^α` times the Mehler–Heine limit. -/
private theorem besselJ_eq_rpow_mul_mhLim (α x : ℝ) :
    Real.besselJ α x = (x / 2) ^ α * (mhLim α x).re := by
  rw [Real.besselJ_eq_rpow_mul, mhLim, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_one]

private theorem mhLim_ofReal_re_eq_zero_iff (α : ℝ) {x : ℝ} (hx : 0 < x) :
    (mhLim α x).re = 0 ↔ Real.besselJ α x = 0 := by
  rw [besselJ_eq_rpow_mul_mhLim, mul_eq_zero,
    or_iff_right (Real.rpow_pos_of_pos (by positivity) _).ne']

/-- The positive zeros of the Mehler–Heine limit are simple. -/
private theorem deriv_mhLim_re_ne_zero {α x : ℝ} (hx : 0 < x) (h : (mhLim α x).re = 0) :
    (deriv (mhLim α) x).re ≠ 0 := by
  intro h0
  refine Real.deriv_besselJ_ne_zero_of_eq_zero hx ((mhLim_ofReal_re_eq_zero_iff α hx).1 h) ?_
  have hd := ((((hasDerivAt_id x).div_const 2).rpow_const (p := α)
    (Or.inl (by simpa using hx.ne'))).mul
      (differentiable_mhLim α x).hasDerivAt.real_of_complex)
  rw [h, h0, mul_zero, mul_zero, add_zero] at hd
  exact (hd.congr_of_eventuallyEq (.of_forall (besselJ_eq_rpow_mul_mhLim α))).deriv

/-- On the real line, the convergence in the Mehler–Heine formula is in `C¹`. -/
private theorem tendstoContDiffAt_mhFun_re (α β x : ℝ) :
    TendstoContDiffAt ℝ 1 (fun (n : ℕ) (x : ℝ) => (mhFun α β n x).re)
      (fun x : ℝ => (mhLim α x).re) atTop x := by
  have h : TendstoLocallyUniformly (deriv ∘ mhFun α β) (deriv (mhLim α)) atTop := by
    rw [← tendstoLocallyUniformlyOn_univ]
    exact (tendstoLocallyUniformly_mhFun α β).tendstoLocallyUniformlyOn.deriv
      (.of_forall fun n => (differentiable_mhFun α β n).differentiableOn) isOpen_univ
  have hc : Continuous (deriv (mhLim α)) :=
    ((differentiable_mhLim α).contDiff (n := 1)).continuous_deriv le_rfl
  have hx : Tendsto (fun p : ℕ × ℝ => (p.1, (p.2 : ℂ))) (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 (x : ℂ)) :=
    tendsto_fst.prodMk ((Complex.continuous_ofReal.tendsto x).comp tendsto_snd)
  -- Locally uniform convergence to a continuous limit is joint convergence.
  have hjoint {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hF : TendstoLocallyUniformly F f atTop)
      (hf : Continuous f) :
      Tendsto (fun p : ℕ × ℝ => (F p.1 p.2).re) (atTop ×ˢ 𝓝 x) (𝓝 (f x).re) :=
    (Complex.continuous_re.tendsto _).comp
      ((((hf.tendsto (x : ℂ)).comp tendsto_snd).congr_uniformity
        (tendstoLocallyUniformly_iff_forall_tendsto.1 hF x)).comp hx)
  refine tendstoContDiffAt_one_iff_deriv.2 ⟨hjoint (tendstoLocallyUniformly_mhFun α β)
    (differentiable_mhLim α).continuous, ?_⟩
  rw [(differentiable_mhLim α x).hasDerivAt.real_of_complex.deriv]
  exact (hjoint h hc).congr fun p =>
    (differentiable_mhFun α β p.1 p.2).hasDerivAt.real_of_complex.deriv.symm

/-- Exactly `k - 1` zeros of the Mehler–Heine limit lie in `(0, j_{α,k})`. -/
private theorem encard_mhLim_zeros {α : ℝ} (k : ℕ) :
    {x ∈ Ioo 0 (Real.besselJZero α k) | (mhLim α x).re = 0}.encard = (k - 1 : ℕ) := by
  have h : {x ∈ Ioo 0 (Real.besselJZero α k) | (mhLim α x).re = 0} =
      {x | 0 < x ∧ x < Real.besselJZero α k ∧ Real.besselJ α x = 0} := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.1.2, (mhLim_ofReal_re_eq_zero_iff α hx.1.1).1 hx.2⟩,
      fun hx => ⟨⟨hx.1, hx.2.1⟩, (mhLim_ofReal_re_eq_zero_iff α hx.1).2 hx.2.2⟩⟩
  have hfin : {x | 0 < x ∧ x < Real.besselJZero α k ∧ Real.besselJ α x = 0}.Finite :=
    (Real.finite_setOf_pos_and_le_and_besselJ_eq_zero α (Real.besselJZero α k)).subset
      fun x hx => ⟨hx.1, hx.2.1.le, hx.2.2⟩
  rw [h, ← hfin.cast_ncard_eq, Real.ncard_setOf_lt_besselJZero]

/-- For large `n`, the Mehler–Heine function has a zero near `j_{α,k}` with `k - 1` zeros in
between it and `0`. -/
private theorem eventually_exists_mhFun_zero {α : ℝ} (β : ℝ) (hα : -1 < α) (k : ℕ) {U : Set ℝ}
    (hU : U ∈ 𝓝 (Real.besselJZero α k)) :
    ∀ᶠ n : ℕ in atTop, ∃ z ∈ U, 0 < z ∧ (mhFun α β n z).re = 0 ∧
      {x ∈ Ioo 0 z | (mhFun α β n x).re = 0}.encard = (k - 1 : ℕ) := by
  have hj := Real.besselJZero_pos α k
  have h0 : (mhLim α (0 : ℝ)).re ≠ 0 := by
    have h := Complex.regularizedHGFun_zero_singleton_ofReal_zero_re (α + 1)
    push_cast at h
    rw [mhLim, Complex.ofReal_zero, zero_div, zero_pow two_ne_zero, neg_zero, h]
    exact (inv_pos.2 (Real.Gamma_pos_of_pos (by linarith))).ne'
  obtain ⟨z, hz, hev⟩ := exists_tendsto_encard_Ioo_inter_preimage_singleton_eq_of_tendstoContDiffAt
    hj (fun x _ => tendstoContDiffAt_mhFun_re α β x) h0
    ((mhLim_ofReal_re_eq_zero_iff α hj).2 (Real.besselJ_besselJZero α k))
    fun x hx hx0 => by
      rw [(differentiable_mhLim α x).hasDerivAt.real_of_complex.deriv]
      exact deriv_mhLim_re_ne_zero hx.1 hx0
  filter_upwards [hz hU, hev] with n hzU ⟨hz0, hzn, hcard⟩
  exact ⟨z n, hzU, hz0, hzn, hcard.trans (encard_mhLim_zeros k)⟩

/-- For large `n`, some zero `y` of `Pₙ^{(α,β)}` has `n arccos y` near `j_{α,k}` and exactly
`k - 1` larger real zeros. -/
private theorem eventually_exists_root {α : ℝ} (β : ℝ) (hα : -1 < α) (k : ℕ) {U : Set ℝ}
    (hU : U ∈ 𝓝 (Real.besselJZero α k)) :
    ∀ᶠ n : ℕ in atTop, ∃ y ∈ (jacobi α β n).roots.toFinset, n * Real.arccos y ∈ U ∧
      #{w ∈ (jacobi α β n).roots.toFinset | y < w} = k - 1 := by
  filter_upwards [eventually_exists_mhFun_zero β hα k
      (inter_mem hU (Iio_mem_nhds (lt_add_one (Real.besselJZero α k)))),
    eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (-(α + β + 1)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((Real.besselJZero α k + 1) / Real.pi)]
    with n ⟨z, ⟨hzU, hzj⟩, hz0, hz, hcard⟩ hn hnab hnj
  have hn0 : n ≠ 0 := by omega
  have hn' : (0 : ℝ) < n := by positivity
  -- all real zeros are less than `1`, and have the form `cos (t / n)` with `0 < t`.
  have hpos {x : ℝ} (hx : 1 ≤ x) : 0 < (jacobi α β n).eval x :=
    eval_jacobi_pos hα (by linarith) hx
  have hP : jacobi α β n ≠ 0 := fun h => by simpa [h] using hpos le_rfl
  have hmem {w : ℝ} : w ∈ (jacobi α β n).roots.toFinset ↔ (jacobi α β n).eval w = 0 := by
    rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
  have hzpi : z / n ≤ Real.pi := by
    rw [div_le_iff₀ hn']
    rw [div_le_iff₀ Real.pi_pos] at hnj
    linarith [mem_Iio.1 hzj]
  have hz0' : 0 < z / n := by positivity
  have harc : Real.arccos (Real.cos (z / n)) = z / n := Real.arccos_cos hz0'.le hzpi
  refine ⟨Real.cos (z / n), hmem.2 ((mhFun_ofReal_re_eq_zero_iff α β hn0 z).1 hz), ?_, ?_⟩
  · rwa [harc, mul_div_cancel₀ _ hn'.ne']
  -- `t ↦ cos (t / n)` maps the zeros in `(0, z)` onto the larger roots.
  have himage : (({w ∈ (jacobi α β n).roots.toFinset | Real.cos (z / n) < w} : Finset ℝ) : Set ℝ) =
      (fun t : ℝ => Real.cos (t / n)) '' {x ∈ Ioo 0 z | (mhFun α β n x).re = 0} := by
    ext w
    simp only [Finset.coe_filter, hmem, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨hw, hzw⟩
      have hw1 : w < 1 := lt_of_not_ge fun h => (hpos h).ne' hw
      have hw' : Real.cos (Real.arccos w) = w :=
        Real.cos_arccos ((Real.neg_one_le_cos _).trans hzw.le) hw1.le
      have hlt : Real.arccos w < z / n := harc ▸ Real.arccos_lt_arccos
        (Real.neg_one_le_cos _) hzw hw1.le
      have hcancel : n * Real.arccos w / n = Real.arccos w := mul_div_cancel_left₀ _ hn'.ne'
      refine ⟨n * Real.arccos w, ⟨⟨mul_pos hn' (Real.arccos_pos.2 hw1), ?_⟩, ?_⟩, ?_⟩
      · rwa [lt_div_iff₀' hn'] at hlt
      · rwa [mhFun_ofReal_re_eq_zero_iff α β hn0, hcancel, hw']
      · rw [hcancel, hw']
    · rintro ⟨t, ⟨⟨ht0, htz⟩, ht⟩, rfl⟩
      exact ⟨(mhFun_ofReal_re_eq_zero_iff α β hn0 t).1 ht, Real.cos_lt_cos_of_nonneg_of_le_pi
        (by positivity) hzpi (by gcongr)⟩
  have hinj : InjOn (fun t : ℝ => Real.cos (t / n)) {x ∈ Ioo 0 z | (mhFun α β n x).re = 0} := by
    intro s ⟨⟨hs0, hsz⟩, _⟩ t ⟨⟨ht0, htz⟩, _⟩ hst
    have hbound {u : ℝ} (hu0 : 0 < u) (huz : u < z) : u / n ∈ Icc 0 Real.pi :=
      ⟨by positivity, (by gcongr : u / n ≤ z / n).trans hzpi⟩
    exact (div_left_inj₀ hn'.ne').1 (Real.injOn_cos (hbound hs0 hsz) (hbound ht0 htz) hst)
  rw [← Nat.cast_inj (R := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard, himage, hinj.encard_image,
    hcard]

/-- **The largest zeros of the Jacobi polynomials.** For `α > -1`, every real `β` and
`k ≥ 1`, let `x_{n,k} = cos θ_{n,k}` be the `k`th largest of the distinct real zeros of
`Pₙ^{(α,β)}`. Then `n θ_{n,k} → j_{α,k}`, the `k`th positive zero of the Bessel function `J_α`.
The statement for `k = 0` repeats the one for `k = 1`. -/
theorem tendsto_mul_arccos_sort_toFinset_roots_jacobi {α : ℝ} (β : ℝ) (hα : -1 < α) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) *
        Real.arccos (((jacobi α β n).roots.toFinset.sort (· ≥ ·)).getD (k - 1) 0))
      atTop (𝓝 (Real.besselJZero α k)) := by
  refine tendsto_def.2 fun U hU => ?_
  filter_upwards [eventually_exists_root β hα k hU] with n ⟨y, hy, hyU, hcard⟩
  have h := Finset.getElem?_sort_card_filter (· ≥ ·) hy
  have hlt (b : ℝ) : b ≥ y ∧ b ≠ y ↔ y < b := by rw [lt_iff_le_and_ne, ne_comm]
  simp only [hlt, hcard] at h
  rwa [mem_preimage, List.getD_eq_getElem?_getD, h, Option.getD_some]

/-- For `α, β > -1`, where `Pₙ^{(α,β)}` has `n` simple real zeros, the `k`th largest zero
`x_{n,k} = cos θ_{n,k}` has index `n - k` in the increasing list of zeros, counted from `0`, and
`n θ_{n,k} → j_{α,k}` for `k ≥ 1`. -/
theorem tendsto_mul_arccos_jacobi_root {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {k : ℕ}
    (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
        (n : ℝ) * Real.arccos (((jacobi α β n).roots.sort (· ≤ ·)).getD (n - k) 0))
      atTop (𝓝 (Real.besselJZero α k)) := by
  refine tendsto_def.2 fun U hU => ?_
  filter_upwards [eventually_exists_root β hα k hU] with n ⟨y, hy, hyU, hcard⟩
  obtain ⟨hnodup, hroots, -⟩ := roots_jacobi hα hβ n
  have hsort : (jacobi α β n).roots.sort (· ≤ ·) = (jacobi α β n).roots.toFinset.sort := by
    rw [← Finset.sort_val, Multiset.toFinset_val, hnodup.dedup]
  have h := Finset.getElem?_sort_card_filter (· ≤ ·) hy
  have hlt (b : ℝ) : b ≤ y ∧ b ≠ y ↔ b < y := lt_iff_le_and_ne.symm
  simp only [hlt] at h
  have hcount : #{b ∈ (jacobi α β n).roots.toFinset | b < y} = n - k := by
    have h₁ := Finset.card_filter_add_card_filter_not (s := (jacobi α β n).roots.toFinset) (· < y)
    have h₂ : {b ∈ (jacobi α β n).roots.toFinset | ¬b < y} =
        insert y {b ∈ (jacobi α β n).roots.toFinset | y < b} := by
      ext b
      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter, not_lt, le_iff_eq_or_lt]
      grind
    rw [h₂, Finset.card_insert_of_notMem (by simp), hcard,
      Multiset.toFinset_card_of_nodup hnodup, hroots] at h₁
    omega
  rw [hcount] at h
  rwa [mem_preimage, hsort, List.getD_eq_getElem?_getD, h, Option.getD_some]

end TauCeti
