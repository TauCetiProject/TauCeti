/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FractionalCalculus.RiemannLiouville.Deriv
public import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.FractionalCalculus.Deriv
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# The Caputo fractional derivative

The Caputo derivative of real order `α` with base point `0` is the Riemann–Liouville derivative of
`f` minus its Taylor polynomial of degree `⌈α⌉₊ - 1` at `0`,
`D_*^α f = D^α [f - ∑_{k < ⌈α⌉₊} f^(k)(0) t^k / k!]`, where the derivatives at `0` are one-sided,
within `[0, ∞)`. The definition is meant for `α ≥ 0` and points `x > 0`; for `α ≤ 0` the Taylor
polynomial is empty. It makes sense for every function, and for `f` of class `C^m` on `[0, ∞)`
and `m - 1 < α < m` it agrees with Caputo's formula `I^(m - α) f^(m)`.

## Main definitions

* `TauCeti.caputoDeriv`: the Caputo derivative `D_*^α f` at a point.

## Main results

* `TauCeti.caputoDeriv_congr`: at `x ∈ (0, T)`, `D_*^α f` depends only on `f` on `[0, T)`.
* `TauCeti.caputoDeriv_const_smul`: `D_*^α` commutes with scalar multiplication.
* `TauCeti.caputoDeriv_sub_of_contDiffOn`: `D_*^α` respects differences of `C^m` functions for
  `α ≤ m` at positive points.
* `TauCeti.caputoDeriv_eq_riemannLiouvilleDeriv_sub_taylorWithinEval`: the Taylor polynomial
  form when `⌈α⌉₊ = n + 1`.
* `TauCeti.caputoDeriv_eq_riemannLiouvilleDeriv`: `D_*^α f = D^α f` if the derivatives of `f` of
  order less than `⌈α⌉₊` vanish at `0`.
* `TauCeti.caputoDeriv_eq_fractionalIntegral`: Caputo's formula `D_*^α f = I^(m - α) f^(m)`.
* `TauCeti.caputoDeriv_eq_riemannLiouvilleDeriv_sub`: the relation
  `D_*^α f(x) = D^α f(x) - ∑_{k < m} f^(k)(0) x^(k - α) / Γ(k - α + 1)`.
* `TauCeti.caputoDeriv_natCast`: at integer order `n` and `x > 0`, the operator is the `n`-th
  derivative, for `f` of class `C^(n - 1)` on `[0, ∞)` with values in a complete space.
* `TauCeti.caputoDeriv_rpow`: the power rule
  `D_*^α t^β = Γ(β + 1) / Γ(β + 1 - α) x^(β - α)` for `β > ⌈α⌉₊ - 1`.
* `TauCeti.caputoDeriv_const`: for `α > 0` the Caputo derivative of a constant is `0`.

## References

* K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics
  2004, Springer, Berlin, 2010, Definition 3.1 and Example 3.1 (p. 49), Definition 3.2 and
  Theorem 3.1 (p. 50), Lemma 3.4 (p. 53).
* R. Gorenflo, A. A. Kilbas, F. Mainardi, S. V. Rogosin, *Mittag-Leffler Functions, Related Topics
  and Applications*, Springer, 2014, (E.4.1) and (E.4.4), p. 336.
-/

public section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Caputo derivative of order `α` with base point `0`: the Riemann–Liouville derivative of `f`
minus its Taylor polynomial of degree `⌈α⌉₊ - 1` at `0`, with one-sided derivatives within `[0, ∞)`.
It is meant for `α ≥ 0` and evaluated at points `x > 0`. -/
noncomputable def caputoDeriv (α : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  riemannLiouvilleDeriv α
    (fun t ↦ f t - ∑ k ∈ Finset.range ⌈α⌉₊, (t ^ k / (k ! : ℝ)) • iteratedDerivWithin k f (Ici 0) 0)
    x

/-- The defining formula of `TauCeti.caputoDeriv`. -/
theorem caputoDeriv_def (α : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDeriv α f x = riemannLiouvilleDeriv α (fun t ↦
      f t - ∑ k ∈ Finset.range ⌈α⌉₊, (t ^ k / (k ! : ℝ)) • iteratedDerivWithin k f (Ici 0) 0) x :=
  (rfl)

/-- At `x ∈ (0, T)` the Caputo derivative depends only on the values of the function on `[0, T)`. -/
theorem caputoDeriv_congr {α T x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ico 0 T)) (hx : x ∈ Ioo 0 T) :
    caputoDeriv α f x = caputoDeriv α g x := by
  have h0 : f =ᶠ[𝓝[Ici 0] 0] g := by
    filter_upwards [Ico_mem_nhdsGE (hx.1.trans hx.2)] with t ht using h ht
  have hk (k : ℕ) : iteratedDerivWithin k f (Ici 0) 0 = iteratedDerivWithin k g (Ici 0) 0 :=
    h0.iteratedDerivWithin_eq (h0.eq_of_nhdsWithin self_mem_Ici)
  simp only [caputoDeriv_def, hk]
  exact riemannLiouvilleDeriv_congr (fun t ht ↦ by rw [h (Ioo_subset_Ico_self ht)]) hx

/-- The Caputo derivative commutes with scalar multiplication. -/
theorem caputoDeriv_const_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    (α : ℝ) (c : 𝕜) (f : ℝ → E) (x : ℝ) :
    caputoDeriv α (fun t ↦ c • f t) x = c • caputoDeriv α f x := by
  -- `c • ·` is additive and continuous, hence `ℝ`-linear
  have := (ContinuousConstSMul.smulCommClass_real 𝕜 E).symm
  simp only [caputoDeriv_def, ← riemannLiouvilleDeriv_const_smul, smul_sub, Finset.smul_sum,
    iteratedDerivWithin_fun_const_smul_field, smul_comm _ c]

/-- If the derivatives of `f` of order less than `⌈α⌉₊` vanish at `0`, then the Caputo and the
Riemann–Liouville derivative of order `α` agree. -/
theorem caputoDeriv_eq_riemannLiouvilleDeriv {α : ℝ} {f : ℝ → E}
    (h : ∀ k < ⌈α⌉₊, iteratedDerivWithin k f (Ici 0) 0 = 0) (x : ℝ) :
    caputoDeriv α f x = riemannLiouvilleDeriv α f x := by
  have h0 (t : ℝ) : ∑ k ∈ Finset.range ⌈α⌉₊,
      (t ^ k / (k ! : ℝ)) • iteratedDerivWithin k f (Ici 0) 0 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [h k (Finset.mem_range.1 hk), smul_zero]
  simp only [caputoDeriv_def, h0, sub_zero]

/-- The Caputo derivative respects differences of functions of class `C^m` on `[0, ∞)`
at every positive point for orders `α ≤ m`. -/
theorem caputoDeriv_sub_of_contDiffOn {α : ℝ} {m : ℕ} (hα : α ≤ m)
    {f g : ℝ → E} (hf : ContDiffOn ℝ m f (Ici 0)) (hg : ContDiffOn ℝ m g (Ici 0))
    {x : ℝ} (hx : 0 < x) :
    caputoDeriv α (fun t ↦ f t - g t) x = caputoDeriv α f x - caputoDeriv α g x := by
  let P (h : ℝ → E) (t : ℝ) :=
    ∑ k ∈ Finset.range ⌈α⌉₊, (t ^ k / (k ! : ℝ)) • iteratedDerivWithin k h (Ici 0) 0
  have hp (t : ℝ) : P (fun y ↦ f y - g y) t = P f t - P g t := by
    unfold P
    rw [← Pi.sub_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm := (Finset.mem_range.mp hk).le.trans (Nat.ceil_le.mpr hα)
    rw [iteratedDerivWithin_sub self_mem_Ici (uniqueDiffOn_Ici 0)
      ((hf 0 self_mem_Ici).of_le (mod_cast hkm)) ((hg 0 self_mem_Ici).of_le (mod_cast hkm)),
      smul_sub]
  have hP (h : ℝ → E) : ContDiffOn ℝ m (P h) (Ici 0) := by unfold P; fun_prop
  unfold P at hp
  simp only [caputoDeriv_def, hp, sub_sub_sub_comm (f _) (g _)]
  exact riemannLiouvilleDeriv_sub_of_contDiffOn hα (hf.sub (hP f)) (hg.sub (hP g)) hx

/-- At positive ceiling `n + 1` the defining sum is the Taylor polynomial of degree `n`. -/
theorem caputoDeriv_eq_riemannLiouvilleDeriv_sub_taylorWithinEval {α : ℝ} {n : ℕ}
    (hα : ⌈α⌉₊ = n + 1) (f : ℝ → E) (x : ℝ) :
    caputoDeriv α f x = riemannLiouvilleDeriv α (f - taylorWithinEval f n (Ici 0) 0) x := by
  rw [caputoDeriv_def, hα]
  congr 1
  ext t
  simp only [Pi.sub_apply, taylor_within_apply, sub_zero, div_eq_inv_mul]

/-- **Caputo's form** of the Caputo derivative: for `m - 1 < α < m` and `f` of class `C^m` on
`[0, ∞)`, `D_*^α f(x) = I^(m - α) f^(m)(x)` at every `x > 0`. For `m = 0` the order is negative and
the formula reads `D^1 I^(1 - α) f = I^(-α) f`. -/
theorem caputoDeriv_eq_fractionalIntegral {α : ℝ} {m : ℕ} (hm : (m : ℝ) - 1 < α) (hm' : α < m)
    {f : ℝ → E} (hf : ContDiffOn ℝ m f (Ici 0)) {x : ℝ} (hx : 0 < x) :
    caputoDeriv α f x = fractionalIntegral (m - α) (iteratedDerivWithin m f (Ici 0)) x := by
  obtain _ | n := m
  · have hα : α < 0 := by simpa using hm'
    simpa [caputoDeriv_def, Nat.ceil_eq_zero.2 hα.le] using
      riemannLiouvilleDeriv_of_neg_of_continuousOn hα hf.continuousOn hx
  have hceil : ⌈α⌉₊ = n + 1 := (Nat.ceil_eq_iff n.succ_ne_zero).2 ⟨by simpa using hm, hm'.le⟩
  have hfloor : ⌊α⌋₊ = n := by
    have hn : (n : ℝ) < α := by simpa using hm
    exact (Nat.floor_eq_iff (n.cast_nonneg.trans hn.le)).2 ⟨hn.le, by simpa using hm'⟩
  have hu := uniqueDiffOn_Ici (0 : ℝ)
  rw [caputoDeriv_eq_riemannLiouvilleDeriv_sub_taylorWithinEval hceil,
    riemannLiouvilleDeriv_def, hfloor,
    iteratedDeriv_fractionalIntegral (f := f - taylorWithinEval f n (Ici 0) 0) (sub_nonneg.2 hm'.le)
      (hf.sub (contDiff_taylorWithinEval f n (Ici 0) 0).contDiffOn)
      (fun k hk ↦ iteratedDerivWithin_sub_taylorWithinEval_self hu self_mem_Ici
        (Nat.le_of_lt_succ hk) ((hf 0 self_mem_Ici).of_le (mod_cast hk.le))) hx]
  exact fractionalIntegral_congr hx.le fun t ht ↦
    iteratedDerivWithin_sub_taylorWithinEval hu 0 ht.1.le (Nat.lt_succ_self n)
      ((hf t ht.1.le).of_le (by norm_cast; omega))

/-- The relation between the Caputo and the Riemann–Liouville derivative: for `m - 1 < α ≤ m` and
`f` of class `C^m` on `[0, ∞)`,
`D_*^α f(x) = D^α f(x) - ∑_{k < m} f^(k)(0) x^(k - α) / Γ(k - α + 1)` at every `x > 0`. The
reciprocal Gamma function is `0` at the poles of `Γ`, so all terms vanish for `α = m`. -/
theorem caputoDeriv_eq_riemannLiouvilleDeriv_sub [CompleteSpace E] {α : ℝ} {m : ℕ}
    (hm : (m : ℝ) - 1 < α) (hm' : α ≤ m) {f : ℝ → E} (hf : ContDiffOn ℝ m f (Ici 0)) {x : ℝ}
    (hx : 0 < x) :
    caputoDeriv α f x = riemannLiouvilleDeriv α f x -
      ∑ k ∈ Finset.range m,
        ((Real.Gamma (k - α + 1))⁻¹ * x ^ ((k : ℝ) - α)) • iteratedDerivWithin k f (Ici 0) 0 := by
  obtain _ | n := m
  · rw [caputoDeriv_eq_riemannLiouvilleDeriv (by simp [Nat.ceil_eq_zero.2 (by simpa using hm')])]
    simp
  have hceil : ⌈α⌉₊ = n + 1 := (Nat.ceil_eq_iff n.succ_ne_zero).2 ⟨by simpa using hm, hm'⟩
  have hterm (k : ℕ) (c : E) : riemannLiouvilleDeriv α (fun t : ℝ ↦ (t ^ k / (k ! : ℝ)) • c) x =
      ((Real.Gamma (k - α + 1))⁻¹ * x ^ ((k : ℝ) - α)) • c := by
    have h : (fun t : ℝ ↦ (t ^ k / (k ! : ℝ)) • c) = fun t ↦ t ^ (k : ℝ) • (k ! : ℝ)⁻¹ • c := by
      ext t
      rw [Real.rpow_natCast, smul_smul, div_eq_mul_inv]
    rw [h, riemannLiouvilleDeriv_rpow_smul_const (neg_one_lt_zero.trans_le k.cast_nonneg) hx,
      Real.Gamma_nat_eq_factorial, smul_smul, add_sub_right_comm]
    congr 1
    field_simp
  -- subtract the monomials one at a time
  have key (l : ℕ) (a : ℕ → E) :
      riemannLiouvilleDeriv α (fun t ↦ f t - ∑ k ∈ Finset.range l, (t ^ k / (k ! : ℝ)) • a k) x =
        riemannLiouvilleDeriv α f x -
          ∑ k ∈ Finset.range l, ((Real.Gamma (k - α + 1))⁻¹ * x ^ ((k : ℝ) - α)) • a k := by
    induction l with
    | zero => simp
    | succ l ih =>
      simp only [Finset.sum_range_succ, ← sub_sub]
      rw [riemannLiouvilleDeriv_sub_of_contDiffOn hm' (hf.sub (by fun_prop)) (by fun_prop) hx, ih,
        hterm]
  rw [caputoDeriv_def, hceil, key]

/-- At integer order `n` the Caputo derivative of a function of class `C^(n - 1)` on `[0, ∞)` is
its `n`-th derivative at every `x > 0`. -/
theorem caputoDeriv_natCast [CompleteSpace E] (n : ℕ) {f : ℝ → E}
    (hf : ContDiffOn ℝ (n - 1 : ℕ) f (Ici 0)) {x : ℝ} (hx : 0 < x) :
    caputoDeriv n f x = iteratedDeriv n f x := by
  obtain _ | n := n
  · simpa [caputoDeriv_def] using riemannLiouvilleDeriv_natCast 0 hf.continuousOn hx
  rw [Nat.add_sub_cancel] at hf
  rw [caputoDeriv_eq_riemannLiouvilleDeriv_sub_taylorWithinEval (Nat.ceil_natCast (n + 1)),
    riemannLiouvilleDeriv_natCast _ (hf.continuousOn.sub
      (contDiff_taylorWithinEval f n (Ici 0) 0 (m := 0)).continuous.continuousOn) hx]
  simpa only [iteratedDerivWithin_univ] using
    iteratedDerivWithin_sub_taylorWithinEval (s := Ici 0) uniqueDiffOn_univ 0 (mem_univ x)
      (Nat.lt_succ_self n) (hf.contDiffAt (Ici_mem_nhds hx)).contDiffWithinAt

/-- **Power rule** for the Caputo derivative: `D_*^α t^β = Γ(β + 1) / Γ(β + 1 - α) x^(β - α)` for
`β > ⌈α⌉₊ - 1` and `x > 0`. The reciprocal Gamma function is `0` at the poles of `Γ`. -/
theorem caputoDeriv_rpow {α β : ℝ} (hβ : (⌈α⌉₊ : ℝ) - 1 < β) {x : ℝ} (hx : 0 < x) :
    caputoDeriv α (fun t : ℝ ↦ t ^ β) x =
      Real.Gamma (β + 1) * (Real.Gamma (β + 1 - α))⁻¹ * x ^ (β - α) := by
  have hβ1 : -1 < β := by linarith [(Nat.cast_nonneg ⌈α⌉₊ : (0 : ℝ) ≤ _)]
  rw [caputoDeriv_eq_riemannLiouvilleDeriv (fun k hk ↦ ?_), riemannLiouvilleDeriv_rpow hβ1 hx]
  -- the derivatives of `t^β` of order `k < ⌈α⌉₊` vanish at `0`, as `k < β`
  have hkβ : (k : ℝ) < β := by
    have : ((k + 1 : ℕ) : ℝ) ≤ ⌈α⌉₊ := Nat.cast_le.2 hk
    push_cast at this
    linarith
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
    (Real.contDiff_rpow_const_of_le hkβ.le).contDiffAt self_mem_Ici, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const, Real.zero_rpow (sub_pos.2 hkβ).ne', mul_zero]

/-- For `α > 0` the Caputo derivative of a constant vanishes, unlike the Riemann–Liouville
derivative at orders that are not integers. -/
@[simp]
theorem caputoDeriv_const {α : ℝ} (hα : 0 < α) (c : E) (x : ℝ) :
    caputoDeriv α (fun _ ↦ c) x = 0 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 hα).ne'
  have h : (fun t : ℝ ↦ c - ∑ k ∈ Finset.range ⌈α⌉₊,
      (t ^ k / (k ! : ℝ)) • iteratedDerivWithin k (fun _ ↦ c) (Ici (0 : ℝ)) 0) =
        fun _ ↦ (0 : ℝ) • c := by
    ext t
    simp [hn, iteratedDerivWithin_const]
  rw [caputoDeriv_def, h, riemannLiouvilleDeriv_const_smul, zero_smul]

end TauCeti
