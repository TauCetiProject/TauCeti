/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FractionalCalculus.RiemannLiouvilleDeriv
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
* `TauCeti.caputoDeriv_eq_riemannLiouvilleDeriv`: `D_*^α f = D^α f` if the derivatives of `f` of
  order less than `⌈α⌉₊` vanish at `0`.
* `TauCeti.caputoDeriv_eq_fractionalIntegral`: Caputo's formula `D_*^α f = I^(m - α) f^(m)`.
* `TauCeti.caputoDeriv_eq_riemannLiouvilleDeriv_sub`: the relation
  `D_*^α f(x) = D^α f(x) - ∑_{k < m} f^(k)(0) x^(k - α) / Γ(k - α + 1)`.
* `TauCeti.caputoDeriv_natCast`: at integer order `n` the operator is the `n`-th derivative.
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
  have hk (k : ℕ) : iteratedDerivWithin k f (Ici 0) 0 = iteratedDerivWithin k g (Ici 0) 0 := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin,
      h0.iteratedFDerivWithin_eq (h0.eq_of_nhdsWithin self_mem_Ici) k]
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

/-- A finite sum of monomials with vector coefficients is smooth. -/
private theorem contDiff_sum_pow_smul {n : WithTop ℕ∞} (s : Finset ℕ) (a : ℕ → E) :
    ContDiff ℝ n fun t : ℝ ↦ ∑ k ∈ s, (t ^ k / (k ! : ℝ)) • a k := by
  fun_prop

/-- The difference of `f` and its Taylor polynomial of degree `m - 1` at `0` has vanishing
derivatives of order less than `m` at `0`, and its `m`-th derivative is that of `f`. -/
private theorem iteratedDerivWithin_sub_taylor {m : ℕ} {f : ℝ → E} (hf : ContDiffOn ℝ m f (Ici 0)) :
    (∀ k < m, iteratedDerivWithin k (fun t ↦ f t - ∑ j ∈ Finset.range m,
      (t ^ j / (j ! : ℝ)) • iteratedDerivWithin j f (Ici 0) 0) (Ici 0) 0 = 0) ∧
    EqOn (iteratedDerivWithin m (fun t ↦ f t - ∑ j ∈ Finset.range m,
      (t ^ j / (j ! : ℝ)) • iteratedDerivWithin j f (Ici 0) 0) (Ici 0))
      (iteratedDerivWithin m f (Ici 0)) (Ici 0) := by
  obtain _ | n := m
  · simp [eqOn_refl]
  have hT : (fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
      (t ^ j / (j ! : ℝ)) • iteratedDerivWithin j f (Ici 0) 0) =
        taylorWithinEval f n (Ici 0) 0 := by
    ext t
    simp only [taylor_within_apply, sub_zero, div_eq_inv_mul]
  have hTc : ContDiff ℝ (n + 1 : ℕ) (taylorWithinEval f n (Ici 0) 0) :=
    hT ▸ contDiff_sum_pow_smul _ _
  have hu := uniqueDiffOn_Ici (0 : ℝ)
  have hsub {k : ℕ} (hk : k ≤ n + 1) {x : ℝ} (hx : x ∈ Ici (0 : ℝ)) :
      iteratedDerivWithin k (fun t ↦ f t - ∑ j ∈ Finset.range (n + 1),
        (t ^ j / (j ! : ℝ)) • iteratedDerivWithin j f (Ici 0) 0) (Ici 0) x =
        iteratedDerivWithin k f (Ici 0) x -
          iteratedDerivWithin k (taylorWithinEval f n (Ici 0) 0) (Ici 0) x := by
    rw [← hT]
    exact iteratedDerivWithin_sub hx hu ((hf x hx).of_le (mod_cast hk))
      ((hT ▸ hTc).contDiffWithinAt.of_le (mod_cast hk))
  refine ⟨fun k hk ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_lt_succ hk)
    rw [hsub hk.le self_mem_Ici, iteratedDerivWithin_taylorWithinEval_add f j k _ hu _ self_mem_Ici,
      taylorWithinEval_self, sub_self]
  · -- the `n`-th derivative of the polynomial of degree `n` is constant
    have hn : EqOn (iteratedDerivWithin n (taylorWithinEval f n (Ici 0) 0) (Ici 0))
        (fun _ ↦ iteratedDerivWithin n f (Ici 0) 0) (Ici 0) := fun y hy ↦ by
      simpa using iteratedDerivWithin_taylorWithinEval_add f 0 n (Ici 0) hu 0 hy
    rw [hsub le_rfl hx, iteratedDerivWithin_succ (f := taylorWithinEval f n (Ici 0) 0),
      derivWithin_congr hn (hn hx), derivWithin_fun_const]
    exact sub_zero _

/-- **Caputo's form** of the Caputo derivative: for `m - 1 < α < m` and `f` of class `C^m` on
`[0, ∞)`, `D_*^α f(x) = I^(m - α) f^(m)(x)` at every `x > 0`. For `m = 0` the order is negative and
the formula reads `D^1 I^(1 - α) f = I^(-α) f`. -/
theorem caputoDeriv_eq_fractionalIntegral {α : ℝ} {m : ℕ} (hm : (m : ℝ) - 1 < α) (hm' : α < m)
    {f : ℝ → E} (hf : ContDiffOn ℝ m f (Ici 0)) {x : ℝ} (hx : 0 < x) :
    caputoDeriv α f x = fractionalIntegral (m - α) (iteratedDerivWithin m f (Ici 0)) x := by
  obtain _ | n := m
  · have hα : α < 0 := by simpa using hm'
    have hd := hasDerivAt_fractionalIntegral_add_one (μ := -α) (T := x + 1) (by linarith)
      (hf.continuousOn.mono Icc_subset_Ici_self) ⟨hx, lt_add_one x⟩
    simpa [caputoDeriv_def, riemannLiouvilleDeriv_def, Nat.ceil_eq_zero.2 hα.le,
      Nat.floor_of_nonpos hα.le, sub_eq_neg_add] using hd.deriv
  have hceil : ⌈α⌉₊ = n + 1 := (Nat.ceil_eq_iff n.succ_ne_zero).2 ⟨by simpa using hm, hm'.le⟩
  have hfloor : ⌊α⌋₊ = n := by
    have hn : (n : ℝ) < α := by simpa using hm
    exact (Nat.floor_eq_iff (n.cast_nonneg.trans hn.le)).2 ⟨hn.le, by simpa using hm'⟩
  obtain ⟨h0, hm⟩ := iteratedDerivWithin_sub_taylor hf
  rw [caputoDeriv_def, riemannLiouvilleDeriv_def, hceil, hfloor,
    iteratedDeriv_fractionalIntegral (sub_nonneg.2 hm'.le)
      (hf.sub (contDiff_sum_pow_smul _ _).contDiffOn) h0 hx]
  exact fractionalIntegral_congr hx.le (hm.mono fun t ht ↦ ht.1.le)

/-- The Riemann–Liouville derivative of order `α ≤ n + 1` respects differences of functions of class
`C^(n + 1)` on `[0, ∞)`. -/
private theorem riemannLiouvilleDeriv_sub_of_contDiffOn [CompleteSpace E] {α : ℝ} {n : ℕ}
    (hα : α ≤ (n + 1 : ℕ)) {f g : ℝ → E} (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Ici 0))
    (hg : ContDiffOn ℝ (n + 1 : ℕ) g (Ici 0)) {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleDeriv α (fun t ↦ f t - g t) x =
      riemannLiouvilleDeriv α f x - riemannLiouvilleDeriv α g x := by
  rcases hα.eq_or_lt with rfl | hα
  · rw [riemannLiouvilleDeriv_natCast _ hf.continuousOn hx,
      riemannLiouvilleDeriv_natCast _ hg.continuousOn hx,
      riemannLiouvilleDeriv_natCast _ (hf.continuousOn.fun_sub hg.continuousOn) hx,
      iteratedDeriv_fun_sub (hf.contDiffAt (Ici_mem_nhds hx)) (hg.contDiffAt (Ici_mem_nhds hx))]
  have hμ : 0 < ((⌊α⌋₊ + 1 : ℕ) : ℝ) - α := by
    rw [Nat.cast_add_one]
    exact sub_pos.2 (Nat.lt_floor_add_one α)
  have hfloor : ⌊α⌋₊ + 1 ≤ n + 1 := (Nat.floor_lt' n.succ_ne_zero).2 hα
  have hint {h : ℝ → E} (hh : ContDiffOn ℝ (n + 1 : ℕ) h (Ici 0)) :
      ∀ᶠ y in 𝓝 x, IntervalIntegrable
        (fun t ↦ (y - t) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) • h t) volume 0 y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    refine intervalIntegrable_sub_rpow_smul hμ (hh.continuousOn.mono ?_)
    rw [uIcc_of_le (le_of_lt hy)]
    exact Icc_subset_Ici_self
  have hdiff {h : ℝ → E} (hh : ContDiffOn ℝ (n + 1 : ℕ) h (Ici 0)) :
      ContDiffAt ℝ (⌊α⌋₊ + 1 : ℕ) (fractionalIntegral (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α) h) x :=
    (contDiffOn_fractionalIntegral (n := (⌊α⌋₊ + 1 : ℕ)) hμ.le
      (hh.of_le (mod_cast hfloor))).contDiffAt (Ioi_mem_nhds hx)
  exact riemannLiouvilleDeriv_sub (hint hf) (hint hg) (hdiff hf) (hdiff hg)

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
      rw [riemannLiouvilleDeriv_sub_of_contDiffOn hm'
        (hf.sub (contDiff_sum_pow_smul _ _).contDiffOn) (by fun_prop) hx, ih, hterm]
  rw [caputoDeriv_def, hceil, key]

/-- At integer order `n` the Caputo derivative of a function of class `C^n` on `[0, ∞)` is its
`n`-th derivative at every `x > 0`. -/
theorem caputoDeriv_natCast [CompleteSpace E] (n : ℕ) {f : ℝ → E} (hf : ContDiffOn ℝ n f (Ici 0))
    {x : ℝ} (hx : 0 < x) : caputoDeriv n f x = iteratedDeriv n f x := by
  rw [caputoDeriv_eq_riemannLiouvilleDeriv_sub (sub_one_lt _) le_rfl hf hx,
    riemannLiouvilleDeriv_natCast n hf.continuousOn hx, Finset.sum_eq_zero, sub_zero]
  intro k hk
  have hk : k < n := Finset.mem_range.1 hk
  have hG : Real.Gamma ((k : ℝ) - n + 1) = 0 := by
    refine (Real.Gamma_eq_zero_iff _).2 ⟨n - (k + 1), ?_⟩
    rw [Nat.cast_sub hk]
    push_cast
    ring
  rw [hG, inv_zero, zero_mul, zero_smul]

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
derivative. -/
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
