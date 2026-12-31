/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Basic
public import TauCeti.Analysis.MellinTransform.Continued
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.MellinTransform.Analytic
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.PowerLog
import TauCeti.Analysis.Meromorphic.Identity

/-!
# Mellin transforms continued through an expansion with logarithms

Let `f` be locally integrable on `(0, ∞)` with `f(t) = O(t^{-b'})` as `t → ∞` for every `b' < b`,
and let `f(t) ∼ ∑ t^{a_k} (log t)^{n_k} A_k` as `t → 0+`, an
`Asymptotics.HasAsymptoticExpansion` along `𝓝[>] 0`, with `Re a_k` unbounded above. The Mellin
transform `∫₀^∞ t^{s-1} f(t) dt` converges for `-Re a_0 < Re s < b`. It continues meromorphically
to `Re s < b`: for `0 < Re (s + a)` the integral of `t^{s-1} t^a (log t)^n` over `(0, 1]` is
`(-1)^n n! / (s + a)^{n+1}`, so on `-Re a_N < Re s < b`, off the points `-a_k` with `k < N`, the
continuation is

`∫₀¹ t^{s-1} (f(t) - ∑_{k<N} t^{a_k} (log t)^{n_k} A_k) dt
  + ∑_{k<N} (-1)^{n_k} n_k! / (s + a_k)^{n_k+1} A_k + ∫₁^∞ t^{s-1} f(t) dt`.

A term `t^a (log t)^n A` contributes a pole of order at most `n + 1` at `-a`; contributions of
terms with the same exponent `a` add up.

The real parts `Re a_k` need not be monotone. An expansion can then contain terms which are larger
than a later remainder, but such terms cancel in total, and
`TauCeti.integral_Ioc_cpow_smul_sum_cpow_mul_log_pow_smul_of_isBigO` shows that their principal
parts cancel as well. The functions take values in a complex normed space, which is complete where
the integral of a term is evaluated.

## Main definitions

* `TauCeti.mellinLogContAtZero f A a n N`: the displayed continuation through `N` terms, with
  `TauCeti.mellinLogContAtZero_def`. Without logarithms it is `TauCeti.mellinContAtZero`
  (`TauCeti.mellinLogContAtZero_zero_exponent`).

## Main results

* `TauCeti.locallyIntegrableOn_sum_cpow_mul_log_pow_smul`: finite sums of powers with logarithms
  are locally integrable on `(0, ∞)`.
* `TauCeti.integral_Ioc_cpow_smul_sum_cpow_mul_log_pow_smul_of_isBigO`: the Mellin integral over
  `(0, 1]` of a finite sum `∑ t^{a_i} (log t)^{n_i} A_i` that is `O(t^c)` as `t → 0+`, on
  `-c < Re s`.
* `TauCeti.mellinLogContAtZero_zero_eq_mellin`: with no terms subtracted the continuation is
  `mellin f`, where the latter converges absolutely.
* `TauCeti.mellinLogContAtZero_eq_mellin_indicator_add`: the two integrals of the definition as
  Mellin transforms of truncated functions.
* `TauCeti.mellinLogContAtZero_eq_of_isBigO`: independence of the number of terms.
* `TauCeti.differentiableOn_mellinLogContAtZero_sub_sum`,
  `TauCeti.meromorphicOn_mellinLogContAtZero`, `TauCeti.differentiableAt_mellinLogContAtZero`:
  holomorphy on a strip after removing the principal parts, meromorphy on the strip, and holomorphy
  off the points `-a_k`, `k < N`.
* `TauCeti.exists_meromorphic_mellin_continuation`: the meromorphic continuation to `Re s < b`.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, §3.2: (3.2.3), p. 86, Lemma 3.3, p. 87, and (3.2.4)–(3.2.5), p. 88.

The case without logarithms is `TauCeti.Analysis.MellinTransform.Continued`, on which the
definition and the statements for a fixed number of terms are modelled.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Finite sums of powers with logarithms -/

section PowerLogSum

variable {ι : Type*} (S : Finset ι) (a : ι → ℂ) (n : ι → ℕ) (A : ι → E)

/-- A finite sum of terms `t^{a_i} (log t)^{n_i} A_i` is locally integrable on `(0, ∞)`. -/
theorem locallyIntegrableOn_sum_cpow_mul_log_pow_smul :
    LocallyIntegrableOn
      (fun t : ℝ ↦ ∑ i ∈ S, ((t : ℂ) ^ a i * (Real.log t : ℂ) ^ n i) • A i) (Ioi 0) :=
  (continuousOn_finsetSum S fun i _ ↦
    (continuousOn_cpow_mul_log_pow (a i) (n i) self_notMem_Ioi).smul
      continuousOn_const).locallyIntegrableOn measurableSet_Ioi

/-- The sum `∑ (-1)^{n_i} n_i! / (s + a_i)^{n_i+1} A_i` is meromorphic in `s`. -/
private theorem meromorphicAt_sum_div_pow (s : ℂ) :
    MeromorphicAt
      (fun w : ℂ ↦ ∑ i ∈ S, ((-1) ^ n i * (n i).factorial / (w + a i) ^ (n i + 1)) • A i) s :=
  MeromorphicAt.fun_sum fun i _ ↦
    ((MeromorphicAt.const _ s).fun_div
      (by fun_prop : AnalyticAt ℂ (fun w ↦ (w + a i) ^ (n i + 1)) s).meromorphicAt).fun_smul
        (MeromorphicAt.const (A i) s)

variable {S a} in
/-- The sum `∑ (-1)^{n_i} n_i! / (s + a_i)^{n_i+1} A_i` is differentiable off the points `-a_i`. -/
private theorem differentiableAt_sum_div_pow {s : ℂ} (hs : ∀ i ∈ S, s ≠ -a i) :
    DifferentiableAt ℂ
      (fun w : ℂ ↦ ∑ i ∈ S, ((-1) ^ n i * (n i).factorial / (w + a i) ^ (n i + 1)) • A i) s :=
  DifferentiableAt.fun_sum fun i hi ↦ by
    have hpow : DifferentiableAt ℂ (fun w ↦ (w + a i) ^ (n i + 1)) s := by fun_prop
    exact ((differentiableAt_const _).fun_div hpow
      (pow_ne_zero _ fun h ↦ hs i hi (eq_neg_of_add_eq_zero_left h))).smul_const _

variable {S a} in
/-- If all `a_i` are `-s`, a finite limit of `∑ (-1)^{n_i} n_i! / (z + a_i)^{n_i+1} A_i` as `z → s`
can only be `0`. -/
private theorem eq_zero_of_tendsto_sum_div_pow {s : ℂ} (hs : ∀ i ∈ S, s = -a i) {L : E}
    (hL : Tendsto (fun z : ℂ ↦
      ∑ i ∈ S, ((-1) ^ n i * (n i).factorial / (z + a i) ^ (n i + 1)) • A i) (𝓝[≠] s) (𝓝 L)) :
    L = 0 := by
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun g ↦ ?_
  -- With the value `g L` at `s`, the image of the sum under `g` is entire and tends to `0` at `∞`.
  set Q : ℂ → ℂ := fun z ↦
    g (∑ i ∈ S, ((-1) ^ n i * (n i).factorial / (z + a i) ^ (n i + 1)) • A i)
  have hd : DifferentiableOn ℂ (Function.update Q s (g L)) univ := by
    refine (differentiableOn_compl_singleton_and_continuousAt_iff univ_mem).mp
      ⟨fun z hz ↦ ?_, continuousAt_update_same.mpr ((g.continuous.tendsto L).comp hL)⟩
    refine (DifferentiableAt.congr_of_eventuallyEq
      (g.differentiableAt.comp z (differentiableAt_sum_div_pow n A fun i hi ↦ ?_))
      ((eventually_ne_nhds hz.2).mono fun w hw ↦
        Function.update_of_ne hw _ _)).differentiableWithinAt
    rw [← hs i hi]
    exact hz.2
  have hterm (i : ι) : Tendsto
      (fun z : ℂ ↦ ((-1) ^ n i * (n i).factorial / (z + a i) ^ (n i + 1)) • A i)
      (Bornology.cobounded ℂ) (𝓝 0) := by
    have hinv := ((tendsto_inv₀_cobounded.comp (tendsto_add_const_cobounded (a i))).pow
      (n i + 1)).const_mul ((-1 : ℂ) ^ n i * (n i).factorial)
    simpa [div_eq_mul_inv] using hinv.smul_const (A i)
  have hQ : Tendsto Q (Bornology.cobounded ℂ) (𝓝 0) := by
    have h := (g.continuous.tendsto _).comp (tendsto_finsetSum S fun i _ ↦ hterm i)
    simp only [Finset.sum_const_zero, map_zero] at h
    exact h
  have hlim : Tendsto (Function.update Q s (g L)) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    refine hQ.congr' ?_
    filter_upwards [Bornology.isBounded_singleton (x := s)] with z hz
    exact (Function.update_of_ne hz _ _).symm
  simpa using (differentiableOn_univ.mp hd).apply_eq_of_tendsto_cocompact s hlim

variable {S a n A} in
/-- The Mellin integral over `(0, 1]` of a finite sum `∑ t^{a_i} (log t)^{n_i} A_i = O(t^c)` is
holomorphic on `-c < Re s`. -/
private theorem differentiableAt_integral_sum_cpow_mul_log_pow {c : ℝ}
    (hc : (fun t : ℝ ↦ ∑ i ∈ S, ((t : ℂ) ^ a i * (Real.log t : ℂ) ^ n i) • A i)
      =O[𝓝[>] 0] fun t ↦ t ^ c)
    {s : ℂ} (hs : -c < s.re) :
    DifferentiableAt ℂ (fun z : ℂ ↦ ∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (z - 1) •
      ∑ i ∈ S, ((t : ℂ) ^ a i * (Real.log t : ℂ) ^ n i) • A i) s :=
  differentiableAt_integral_Ioc_cpow_smul_of_isBigO
    (locallyIntegrableOn_sum_cpow_mul_log_pow_smul S a n A) (by rwa [neg_neg]) hs

variable {S a n A} in
/-- The value of the Mellin integral over `(0, 1]` of `∑ t^{a_i} (log t)^{n_i} A_i = O(t^c)`, on a
punctured neighbourhood of every point `s` with `-c < Re s`. -/
private theorem eventuallyEq_integral_sum_cpow_mul_log_pow [CompleteSpace E] {c : ℝ}
    (hc : (fun t : ℝ ↦ ∑ i ∈ S, ((t : ℂ) ^ a i * (Real.log t : ℂ) ^ n i) • A i)
      =O[𝓝[>] 0] fun t ↦ t ^ c)
    {s : ℂ} (hs : -c < s.re) :
    (fun z : ℂ ↦ ∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (z - 1) •
        ∑ i ∈ S, ((t : ℂ) ^ a i * (Real.log t : ℂ) ^ n i) • A i) =ᶠ[𝓝[≠] s]
      fun z ↦ ∑ i ∈ S, ((-1) ^ n i * (n i).factorial / (z + a i) ^ (n i + 1)) • A i := by
  -- Far to the right every term is integrable, and the two sides agree term by term.
  obtain ⟨R, hR⟩ := (S.image fun i ↦ -(a i).re).exists_le
  have hfar (z : ℂ) (hz : R < z.re) : ∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (z - 1) •
        ∑ i ∈ S, ((t : ℂ) ^ a i * (Real.log t : ℂ) ^ n i) • A i =
      ∑ i ∈ S, ((-1) ^ n i * (n i).factorial / (z + a i) ^ (n i + 1)) • A i := by
    have hre (i : ι) (hi : i ∈ S) : 0 < (z + a i).re := by
      have := hR _ (Finset.mem_image_of_mem _ hi)
      rw [add_re]
      linarith
    simp_rw [Finset.smul_sum]
    rw [integral_finsetSum _ fun i hi ↦
      integrableOn_Ioc_cpow_smul_cpow_mul_log_pow_smul (hre i hi) _ _]
    exact Finset.sum_congr rfl fun i hi ↦
      integral_Ioc_cpow_smul_cpow_mul_log_pow_smul (hre i hi) _ _
  -- Both sides are meromorphic on the half-plane, so equality of germs propagates.
  obtain ⟨x, hxc, hxR⟩ : ∃ x : ℝ, -c < x ∧ R < x :=
    (exists_gt (max (-c) R)).imp fun _ ↦ max_lt_iff.mp
  exact MeromorphicOn.eventuallyEq_of_isPreconnected (x := (x : ℂ))
    (fun z hz ↦ (DifferentiableOn.analyticAt (fun w hw ↦
      (differentiableAt_integral_sum_cpow_mul_log_pow hc hw).differentiableWithinAt)
      ((isOpen_lt continuous_const continuous_re).mem_nhds hz)).meromorphicAt)
    (fun z _ ↦ meromorphicAt_sum_div_pow S a n A z) (convex_halfSpace_re_gt (-c)).isPreconnected
    (by simpa using hxc) hs
    (eventually_nhdsWithin_of_eventually_nhds <|
      ((continuous_re.tendsto (x : ℂ)).eventually_const_lt (by simpa using hxR)).mono hfar)

variable {S a n A} in
/-- If a finite sum `∑ t^{a_i} (log t)^{n_i} A_i` is `O(t^c)` as `t → 0+`, its Mellin integral over
`(0, 1]` is `∑ (-1)^{n_i} n_i! / (s + a_i)^{n_i+1} A_i` at every `s` with `-c < Re s`. Individual
terms may fail to be integrable there: the terms of the sum that are not `O(t^c)` cancel. At a
point `s = -a_i` the `i`th term of the value is `0`. -/
theorem integral_Ioc_cpow_smul_sum_cpow_mul_log_pow_smul_of_isBigO [CompleteSpace E] {c : ℝ}
    (hc : (fun t : ℝ ↦ ∑ i ∈ S, ((t : ℂ) ^ a i * (Real.log t : ℂ) ^ n i) • A i)
      =O[𝓝[>] 0] fun t ↦ t ^ c)
    {s : ℂ} (hs : -c < s.re) :
    ∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (s - 1) •
        ∑ i ∈ S, ((t : ℂ) ^ a i * (Real.log t : ℂ) ^ n i) • A i =
      ∑ i ∈ S, ((-1) ^ n i * (n i).factorial / (s + a i) ^ (n i + 1)) • A i := by
  classical
  have hsplit (z : ℂ) := Finset.sum_filter_add_sum_filter_not S (fun i ↦ s = -a i) fun i ↦
    ((-1) ^ n i * (n i).factorial / (z + a i) ^ (n i + 1)) • A i
  have hreg := (differentiableAt_sum_div_pow (S := {i ∈ S | ¬s = -a i}) (a := a) (s := s) n A
    fun i hi ↦ (Finset.mem_filter.mp hi).2).continuousAt
  -- The terms with `a_i = -s` have a finite limit at `s`, hence the limit `0`.
  have hzero := eq_zero_of_tendsto_sum_div_pow n A (S := {i ∈ S | s = -a i})
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    ((((differentiableAt_integral_sum_cpow_mul_log_pow hc hs).continuousAt.tendsto.sub
      hreg.tendsto).mono_left nhdsWithin_le_nhds).congr'
      ((eventuallyEq_integral_sum_cpow_mul_log_pow hc hs).mono fun z hz ↦
        sub_eq_iff_eq_add.mpr (hz.trans (hsplit z).symm)))
  -- At `s` itself these terms have the value `0`.
  have hpole : ∑ i ∈ S with s = -a i,
      ((-1) ^ n i * (n i).factorial / (s + a i) ^ (n i + 1)) • A i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [eq_neg_iff_add_eq_zero.mp (Finset.mem_filter.mp hi).2, zero_pow (Nat.succ_ne_zero _),
        div_zero, zero_smul]
  rw [← hsplit s, hpole, zero_add]
  exact sub_eq_zero.mp hzero

end PowerLogSum

/-! ### The continuation through finitely many terms -/

/-- The Mellin transform of `f` continued to the left through the first `N` terms of an expansion
`f(t) ∼ ∑ t^{a_k} (log t)^{n_k} A_k` as `t → 0+`:
`∫₀¹ t^{s-1} (f(t) - ∑_{k<N} t^{a_k} (log t)^{n_k} A_k) dt
  + ∑_{k<N} (-1)^{n_k} n_k! / (s + a_k)^{n_k+1} A_k + ∫₁^∞ t^{s-1} f(t) dt`.
At a point `s = -a_k`, `k < N`, the `k`th term of the middle sum has the value `0`. -/
def mellinLogContAtZero (f : ℝ → E) (A : ℕ → E) (a : ℕ → ℂ) (n : ℕ → ℕ) (N : ℕ) (s : ℂ) : E :=
  (∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (s - 1) •
      (f t - ∑ k ∈ Finset.range N, ((t : ℂ) ^ a k * (Real.log t : ℂ) ^ n k) • A k)) +
    ∑ k ∈ Finset.range N, ((-1) ^ n k * (n k).factorial / (s + a k) ^ (n k + 1)) • A k +
    ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (s - 1) • f t

variable {f : ℝ → E} {A : ℕ → E} {a : ℕ → ℂ} {n : ℕ → ℕ} {N : ℕ} {s : ℂ}

theorem mellinLogContAtZero_def (f : ℝ → E) (A : ℕ → E) (a : ℕ → ℂ) (n : ℕ → ℕ) (N : ℕ) (s : ℂ) :
    mellinLogContAtZero f A a n N s =
      (∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (s - 1) •
          (f t - ∑ k ∈ Finset.range N, ((t : ℂ) ^ a k * (Real.log t : ℂ) ^ n k) • A k)) +
        ∑ k ∈ Finset.range N, ((-1) ^ n k * (n k).factorial / (s + a k) ^ (n k + 1)) • A k +
        ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (s - 1) • f t :=
  (rfl)

/-- Without logarithms, the continuation is `TauCeti.mellinContAtZero`. -/
@[simp]
theorem mellinLogContAtZero_zero_exponent (f : ℝ → E) (A : ℕ → E) (a : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    mellinLogContAtZero f A a 0 N s = mellinContAtZero f A a N s := by
  simp [mellinLogContAtZero_def, mellinContAtZero_def]

/-- With no terms subtracted, the continuation is the Mellin transform wherever the latter
converges absolutely. -/
theorem mellinLogContAtZero_zero_eq_mellin (hf : MellinConvergent f s) :
    mellinLogContAtZero f A a n 0 s = mellin f s := by
  rw [← mellinContAtZero_zero_eq_mellin (a := A) (α := a) hf]
  simp only [mellinLogContAtZero_def, mellinContAtZero_def, Finset.range_zero, Finset.sum_empty]

/-- The two truncated integrals in `TauCeti.mellinLogContAtZero` as Mellin transforms. -/
theorem mellinLogContAtZero_eq_mellin_indicator_add (f : ℝ → E) (A : ℕ → E) (a : ℕ → ℂ)
    (n : ℕ → ℕ) (N : ℕ) (s : ℂ) :
    mellinLogContAtZero f A a n N s =
      mellin ((Ioc 0 1).indicator fun t : ℝ ↦
          f t - ∑ k ∈ Finset.range N, ((t : ℂ) ^ a k * (Real.log t : ℂ) ^ n k) • A k) s +
        ∑ k ∈ Finset.range N, ((-1) ^ n k * (n k).factorial / (s + a k) ^ (n k + 1)) • A k +
        mellin ((Ioi 1).indicator f) s := by
  rw [mellinLogContAtZero_def, mellin_indicator_of_subset_Ioi _ measurableSet_Ioc
    Ioc_subset_Ioi_self, mellin_indicator_Ioi _ zero_le_one]

/-- The continuations through `N` and through `M` terms agree on `-c < Re s`, when the remainders
after `N` and after `M` terms are both `O(t^c)` as `t → 0+`. -/
theorem mellinLogContAtZero_eq_of_isBigO [CompleteSpace E] {M : ℕ} {c : ℝ}
    (hf : LocallyIntegrableOn f (Ioi 0))
    (hN : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range N, ((t : ℂ) ^ a k * (Real.log t : ℂ) ^ n k) • A k)
      =O[𝓝[>] 0] fun t ↦ t ^ c)
    (hM : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range M, ((t : ℂ) ^ a k * (Real.log t : ℂ) ^ n k) • A k)
      =O[𝓝[>] 0] fun t ↦ t ^ c)
    (hs : -c < s.re) :
    mellinLogContAtZero f A a n N s = mellinLogContAtZero f A a n M s := by
  wlog hNM : N ≤ M generalizing N M
  · exact (this hM hN (le_of_not_ge hNM)).symm
  have hloc (K : ℕ) : LocallyIntegrableOn (fun t : ℝ ↦
      f t - ∑ k ∈ Finset.range K, ((t : ℂ) ^ a k * (Real.log t : ℂ) ^ n k) • A k) (Ioi 0) :=
    hf.sub (locallyIntegrableOn_sum_cpow_mul_log_pow_smul (Finset.range K) a n A)
  have hint {K : ℕ} (hK : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range K,
      ((t : ℂ) ^ a k * (Real.log t : ℂ) ^ n k) • A k) =O[𝓝[>] 0] fun t ↦ t ^ c) :=
    integrableOn_Ioc_cpow_smul_of_isBigO (hloc K)
      (by simpa only [neg_neg] using hK) hs
  -- The terms between `N` and `M` sum to the difference of the two remainders.
  have hsum (t : ℝ) : ∑ k ∈ Finset.Ico N M, ((t : ℂ) ^ a k * (Real.log t : ℂ) ^ n k) • A k =
      (f t - ∑ k ∈ Finset.range N, ((t : ℂ) ^ a k * (Real.log t : ℂ) ^ n k) • A k) -
        (f t - ∑ k ∈ Finset.range M, ((t : ℂ) ^ a k * (Real.log t : ℂ) ^ n k) • A k) := by
    rw [Finset.sum_Ico_eq_sub _ hNM]
    abel
  have h := integral_Ioc_cpow_smul_sum_cpow_mul_log_pow_smul_of_isBigO
    ((hN.sub hM).congr_left fun t ↦ (hsum t).symm) hs
  simp_rw [hsum, smul_sub _ (f _ - _) (f _ - _)] at h
  rw [integral_sub (hint hN) (hint hM), Finset.sum_Ico_eq_sub _ hNM] at h
  rw [mellinLogContAtZero_def, mellinLogContAtZero_def]
  linear_combination (norm := module) h

/-- Removing the principal parts leaves a function holomorphic on the strip `-c < Re s < b`, when
the remainder after `N` terms is `O(t^c)` as `t → 0+` and `f = O(t^{-b})` as `t → ∞`. -/
theorem differentiableOn_mellinLogContAtZero_sub_sum {b c : ℝ}
    (hN : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range N, ((t : ℂ) ^ a k * (Real.log t : ℂ) ^ n k) • A k)
      =O[𝓝[>] 0] fun t ↦ t ^ c)
    (hb : f =O[atTop] fun t ↦ t ^ (-b)) :
    DifferentiableOn ℂ (fun s ↦ mellinLogContAtZero f A a n N s -
        ∑ k ∈ Finset.range N, ((-1) ^ n k * (n k).factorial / (s + a k) ^ (n k + 1)) • A k)
      {s | -c < s.re ∧ s.re < b} := by
  intro s hs
  have h := (differentiableAt_mellin_indicator_Ioc (by simpa only [neg_neg] using hN) hs.1).fun_add
    (differentiableAt_mellin_indicator_Ioi hb hs.2)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).differentiableWithinAt
  rw [mellinLogContAtZero_eq_mellin_indicator_add, add_right_comm, add_sub_cancel_right]

/-- The continuation through `N` terms is meromorphic on the strip `-c < Re s < b`, when the
remainder after `N` terms is `O(t^c)` as `t → 0+` and `f = O(t^{-b})` as `t → ∞`. -/
theorem meromorphicOn_mellinLogContAtZero {b c : ℝ}
    (hN : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range N, ((t : ℂ) ^ a k * (Real.log t : ℂ) ^ n k) • A k)
      =O[𝓝[>] 0] fun t ↦ t ^ c)
    (hb : f =O[atTop] fun t ↦ t ^ (-b)) :
    MeromorphicOn (mellinLogContAtZero f A a n N) {s | -c < s.re ∧ s.re < b} := fun s hs ↦ by
  by_cases hE : CompleteSpace E
  swap
  · -- Without completeness the integrals are `0` by definition.
    exact (meromorphicAt_sum_div_pow (Finset.range N) a n A s).congr <| Eventually.of_forall
      fun w ↦ by simp only [mellinLogContAtZero_def, integral_of_not_completeSpace hE, zero_add,
        add_zero]
  have h := ((differentiableOn_mellinLogContAtZero_sub_sum hN hb).analyticAt
    (((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).mem_nhds hs)).meromorphicAt.fun_add
    (meromorphicAt_sum_div_pow (Finset.range N) a n A s)
  simpa only [sub_add_cancel] using h

/-- The continuation through `N` terms is holomorphic on the strip `-c < Re s < b` off the points
`-a_k`, `k < N`, when the remainder after `N` terms is `O(t^c)` as `t → 0+` and `f = O(t^{-b})` as
`t → ∞`. -/
theorem differentiableAt_mellinLogContAtZero {b c : ℝ}
    (hN : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range N, ((t : ℂ) ^ a k * (Real.log t : ℂ) ^ n k) • A k)
      =O[𝓝[>] 0] fun t ↦ t ^ c)
    (hb : f =O[atTop] fun t ↦ t ^ (-b)) (hs : -c < s.re) (hsb : s.re < b)
    (hsa : ∀ k < N, s ≠ -a k) :
    DifferentiableAt ℂ (mellinLogContAtZero f A a n N) s := by
  have h := ((differentiableOn_mellinLogContAtZero_sub_sum hN hb).differentiableAt
    (((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).mem_nhds ⟨hs, hsb⟩)).fun_add
    (differentiableAt_sum_div_pow n A fun k hk ↦ hsa k (Finset.mem_range.mp hk))
  simpa only [sub_add_cancel] using h

/-! ### The continuation to a left half-plane -/

/-- In an expansion with logarithms, the remainder after `N` terms is `O(t^c)` as `t → 0+` for every
`c < Re a_N`. -/
private theorem isBigO_rpow_of_hasAsymptoticExpansion
    (hexp : HasAsymptoticExpansion (𝓝[>] 0)
      (fun k (t : ℝ) ↦ (t : ℂ) ^ a k * (Real.log t : ℂ) ^ n k) A f)
    {c : ℝ} (hc : c < (a N).re) :
    (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range N, ((t : ℂ) ^ a k * (Real.log t : ℂ) ^ n k) • A k)
      =O[𝓝[>] 0] fun t ↦ t ^ c :=
  (hexp.isBigO N).trans (isLittleO_cpow_mul_log_pow_nhdsGT_zero hc (n N)).isBigO

/-- **Meromorphic continuation from an expansion with logarithms.** Let `f` be locally integrable on
`(0, ∞)`, `f(t) = O(t^{-b'})` as `t → ∞` for every `b' < b`, and
`f(t) ∼ ∑ t^{a_k} (log t)^{n_k} A_k` as `t → 0+`, with `Re a_k` unbounded above. Then there is `G`,
meromorphic on `Re s < b`, equal to `mellin f` on `-Re a_0 < Re s < b` and holomorphic on
`Re s < b` off the points `-a_k`, such that for every `N`, on `-Re a_N < Re s < b`, `G(s)` is the
Mellin transform over `(0, 1]` of the remainder after `N` terms, plus
`∑_{k<N} (-1)^{n_k} n_k! / (s + a_k)^{n_k+1} A_k`, plus the Mellin transform of `f` over
`(1, ∞)`. At a point `s = -a_k` the `k`th term of the sum is `0`. -/
theorem exists_meromorphic_mellin_continuation [CompleteSpace E] {b : ℝ}
    (hf : LocallyIntegrableOn f (Ioi 0)) (ha : ¬BddAbove (range fun k ↦ (a k).re))
    (hexp : HasAsymptoticExpansion (𝓝[>] 0)
      (fun k (t : ℝ) ↦ (t : ℂ) ^ a k * (Real.log t : ℂ) ^ n k) A f)
    (hb : ∀ b' < b, f =O[atTop] fun t ↦ t ^ (-b')) :
    ∃ G : ℂ → E, MeromorphicOn G {s | s.re < b} ∧
      (∀ s : ℂ, -(a 0).re < s.re → s.re < b → G s = mellin f s) ∧
      (∀ s : ℂ, s.re < b → (∀ k, s ≠ -a k) → DifferentiableAt ℂ G s) ∧
      ∀ N : ℕ, ∀ s : ℂ, s.re < b → -(a N).re < s.re →
        G s = mellin ((Ioc 0 1).indicator fun t : ℝ ↦
              f t - ∑ k ∈ Finset.range N, ((t : ℂ) ^ a k * (Real.log t : ℂ) ^ n k) • A k) s +
          ∑ k ∈ Finset.range N, ((-1) ^ n k * (n k).factorial / (s + a k) ^ (n k + 1)) • A k +
          mellin ((Ioi 1).indicator f) s := by
  have hex (s : ℂ) : ∃ N, -(a N).re < s.re := by
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := not_bddAbove_iff.mp ha (-s.re)
    exact ⟨N, neg_lt.mp hN⟩
  -- At `s`, `G` is the continuation through any number of terms that is sufficient for `s`.
  choose N hN using hex
  set G : ℂ → E := fun s ↦ mellinLogContAtZero f A a n (N s) s
  have key {M : ℕ} {s : ℂ} (hM : -(a M).re < s.re) : G s = mellinLogContAtZero f A a n M s := by
    obtain ⟨c, hsc, hc⟩ := exists_between (lt_min (neg_lt.mp (hN s)) (neg_lt.mp hM))
    exact mellinLogContAtZero_eq_of_isBigO hf
      (isBigO_rpow_of_hasAsymptoticExpansion hexp (hc.trans_le (min_le_left _ _)))
      (isBigO_rpow_of_hasAsymptoticExpansion hexp (hc.trans_le (min_le_right _ _)))
      (neg_lt.mp hsc)
  have hev (s : ℂ) : G =ᶠ[𝓝 s] mellinLogContAtZero f A a n (N s) :=
    ((continuous_re.tendsto s).eventually_const_lt (hN s)).mono fun _ hw ↦ key hw
  refine ⟨G, fun s (hs : s.re < b) ↦ ?_, fun s hs hsb ↦ ?_, fun s hsb hsa ↦ ?_,
    fun M s _ hM ↦ (key hM).trans (mellinLogContAtZero_eq_mellin_indicator_add ..)⟩
  · obtain ⟨c, hsc, hc⟩ := exists_between (neg_lt.mp (hN s))
    obtain ⟨b', hsb', hb'⟩ := exists_between hs
    exact (meromorphicOn_mellinLogContAtZero (isBigO_rpow_of_hasAsymptoticExpansion hexp hc)
      (hb b' hb') s ⟨neg_lt.mp hsc, hsb'⟩).congr ((hev s).symm.filter_mono nhdsWithin_le_nhds)
  · obtain ⟨c, hsc, hc⟩ := exists_between (neg_lt.mp hs)
    obtain ⟨b', hsb', hb'⟩ := exists_between hsb
    rw [key hs]
    refine mellinLogContAtZero_zero_eq_mellin
      (mellinConvergent_of_isBigO_rpow hf (hb b' hb') hsb' (b := -c) ?_ (neg_lt.mp hsc))
    simpa using isBigO_rpow_of_hasAsymptoticExpansion hexp hc
  · obtain ⟨c, hsc, hc⟩ := exists_between (neg_lt.mp (hN s))
    obtain ⟨b', hsb', hb'⟩ := exists_between hsb
    exact (differentiableAt_mellinLogContAtZero
      (isBigO_rpow_of_hasAsymptoticExpansion hexp hc) (hb b' hb') (neg_lt.mp hsc) hsb'
      fun k _ ↦ hsa k).congr_of_eventuallyEq (hev s)

end TauCeti
