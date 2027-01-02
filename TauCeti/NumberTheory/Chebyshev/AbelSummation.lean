/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
public import TauCeti.NumberTheory.Chebyshev.ResidueClass
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.NumberTheory.AbelSummation
import TauCeti.NumberTheory.Chebyshev.ExceptionalMainTerm
import TauCeti.NumberTheory.PrimeCounting

/-!
# From weighted to unweighted prime counts in progressions

Partial summation against `1 / log t` relates the ordinary prime count in a residue class to
its Chebyshev sum. In Gallagher's prime number theorem in Linnik's range, the main term for
the Chebyshev sum can be depleted by an exceptional real zero. Transferring both parts of that
main term together preserves the relative error, up to terms from the lower cutoff and from
higher prime powers.

An absolute error `|ψ(t; q, a) - t / φ(q)| ≤ E t` on `[√x, x]` transfers to the prime count
with an error `E x / log 2 + O((1 + E) √x)` that does not depend on the modulus.

The partial summation specializes `TauCeti.sum_Icc_div_log_eq` to primes in a residue class.
For the exceptional main term, see P. X. Gallagher, *A large sieve density estimate near σ = 1*,
Invent. Math. 11 (1970), 329–339.
-/

public section

open Finset MeasureTheory Set
open scoped Chebyshev Interval

namespace Chebyshev

open Real (log sqrt)
open TauCeti.Real (logIntegral intervalIntegrable_div_mul_log_sq)

/-- Abel summation between two real cutoffs for primes in a residue class. The count and the
integrand vanish below `2`, so the endpoints need not lie above the logarithmic singularity. -/
theorem primeCountAP_sub_eq_thetaAP_div_log_add_integral (q : ℕ) (a : ZMod q) (u x : ℝ) :
    (primeCountAP q a x : ℝ) - primeCountAP q a u =
      thetaAP q a x / log x - thetaAP q a u / log u +
        ∫ t in u..x, thetaAP q a t / (t * log t ^ 2) := by
  classical
  let P (n : ℕ) : Prop := n.Prime ∧ (n : ZMod q) = a
  let c (n : ℕ) : ℝ := if P n then log n else 0
  have hθ (t : ℝ) : ∑ n ∈ Icc 2 ⌊t⌋₊, c n = thetaAP q a t := by
    simp only [thetaAP_def, Nat.primesLE_eq_filter_Icc_two, filter_filter, c, P, sum_filter]
  have hπ (t : ℝ) : ∑ n ∈ Icc 2 ⌊t⌋₊, c n / log n = (primeCountAP q a t : ℝ) := by
    rw [primeCountAP_def, card_eq_sum_ones, Nat.cast_sum, Nat.primesLE_eq_filter_Icc_two,
      filter_filter, sum_filter]
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases hn : P n
    · have hn₁ : 1 < (n : ℝ) := by exact_mod_cast hn.1.one_lt
      simp [c, P, hn.1, hn.2, (Real.log_pos hn₁).ne']
    · simp [c, P, hn]
  let f (t : ℝ) : ℝ := thetaAP q a t / (t * log t ^ 2)
  have h (t : ℝ) : IntervalIntegrable f volume 2 t ∧
      (∫ s in Set.Ioc 2 t, f s) = ∫ s in (2 : ℝ)..t, f s := by
    rcases le_or_gt 2 t with ht | ht
    · exact ⟨intervalIntegrable_div_mul_log_sq (by norm_num) (by linarith)
        (thetaAP_mono q a).intervalIntegrable, (intervalIntegral.integral_of_le ht).symm⟩
    -- For the oriented interval below `2`, the possible nonzero endpoint is a null set.
    · have hz : ∀ᵐ s ∂volume, s ∈ Ι (2 : ℝ) t → f s = 0 := by
        filter_upwards [(Set.countable_singleton (2 : ℝ)).ae_notMem volume] with s hs hst
        rw [uIoc_of_ge ht.le] at hst
        simp [f, thetaAP_eq_zero_of_lt_two (lt_of_le_of_ne hst.2 hs)]
      refine ⟨(intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_, ?_⟩
      · rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        exact hz.mono fun s hs hst ↦ (hs hst).symm
      · rw [Set.Ioc_eq_empty_of_le ht.le, setIntegral_empty,
          intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) hz,
          intervalIntegral.integral_zero]
  have hend (t : ℝ) : (primeCountAP q a t : ℝ) =
      thetaAP q a t / log t + ∫ s in (2 : ℝ)..t, f s := by
    have he := TauCeti.sum_Icc_div_log_eq c t
    rw [hπ, hθ] at he
    simp_rw [hθ] at he
    rw [he, ← (h t).2]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only [f]
    ring
  have hsub := intervalIntegral.integral_interval_sub_left (h x).1 (h u).1
  rw [hend x, hend u]
  dsimp only [f] at hsub
  linarith

/-- **Exact error identity.** If `A` and `B` are primitives of the same density before and
after division by `log`, the error `π(x; q, a) - B x` is the error at `u` plus the boundary terms
and the integral of the Chebyshev error `θ(t; q, a) - A t` against `1 / (t log² t)`. The cutoffs
may come in either order. -/
theorem primeCountAP_sub_eq_of_thetaAP (q : ℕ) (a : ZMod q) {A B D : ℝ → ℝ} {u x : ℝ}
    (hu : 1 < u) (hx : 1 < x) (hAc : ContinuousOn A (uIcc u x))
    (hBc : ContinuousOn B (uIcc u x)) (hA : ∀ t ∈ Ioo (min u x) (max u x), HasDerivAt A (D t) t)
    (hB : ∀ t ∈ Ioo (min u x) (max u x), HasDerivAt B (D t / log t) t) :
    (primeCountAP q a x : ℝ) - B x = (primeCountAP q a u - B u) +
      (thetaAP q a x - A x) / log x - (thetaAP q a u - A u) / log u +
        ∫ t in u..x, (thetaAP q a t - A t) / (t * log t ^ 2) := by
  have hsub := TauCeti.Real.sub_eq_div_log_sub_add_integral hu hx hAc hBc hA hB
  have hθ := primeCountAP_sub_eq_thetaAP_div_log_add_integral q a u x
  simp_rw [sub_div]
  rw [intervalIntegral.integral_sub
    (intervalIntegrable_div_mul_log_sq hu hx (thetaAP_mono q a).intervalIntegrable)
    (intervalIntegrable_div_mul_log_sq hu hx hAc.intervalIntegrable)]
  linarith

/-- Transfer a Chebyshev error majorized by `ε A + δ` to an error for the prime count.
If `A` and `B` are primitives of the same density before and after division by `log`, the
weighted error on the interval contributes `ε (B(x) - B(u))` plus a lower-endpoint term. -/
theorem abs_primeCountAP_sub_le_of_thetaAP (q : ℕ) (a : ZMod q) {A B D : ℝ → ℝ}
    {u x ε δ : ℝ} (hu : 1 < u) (hux : u ≤ x) (hAc : ContinuousOn A (Set.Icc u x))
    (hBc : ContinuousOn B (Set.Icc u x)) (hA : ∀ t ∈ Set.Ioo u x, HasDerivAt A (D t) t)
    (hB : ∀ t ∈ Set.Ioo u x, HasDerivAt B (D t / log t) t)
    (h : ∀ t ∈ Set.Icc u x, |thetaAP q a t - A t| ≤ ε * A t + δ) :
    |(primeCountAP q a x : ℝ) - B x| ≤ |(primeCountAP q a u : ℝ) - B u| +
      ε * (B x - B u) + 2 * (ε * A u + δ) / log u := by
  have hAc' : ContinuousOn A (uIcc u x) := by rwa [uIcc_of_le hux]
  have hBc' : ContinuousOn B (uIcc u x) := by rwa [uIcc_of_le hux]
  have hAi : IntervalIntegrable A volume u x := hAc'.intervalIntegrable
  let E : ℝ → ℝ := fun t ↦ thetaAP q a t - A t
  let G : ℝ → ℝ := fun t ↦ ε * A t + δ
  have hE := (thetaAP_mono q a).intervalIntegrable.sub hAi
  have hG : IntervalIntegrable G volume u x := (hAi.const_mul ε).add intervalIntegrable_const
  -- The error majorant is itself a smooth main term, so its integral has the same Abel formula.
  have hg := TauCeti.Real.sub_eq_div_log_sub_add_integral (A := G) (B := fun t ↦ ε * B t)
    hu (hu.trans_le hux) (D := fun t ↦ ε * D t)
    ((continuousOn_const.mul hAc').add continuousOn_const) (continuousOn_const.mul hBc')
    (fun t ht ↦ ((hA t (by simpa only [min_eq_left hux, max_eq_right hux] using ht)).const_mul
      ε).add_const δ)
    (fun t ht ↦ by
      simpa only [mul_div_assoc] using
        (hB t (by simpa only [min_eq_left hux, max_eq_right hux] using ht)).const_mul ε)
  have hdiff := primeCountAP_sub_eq_of_thetaAP q a hu (hu.trans_le hux) hAc' hBc'
    (by simpa only [min_eq_left hux, max_eq_right hux] using hA)
    (by simpa only [min_eq_left hux, max_eq_right hux] using hB)
  have hi : |∫ t in u..x, E t / (t * log t ^ 2)| ≤ ∫ t in u..x, G t / (t * log t ^ 2) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hux).trans ?_
    refine intervalIntegral.integral_mono_on hux
      (intervalIntegrable_div_mul_log_sq (f := E) hu (hu.trans_le hux) hE).abs
      (intervalIntegrable_div_mul_log_sq hu (hu.trans_le hux) hG) fun t ht ↦ ?_
    have hw : 0 ≤ t * log t ^ 2 := mul_nonneg (by linarith [ht.1]) (sq_nonneg _)
    rw [abs_div, abs_of_nonneg hw]
    exact div_le_div_of_nonneg_right (h t ht) hw
  have hb (t : ℝ) (ht : t ∈ Set.Icc u x) : |E t / log t| ≤ G t / log t := by
    have hl := Real.log_pos (hu.trans_le ht.1)
    rw [abs_div, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (h t ht) hl.le
  let p : ℝ := (primeCountAP q a u : ℝ) - B u
  let I : ℝ := ∫ t in u..x, E t / (t * log t ^ 2)
  rw [hdiff]
  calc
    |p + E x / log x - E u / log u + I| ≤
        |p| + G x / log x + G u / log u + ∫ t in u..x, G t / (t * log t ^ 2) := by
      linarith [abs_add_le (p + E x / log x - E u / log u) I,
        abs_sub (p + E x / log x) (E u / log u), abs_add_le p (E x / log x),
        hb u ⟨le_rfl, hux⟩, hb x ⟨hux, le_rfl⟩]
    _ = _ := by
      dsimp only [G, p] at hg ⊢
      rw [mul_div_assoc]
      linear_combination -hg

/-- Transfer a relative `ψ(x; q, a)` estimate to an estimate for `π(x; q, a)`.

The models are `A(t) = α t - c t^β / β` and `B(t) = α Li(t) - c Li(t^β)`. For a depleted
progression one takes `α = c = 1 / φ(q)`; `c = 0` gives the case with no exceptional term.
A uniform relative error `ε` on `[u, x]` costs `ε (B(x) - B(u))`, plus the lower-cutoff
boundary errors and the displayed contribution of higher prime powers. -/
theorem abs_primeCountAP_sub_logIntegral_le_of_psiAP (q : ℕ) (a : ZMod q)
    {u x α c β ε : ℝ} (hu : 1 < u) (hux : u ≤ x) (hβ : 0 < β)
    (h : ∀ t ∈ Set.Icc u x, |psiAP q a t - (α * t - c * (t ^ β / β))| ≤
      ε * (α * t - c * (t ^ β / β))) :
    |(primeCountAP q a x : ℝ) - (α * logIntegral x - c * logIntegral (x ^ β))| ≤
      |(primeCountAP q a u : ℝ) - (α * logIntegral u - c * logIntegral (u ^ β))| +
        ε * ((α * logIntegral x - c * logIntegral (x ^ β)) -
          (α * logIntegral u - c * logIntegral (u ^ β))) +
        2 * (ε * (α * u - c * (u ^ β / β)) + 2 * sqrt x * log x) / log u := by
  let A : ℝ → ℝ := fun t ↦ α * t - c * (t ^ β / β)
  let B : ℝ → ℝ := fun t ↦ α * logIntegral t - c * logIntegral (t ^ β)
  let D : ℝ → ℝ := fun t ↦ α - c * t ^ (β - 1)
  have hA (t : ℝ) (ht : t ∈ Set.Icc u x) : HasDerivAt A (D t) t := by
    have hp := Real.hasDerivAt_rpow_const (p := β) (Or.inl (by linarith [ht.1] : t ≠ 0))
    convert ((hasDerivAt_id' t).const_mul α).sub ((hp.div_const β).const_mul c) using 1
    simp [D, hβ.ne', mul_comm β]
  have hB (t : ℝ) (ht : t ∈ Set.Icc u x) : HasDerivAt B (D t / log t) t := by
    have ht₁ := hu.trans_le ht.1
    have ht₀ : 0 < t := by linarith
    have hp := Real.hasDerivAt_rpow_const (p := β) (Or.inl ht₀.ne')
    have hlog := TauCeti.Real.hasDerivAt_logIntegral (Real.one_lt_rpow ht₁ hβ)
    convert ((TauCeti.Real.hasDerivAt_logIntegral ht₁).const_mul α).sub
      ((hlog.comp t hp).const_mul c) using 1
    · rfl
    · rw [Real.log_rpow ht₀]
      dsimp only [D]
      field_simp [hβ.ne', (Real.log_pos ht₁).ne']
  refine abs_primeCountAP_sub_le_of_thetaAP q a hu hux
    (fun t ht ↦ (hA t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hA t (Set.Ioo_subset_Icc_self ht)) (fun t ht ↦ hB t (Set.Ioo_subset_Icc_self ht))
    fun t ht ↦ ?_
  have ht₁ := hu.trans_le ht.1
  have hgap := (psiAP_sub_thetaAP_le q a t).trans (psi_sub_theta_le ht₁.le)
  have hmono : 2 * sqrt t * log t ≤ 2 * sqrt x * log x := by
    gcongr <;> first | exact (Real.log_pos ht₁).le | exact ht.2
  calc
    |thetaAP q a t - A t| ≤ |psiAP q a t - A t| + (psiAP q a t - thetaAP q a t) := by
      have habs : |thetaAP q a t - psiAP q a t| = psiAP q a t - thetaAP q a t := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (thetaAP_le_psiAP q a t))]
      simpa only [habs, add_comm] using abs_sub_le (thetaAP q a t) (psiAP q a t) (A t)
    _ ≤ ε * A t + 2 * sqrt x * log x := add_le_add (h t ht) (hgap.trans hmono)

/-- The trivial bound `|π(x; q, a) - Li(x) / φ(q)| ≤ (1 + 1 / log 2) x` for `x ≥ 2`: both terms are
nonnegative, `π(x; q, a) ≤ x`, and `Li(x) ≤ (x - 2) / log 2`. -/
theorem abs_primeCountAP_sub_logIntegral_div_totient_le (q : ℕ) (a : ZMod q) {x : ℝ}
    (hx : 2 ≤ x) :
    |(primeCountAP q a x : ℝ) - logIntegral x / q.totient| ≤ (1 + 1 / log 2) * x := by
  have hl2 : 0 < log 2 := Real.log_pos one_lt_two
  have hLi₀ := TauCeti.Real.logIntegral_nonneg hx
  have hdiv : logIntegral x / q.totient ≤ logIntegral x := by
    rcases Nat.eq_zero_or_pos q.totient with h | h
    · simpa [h] using hLi₀
    · exact div_le_self hLi₀ (by exact_mod_cast h)
  have hLi : logIntegral x / q.totient ≤ x / log 2 :=
    hdiv.trans <| (TauCeti.Real.logIntegral_le_sub_div_log_two (by linarith)).trans
      (div_le_div_of_nonneg_right (by linarith) hl2.le)
  have hπ : (primeCountAP q a x : ℝ) ≤ x :=
    (Nat.cast_le.2 ((primeCountAP_le_primeCounting q a x).trans
      (Nat.primeCounting_le_self _))).trans (Nat.floor_le (by linarith))
  have h₀ : 0 ≤ logIntegral x / q.totient := by positivity
  have h₁ : (1 + 1 / log 2) * x = x + x / log 2 := by ring
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (primeCountAP q a x)]

private theorem mainTerms_at_lower_endpoint {q : ℕ} (u : ℝ) (hu : 4 ≤ u)
    {β w : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) 1) (hw : |w| ≤ 1) :
    let A := (u - w * (u ^ β / β)) / (q.totient : ℝ)
    let B := (logIntegral u - w * logIntegral (u ^ β)) / (q.totient : ℝ)
    A ≤ 3 * u / q.totient ∧ 0 ≤ B ∧ B ≤ 2 * u / log 2 := by
  intro A B
  have hu₁ : 1 < u := by linarith
  have hβ₀ : 0 < β := by linarith [hβ.1]
  have hus : 2 ≤ u ^ β := calc
    2 ≤ √u := Real.le_sqrt_of_sq_le (by norm_num; exact hu)
    _ = u ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow u
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hu₁.le hβ.1
  have hup : u ^ β ≤ u := by simpa using Real.rpow_le_rpow_of_exponent_le hu₁.le hβ.2
  have hpow : u ^ β / β ≤ 2 * u := (div_le_iff₀ hβ₀).mpr
    (hup.trans (by nlinarith only [hβ.1, show 0 ≤ u by linarith]))
  have hw' := abs_le.mp hw
  have hφ : 0 ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  have hdiv {b K : ℝ} (hK : 0 ≤ K) (h : b ≤ K) : b / q.totient ≤ K := by
    rcases hφ.eq_or_lt with h₀ | h₀
    · simpa [← h₀]
    · have hφ₁ : (1 : ℝ) ≤ q.totient := by exact_mod_cast (by exact_mod_cast h₀ : 0 < q.totient)
      exact (div_le_iff₀ h₀).mpr (h.trans (le_mul_of_one_le_right hK hφ₁))
  have hLi := TauCeti.Real.logIntegral_nonneg hus
  refine ⟨div_le_div_of_nonneg_right ?_ hφ, div_nonneg ?_ hφ, hdiv (by positivity) ?_⟩
  · linarith [mul_le_mul_of_nonneg_right (neg_le.mpr hw'.1) (by positivity : 0 ≤ u ^ β / β)]
  · exact (by positivity [sub_nonneg.mpr hβ.2, (Real.log_pos hu₁).le] :
      0 ≤ u * (min 1 ((1 - β) * log u) / 2) / log u).trans
      (TauCeti.Real.mul_min_one_le_logIntegral_sub_mul_logIntegral_rpow hu₁ hβ.2 hus hw'.2)
  · have hL₁ := TauCeti.Real.logIntegral_le_sub_div_log_two hu₁
    have hL₂ := (TauCeti.Real.logIntegral_le_sub_div_log_two (one_lt_two.trans_le hus)).trans
      (div_le_div_of_nonneg_right (sub_le_sub_right hup 2) (Real.log_pos one_lt_two).le)
    have hm : -w * logIntegral (u ^ β) ≤ logIntegral (u ^ β) :=
      mul_le_of_le_one_left hLi (neg_le.mpr hw'.1)
    rw [mul_div_assoc]
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_pos one_lt_two).le,
      sub_div u 2 (log 2)]

/-- Transfer a relative error `ε` for `ψ(t; q, a)` on `[√x, x]` to the prime count, for the main
term with an optional exceptional correction `w t^β / β`, `|w| ≤ 1`. The lower endpoint and the
higher prime powers cost `O((1 + ε / φ(q)) √x)`, so an error `ε` proportional to `φ(q)`, that is an
absolute error for `ψ`, still transfers uniformly in the modulus. -/
theorem abs_primeCountAP_sub_logIntegral_le_of_psiAP_on_sqrt
    {q : ℕ} (a : ZMod q) {x β w ε : ℝ} (hx : 4 ≤ √x)
    (hβ : β ∈ Set.Icc (1 / 2 : ℝ) 1) (hw : |w| ≤ 1) (hε : 0 ≤ ε)
    (hψ : ∀ t ∈ Set.Icc (√x) x, |psiAP q a t - (t - w * (t ^ β / β)) / q.totient| ≤
      ε * ((t - w * (t ^ β / β)) / q.totient)) :
    |(primeCountAP q a x : ℝ) - (logIntegral x - w * logIntegral (x ^ β)) / q.totient| ≤
      ε * ((logIntegral x - w * logIntegral (x ^ β)) / q.totient) +
        (9 + (2 + 6 * (ε / q.totient)) / log 2) * √x := by
  let A := fun t : ℝ ↦ (t - w * (t ^ β / β)) / (q.totient : ℝ)
  let B := fun t : ℝ ↦ (logIntegral t - w * logIntegral (t ^ β)) / (q.totient : ℝ)
  have hs : 1 < √x := by linarith
  have hx₀ : 0 < x := Real.sqrt_pos.mp (by linarith)
  have hsx : √x ≤ x := Real.sqrt_le_self_iff.mpr (.inr (by nlinarith [Real.sq_sqrt hx₀.le]))
  have hφ (t b : ℝ) : t / (q.totient : ℝ) - w / q.totient * b = (t - w * b) / q.totient := by
    ring
  have htransfer := abs_primeCountAP_sub_logIntegral_le_of_psiAP q a hs hsx
    (by linarith [hβ.1] : 0 < β) (α := (q.totient : ℝ)⁻¹) (c := w / q.totient)
    (by simpa only [inv_mul_eq_div, hφ] using hψ)
  simp only [inv_mul_eq_div, hφ] at htransfer
  obtain ⟨hA, hB₀, hB⟩ := mainTerms_at_lower_endpoint (q := q) (√x) hx hβ hw
  have hπ : (primeCountAP q a √x : ℝ) ≤ √x :=
    (Nat.cast_le.mpr (primeCountAP_le_primeCounting q a √x)).trans
      ((Nat.cast_le.mpr (Nat.primeCounting_le_self _)).trans (Nat.floor_le (Real.sqrt_nonneg x)))
  have hlog : log 2 ≤ log (√x) := Real.log_le_log two_pos (by linarith)
  have hlog₀ : 0 < log 2 := Real.log_pos one_lt_two
  have hb : (ε * A (√x)) / log (√x) ≤ (ε * (3 * √x / q.totient)) / log 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA hε) (hlog₀.le.trans hlog)).trans
      (div_le_div_of_nonneg_left (by positivity) hlog₀ hlog)
  have hp : (2 * √x * log x) / log (√x) = 4 * √x := by
    rw [Real.log_sqrt hx₀.le]
    field_simp [ne_of_gt (Real.log_pos (hs.trans_le hsx))]
    ring
  have hBu : 0 ≤ B (√x) := hB₀
  have he : |(primeCountAP q a √x : ℝ) - B (√x)| ≤ (primeCountAP q a √x : ℝ) + B (√x) := by
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (primeCountAP q a √x)), abs_of_nonneg hBu]
      using abs_sub (primeCountAP q a √x : ℝ) (B (√x))
  have hdiff : ε * (B x - B (√x)) ≤ ε * B x := by gcongr; exact sub_le_self _ hB₀
  calc
    _ ≤ (√x + 2 * √x / log 2) + ε * B x + 2 * ((ε * (3 * √x / q.totient)) / log 2 + 4 * √x) := by
      refine htransfer.trans ?_
      rw [mul_div_assoc, add_div, hp]
      dsimp only [A, B] at *
      linarith only [he, hB, hπ, hb, hdiff]
    _ = _ := by ring

/-- Transfer an error `|ψ(t; q, a) - t / φ(q)| ≤ E t` on `[√x, x]` to the prime count: for
`x ≥ 2`, `|π(x; q, a) - Li(x) / φ(q)| ≤ E x / log 2 + (9 + (2 + 6 E) / log 2) √x`. The terms in
`√x` bound the primes up to `√x`, the boundary terms of the partial summation and the higher
prime powers. The coefficient `E` is absolute rather than relative to `1 / φ(q)`, so the bound
has no factor `φ(q)` and stays uniform in the modulus. -/
theorem abs_primeCountAP_sub_logIntegral_div_totient_le_of_abs_psiAP_sub_le (q : ℕ) [NeZero q]
    (a : ZMod q) {x E : ℝ} (hx : 2 ≤ x)
    (h : ∀ t ∈ Set.Icc (sqrt x) x, |psiAP q a t - t / q.totient| ≤ E * t) :
    |(primeCountAP q a x : ℝ) - logIntegral x / q.totient| ≤
      E * x / log 2 + (9 + (2 + 6 * E) / log 2) * sqrt x := by
  have hx₀ : 0 < x := by linarith
  have hl2 : 0 < log 2 := Real.log_pos one_lt_two
  have hsx : sqrt x ≤ x := Real.sqrt_le_self_iff.2 (.inr (by linarith))
  have hE : 0 ≤ E := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h x ⟨hsx, le_rfl⟩)) hx₀
  rcases lt_or_ge (sqrt x) 4 with hx₄ | hx₄
  · -- Below `16`, `x ≤ 4 √x` and the trivial bound suffices.
    have hx₂ : x ≤ 4 * sqrt x := by nlinarith [Real.sq_sqrt hx₀.le, Real.sqrt_nonneg x]
    have h₂ : 2 / log 2 ≤ 5 := by rw [div_le_iff₀ hl2]; linarith [Real.log_two_gt_d9]
    calc
      _ ≤ (1 + 1 / log 2) * (4 * sqrt x) :=
        (abs_primeCountAP_sub_logIntegral_div_totient_le q a hx).trans (by gcongr)
      _ = (4 + 2 / log 2 + 2 / log 2) * sqrt x := by ring
      _ ≤ (9 + (2 + 6 * E) / log 2) * sqrt x := by
        gcongr ?_ * _
        rw [add_div]
        linarith [(by positivity : 0 ≤ 6 * E / log 2)]
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  have hT := abs_primeCountAP_sub_logIntegral_le_of_psiAP_on_sqrt a hx₄ (β := 1) (w := 0)
    (ε := E * q.totient) (by norm_num) (by simp) (by positivity) fun t ht ↦ by
      rw [zero_mul, sub_zero, mul_assoc, mul_div_cancel₀ _ hφ]
      exact h t ht
  simp only [zero_mul, sub_zero, mul_div_cancel_right₀ _ hφ] at hT
  rw [mul_assoc, mul_div_cancel₀ _ hφ] at hT
  refine hT.trans (add_le_add_left ?_ _)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((TauCeti.Real.logIntegral_le_sub_div_log_two (by linarith)).trans
    (div_le_div_of_nonneg_right (by linarith) hl2.le)) hE

end Chebyshev
