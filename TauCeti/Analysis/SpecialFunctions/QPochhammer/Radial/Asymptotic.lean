/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Algebra.Ring.CyclicDilog.Basic
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
import TauCeti.Analysis.Complex.RootsOfUnity.SlitPlane
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Image
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Distribution
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Radial.Expansion
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Radial.Remainder

/-!
# Radial asymptotics of the infinite q-Pochhammer product at a root of unity

Let `ζ` be a primitive `n`-th root of unity and let `q = ζ exp (-ε / n)` tend radially to `ζ` as
`ε → 0⁺`. For `x ^ n ∉ [1, ∞)`,

`(x; q)_∞ ^ (-n) = D_ζ(x) (1 - x ^ n) ^ (-n / 2) exp (Li₂(x ^ n) / ε) (1 + O(ε))`,

uniformly for `x` in compact sets. Here `D_ζ(x) = ∏_{k < n} (1 - ζ ^ k x) ^ k` is the cyclic
dilogarithm `TauCeti.cyclicDilog`, `Li₂` is the principal dilogarithm `TauCeti.Polylog.polylog 2`,
and the half power is the principal one, `exp (-(n / 2) Log (1 - x ^ n))`. This is how the cyclic
dilogarithm arises from the Pochhammer products in the Kashaev–Mangazeev–Stroganov identity and in
the asymptotics of Nahm sums at roots of unity.

The proof exponentiates the expansion of `log (q w exp (-ν ε / n); q)_∞` in
`TauCeti.exists_norm_logQPochhammerInf_radial_sub_sum_le`, truncated after `r = 1`, at `w = ζ⁻¹ x`
and `ν = -1`. This expands the logarithm of `(x; q)_∞` as

`∑_{r < n} (-Li₂(ζ ^ r x) / ε + (1 / 2 - r / n) Log (1 - ζ ^ r x)) + O(ε)`.

The terms `r / n` give the factors `(1 - ζ ^ r x) ^ r` of `D_ζ(x)`, and the distribution relations
of `Li₁` and `Li₂` give the other two factors.

## Main results

* `TauCeti.exists_tprod_one_sub_exp_neg_mul_eq`: the asymptotics of `(exp (-ε a) w; exp (-ε))_∞`
  for `0 ≤ a ≤ 1`, with an error in the exponent that is `O(ε)` uniformly for `w` in a compact
  subset of `ℂ ∖ [1, ∞)`.
* `IsPrimitiveRoot.exists_tprod_one_sub_mul_pow_zpow_neg_eq`: the asymptotics at a primitive `n`-th
  root of unity, with the same uniform error.
* `IsPrimitiveRoot.tendstoUniformlyOn_tprod_one_sub_mul_pow_zpow_neg`,
  `IsPrimitiveRoot.tendsto_tprod_one_sub_mul_pow_zpow_neg`: the resulting limits as `ε → 0⁺`,
  uniformly on compact sets and at a single point.
* `TauCeti.cyclicDilog_eq_exp_sum_log`: where `D_ζ(x) ≠ 0`, it is the exponential of
  `∑_{r < n} r Log (1 - ζ ^ r x)`.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238; arXiv:1812.07690, Lemma 2.1, equation (4), §4.1 and Appendix A, equation (57).
-/

public section

open Filter Finset Set
open scoped Topology

namespace TauCeti

open Polylog

variable {K : Set ℂ} {w : ℂ} {ε : ℝ}

/-- **Asymptotics of the infinite q-Pochhammer product as `q → 1`.** For `0 ≤ a ≤ 1`,
`(exp (-ε a) w; exp (-ε))_∞ = exp (-Li₂(w) / ε + (1 / 2 - a) Log (1 - w) + O(ε))`, where the
constant in `O(ε)` is uniform in `a` and in `w` in a compact subset of `ℂ ∖ [1, ∞)`. -/
theorem exists_tprod_one_sub_exp_neg_mul_eq (hK : IsCompact K)
    (hKΩ : K ⊆ {z : ℂ | 1 - z ∈ Complex.slitPlane}) :
    ∃ C, ∀ w ∈ K, ∀ a ∈ Icc (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∃ R : ℂ, ‖R‖ ≤ C * ε ∧
      ∏' k : ℕ, (1 - (Real.exp (-ε * a) : ℂ) * w * (Real.exp (-ε) : ℂ) ^ k) =
        Complex.exp (-(polylog 2 w / ε) + (1 / 2 - a) * Complex.log (1 - w) + R) := by
  -- The arguments `exp (-ε t a) w` stay in a compact subset of the cut plane.
  obtain ⟨C, hC₀, hC⟩ := exists_norm_logQPochhammerInf_exp_neg_mul_sub_sum_le
    (K := (fun p : ℝ × ℂ ↦ (p.1 : ℂ) * p.2) '' (Icc (0 : ℝ) 1 ×ˢ K))
    ((isCompact_Icc.prod hK).image (by fun_prop)) (by
      rintro _ ⟨p, hp, rfl⟩
      exact Complex.one_sub_ofReal_mul_mem_slitPlane (hKΩ hp.2) hp.1) 1
  refine ⟨C * 4, fun w hw a ha ε hε ↦ ?_⟩
  have hexp (x : ℝ) : (Real.exp (-ε * x) : ℂ) = Complex.exp (-(ε * x)) := by
    push_cast
    ring_nf
  have h := hC ε hε a w fun t ht ↦
    ⟨(_, w), ⟨Real.exp_neg_mul_mem_Icc hε.le (mul_nonneg ht.1 ha.1), hw⟩,
      congrArg (· * w) ((hexp _).trans (by push_cast; ring_nf))⟩
  have ha' : (1 + ‖(a : ℂ)‖) ^ 2 ≤ 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha.1]
    nlinarith [ha.1, ha.2]
  refine ⟨_, (h.trans (mul_le_mul_of_nonneg_left ha' (by positivity))).trans_eq (by ring), ?_⟩
  have hq : ‖(Real.exp (-ε) : ℂ)‖ < 1 := by
    simpa using Complex.norm_mul_exp_neg_lt_one norm_one.le hε
  rw [hexp, ← exp_logQPochhammerInf hq fun k hk ↦ ?_]
  · congr 1
    simp [sum_range_succ, polylog_one, Polynomial.bernoulli_one]
    ring
  · have hk' : Complex.exp (-(ε * a)) * w * (Real.exp (-ε) : ℂ) ^ k =
        (Real.exp (-ε * (a + k)) : ℂ) * w := by
      rw [← Complex.ofReal_pow, ← Real.exp_natCast_mul, mul_right_comm, ← hexp,
        ← Complex.ofReal_mul, ← Real.exp_add]
      ring_nf
    refine Complex.slitPlane_ne_zero (Complex.one_sub_ofReal_mul_mem_slitPlane (hKΩ hw)
      (Real.exp_neg_mul_mem_Icc hε.le (add_nonneg ha.1 k.cast_nonneg))) ?_
    rw [← hk', hk, sub_self]

/-! ### Roots of unity -/

variable {n : ℕ} {ζ x : ℂ}

/-- Where it does not vanish, the cyclic dilogarithm is the exponential of a sum of principal
logarithms: `D_ζ(x) = exp (∑ r ∈ range n, r * Log (1 - ζ ^ r * x))`. -/
theorem cyclicDilog_eq_exp_sum_log (h : cyclicDilog n ζ x ≠ 0) :
    cyclicDilog n ζ x = Complex.exp (∑ r ∈ range n, r * Complex.log (1 - ζ ^ r * x)) := by
  rw [cyclicDilog_eq_prod, prod_ne_zero_iff] at h
  rw [cyclicDilog_eq_prod, Complex.exp_sum]
  refine prod_congr rfl fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rw [Complex.exp_natCast_mul, Complex.exp_log ((pow_ne_zero_iff hr0).1 (h r hr))]

/-- The leading term of the radial asymptotics, times `exp R`, as a single exponential. -/
private theorem cyclicDilog_mul_cpow_mul_exp_mul_exp_eq
    (hD : cyclicDilog n ζ x ≠ 0) (hxn : 1 - x ^ n ≠ 0) (P R : ℂ) :
    cyclicDilog n ζ x * (1 - x ^ n) ^ (-(n / 2) : ℂ) * Complex.exp P * Complex.exp R =
      Complex.exp (∑ r ∈ range n, r * Complex.log (1 - ζ ^ r * x) +
        Complex.log (1 - x ^ n) * -(n / 2) + P + R) := by
  simp only [Complex.exp_add, cyclicDilog_eq_exp_sum_log hD, Complex.cpow_def_of_ne_zero hxn]

private theorem pow_succ_mul_inv_mul (hζ : ζ ≠ 0) (r : ℕ) :
    ζ ^ (r + 1) * (ζ⁻¹ * x) = ζ ^ r * x := by
  rw [pow_succ, mul_assoc, mul_inv_cancel_left₀ hζ]

private theorem radial_base_eq (hζ : ζ ≠ 0) (ε : ℝ) :
    ζ * (Real.exp (-(ε / n)) : ℂ) * (ζ⁻¹ * x) * Complex.exp (-(-1 * ε / n)) = x := by
  rw [Complex.ofReal_exp, mul_right_comm, mul_assoc ζ, ← Complex.exp_add]
  push_cast
  rw [show -((ε : ℂ) / n) + -(-1 * ε / n) = 0 by ring, Complex.exp_zero, mul_one,
    mul_inv_cancel_left₀ hζ]

/-- For `x ^ n ∉ [1, ∞)` no factor of `(x; ζ exp (-ε / n))_∞` vanishes, so the product is the
exponential of its logarithm by factors. -/
private theorem tprod_radial_eq_exp (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0)
    (hx : 1 - x ^ n ∈ Complex.slitPlane) (hε : 0 < ε) :
    ∏' k : ℕ, (1 - x * (ζ * (Real.exp (-(ε / n)) : ℂ)) ^ k) =
      Complex.exp (logQPochhammerInf x (ζ * Real.exp (-(ε / n)))) := by
  refine (exp_logQPochhammerInf (Complex.norm_mul_exp_neg_lt_one
    (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hn).le (show 0 < ε / n by positivity))
      fun k hk ↦ ?_).symm
  refine Complex.slitPlane_ne_zero (Complex.one_sub_ofReal_mul_mem_slitPlane hx
    (Real.exp_neg_mul_mem_Icc hε.le k.cast_nonneg)) ?_
  have hqn : (ζ * (Real.exp (-(ε / n)) : ℂ)) ^ n = Real.exp (-ε) := by
    rw [mul_pow, hζ.pow_eq_one, one_mul, ← Complex.ofReal_pow, ← Real.exp_natCast_mul]
    field_simp
  rw [mul_comm (-ε), Real.exp_natCast_mul, Complex.ofReal_pow, ← hqn, pow_right_comm, ← mul_pow,
    mul_comm _ x, hk, one_pow, sub_self]

/-- The terms with `r ≤ 1` of `exists_norm_logQPochhammerInf_radial_sub_sum_le` for `w = ζ⁻¹ x` and
`ν = -1`. -/
private theorem sum_radial_eq (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0) (hx : 1 - x ^ n ≠ 0) :
    ∑ a ∈ range n, ∑ r ∈ range (1 + 1), (-ε : ℂ) ^ (r - 1 : ℤ) / r.factorial *
        Polynomial.aeval ((a + 1 + -1 : ℂ) / n) (Polynomial.bernoulli r) *
          polylog (2 - r) (ζ ^ (a + 1) * (ζ⁻¹ * x)) =
      -(∑ r ∈ range n, polylog 2 (ζ ^ r * x)) / ε + Complex.log (1 - x ^ n) / 2 -
        (∑ r ∈ range n, r * Complex.log (1 - ζ ^ r * x)) / n := by
  have hlog : Complex.log (1 - x ^ n) = ∑ r ∈ range n, Complex.log (1 - ζ ^ r * x) := by
    simpa using polylog_distribution_of_isPrimitiveRoot 1 hζ hn (.inl (sub_ne_zero.mp hx).symm)
  rw [hlog, neg_div, sum_div, sum_div, sum_div, ← sum_neg_distrib, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  simp [sum_range_succ, pow_succ_mul_inv_mul (hζ.ne_zero hn), polylog_one,
    Polynomial.bernoulli_one]
  ring

/-- **Radial asymptotics of the infinite q-Pochhammer product at a root of unity.** Let `ζ` be a
primitive `n`-th root of unity and `q = ζ exp (-ε / n)`. Then
`(x; q)_∞ ^ (-n) = D_ζ(x) (1 - x ^ n) ^ (-n / 2) exp (Li₂(x ^ n) / ε) exp (O(ε))`, where the
constant in `O(ε)` is uniform for `x` in a compact set on which `x ^ n ∉ [1, ∞)`. -/
theorem _root_.IsPrimitiveRoot.exists_tprod_one_sub_mul_pow_zpow_neg_eq
    (hζ : IsPrimitiveRoot ζ n) (hK : IsCompact K)
    (hKΩ : K ⊆ {x : ℂ | 1 - x ^ n ∈ Complex.slitPlane}) :
    ∃ C, ∀ x ∈ K, ∀ ε > (0 : ℝ), ∃ R : ℂ, ‖R‖ ≤ C * ε ∧
      (∏' k : ℕ, (1 - x * (ζ * (Real.exp (-(ε / n)) : ℂ)) ^ k)) ^ (-n : ℤ) =
        cyclicDilog n ζ x * (1 - x ^ n) ^ (-(n / 2) : ℂ) * Complex.exp (polylog 2 (x ^ n) / ε) *
          Complex.exp R := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, fun x hx ↦ absurd (hKΩ hx) (by simp)⟩
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hslit (x) (hx : x ∈ K) :=
    (hζ.one_sub_pow_mem_slitPlane_iff (Nat.pos_of_ne_zero hn)).1 (hKΩ hx)
  -- The arguments `exp (-ε t r / n) ζ ^ r x` stay in a compact subset of the cut plane.
  obtain ⟨C, -, hC⟩ := exists_norm_logQPochhammerInf_radial_sub_sum_le hn
    (K := (fun p : ℝ × ℂ ↦ (p.1 : ℂ) * p.2) ''
      (Icc (0 : ℝ) 1 ×ˢ ⋃ r ∈ range n, (fun x ↦ ζ ^ r * x) '' K))
    ((isCompact_Icc.prod ((range n).isCompact_biUnion fun r _ ↦
      hK.image (by fun_prop))).image (by fun_prop)) (by
      rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      obtain ⟨r, hr, x, hx, rfl⟩ := Set.mem_iUnion₂.1 hy
      exact Complex.one_sub_ofReal_mul_mem_slitPlane (hslit x hx r hr) ht) 1
  refine ⟨n * (C * 4), fun x hx ε hε ↦ ?_⟩
  have hζ₀ : ζ ≠ 0 := hζ.ne_zero hn
  -- The product `(x; q)_∞` is `(q w exp (-ν ε / n); q)_∞` with `w = ζ⁻¹ x` and `ν = -1`.
  have h := hC ζ hζ.pow_eq_one ε hε (ζ⁻¹ * x) (-1) fun r hr t ht ↦
    ⟨(Real.exp (-ε * (t * (r / n))), ζ ^ r * x), ⟨Real.exp_neg_mul_mem_Icc hε.le
      (mul_nonneg ht.1 (by positivity)), Set.mem_biUnion (Finset.mem_range.2 hr) ⟨x, hx, rfl⟩⟩, by
        simp only [pow_succ_mul_inv_mul hζ₀]
        push_cast
        ring_nf⟩
  rw [radial_base_eq hζ₀, sum_radial_eq hζ hn (Complex.slitPlane_ne_zero (hKΩ hx))] at h
  have hxn := Complex.slitPlane_ne_zero (hKΩ hx)
  have hdil : polylog 2 (x ^ n) = n * ∑ r ∈ range n, polylog 2 (ζ ^ r * x) := by
    simpa using polylog_distribution_of_isPrimitiveRoot 2 hζ hn (.inr le_rfl)
  refine ⟨-(n * (logQPochhammerInf x (ζ * Real.exp (-(ε / n))) -
    (-(∑ r ∈ range n, polylog 2 (ζ ^ r * x)) / ε + Complex.log (1 - x ^ n) / 2 -
      (∑ r ∈ range n, r * Complex.log (1 - ζ ^ r * x)) / n))), ?_, ?_⟩
  · rw [norm_neg, norm_mul, Complex.norm_natCast, mul_assoc (n : ℝ)]
    refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) n.cast_nonneg
    norm_num
    ring
  · rw [tprod_radial_eq_exp hζ hn (hKΩ hx) hε, ← Complex.exp_intCast_mul,
      cyclicDilog_mul_cpow_mul_exp_mul_exp_eq
      (cyclicDilog_ne_zero hζ.pow_eq_one (sub_ne_zero.1 hxn).symm) hxn, hdil]
    congr 1
    push_cast
    generalize logQPochhammerInf x _ = L
    generalize ∑ r ∈ range n, (r : ℂ) * Complex.log (1 - ζ ^ r * x) = D
    generalize ∑ r ∈ range n, polylog 2 (ζ ^ r * x) = P
    field_simp
    ring

private theorem cyclicDilog_mul_cpow_ne_zero (hζ : ζ ^ n = 1) (hx : 1 - x ^ n ≠ 0) :
    cyclicDilog n ζ x * (1 - x ^ n) ^ (-(n / 2) : ℂ) ≠ 0 :=
  mul_ne_zero (cyclicDilog_ne_zero hζ (sub_ne_zero.1 hx).symm)
    (by simp [Complex.cpow_eq_zero_iff, hx])

/-- On a compact set on which `x ^ n ∉ [1, ∞)`, the quotient of `(x; ζ exp (-ε / n))_∞ ^ (-n)` by
its leading term `D_ζ(x) (1 - x ^ n) ^ (-n / 2) exp (Li₂(x ^ n) / ε)` tends uniformly to `1` as
`ε → 0⁺`. -/
theorem _root_.IsPrimitiveRoot.tendstoUniformlyOn_tprod_one_sub_mul_pow_zpow_neg
    (hζ : IsPrimitiveRoot ζ n) (hK : IsCompact K)
    (hKΩ : K ⊆ {x : ℂ | 1 - x ^ n ∈ Complex.slitPlane}) :
    TendstoUniformlyOn (fun (ε : ℝ) (x : ℂ) ↦
      (∏' k : ℕ, (1 - x * (ζ * (Real.exp (-(ε / n)) : ℂ)) ^ k)) ^ (-n : ℤ) /
        (cyclicDilog n ζ x * (1 - x ^ n) ^ (-(n / 2) : ℂ) *
          Complex.exp (polylog 2 (x ^ n) / ε)))
      (fun _ ↦ 1) (𝓝[>] 0) K := by
  obtain ⟨C, hC⟩ := hζ.exists_tprod_one_sub_mul_pow_zpow_neg_eq hK hKΩ
  have hlim : Tendsto (fun ε : ℝ ↦ C * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul C).mono_left nhdsWithin_le_nhds
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin, hlim.eventually_lt_const (half_pos hδ),
    hlim.eventually_le_const one_pos] with ε hε h1 h2 x hx
  obtain ⟨R, hR, h⟩ := hC x hx ε hε
  rw [h, mul_div_cancel_left₀ _ (mul_ne_zero (cyclicDilog_mul_cpow_ne_zero hζ.pow_eq_one
    (Complex.slitPlane_ne_zero (hKΩ hx))) (Complex.exp_ne_zero _)), dist_comm, dist_eq_norm]
  linarith [Complex.norm_exp_sub_one_le (hR.trans h2)]

/-- For a primitive `n`-th root of unity `ζ` and `x ^ n ∉ [1, ∞)`,
`(x; ζ exp (-ε / n))_∞ ^ (-n) / exp (Li₂(x ^ n) / ε)` tends to `D_ζ(x) (1 - x ^ n) ^ (-n / 2)` as
`ε → 0⁺`. -/
theorem _root_.IsPrimitiveRoot.tendsto_tprod_one_sub_mul_pow_zpow_neg
    (hζ : IsPrimitiveRoot ζ n) (hx : 1 - x ^ n ∈ Complex.slitPlane) :
    Tendsto (fun ε : ℝ ↦
      (∏' k : ℕ, (1 - x * (ζ * (Real.exp (-(ε / n)) : ℂ)) ^ k)) ^ (-n : ℤ) /
        Complex.exp (polylog 2 (x ^ n) / ε))
      (𝓝[>] 0) (𝓝 (cyclicDilog n ζ x * (1 - x ^ n) ^ (-(n / 2) : ℂ))) := by
  have h := ((hζ.tendstoUniformlyOn_tprod_one_sub_mul_pow_zpow_neg isCompact_singleton
    (by simpa using hx)).tendsto_at (Set.mem_singleton x)).const_mul
      (cyclicDilog n ζ x * (1 - x ^ n) ^ (-(n / 2) : ℂ))
  rw [mul_one] at h
  refine h.congr fun ε ↦ ?_
  rw [mul_div_assoc', mul_div_mul_left _ _ (cyclicDilog_mul_cpow_ne_zero hζ.pow_eq_one
    (Complex.slitPlane_ne_zero hx))]

end TauCeti
