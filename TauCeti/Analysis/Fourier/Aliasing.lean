/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.ZMod

/-!
# Aliasing of equispaced samples

For a function `f : ℝ → ℂ` and `N ≥ 1`, the trapezoidal approximation of the `k`-th Fourier
coefficient of `f` on `[0, 2π]` from the `N` equispaced samples `f (2πj/N)`, `j < N`, is
`sampleDFT N f k = N⁻¹ ∑_{j < N} f (2πj/N) w_N^{jk}` with `w_N = exp (-2πi/N)`, written with
Mathlib's discrete Fourier transform `ZMod.dft`.

If `f` is continuous on `[0, 2π]` with absolutely summable Fourier coefficients `cₙ`, then
`sampleDFT N f k` is the sum of the aliases `c_{k + lN}` over `l ∈ ℤ`, and so it differs from
`c_k` by at most `∑_{l ≠ 0} ‖c_{k + lN}‖`. No periodicity is assumed: such a function is the sum
of its Fourier series on all of `[0, 2π]`. For band-limited data, with `cₙ = 0` for `2|n| ≥ N`,
there is no aliasing: `sampleDFT N f k = c_k` for `2|k| < N`.

## Main definitions

* `TauCeti.sampleDFT N f k`: the trapezoidal value `N⁻¹ ∑_{j < N} f (2πj/N) w_N^{jk}`. It is
  linear in `f` and `N`-periodic in `k`.

## Main results

* `TauCeti.norm_sub_le_tsum_aliases`: the tail estimate shared by sample and translate aliasing.
* `TauCeti.hasSum_sampleDFT_and_norm_sub_le`: the aliasing formula and its error bound.
* `TauCeti.sampleDFT_eq_of_band`: no aliasing for band-limited data.
* `TauCeti.tsum_norm_alias_le_geometric`: for `0 ≤ k < N` and a one-sided sequence `c` with
  `‖c n‖ ≤ M * q ^ n`, `0 ≤ q < 1`, the alias tail `∑_{l ≠ 0} ‖c (k + l * N)‖`, the sum of the
  norms of `c (k + l * N)` over the nonzero offsets `l : ℤ`, is at most
  `M * q ^ (k + N) / (1 - q ^ N)`.

## References

* G. Plonka, D. Potts, G. Steidl and M. Tasche, *Numerical Fourier Analysis*, Birkhäuser, 2018,
  §3.1, Theorem 3.3 and Corollary 3.4, pp. 111–112.
* C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods: Fundamentals in
  Single Domains*, Springer, 2006, (2.1.36), p. 50.
* Adapted from `fourierCoeffOn_aliasing` and its helpers in
  `NASC/DiscreteFourier/SamplingAndTransforms.lean` of https://github.com/bjbraams/lean-NASC,
  stated there for periodic `f`.
-/

public section

open Complex Real

namespace TauCeti

/-- The **trapezoidal value** `N⁻¹ ∑_{j < N} f (2πj/N) w_N^{jk}`, `w_N = exp (-2πi/N)`, of the
`k`-th Fourier coefficient of `f` on `[0, 2π]`, written with `ZMod.dft` of the samples. -/
noncomputable def sampleDFT (N : ℕ) [NeZero N] (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  (N : ℂ)⁻¹ * ZMod.dft (fun j : ZMod N ↦ f (2 * π * j.val / N)) (k : ZMod N)

/-- The defining formula of `sampleDFT`. -/
theorem sampleDFT_def (N : ℕ) [NeZero N] (f : ℝ → ℂ) (k : ℤ) :
    sampleDFT N f k = (N : ℂ)⁻¹ * ZMod.dft (fun j : ZMod N ↦ f (2 * π * j.val / N)) (k : ZMod N) :=
  (rfl)

/-- The trapezoidal value of the zero function vanishes. -/
@[simp]
theorem sampleDFT_zero (N : ℕ) [NeZero N] (k : ℤ) : sampleDFT N 0 k = 0 := by
  simp [sampleDFT_def, ← Pi.zero_def]

/-- The trapezoidal value is additive in the sampled function. -/
theorem sampleDFT_add (N : ℕ) [NeZero N] (f g : ℝ → ℂ) (k : ℤ) :
    sampleDFT N (f + g) k = sampleDFT N f k + sampleDFT N g k := by
  -- the samples of `f + g` are the sum of the samples, by definition of `+` on functions
  have h : (fun j : ZMod N ↦ (f + g) (2 * π * j.val / N)) =
      (fun j : ZMod N ↦ f (2 * π * j.val / N)) + fun j : ZMod N ↦ g (2 * π * j.val / N) := rfl
  rw [sampleDFT_def, sampleDFT_def, sampleDFT_def, h, map_add, Pi.add_apply, mul_add]

/-- The trapezoidal value is homogeneous in the sampled function. -/
theorem sampleDFT_smul (N : ℕ) [NeZero N] (c : ℂ) (f : ℝ → ℂ) (k : ℤ) :
    sampleDFT N (c • f) k = c * sampleDFT N f k := by
  -- the samples of `c • f` are `c` times the samples, by definition of `•` on functions
  have h : (fun j : ZMod N ↦ (c • f) (2 * π * j.val / N)) =
      c • fun j : ZMod N ↦ f (2 * π * j.val / N) := rfl
  rw [sampleDFT_def, sampleDFT_def, h, map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- The trapezoidal value is `N`-periodic in the frequency. -/
theorem sampleDFT_add_mul_natCast (N : ℕ) [NeZero N] (f : ℝ → ℂ) (k m : ℤ) :
    sampleDFT N f (k + m * N) = sampleDFT N f k := by
  simp [sampleDFT_def]

/-- With one sample, the trapezoidal value is `f 0` for every `k`. -/
@[simp]
theorem sampleDFT_one (f : ℝ → ℂ) (k : ℤ) : sampleDFT 1 f k = f 0 := by
  rw [sampleDFT_def, ZMod.dft_apply, Fintype.sum_subsingleton _ 0]
  simp

/-- For an alias series whose term norms are `c (k + r * N)`, the distance from its sum to
its zeroth term is bounded by the sum of the remaining coefficient norms. -/
theorem norm_sub_le_tsum_aliases {E : Type*} [SeminormedAddCommGroup E] {N : ℕ} [NeZero N]
    (k : ℤ) {c : ℤ → ℝ} (hs : Summable c) {g : ℤ → E} {s : E} (h : HasSum g s)
    (hnorm : ∀ r, ‖g r‖ = c (k + r * N)) :
    ‖s - g 0‖ ≤ ∑' r : ℤ, if r = 0 then 0 else c (k + r * N) := by
  have hinj : Function.Injective fun r : ℤ ↦ k + r * N := fun r t hrt ↦ by
    simpa [NeZero.ne N] using hrt
  have ht := (hasSum_ite_sub_hasSum (hs.comp_injective hinj).hasSum 0).summable
  exact (hasSum_ite_sub_hasSum h 0).norm_le_of_bounded ht.hasSum
    (fun r ↦ by split_ifs <;> simp [hnorm])

/-- **Aliasing.** If `f` is continuous on `[0, 2π]` with absolutely summable Fourier coefficients
`cₙ` on `[0, 2π]`, then the trapezoidal value `sampleDFT N f k` is the sum of the aliases
`c_{k + lN}` over `l ∈ ℤ`, and its distance to `c_k` is at most `∑_{l ≠ 0} ‖c_{k + lN}‖`. -/
theorem hasSum_sampleDFT_and_norm_sub_le {N : ℕ} [NeZero N] (f : ℝ → ℂ)
    (hf : ContinuousOn f (Set.Icc 0 (2 * π)))
    (hs : Summable fun n ↦ ‖AddCircle.fourierCoeffOn Real.two_pi_pos f n‖) (k : ℤ) :
    HasSum (fun l : ℤ ↦ AddCircle.fourierCoeffOn Real.two_pi_pos f (k + l * N))
        (sampleDFT N f k) ∧
      ‖sampleDFT N f k - AddCircle.fourierCoeffOn Real.two_pi_pos f k‖ ≤
        ∑' l : ℤ, if l = 0 then 0 else
          ‖AddCircle.fourierCoeffOn Real.two_pi_pos f (k + l * N)‖ := by
  set c := AddCircle.fourierCoeffOn Real.two_pi_pos f
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_neZero N)
  -- the series at each node
  have hnode (j : ZMod N) : HasSum (fun l : ℤ ↦ ZMod.stdAddChar (j * (l : ZMod N)) * c l)
      (f (2 * π * j.val / N)) := by
    have hx : 2 * π * j.val / N ∈ Set.Icc 0 (2 * π) := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hN]
      gcongr
      exact_mod_cast (ZMod.val_lt j).le
    have hmode (l : ℤ) : AddCircle.fourier l ((2 * π * j.val / N : ℝ) : AddCircle (2 * π - 0)) =
        ZMod.stdAddChar (j * (l : ZMod N)) := by
      -- the node `2πj/N` written as `(2π - 0) * j.val / N`, the period of the interval
      rw [show (2 * π * j.val / N : ℝ) = (2 * π - 0) * j.val / N by rw [sub_zero]]
      exact ZMod.fourier_mul_val_div_eq_stdAddChar (by simp [pi_ne_zero]) j l
    have h := hasSum_fourier_smul_fourierCoeffOn Real.two_pi_pos hf hs hx
    simp only [hmode, smul_eq_mul] at h
    exact h
  have hsum : HasSum (fun l : ℤ ↦ if ((l - k : ℤ) : ZMod N) = 0 then c l else 0)
      (sampleDFT N f k) := by
    have h := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦
      ((hnode j).mul_left (ZMod.stdAddChar (-(j * (k : ZMod N))))).mul_left (N : ℂ)⁻¹
    simp_rw [ZMod.sum_inv_mul_stdAddChar_mul] at h
    simpa [sampleDFT_def, ZMod.dft_apply, Finset.mul_sum] using h
  have hinj : Function.Injective fun l : ℤ ↦ k + l * N := fun l m hlm ↦ by
    simpa [NeZero.ne N] using hlm
  have halias : HasSum (fun l : ℤ ↦ c (k + l * N)) (sampleDFT N f k) := by
    refine (hinj.hasSum_iff fun l hl ↦ ?_).2 hsum |>.congr_fun fun l ↦ by simp
    refine ite_eq_right_iff.2 fun h0 ↦ ?_
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 h0
    exact (hl ⟨m, by simp only; linarith⟩).elim
  refine ⟨halias, ?_⟩
  simpa only [zero_mul, add_zero] using
    norm_sub_le_tsum_aliases (N := N) k hs halias (fun _ ↦ rfl)

/-- **No aliasing for band-limited data.** If `f` is continuous on `[0, 2π]` and its Fourier
coefficients on `[0, 2π]` vanish for `2|n| ≥ N`, then the trapezoidal value `sampleDFT N f k` is
the coefficient `c_k` for every `k` with `2|k| < N`. -/
theorem sampleDFT_eq_of_band {N : ℕ} [NeZero N] (f : ℝ → ℂ)
    (hf : ContinuousOn f (Set.Icc 0 (2 * π)))
    (hband : ∀ n : ℤ, (N : ℤ) ≤ 2 * |n| → AddCircle.fourierCoeffOn Real.two_pi_pos f n = 0)
    (k : ℤ) (hk : 2 * |k| < N) :
    sampleDFT N f k = AddCircle.fourierCoeffOn Real.two_pi_pos f k := by
  have hs : Summable fun n ↦ ‖AddCircle.fourierCoeffOn Real.two_pi_pos f n‖ := by
    refine summable_of_ne_finset_zero (s := Finset.Ioo (-(N : ℤ)) N) fun n hn ↦ ?_
    rw [hband n, norm_zero]
    rw [Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hn
    have h1 := neg_abs_le n
    have h2 := le_abs_self n
    omega
  have hzero (l : ℤ) (hl : l ≠ 0) :
      AddCircle.fourierCoeffOn Real.two_pi_pos f (k + l * N) = 0 := by
    apply hband
    have h1 : (N : ℤ) ≤ |l * N| := by
      rw [abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hl)
    have h2 : |l * (N : ℤ)| ≤ |k + l * N| + |k| := by
      simpa using abs_sub (k + l * N) k
    omega
  have h := (hasSum_sampleDFT_and_norm_sub_le (N := N) f hf hs k).1
  simpa using h.unique (hasSum_single 0 hzero)

private lemma alias_neg_eq_zero {E : Type*} [SeminormedAddCommGroup E]
    (c : ℤ → E) (N k : ℕ) (hk : k < N)
    (hcoeff_neg : ∀ {n : ℤ}, n < 0 → c n = 0)
    (l : ℤ) (hl : l < 0) :
    (if l = 0 then 0 else
      ‖c ((k : ℤ) + l * N)‖) = 0 := by
  rw [ite_eq_right (ne_of_lt hl), hcoeff_neg, norm_zero]
  have hl1 : l ≤ -1 := by omega
  have hmul : l * (N : ℤ) ≤ -1 * N :=
    mul_le_mul_of_nonneg_right hl1 (by positivity)
  omega

private lemma tsum_alias_error_le_geometric (err : ℤ → ℝ) (C p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hzero : err 0 = 0)
    (hneg : ∀ l : ℤ, l < 0 → err l = 0) (hnonneg : ∀ l, 0 ≤ err l)
    (hbound : ∀ n : ℕ, err ((n + 1 : ℕ) : ℤ) ≤ C * p ^ n) :
    (∑' l : ℤ, err l) ≤ C / (1 - p) := by
  have hmajor : Summable fun n : ℕ ↦ C * p ^ n :=
    (summable_geometric_of_lt_one hp0 hp1).mul_left C
  have htail : Summable fun n : ℕ ↦ err ((n + 1 : ℕ) : ℤ) :=
    hmajor.of_nonneg_of_le (fun n ↦ hnonneg _) hbound
  have hnat : Summable fun n : ℕ ↦ err (n : ℤ) := by
    apply (summable_nat_add_iff (f := fun n : ℕ ↦ err (n : ℤ)) 1).1
    simpa only [Nat.cast_add, Nat.cast_one] using htail
  have hneg_succ (n : ℕ) : err (-((n : ℤ) + 1)) = 0 := hneg _ (by omega)
  have hsneg : HasSum (fun n : ℕ ↦ err (-((n : ℤ) + 1))) 0 := by
    simpa only [hneg_succ] using (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0)
  have hreindex : (∑' l : ℤ, err l) = ∑' n : ℕ, err (n : ℤ) := by
    simpa only [add_zero] using (hnat.hasSum.of_nat_of_neg_add_one hsneg).tsum_eq
  rw [hreindex, tsum_eq_zero_add' htail]
  simp only [Nat.cast_zero, hzero, zero_add]
  calc
    _ ≤ ∑' n : ℕ, C * p ^ n := htail.tsum_le_tsum hbound hmajor
    _ = C * ∑' n : ℕ, p ^ n :=
      (summable_geometric_of_lt_one hp0 hp1).tsum_mul_left C
    _ = C / (1 - p) := by
      rw [tsum_geometric_of_lt_one hp0 hp1]
      ring

/-- Let `c : ℤ → E` vanish at negative indices and satisfy `‖c n‖ ≤ M * q ^ n` for `n : ℕ`, with
`0 ≤ q < 1`. For `0 ≤ k < N`, the alias tail `∑_{l ≠ 0} ‖c (k + l * N)‖`, the sum of the norms of
`c (k + l * N)` over the nonzero offsets `l : ℤ`, is at most `M * q ^ (k + N) / (1 - q ^ N)`. -/
theorem tsum_norm_alias_le_geometric {E : Type*} [SeminormedAddCommGroup E]
    (c : ℤ → E) (M q : ℝ)
    (N k : ℕ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hk : k < N)
    (hcoeff_neg : ∀ {n : ℤ}, n < 0 → c n = 0)
    (hc_bound : ∀ n : ℕ, ‖c n‖ ≤ M * q ^ n) :
    (∑' l : ℤ, if l = 0 then 0 else
      ‖c ((k : ℤ) + l * N)‖) ≤
      M * q ^ (k + N) / (1 - q ^ N) := by
  let err : ℤ → ℝ := fun l ↦ if l = 0 then 0 else
    ‖c ((k : ℤ) + l * N)‖
  have hN0 : N ≠ 0 := Nat.ne_of_gt ((Nat.zero_le k).trans_lt hk)
  have hM0 : 0 ≤ M := (norm_nonneg (c 0)).trans (by simpa only [Int.ofNat_zero, pow_zero, mul_one]
    using (hc_bound 0))
  have herr_neg (l : ℤ) (hl : l < 0) : err l = 0 :=
    alias_neg_eq_zero c N k hk hcoeff_neg l hl
  have hqN0 : 0 ≤ q ^ N := pow_nonneg hq0 N
  have hqN1 : q ^ N < 1 := pow_lt_one₀ hq0 hq1 hN0
  have herr_succ (n : ℕ) : err ((n + 1 : ℕ) : ℤ) ≤ M * q ^ (k + N) * (q ^ N) ^ n := by
    simp only [err]
    split
    · positivity
    · have hindex : (k : ℤ) + ((n + 1 : ℕ) : ℤ) * N = ((k + (n + 1) * N : ℕ) : ℤ) := by
        push_cast; ring
      rw [hindex]
      refine (hc_bound (k + (n + 1) * N)).trans_eq ?_
      rw [show k + (n + 1) * N = (k + N) + N * n by ring, pow_add, pow_mul]
      ring
  exact tsum_alias_error_le_geometric err (M * q ^ (k + N)) (q ^ N) hqN0 hqN1
    (by simp [err]) herr_neg (fun l ↦ by simp only [err]; positivity) herr_succ

end TauCeti
