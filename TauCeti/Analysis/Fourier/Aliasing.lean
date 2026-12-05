/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.Analysis.Fourier.FourierCoeffOn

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

* `TauCeti.sampleDFT N f k`: the trapezoidal value `N⁻¹ ∑_{j < N} f (2πj/N) w_N^{jk}`.

## Main results

* `TauCeti.hasSum_sampleDFT_and_norm_sub_le`: the aliasing formula and its error bound.
* `TauCeti.sampleDFT_eq_of_band`: no aliasing for band-limited data.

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

/-- With one sample, the trapezoidal value is `f 0` for every `k`. -/
@[simp]
theorem sampleDFT_one (f : ℝ → ℂ) (k : ℤ) : sampleDFT 1 f k = f 0 := by
  rw [sampleDFT_def, ZMod.dft_apply, Fintype.sum_subsingleton _ 0]
  simp

/-- At the node `2πj/N`, the Fourier mode of frequency `l` on `[0, 2π]` is the character
value `w_N^{-jl}`. -/
theorem fourier_two_pi_mul_val_div_eq_stdAddChar {N : ℕ} [NeZero N] (j : ZMod N) (l : ℤ) :
    AddCircle.fourier l ((2 * π * j.val / N : ℝ) : AddCircle (2 * π - 0)) =
      ZMod.stdAddChar (j * (l : ZMod N)) := by
  have hj : j * (l : ZMod N) = ((j.val * l : ℤ) : ZMod N) := by simp
  rw [AddCircle.fourier_coe_apply, hj, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp
  ring

/-- The averaged samples of `l ↦ w_N^{-jl} c_l` against `w_N^{jk}` keep exactly the terms with
`l ≡ k (mod N)`. -/
theorem sum_inv_mul_stdAddChar_mul {N : ℕ} [NeZero N] (k l : ℤ) (c : ℂ) :
    ∑ j : ZMod N, (N : ℂ)⁻¹ * (ZMod.stdAddChar (-(j * (k : ZMod N))) *
      (ZMod.stdAddChar (j * (l : ZMod N)) * c)) =
      if ((l - k : ℤ) : ZMod N) = 0 then c else 0 := by
  have h (j : ZMod N) :
      ZMod.stdAddChar (-(j * (k : ZMod N))) * (ZMod.stdAddChar (j * (l : ZMod N)) * c) =
      ZMod.stdAddChar (j * ((l - k : ℤ) : ZMod N)) * c := by
    rw [← mul_assoc, ← AddChar.map_add_eq_mul]
    push_cast
    ring_nf
  simp_rw [h, ← Finset.mul_sum, ← Finset.sum_mul,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  split_ifs
  · exact inv_mul_cancel_left₀ ((Nat.cast_ne_zero (R := ℂ)).2 (NeZero.ne N)) c
  · simp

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
    have h := hasSum_fourier_smul_fourierCoeffOn Real.two_pi_pos hf hs hx
    simp only [fourier_two_pi_mul_val_div_eq_stdAddChar, smul_eq_mul] at h
    exact h
  have hsum : HasSum (fun l : ℤ ↦ if ((l - k : ℤ) : ZMod N) = 0 then c l else 0)
      (sampleDFT N f k) := by
    have h := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦
      ((hnode j).mul_left (ZMod.stdAddChar (-(j * (k : ZMod N))))).mul_left (N : ℂ)⁻¹
    simp_rw [sum_inv_mul_stdAddChar_mul] at h
    simpa [sampleDFT_def, ZMod.dft_apply, Finset.mul_sum] using h
  have hinj : Function.Injective fun l : ℤ ↦ k + l * N := fun l m hlm ↦ by
    simpa [NeZero.ne N] using hlm
  have halias : HasSum (fun l : ℤ ↦ c (k + l * N)) (sampleDFT N f k) := by
    refine (hinj.hasSum_iff fun l hl ↦ ?_).2 hsum |>.congr_fun fun l ↦ by simp
    refine ite_eq_right_iff.2 fun h0 ↦ ?_
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 h0
    exact (hl ⟨m, by simp only; linarith⟩).elim
  refine ⟨halias, ?_⟩
  have herr := hasSum_ite_sub_hasSum halias 0
  simp only [zero_mul, add_zero] at herr
  rw [← herr.tsum_eq]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun l ↦ by split_ifs <;> simp)
  refine (hs.comp_injective hinj).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun l ↦ ?_
  split_ifs <;> simp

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

end TauCeti
