/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.NumberTheory.CircleMethod.RamanujanSum

/-!
# The window method for nonequispaced Fourier sums

A trigonometric polynomial `f(x) = ∑ₖ aₖ e^{ikx}` on the band `-n ≤ k < n` is approximated by
translates of a `2π`-periodic window `w` on a grid of `n'` points: with the Fourier coefficients
`cₖ(w)` of `w` on `[0, 2π]`, the coefficients
`gₗ = n'⁻¹ ∑ₖ aₖ / cₖ(w) · e^{2πikl/n'}` define `s(x) = ∑_{l < n'} gₗ w(x - 2πl/n')`.
Expanding `w` in its Fourier series, the sum over the grid keeps exactly the frequencies
`k + r n'`, `r ∈ ℤ`, so that `s(x) - f(x)` collects the aliases with `r ≠ 0`, and
`|f(x) - s(x)| ≤ ∑ₖ |aₖ| ∑_{r ≠ 0} |c_{k + rn'}(w)| / |cₖ(w)|`. No oversampling is needed for
this bound.

## Main definitions

* `TauCeti.band N`: the band `-N ≤ k < N` of `2N` frequencies.
* `TauCeti.bandTrigPoly N d`: the trigonometric polynomial `∑_{k ∈ band N} d k e^{ikx}`.
* `TauCeti.nfftCoeffs n n' w fh l`: the grid coefficient `gₗ` of the window method.
* `TauCeti.nfftApprox n n' w fh`: the approximation `s(x) = ∑_{l < n'} gₗ w(x - 2πl/n')`.

## Main results

* `TauCeti.hasSum_fourierCoeffOn_aliases_and_norm_sub_le`: for a `2π`-periodic window with
  absolutely summable coefficients, the grid average `n'⁻¹ ∑_{l < n'} e^{2πikl/n'} w(x - 2πl/n')`
  is the sum of the aliases `c_{k + rn'}(w) e^{i(k + rn')x}` over `r ∈ ℤ`, and differs from
  `cₖ(w) e^{ikx}` by at most `∑_{r ≠ 0} |c_{k + rn'}(w)|`.
* `TauCeti.norm_sub_nfftApprox_le`: the aliasing error bound of the window method.

## References

* G. Plonka, D. Potts, G. Steidl and M. Tasche, *Numerical Fourier Analysis*, Birkhäuser, 2018,
  §7.1, (7.1)–(7.11), pp. 377–379, and §7.2, (7.24)–(7.25), pp. 385–386.
-/

public section

open Complex Real Finset

namespace TauCeti

/-! ### The band and its trigonometric polynomials -/

/-- The band `-N ≤ k < N` of `2N` frequencies. -/
def band (N : ℕ) : Finset ℤ := Finset.Ico (-(N : ℤ)) N

/-- The defining formula of `band`. -/
theorem band_def (N : ℕ) : band N = Finset.Ico (-(N : ℤ)) N := (rfl)

/-- Membership in the band `-N ≤ k < N`. -/
@[simp]
theorem mem_band {N : ℕ} {k : ℤ} : k ∈ band N ↔ -(N : ℤ) ≤ k ∧ k < N := by
  rw [band_def, Finset.mem_Ico]

/-- The band of width zero is empty. -/
@[simp]
theorem band_zero : band 0 = ∅ := by
  simp [band_def]

/-- The band `-N ≤ k < N` has `2N` frequencies. -/
@[simp]
theorem card_band (N : ℕ) : (band N).card = 2 * N := by
  rw [band_def, Int.card_Ico]
  omega

/-- A trigonometric polynomial `∑_{k ∈ band N} d k e^{ikx}` with coefficients `d` on the
band. -/
noncomputable def bandTrigPoly (N : ℕ) (d : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ band N, d k * cexp (k * x * I)

/-- The defining formula of `bandTrigPoly`. -/
theorem bandTrigPoly_def (N : ℕ) (d : ℤ → ℂ) (x : ℝ) :
    bandTrigPoly N d x = ∑ k ∈ band N, d k * cexp (k * x * I) :=
  (rfl)

/-- The trigonometric polynomial on the empty band vanishes. -/
@[simp]
theorem bandTrigPoly_zero_left (d : ℤ → ℂ) (x : ℝ) : bandTrigPoly 0 d x = 0 := by
  simp [bandTrigPoly_def]

/-! ### The window method -/

/-- The grid coefficient `gₗ = n'⁻¹ ∑_{k ∈ band n} aₖ / cₖ(w) e^{2πikl/n'}`, `aₖ = fh k`, of the
window method, for a window `w` with Fourier coefficients `cₖ(w)` on `[0, 2π]` and a grid of `n'`
points. A coefficient `cₖ(w) = 0` contributes the junk value `aₖ / 0 = 0`. -/
noncomputable def nfftCoeffs (n n' : ℕ) (w : ℝ → ℂ) (fh : ℤ → ℂ) (l : ℕ) : ℂ :=
  (n' : ℂ)⁻¹ * ∑ k ∈ band n,
    fh k / AddCircle.fourierCoeffOn two_pi_pos w k * cexp (2 * π * I * k * l / n')

/-- The defining formula of `nfftCoeffs`. -/
theorem nfftCoeffs_def (n n' : ℕ) (w : ℝ → ℂ) (fh : ℤ → ℂ) (l : ℕ) :
    nfftCoeffs n n' w fh l = (n' : ℂ)⁻¹ * ∑ k ∈ band n,
      fh k / AddCircle.fourierCoeffOn two_pi_pos w k * cexp (2 * π * I * k * l / n') :=
  (rfl)

/-- The approximation `s(x) = ∑_{l < n'} gₗ w(x - 2πl/n')` of the window method. -/
noncomputable def nfftApprox (n n' : ℕ) (w : ℝ → ℂ) (fh : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ l ∈ range n', nfftCoeffs n n' w fh l * w (x - 2 * π * l / n')

/-- The defining formula of `nfftApprox`. -/
theorem nfftApprox_def (n n' : ℕ) (w : ℝ → ℂ) (fh : ℤ → ℂ) (x : ℝ) :
    nfftApprox n n' w fh x = ∑ l ∈ range n', nfftCoeffs n n' w fh l * w (x - 2 * π * l / n') :=
  (rfl)

/-- On the empty grid the approximation of the window method vanishes. -/
@[simp]
theorem nfftApprox_zero_grid (n : ℕ) (w : ℝ → ℂ) (fh : ℤ → ℂ) (x : ℝ) :
    nfftApprox n 0 w fh x = 0 := by
  simp [nfftApprox_def]

/-- On the empty band the approximation of the window method vanishes. -/
@[simp]
theorem nfftApprox_zero_band (n' : ℕ) (w : ℝ → ℂ) (fh : ℤ → ℂ) (x : ℝ) :
    nfftApprox 0 n' w fh x = 0 := by
  simp [nfftApprox_def, nfftCoeffs_def]

/-- The approximation of the window method is the combination `∑ₖ aₖ / cₖ(w) Aₖ`, `aₖ = fh k`,
over the band, of the grid averages `Aₖ = n'⁻¹ ∑_{l < n'} e^{2πikl/n'} w(x - 2πl/n')`. -/
theorem nfftApprox_eq_sum (n n' : ℕ) (w : ℝ → ℂ) (fh : ℤ → ℂ) (x : ℝ) :
    nfftApprox n n' w fh x = ∑ k ∈ band n, fh k / AddCircle.fourierCoeffOn two_pi_pos w k *
      ((n' : ℂ)⁻¹ * ∑ l ∈ range n', cexp (2 * π * I * k * l / n') * w (x - 2 * π * l / n')) := by
  simp only [nfftApprox_def, nfftCoeffs_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring

/-- The grid average of the translates of a `2π`-periodic window with absolutely summable
coefficients `cₘ` keeps the terms `cₘ e^{imx}` of its Fourier series with `m ≡ k (mod N)`. -/
private theorem hasSum_ite_dvd_grid {w : ℝ → ℂ} (hper : Function.Periodic w (2 * π))
    (hw : ContinuousOn w (Set.Icc 0 (2 * π)))
    (hs : Summable fun m ↦ ‖AddCircle.fourierCoeffOn two_pi_pos w m‖) {N : ℕ} (hN : 0 < N)
    (k : ℤ) (x : ℝ) :
    HasSum (fun m : ℤ ↦ if (N : ℤ) ∣ k - m then
        AddCircle.fourierCoeffOn two_pi_pos w m * cexp (m * x * I) else 0)
      ((N : ℂ)⁻¹ * ∑ l ∈ range N, cexp (2 * π * I * k * l / N) * w (x - 2 * π * l / N)) := by
  set c := AddCircle.fourierCoeffOn two_pi_pos w
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hper' : Function.Periodic w (2 * π - 0) := by rwa [sub_zero]
  -- the Fourier series of `w` at the grid point `x - 2πl/N`
  have hnode (l : ℕ) : HasSum (fun m : ℤ ↦ c m * cexp (m * x * I) *
      cexp (-(2 * π * I * m * l / N))) (w (x - 2 * π * l / N)) := by
    refine (hper'.hasSum_fourier_smul_fourierCoeffOn two_pi_pos hw hs _).congr_fun fun m ↦ ?_
    rw [AddCircle.fourier_coe_apply, smul_eq_mul, sub_zero, mul_assoc, ← Complex.exp_add,
      mul_comm]
    congr 2
    push_cast
    field_simp
    ring
  -- the grid average keeps the frequencies `m ≡ k (mod N)`
  have hgrid (m : ℤ) : (N : ℂ)⁻¹ * ∑ l ∈ range N, cexp (2 * π * I * k * l / N) *
      (c m * cexp (m * x * I) * cexp (-(2 * π * I * m * l / N))) =
      if (N : ℤ) ∣ k - m then c m * cexp (m * x * I) else 0 := by
    have hterm (l : ℕ) : cexp (2 * π * I * k * l / N) *
        (c m * cexp (m * x * I) * cexp (-(2 * π * I * m * l / N))) =
        c m * cexp (m * x * I) * cexp (2 * π * I * ((l * (k - m : ℤ) / N : ℝ) : ℂ)) := by
      rw [mul_comm, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [sum_congr rfl fun l _ ↦ hterm l, ← Finset.mul_sum, sum_range_exp_two_pi_I_mul_div]
    split_ifs
    · field_simp
    · simp
  have h := (hasSum_sum fun l (_ : l ∈ range N) ↦
    (hnode l).mul_left (cexp (2 * π * I * k * l / N))).mul_left (N : ℂ)⁻¹
  exact h.congr_fun fun m ↦ (hgrid m).symm

/-- **Aliasing on a grid of translates.** Let `w` be `2π`-periodic and continuous on `[0, 2π]`,
with absolutely summable Fourier coefficients `cₘ` on `[0, 2π]`, and let `N ≥ 1`. Then the grid
average `N⁻¹ ∑_{l < N} e^{2πikl/N} w(x - 2πl/N)` is the sum of the aliases
`c_{k + rN} e^{i(k + rN)x}` over `r ∈ ℤ`, and its distance to `c_k e^{ikx}` is at most
`∑_{r ≠ 0} ‖c_{k + rN}‖`. -/
theorem hasSum_fourierCoeffOn_aliases_and_norm_sub_le {w : ℝ → ℂ}
    (hper : Function.Periodic w (2 * π)) (hw : ContinuousOn w (Set.Icc 0 (2 * π)))
    (hs : Summable fun m ↦ ‖AddCircle.fourierCoeffOn two_pi_pos w m‖) {N : ℕ} (hN : 0 < N)
    (k : ℤ) (x : ℝ) :
    HasSum (fun r : ℤ ↦ AddCircle.fourierCoeffOn two_pi_pos w (k + r * N) *
        cexp ((k + r * N : ℤ) * x * I))
      ((N : ℂ)⁻¹ * ∑ l ∈ range N, cexp (2 * π * I * k * l / N) * w (x - 2 * π * l / N)) ∧
    ‖(N : ℂ)⁻¹ * ∑ l ∈ range N, cexp (2 * π * I * k * l / N) * w (x - 2 * π * l / N) -
        AddCircle.fourierCoeffOn two_pi_pos w k * cexp (k * x * I)‖ ≤
      ∑' r : ℤ, if r = 0 then 0 else ‖AddCircle.fourierCoeffOn two_pi_pos w (k + r * N)‖ := by
  set c := AddCircle.fourierCoeffOn two_pi_pos w
  have hinj : Function.Injective fun r : ℤ ↦ k + r * N := fun r s h ↦ by
    simpa [hN.ne'] using h
  have halias : HasSum (fun r : ℤ ↦ c (k + r * N) * cexp ((k + r * N : ℤ) * x * I))
      ((N : ℂ)⁻¹ * ∑ l ∈ range N, cexp (2 * π * I * k * l / N) * w (x - 2 * π * l / N)) := by
    refine ((hinj.hasSum_iff fun m hm ↦ ?_).2
      (hasSum_ite_dvd_grid hper hw hs hN k x)).congr_fun fun r ↦ ?_
    · refine ite_eq_right_iff.2 fun ⟨r, hr⟩ ↦ (hm ⟨-r, ?_⟩).elim
      simp only
      linarith
    · simp [c]
  refine ⟨halias, ?_⟩
  have herr := hasSum_ite_sub_hasSum halias 0
  simp only [zero_mul, add_zero] at herr
  have hnorm (r : ℤ) : ‖if r = 0 then 0 else c (k + r * N) * cexp ((k + r * N : ℤ) * x * I)‖ =
      if r = 0 then 0 else ‖c (k + r * N)‖ := by
    split_ifs
    · exact norm_zero
    · rw [norm_mul, ← ofReal_intCast, ← ofReal_mul, norm_exp_ofReal_mul_I, mul_one]
  rw [← herr.tsum_eq]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr hnorm)
  simp_rw [hnorm]
  exact (hs.comp_injective hinj).of_nonneg_of_le (fun r ↦ by split_ifs <;> simp)
    fun r ↦ by split_ifs <;> simp

/-- **The aliasing error of the window method.** Let the window `w` be `2π`-periodic and
continuous on `[0, 2π]`, with absolutely summable Fourier coefficients `cₘ(w)` on `[0, 2π]` that
do not vanish on the band `-n ≤ k < n`, and let `n' ≥ 1`. Then the approximation `s` of the
window method differs from the trigonometric polynomial `f(x) = ∑ₖ aₖ e^{ikx}`, `aₖ = fh k`, on
the band by at most `∑ₖ ‖aₖ‖ ∑_{r ≠ 0} ‖c_{k + rn'}(w)‖ / ‖cₖ(w)‖`, at every real `x`. -/
theorem norm_sub_nfftApprox_le (n n' : ℕ) (hn' : 0 < n') (w : ℝ → ℂ)
    (hw : ContinuousOn w (Set.Icc 0 (2 * π))) (hwper : Function.Periodic w (2 * π))
    (hws : Summable fun k ↦ ‖AddCircle.fourierCoeffOn two_pi_pos w k‖)
    (hw0 : ∀ k ∈ band n, AddCircle.fourierCoeffOn two_pi_pos w k ≠ 0) (fh : ℤ → ℂ) (x : ℝ) :
    ‖bandTrigPoly n fh x - nfftApprox n n' w fh x‖ ≤
      ∑ k ∈ band n, ‖fh k‖ * ∑' r : ℤ, if r = 0 then 0 else
        ‖AddCircle.fourierCoeffOn two_pi_pos w (k + r * n')‖ /
          ‖AddCircle.fourierCoeffOn two_pi_pos w k‖ := by
  have hdiff : bandTrigPoly n fh x - nfftApprox n n' w fh x =
      ∑ k ∈ band n, fh k / AddCircle.fourierCoeffOn two_pi_pos w k *
        (AddCircle.fourierCoeffOn two_pi_pos w k * cexp (k * x * I) - (n' : ℂ)⁻¹ *
          ∑ l ∈ range n', cexp (2 * π * I * k * l / n') * w (x - 2 * π * l / n')) := by
    rw [bandTrigPoly_def, nfftApprox_eq_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mul_sub]
    congr 1
    rw [← mul_assoc, div_mul_cancel₀ _ (hw0 k hk)]
  rw [hdiff]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
  have hbound := (hasSum_fourierCoeffOn_aliases_and_norm_sub_le hwper hw hws hn' k x).2
  set c := AddCircle.fourierCoeffOn two_pi_pos w
  have hite : (∑' r : ℤ, if r = 0 then 0 else ‖c (k + r * n')‖ / ‖c k‖) =
      (∑' r : ℤ, if r = 0 then 0 else ‖c (k + r * n')‖) / ‖c k‖ := by
    rw [← tsum_div_const]
    exact tsum_congr fun r ↦ by split_ifs <;> simp
  rw [norm_mul, norm_div, norm_sub_rev, hite, div_mul_eq_mul_div, mul_div_assoc']
  gcongr

end TauCeti
