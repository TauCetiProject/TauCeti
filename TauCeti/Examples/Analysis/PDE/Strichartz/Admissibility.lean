/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.MixedNorm
public import TauCeti.Analysis.PDE.Wave.Sobolev.Seminorm
public import TauCeti.Analysis.PDE.Wave.TimeExponentTwo
import TauCeti.Data.ENNReal.Inv

/-!
# Admissible pairs of the Schrödinger and wave equations in dimensions one to four

On a real inner product space of dimension `d`, a pair of exponents `(q, r)` with `2 ≤ q, r ≤ ∞` is
**Schrödinger-admissible** when `2 / q + d / r = d / 2`, the time exponent `q = 2` being allowed
only for `d ≥ 3`, and **wave-admissible** when `2 / q + (d - 1) / r ≤ (d - 1) / 2`, the pair
`(2, ∞)` being excluded in dimension `3`. Schrödinger admissibility is the hypothesis of the
Strichartz estimate `TauCeti.exists_eLpNorm_eLpNorm_schrodingerPropagator_le`, written as there
with `(q⁻¹).toReal` and `(r⁻¹).toReal` for `1 / q` and `1 / r`; the lemmas below use the same form
for both equations. The wave Strichartz estimate
`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_of_two_le`
instead takes a finite time exponent `q : ℝ≥0` with `2 / q`, and requires `d ≥ 4` when `q = 2`;
its time-exponent-`2` case
`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_of_le_endpoint`
takes `1 + (d - 1) (r⁻¹).toReal ≤ (d - 1) / 2` with `d ≥ 4`. This file computes the admissible
pairs in the dimensions `d = 1, 2, 3, 4`, where the shape of the admissible range changes, and reads
off the estimates they give.

* **Schrödinger, `d = 1`.** The pair `(4, ∞)` is admissible (`schrodinger_four_top_of_dim_one`),
  and every admissible pair has `q ≥ 4` (`four_le_of_schrodinger_of_dim_one`), so no pair has the
  time exponent `2`. The estimate at `(4, ∞)` is
  `TauCeti.exists_eLpNorm_eLpNorm_schrodingerPropagator_le_of_finrank_eq_one`.
* **Schrödinger, `d = 2`.** The time exponent `2` satisfies the scaling relation `1 + 2 / r = 1`
  only with `r = ∞` (`schrodinger_two_iff_of_dim_two`). This is the excluded pair `(2, ∞)`, ruled
  out by the hypothesis `q = 2 → 2 < d` of the Strichartz theorems.
* **Schrödinger, `d = 3` and `d = 4`.** The time exponent `2` is admissible exactly with `r = 6`,
  respectively `r = 4` (`schrodinger_two_iff_of_dim_three`, `schrodinger_two_iff_of_dim_four`): the
  endpoint pairs `(2, 2d / (d - 2))` of Keel and Tao. The endpoint estimates read
  `‖S(t) f‖_{L²_t L⁶_x} ≤ C ‖f‖₂` in dimension `3`
  (`exists_eLpNorm_eLpNorm_schrodingerPropagator_two_six_le_of_finrank_eq_three`) and
  `‖S(t) f‖_{L²_t L⁴_x} ≤ C ‖f‖₂` in dimension `4`
  (`exists_eLpNorm_eLpNorm_schrodingerPropagator_two_four_le_of_finrank_eq_four`).
* **The diagonal pairs.** Strichartz's space-time estimate at the admissible pair
  `q = r = 2 + 4 / d` (`TauCeti.exists_eLpNorm_eLpNorm_schrodingerPropagator_two_add_four_div_le`)
  has the exponent `6`, `4`, `10 / 3` and `3` in dimensions `1` to `4`. The integral exponents give
  `‖S(t) f‖_{L⁶(ℝ × E)} ≤ C ‖f‖₂` on the line, `‖S(t) f‖_{L⁴(ℝ × E)} ≤ C ‖f‖₂` in the plane and
  `‖S(t) f‖_{L³(ℝ × E)} ≤ C ‖f‖₂` in dimension `4`
  (`exists_eLpNorm_eLpNorm_schrodingerPropagator_six_le_of_finrank_eq_one`,
  `exists_eLpNorm_eLpNorm_schrodingerPropagator_four_le_of_finrank_eq_two`,
  `exists_eLpNorm_eLpNorm_schrodingerPropagator_three_le_of_finrank_eq_four`).
* **Wave, `d = 1`.** The decay exponent `(d - 1) / 2` vanishes, and wave admissibility forces
  `q = ∞` (`eq_top_of_wave_of_dim_one`): there is no Strichartz gain in time.
* **Wave, `d = 2`.** Every wave-admissible pair has `q ≥ 4` (`four_le_of_wave_of_dim_two`), so no
  pair has the time exponent `2`. The decay exponent `(d - 1) / 2 = 1 / 2` is that of the
  Schrödinger equation on the line, and so is the bound on `q`.
* **Wave, `d = 3`.** The time exponent `2` is wave-admissible only with `r = ∞`
  (`wave_two_iff_of_dim_three`), where `1 + 2 / ∞ = 1 = (d - 1) / 2` lies on the boundary line.
  This is the excluded pair `(2, ∞)`.
* **Wave, `d = 4`.** The time exponent `2` is wave-admissible exactly for `r ≥ 6`
  (`wave_two_iff_of_dim_four`), and the endpoint `r = 2 (d - 1) / (d - 3) = 6` is the only exponent
  on the boundary line (`wave_two_eq_iff_of_dim_four`). Its scaling-critical regularity is
  `s = d / 2 - d / r - 1 / q = 2 - 4 / 6 - 1 / 2 = 5 / 6` (`wave_regularity_two_six_of_dim_four`),
  and the free wave equation satisfies the endpoint estimate
  `‖cos(tD) f + D⁻¹ sin(tD) g‖_{L²_t L⁶_x} ≤ C (∑ⱼ 2^{5j/6} ‖Pⱼ f‖₂ + ∑ⱼ 2^{-j/6} ‖Pⱼ g‖₂)`
  (`exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_of_finrank_eq_four`).
  With the homogeneous Sobolev seminorm on the right, the half-wave propagator satisfies
  `‖W₊(t) f‖_{L²_t L⁶_x} ≤ C |f|_{\dot H^{5/6}}`
  (`exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm_of_finrank_eq_four`).

## References

* R. S. Strichartz, *Restrictions of Fourier transforms to quadratic surfaces and decay of
  solutions of wave equations*, Duke Math. J. 44 (1977), 705–714.
* M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. 120 (1998), 955–980.
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorems 2.3 and 2.6.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.Examples.StrichartzAdmissibility

/-! ### The Schrödinger equation -/

/-- **Schrödinger, `d = 1`.** The pair `(4, ∞)` is admissible: `2 / 4 + 1 / ∞ = 1 / 2`. -/
theorem schrodinger_four_top_of_dim_one :
    2 * ((4 : ℝ≥0∞)⁻¹).toReal + 1 * ((∞ : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by
  rw [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- **Schrödinger, `d = 1`.** Every pair `2 / q + 1 / r = 1 / 2` with `q ≠ 0` has `q ≥ 4`. In
particular no admissible pair has the time exponent `2`. -/
theorem four_le_of_schrodinger_of_dim_one {q r : ℝ≥0∞} (hq : q ≠ 0)
    (hqr : 2 * (q⁻¹).toReal + 1 * (r⁻¹).toReal = 1 / 2) : 4 ≤ q := by
  have h := (ENNReal.toReal_inv_le_inv_natCast_iff (r := q) (n := 4) (by norm_num) hq).1
    (by push_cast; linarith [ENNReal.toReal_nonneg (a := r⁻¹)])
  exact_mod_cast h

/-- **Schrödinger, `d = 2`.** The time exponent `2` satisfies the scaling relation
`2 / 2 + 2 / r = 2 / 2` exactly at the excluded pair `(2, ∞)`. -/
theorem schrodinger_two_iff_of_dim_two {r : ℝ≥0∞} (hr : r ≠ 0) :
    2 * ((2 : ℝ≥0∞)⁻¹).toReal + 2 * (r⁻¹).toReal = 2 / 2 ↔ r = ∞ := by
  rw [← ENNReal.toReal_inv_eq_zero_iff hr, show 2 * ((2 : ℝ≥0∞)⁻¹).toReal = 1 by simp]
  constructor <;> intro h <;> linarith

/-- **Schrödinger, `d = 3`.** The time exponent `2` is admissible exactly at the endpoint pair
`(2, 6)`: `2 / 2 + 3 / r = 3 / 2` holds exactly for `r = 6`. -/
theorem schrodinger_two_iff_of_dim_three {r : ℝ≥0∞} :
    2 * ((2 : ℝ≥0∞)⁻¹).toReal + 3 * (r⁻¹).toReal = 3 / 2 ↔ r = 6 := by
  have h := ENNReal.toReal_inv_eq_inv_natCast_iff (r := r) (n := 6) (by norm_num)
  push_cast at h
  rw [← h, show 2 * ((2 : ℝ≥0∞)⁻¹).toReal = 1 by simp]
  constructor <;> intro h <;> linarith

/-- **Schrödinger, `d = 4`.** The time exponent `2` is admissible exactly at the endpoint pair
`(2, 4)`: `2 / 2 + 4 / r = 4 / 2` holds exactly for `r = 4`. -/
theorem schrodinger_two_iff_of_dim_four {r : ℝ≥0∞} :
    2 * ((2 : ℝ≥0∞)⁻¹).toReal + 4 * (r⁻¹).toReal = 4 / 2 ↔ r = 4 := by
  have h := ENNReal.toReal_inv_eq_inv_natCast_iff (r := r) (n := 4) (by norm_num)
  push_cast at h
  rw [← h, show 2 * ((2 : ℝ≥0∞)⁻¹).toReal = 1 by simp]
  constructor <;> intro h <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The endpoint Strichartz estimate in dimension three.** On a space of dimension `3` there is
`C` such that for every `f ∈ L²(E)`,

`‖S(t) f‖_{L²_t L⁶_x} ≤ C ‖f‖₂`. -/
theorem exists_eLpNorm_eLpNorm_schrodingerPropagator_two_six_le_of_finrank_eq_three
    (hE : Module.finrank ℝ E = 3) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) 6 volume) 2 volume ≤ C * ‖f‖ₑ :=
  exists_eLpNorm_eLpNorm_schrodingerPropagator_le (by omega) le_rfl (fun _ ↦ by omega)
    (by rw [hE]; exact_mod_cast schrodinger_two_iff_of_dim_three.2 rfl)

/-- **The endpoint Strichartz estimate in dimension four.** On a space of dimension `4` there is
`C` such that for every `f ∈ L²(E)`,

`‖S(t) f‖_{L²_t L⁴_x} ≤ C ‖f‖₂`. -/
theorem exists_eLpNorm_eLpNorm_schrodingerPropagator_two_four_le_of_finrank_eq_four
    (hE : Module.finrank ℝ E = 4) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) 4 volume) 2 volume ≤ C * ‖f‖ₑ :=
  exists_eLpNorm_eLpNorm_schrodingerPropagator_le (by omega) le_rfl (fun _ ↦ by omega)
    (by rw [hE]; exact_mod_cast schrodinger_two_iff_of_dim_four.2 rfl)

/-- **Strichartz's estimate on the line.** On a space of dimension `1`, the diagonal exponent
`2 + 4 / 1` is `6`, and there is `C` such that for every `f ∈ L²(E)`,

`‖S(t) f‖_{L⁶_t L⁶_x} ≤ C ‖f‖₂`. -/
theorem exists_eLpNorm_eLpNorm_schrodingerPropagator_six_le_of_finrank_eq_one
    (hE : Module.finrank ℝ E = 1) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) 6 volume) 6 volume ≤ C * ‖f‖ₑ := by
  have hp : (2 + 4 / Module.finrank ℝ E : ℝ≥0∞) = 6 := by
    simpa [hE] using ENNReal.two_add_four_div_natCast_eq (n := 1) (m := 6) (by norm_num) rfl
  simpa only [hp] using exists_eLpNorm_eLpNorm_schrodingerPropagator_two_add_four_div_le
    (E := E) (by omega)

/-- **Strichartz's estimate in the plane.** On a space of dimension `2`, the diagonal exponent
`2 + 4 / 2` is `4`, and there is `C` such that for every `f ∈ L²(E)`,

`‖S(t) f‖_{L⁴_t L⁴_x} ≤ C ‖f‖₂`. -/
theorem exists_eLpNorm_eLpNorm_schrodingerPropagator_four_le_of_finrank_eq_two
    (hE : Module.finrank ℝ E = 2) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) 4 volume) 4 volume ≤ C * ‖f‖ₑ := by
  have hp : (2 + 4 / Module.finrank ℝ E : ℝ≥0∞) = 4 := by
    simpa [hE] using ENNReal.two_add_four_div_natCast_eq (n := 2) (m := 4) (by norm_num) rfl
  simpa only [hp] using exists_eLpNorm_eLpNorm_schrodingerPropagator_two_add_four_div_le
    (E := E) (by omega)

/-- **Strichartz's estimate in dimension four.** On a space of dimension `4`, the diagonal exponent
`2 + 4 / 4` is `3`, and there is `C` such that for every `f ∈ L²(E)`,

`‖S(t) f‖_{L³_t L³_x} ≤ C ‖f‖₂`. -/
theorem exists_eLpNorm_eLpNorm_schrodingerPropagator_three_le_of_finrank_eq_four
    (hE : Module.finrank ℝ E = 4) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) 3 volume) 3 volume ≤ C * ‖f‖ₑ := by
  have hp : (2 + 4 / Module.finrank ℝ E : ℝ≥0∞) = 3 := by
    simpa [hE] using ENNReal.two_add_four_div_natCast_eq (n := 4) (m := 3) (by norm_num) rfl
  simpa only [hp] using exists_eLpNorm_eLpNorm_schrodingerPropagator_two_add_four_div_le
    (E := E) (by omega)

/-! ### The wave equation -/

/-- **Wave, `d = 1`.** The decay exponent `(d - 1) / 2` vanishes, so wave admissibility
`2 / q + 0 / r ≤ 0` with `q ≠ 0` forces `q = ∞`. -/
theorem eq_top_of_wave_of_dim_one {q r : ℝ≥0∞} (hq : q ≠ 0)
    (hqr : 2 * (q⁻¹).toReal + ((1 : ℝ) - 1) * (r⁻¹).toReal ≤ ((1 : ℝ) - 1) / 2) : q = ∞ := by
  rw [sub_self, zero_mul, add_zero, zero_div] at hqr
  exact (ENNReal.toReal_inv_eq_zero_iff hq).1
    (by linarith [ENNReal.toReal_nonneg (a := q⁻¹)])

/-- **Wave, `d = 2`.** Every pair `2 / q + 1 / r ≤ 1 / 2` with `q ≠ 0` has `q ≥ 4`. In particular
no wave-admissible pair has the time exponent `2`. -/
theorem four_le_of_wave_of_dim_two {q r : ℝ≥0∞} (hq : q ≠ 0)
    (hqr : 2 * (q⁻¹).toReal + ((2 : ℝ) - 1) * (r⁻¹).toReal ≤ ((2 : ℝ) - 1) / 2) : 4 ≤ q := by
  rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at hqr
  have h := (ENNReal.toReal_inv_le_inv_natCast_iff (r := q) (n := 4) (by norm_num) hq).1
    (by push_cast; linarith [ENNReal.toReal_nonneg (a := r⁻¹)])
  exact_mod_cast h

/-- **Wave, `d = 3`.** The time exponent `2` is wave-admissible, `1 + 2 / r ≤ 2 / 2`, only at the
pair `(2, ∞)` on the boundary line, which is excluded. -/
theorem wave_two_iff_of_dim_three {r : ℝ≥0∞} (hr : r ≠ 0) :
    1 + ((3 : ℝ) - 1) * (r⁻¹).toReal ≤ ((3 : ℝ) - 1) / 2 ↔ r = ∞ := by
  rw [← ENNReal.toReal_inv_eq_zero_iff hr, show (3 : ℝ) - 1 = 2 by norm_num]
  constructor <;> intro h <;> linarith [ENNReal.toReal_nonneg (a := r⁻¹)]

/-- **Wave, `d = 4`.** The time exponent `2` is wave-admissible, `1 + 3 / r ≤ 3 / 2`, exactly for
`r ≥ 6`. -/
theorem wave_two_iff_of_dim_four {r : ℝ≥0∞} (hr : r ≠ 0) :
    1 + ((4 : ℝ) - 1) * (r⁻¹).toReal ≤ ((4 : ℝ) - 1) / 2 ↔ 6 ≤ r := by
  have h := ENNReal.toReal_inv_le_inv_natCast_iff (r := r) (n := 6) (by norm_num) hr
  push_cast at h
  rw [← h, show (4 : ℝ) - 1 = 3 by norm_num]
  constructor <;> intro h <;> linarith

/-- **Wave, `d = 4`.** The endpoint `r = 2 (d - 1) / (d - 3) = 6` is the only exponent with
`1 + 3 / r = 3 / 2`, on the boundary line. -/
theorem wave_two_eq_iff_of_dim_four {r : ℝ≥0∞} :
    1 + ((4 : ℝ) - 1) * (r⁻¹).toReal = ((4 : ℝ) - 1) / 2 ↔ r = 6 := by
  have h := ENNReal.toReal_inv_eq_inv_natCast_iff (r := r) (n := 6) (by norm_num)
  push_cast at h
  rw [← h, show (4 : ℝ) - 1 = 3 by norm_num]
  constructor <;> intro h <;> linarith

/-- **Wave, `d = 4`.** The scaling-critical regularity `s = d / 2 - d / r - 1 / q` of the endpoint
pair `(2, 6)` is `2 - 4 / 6 - 1 / 2 = 5 / 6`. -/
theorem wave_regularity_two_six_of_dim_four :
    (4 : ℝ) / 2 - 4 * ((6 : ℝ≥0∞)⁻¹).toReal - 2⁻¹ = 5 / 6 := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- **The endpoint Strichartz estimate for the wave equation in dimension four.** Let `E` have
dimension `4`, let `ψⱼ` be the Littlewood–Paley cutoffs built from `φ`, and let `Pⱼ` be the `L²`
Fourier multiplier with symbol `ψⱼ`. There is `C` such that for all `f, g ∈ L²(E)`, the solution
`u(t) = cos(tD) f + D⁻¹ sin(tD) g` of `∂ₜ²u = Δu` with `u(0) = f` and `∂ₜu(0) = g` satisfies

`‖u‖_{L²_t L⁶_x} ≤ C (∑ⱼ 2^{5j/6} ‖Pⱼ f‖₂ + ∑ⱼ 2^{-j/6} ‖Pⱼ g‖₂)`.

The data norms are those of the homogeneous Besov spaces `\dot B^{5/6}_{2,1}` and
`\dot B^{-1/6}_{2,1}`. -/
theorem
    exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_of_finrank_eq_four
    (φ : ContDiffBump (0 : E)) (hE : Module.finrank ℝ E = 4) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f g : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t f + waveSinPropagator ℂ t g) 6 volume) 2
            volume ≤
          C * (∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((5 : ℝ) / 6)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ +
            ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-(1 : ℝ) / 6)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ) := by
  have h := φ.exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_of_le_endpoint
    (r := 6) (by omega) (by rw [hE]; exact_mod_cast (wave_two_eq_iff_of_dim_four.2 rfl).le)
  have hs : (Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * ((6 : ℝ≥0∞)⁻¹).toReal - 2⁻¹ =
      5 / 6 := by
    rw [hE]
    exact_mod_cast wave_regularity_two_six_of_dim_four
  rwa [hs, show (5 : ℝ) / 6 - 1 = -(1 : ℝ) / 6 by norm_num] at h

/-- **The endpoint Strichartz estimate for the wave equation in dimension four, with the
`\dot H^{5/6}` seminorm.** Let `E` have dimension `4`. There is `C` such that for every
`f ∈ L²(E)`,

`‖W₊(t) f‖_{L²_t L⁶_x} ≤ C |f|_{\dot H^{5/6}}`.

This is the instance `d = 4`, `(q, r) = (2, 6)` of
`TauCeti.exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm`, with the
regularity `5 / 6` of `wave_regularity_two_six_of_dim_four`. -/
theorem exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm_of_finrank_eq_four
    (hE : Module.finrank ℝ E = 4) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (TauCeti.halfWavePropagator ℂ t f) 6 volume) 2 volume ≤
        C * Lp.eHomogeneousSobolevNorm f (5 / 6) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  have h := TauCeti.exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm
    (E := E) (q := 2) (r := 6) le_rfl
    (by rw [hE, NNReal.coe_ofNat, div_self two_ne_zero]
        exact_mod_cast (wave_two_eq_iff_of_dim_four.2 rfl).le) (by simp)
  have hs : (Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * ((6 : ℝ≥0∞)⁻¹).toReal -
      ((2 : ℝ≥0) : ℝ)⁻¹ = 5 / 6 := by
    rw [hE, NNReal.coe_ofNat]
    exact_mod_cast wave_regularity_two_six_of_dim_four
  rwa [hs, ENNReal.coe_ofNat] at h

end TauCeti.Examples.StrichartzAdmissibility
