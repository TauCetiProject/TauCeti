/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.FreeHamiltonian.Basic
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Laplacian

/-!
# The supremum norm on the domain of the free Hamiltonian

Let `E` be a real inner product space of dimension `d < 4` and `F` a complex Hilbert space. A
function `u` in `H²(E; F)`, the domain of `-Δ`, has an integrable Fourier transform and is
essentially bounded. The bounds of its supremum norm by `‖u‖₂` and `‖Δu‖₂` are those of
`TauCeti/Analysis/Sobolev/GagliardoNirenberg/Laplacian.lean`, stated here for the operator `-Δ`,
which is `TauCeti.freeHamiltonian` at mass `1/2`.

## Main results

* `TauCeti.integrable_fourier_of_mem_domain_freeHamiltonian`: `𝓕 u` is integrable for
  `u ∈ H²(E; F)`.
* `TauCeti.exists_eLpNorm_top_le_of_mem_domain_freeHamiltonian`: the bound
  `‖u‖∞ ≤ K R^(d/2) (‖u‖₂ + ‖Δu‖₂ / (4π²R²))` for every `R > 0`.
* `TauCeti.memLp_top_of_mem_domain_freeHamiltonian`: functions in `H²(E; F)` are essentially
  bounded.
* `TauCeti.exists_eLpNorm_top_le_rpow_mul_rpow_freeHamiltonian`: the Gagliardo–Nirenberg
  inequality `‖u‖∞ ≤ C ‖u‖₂^(1 - d/4) ‖Δu‖₂^(d/4)` on the domain of `-Δ`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Lemma 10.1.
-/

public section

noncomputable section

namespace TauCeti

open Laplacian MeasureTheory Module TemperedDistribution
open scoped ENNReal FourierTransform SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {m : ℝ}

/-- **The Fourier transform of a function in `H²` is integrable** in dimension less than four. -/
theorem integrable_fourier_of_mem_domain_freeHamiltonian (hd : finrank ℝ E < 4)
    (hm : m ≠ 0) {u : Lp F 2 (volume : Measure E)} (hu : u ∈ (freeHamiltonian F m).domain) :
    Integrable (𝓕 u : Lp F 2 (volume : Measure E)) := by
  obtain ⟨v, hv⟩ := ((mem_domain_freeHamiltonian_iff_memSobolev hm).1 hu).fourier_memL1
    (by norm_num; exact_mod_cast hd)
  rw [Lp.fourier_toTemperedDistribution_eq] at hv
  exact (L1.integrable_coeFn v).congr
    (Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 hv).symm

/-- At mass `1/2` the free Hamiltonian is `-Δ`. -/
private theorem laplacian_eq_neg_freeHamiltonian
    (u : (freeHamiltonian (E := E) F (1 / 2)).domain) :
    Δ ((u : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
      ((-freeHamiltonian F (1 / 2) u : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by
  rw [laplacian_toTemperedDistribution_eq_freeHamiltonian one_half_pos.ne',
    show (-(2 * ((1 / 2 : ℝ) : ℂ))) = -1 by push_cast; ring, neg_one_smul]

/-- **The supremum norm on `H²`, with a parameter.** In dimension `d < 4` there is a constant `K`
with `‖u‖∞ ≤ K R^(d/2) (‖u‖₂ + ‖Δu‖₂ / (4π²R²))` for every `u` in the domain of `-Δ` and every
`R > 0`. -/
theorem exists_eLpNorm_top_le_of_mem_domain_freeHamiltonian (hd : finrank ℝ E < 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (R : ℝ), 0 < R → ∀ u : (freeHamiltonian (E := E) F (1 / 2)).domain,
      eLpNorm (u : Lp F 2 (volume : Measure E)) ∞ volume ≤
        ENNReal.ofReal (K * R ^ ((finrank ℝ E : ℝ) / 2) *
          (‖(u : Lp F 2 (volume : Measure E))‖ +
            ‖freeHamiltonian F (1 / 2) u‖ / (4 * Real.pi ^ 2 * R ^ 2))) := by
  obtain ⟨K, hK₀, hK⟩ := exists_eLpNorm_top_le_of_laplacian_eq (E := E) (F := F) hd
  refine ⟨K, hK₀, fun R hR u ↦ ?_⟩
  simpa only [norm_neg] using hK R hR _ _ (laplacian_eq_neg_freeHamiltonian u)

/-- **Functions in `H²` are essentially bounded** in dimension less than four. -/
theorem memLp_top_of_mem_domain_freeHamiltonian (hd : finrank ℝ E < 4) (hm : m ≠ 0)
    {u : Lp F 2 (volume : Measure E)} (hu : u ∈ (freeHamiltonian F m).domain) :
    MemLp u ∞ volume := by
  rw [domain_freeHamiltonian_eq hm one_half_pos.ne'] at hu
  obtain ⟨K, -, hK⟩ := exists_eLpNorm_top_le_of_mem_domain_freeHamiltonian (F := F) hd
  exact (memLp_iff_eLpNorm_of_pos (by simp)).2
    ((hK 1 one_pos ⟨u, hu⟩).trans_lt ENNReal.ofReal_lt_top)

/-- **The Gagliardo–Nirenberg inequality on the domain of `-Δ`.** In dimension `d < 4` there is a
constant `C` with `‖u‖∞ ≤ C ‖u‖₂^(1 - d/4) ‖Δu‖₂^(d/4)`. In dimension three the exponents are `1/4`
and `3/4`. -/
theorem exists_eLpNorm_top_le_rpow_mul_rpow_freeHamiltonian (hd : finrank ℝ E < 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : (freeHamiltonian (E := E) F (1 / 2)).domain,
      eLpNorm (u : Lp F 2 (volume : Measure E)) ∞ volume ≤
        ENNReal.ofReal (C * ‖(u : Lp F 2 (volume : Measure E))‖ ^ (1 - (finrank ℝ E : ℝ) / 4) *
          ‖freeHamiltonian F (1 / 2) u‖ ^ ((finrank ℝ E : ℝ) / 4)) := by
  obtain ⟨C, hC₀, hC⟩ := exists_eLpNorm_top_le_rpow_mul_rpow_laplacian (E := E) (F := F) hd
  refine ⟨C, hC₀, fun u ↦ ?_⟩
  simpa only [norm_neg] using hC _ _ (laplacian_eq_neg_freeHamiltonian u)

end TauCeti
