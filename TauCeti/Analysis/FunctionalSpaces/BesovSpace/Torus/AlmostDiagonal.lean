/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Normed.Lp.DyadicWeight

/-!
# Almost diagonal series in periodic Besov spaces

Let `uₖ`, `k ∈ ℕ`, be formal Fourier series on the torus `𝕋ᵈ = UnitAddTorus d` whose
Littlewood–Paley blocks are concentrated near the `k`-th one: for a real number `N`,

`2^{ks} ‖Δⱼ uₖ‖_p ≤ K 2^{-N |j - k|} wₖ`, with `w ∈ ℓ^q`.

If `N > |s|`, then every Fourier coefficient of `∑ₖ uₖ` converges, and the sum is an element of
`B^s_{p,q}(𝕋ᵈ)` of norm `O(‖w‖)`
(`TauCeti.UnitAddTorus.BesovSpace.exists_hasSum_coeff_and_norm_le_of_littlewoodPaleyBlockLp_le`).
The spectra of the `uₖ` need not be localized in dyadic annuli; the tails of a term away from its
own block only have to decay fast enough. This is the periodic counterpart of
`TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_le`, with convergence
in the tempered distributions replaced by convergence of the Fourier coefficients.

The weighted interaction `2^{js} 2^{-N |j - k|} 2^{-ks}` of the blocks `j` and `k` is at most
`r^{|j - k|}` with `r = 2^{|s| - N} < 1`, so the weighted blocks of the sum are the row sums of a
matrix with geometric decay away from the diagonal
(`lp.exists_two_rpow_mul_norm_tsum_le_of_two_rpow_mul_norm_le`). A Fourier coefficient of
`uₖ` is a sum of coefficients of finitely many blocks, whose number depends on the frequency but not
on `k`, so the convergence of the rows gives that of the coefficients.

## References

* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, §2.8.
* H.-J. Schmeisser and H. Triebel, *Topics in Fourier Analysis and Function Spaces*, Wiley, 1987,
  Chapter 3 (the periodic Besov spaces).
-/

public section

open MeasureTheory
open scoped ENNReal lp

namespace TauCeti.UnitAddTorus.BesovSpace

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- The periodic Besov spaces live on `Lᵖ` for the product of the Haar probability measures on the
-- circle factors, the volume this scope gives; use it here as well.
open scoped TauCeti.UnitAddTorus.Haar

variable {φ : ContDiffBump (0 : EuclideanSpace ℝ d)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (1 ≤ q)]

/-- **Reconstruction from almost diagonal pieces.** Let `N` be a real number with `|s| < N` and let
`uₖ` be formal Fourier series. If `2^{ks} ‖Δⱼ uₖ‖_p ≤ K 2^{-N |j - k|} wₖ` for a sequence
`w ∈ ℓ^q`, then the Fourier coefficients of `∑ₖ uₖ` converge to those of an element of
`B^s_{p,q}(𝕋ᵈ)`, of norm at most `K ∑_{d ∈ ℤ} r^{|d|} ‖w‖` for `r = 2^{|s| - N} < 1`. -/
theorem exists_hasSum_coeff_and_norm_le_of_littlewoodPaleyBlockLp_le {N : ℝ} (hN : |s| < N) {K : ℝ}
    (hK : 0 ≤ K) (u : ℕ → (d → ℤ) → ℂ) (w : lp (fun _ : ℕ ↦ ℝ) q)
    (hu : ∀ j k : ℕ, 2 ^ (s * k) * ‖littlewoodPaleyBlockLp φ p j (u k)‖ ≤
      K * (2 : ℝ) ^ (-(N * |(j : ℝ) - k|)) * w k) :
    ∃ v : BesovSpace φ s p q, HasSum u v.coeff ∧
      ‖v‖ ≤ K * (∑' d : ℤ, ((2 : ℝ) ^ (|s| - N)) ^ d.natAbs) * ‖w‖ := by
  obtain ⟨hrow, a, ha, han⟩ :=
    lp.exists_two_rpow_mul_norm_tsum_le_of_two_rpow_mul_norm_le hN hK w hu
  -- A coefficient of `uₖ` is a sum of coefficients of finitely many blocks, uniformly in `k`.
  have hsum : HasSum u fun n ↦ ∑' k, u k n := Pi.hasSum.2 fun n ↦ Summable.hasSum <| by
    obtain ⟨J, hJ⟩ := φ.exists_le_two_pow_mul_rIn ‖latticePoint n‖
    refine (summable_sum fun j (_ : j ∈ Finset.range (J + 1)) ↦
      (hrow j).mapL (mFourierCoeffCLM p n)).congr fun k ↦ ?_
    simpa only [mFourierCoeffCLM_apply] using
      sum_mFourierCoeff_littlewoodPaleyBlockLp (p := p) hJ (u k)
  obtain ⟨v, hv, hvn⟩ := exists_coeff_eq_and_norm_le_of_forall_rpow_mul_norm_le (φ := φ) (s := s)
    (p := p) a fun j ↦ by
      rw [← (hasSum_littlewoodPaleyBlockLp hsum j).tsum_eq]
      exact ha j
  exact ⟨v, hv ▸ hsum, hvn.trans han⟩

end TauCeti.UnitAddTorus.BesovSpace
