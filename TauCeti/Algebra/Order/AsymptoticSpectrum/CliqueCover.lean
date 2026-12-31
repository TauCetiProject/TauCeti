/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Algebra.Order.AsymptoticSpectrum.FractionalCliqueCover
public import TauCeti.Algebra.Order.AsymptoticSpectrum.ShannonCapacity
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Bounds
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Operations

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.NumberTheory.Harmonic.Basic

/-!
# The asymptotic rank of a graph is its fractional clique cover number

For the cohomomorphism preorder on finite graphs, the rank of `G` is the clique cover number
`χ(Gᶜ)` of `G`. The `n`-th power of `G` is the strong power `G^⊠n`, whose fractional clique
cover number is the `n`-th power of that of `G`. The greedy harmonic bound therefore gives
`R(Gⁿ) ≤ H_{|V|ⁿ} χ_f(Gᶜ)ⁿ`. Taking `n`-th roots and letting `n → ∞`,
the harmonic factor tends to `1`, so the asymptotic rank of `G` is at most `χ_f(Gᶜ)`.
The reverse inequality holds
because the fractional clique cover number is a spectral point, hence at most the asymptotic
rank. For a graph with a vertex the asymptotic rank is the largest spectral value, so
`χ_f(Gᶜ)` is that largest value. Equivalently, `χ((G^⊠n)ᶜ)^{1/n}` tends to `χ_f(Gᶜ)`.

## Main results

* `TauCeti.asympRank_cohomLE`: the asymptotic rank of `G` is `χ_f(Gᶜ)`.
* `TauCeti.isGreatest_fractionalChromaticNumber_compl`: `χ_f(Gᶜ)` is the largest value at `G`
  of a point of the asymptotic spectrum of graphs.
* `TauCeti.tendsto_chromaticNumber_compl_strongPow_rpow`: `χ((G^⊠n)ᶜ)^{1/n}` tends to
  `χ_f(Gᶜ)`.

## References

* R. J. McEliece and E. C. Posner, *Hide and seek, data storage, and entropy*, Ann. Math.
  Statist. 42 (1971), 1706–1716.
* J. Zuiddam, *The asymptotic spectrum of graphs and the Shannon capacity*, Combinatorica 39
  (2019), arXiv:1807.00169, Remark 1.2 and §5.2.1.
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications and extensions*, 2022,
  Example 3.39.
-/

public section

open Filter Topology SimpleGraph

namespace TauCeti

open Classical in
/-- The rank of `Gⁿ` is at most `H_d χ_f(Gᶜ)ⁿ`, where `d` is the number of vertices of `Gⁿ`. -/
private theorem abstractRank_cohomLE_npowRec_le_harmonic_mul (G : FinGraph) (n : ℕ) :
    (abstractRank cohomLE (npowRec n G) : ℝ) ≤
      harmonic (Fintype.card G.V ^ n) * G.Gᶜ.fractionalChromaticNumber ^ n := by
  have hcard : Fintype.card (npowRec n G).V = Fintype.card G.V ^ n := by
    rw [Fintype.card_congr (G.npowRecIso n).toEquiv, Fintype.card_fun, Fintype.card_fin]
  have hα : (npowRec n G).Gᶜ.indepNum ≤ Fintype.card (npowRec n G).V := by
    obtain ⟨T, hT⟩ := (npowRec n G).Gᶜ.exists_isNIndepSet_indepNum
    exact hT.card_eq ▸ Finset.card_le_univ T
  have hχ := (chromaticNumber_toNat_le_harmonic_mul (npowRec n G).Gᶜ).trans
    (mul_le_mul_of_nonneg_right (Rat.cast_le.2 (harmonic_monotone hα))
      (fractionalChromaticNumber_nonneg _))
  have hrank : (abstractRank cohomLE (npowRec n G) : ℕ∞) =
      (npowRec n G).Gᶜ.chromaticNumber :=
    abstractRank_cohomLE _
  have htoNat : (npowRec n G).Gᶜ.chromaticNumber.toNat = abstractRank cohomLE (npowRec n G) := by
    rw [← hrank, ENat.toNat_natCast]
  have hfrac : (npowRec n G).Gᶜ.fractionalChromaticNumber =
      G.Gᶜ.fractionalChromaticNumber ^ n := by
    rw [fractionalChromaticNumber_congr (G.npowRecIso n).compl,
      fractionalChromaticNumber_compl_strongPow]
  rw [htoNat] at hχ
  rwa [hcard, hfrac] at hχ

open Classical in
/-- The `n`-th root of the rank of `Gⁿ` is at most `(1 + n log |V|)^{1/n}` times the fractional
clique cover number. -/
private theorem abstractRank_cohomLE_rpow_le (G : FinGraph) {n : ℕ} (hn : n ≠ 0) :
    (abstractRank cohomLE (npowRec n G) : ℝ) ^ (n : ℝ)⁻¹ ≤
      (1 + n * Real.log (Fintype.card G.V)) ^ (n : ℝ)⁻¹ *
        G.Gᶜ.fractionalChromaticNumber := by
  have hχ0 : 0 ≤ G.Gᶜ.fractionalChromaticNumber := fractionalChromaticNumber_nonneg _
  have hR := abstractRank_cohomLE_npowRec_le_harmonic_mul G n
  have hH0 : (0 : ℝ) ≤ harmonic (Fintype.card G.V ^ n) :=
    Rat.cast_nonneg.2 (harmonic_nonneg _)
  have hbound :
      (abstractRank cohomLE (npowRec n G) : ℝ) ^ (n : ℝ)⁻¹ ≤
        (harmonic (Fintype.card G.V ^ n) : ℝ) ^ (n : ℝ)⁻¹ *
          G.Gᶜ.fractionalChromaticNumber := by
    have := Real.rpow_le_rpow (z := (n : ℝ)⁻¹) (Nat.cast_nonneg _) hR
      (inv_nonneg.2 (Nat.cast_nonneg n))
    rwa [Real.mul_rpow hH0 (pow_nonneg hχ0 _), Real.pow_rpow_inv_natCast hχ0 hn] at this
  have hHle : (harmonic (Fintype.card G.V ^ n) : ℝ) ≤
      1 + n * Real.log (Fintype.card G.V) := by
    refine (harmonic_le_one_add_log _).trans ?_
    rw [Nat.cast_pow, Real.log_pow]
  have hHpow : (harmonic (Fintype.card G.V ^ n) : ℝ) ^ (n : ℝ)⁻¹ ≤
      (1 + n * Real.log (Fintype.card G.V)) ^ (n : ℝ)⁻¹ :=
    Real.rpow_le_rpow hH0 hHle (inv_nonneg.2 (Nat.cast_nonneg n))
  exact hbound.trans (mul_le_mul_of_nonneg_right hHpow hχ0)

open Classical in
/-- The asymptotic rank of a finite graph for `cohomLE` is at most its fractional clique cover
number. -/
private theorem asympRank_cohomLE_le (G : FinGraph) :
    asympRank cohomLE G ≤ G.Gᶜ.fractionalChromaticNumber := by
  have hlog : 0 ≤ Real.log (Fintype.card G.V) := Real.log_natCast_nonneg _
  have hlimR := tendsto_abstractRank_npowRec_rpow isStrassenPreorder_cohomLE G
  have hlimU : Tendsto (fun n : ℕ ↦
      (1 + n * Real.log (Fintype.card G.V)) ^ (n : ℝ)⁻¹ *
        G.Gᶜ.fractionalChromaticNumber) atTop
      (𝓝 G.Gᶜ.fractionalChromaticNumber) := by
    simpa using (Real.tendsto_one_add_natCast_mul_rpow_inv hlog).mul_const _
  refine le_of_tendsto_of_tendsto hlimR hlimU ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact abstractRank_cohomLE_rpow_le G (Nat.pos_iff_ne_zero.1 hn)

open Classical in
/-- **McEliece–Posner.** For every finite graph `G`, including the empty graph, the asymptotic
rank for the cohomomorphism preorder `cohomLE` equals the fractional clique cover number, that is,
the fractional chromatic number `χ_f(Gᶜ)` of the complement. Here `cohomLE G H` means that there
is a homomorphism from `Gᶜ` to `Hᶜ`. -/
theorem asympRank_cohomLE (G : FinGraph) :
    asympRank cohomLE G = G.Gᶜ.fractionalChromaticNumber :=
  le_antisymm (asympRank_cohomLE_le G)
    (AsymptoticSpectrum.apply_le_asympRank isStrassenPreorder_cohomLE
      fractionalChromaticNumber_compl_mem_asymptoticSpectrum G)

open Classical in
/-- **McEliece–Posner.** For every finite graph `G`, including the empty graph, the fractional
clique cover number `χ_f(Gᶜ)` is the largest value `φ G` among the points `φ` of the asymptotic
spectrum of the cohomomorphism preorder `cohomLE`, and the fractional clique cover number itself
attains it. -/
theorem isGreatest_fractionalChromaticNumber_compl (G : FinGraph) :
    IsGreatest ((fun φ ↦ φ G) '' asymptoticSpectrum cohomLE)
      G.Gᶜ.fractionalChromaticNumber := by
  refine ⟨⟨_, fractionalChromaticNumber_compl_mem_asymptoticSpectrum, rfl⟩, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  rw [← asympRank_cohomLE G]
  exact AsymptoticSpectrum.apply_le_asympRank isStrassenPreorder_cohomLE hψ G

open Classical in
/-- **McEliece–Posner.** For every finite graph `G`, the clique cover numbers of the strong
powers `G^⊠n` satisfy `χ((G^⊠n)ᶜ)^{1/n} → χ_f(Gᶜ)` as `n → ∞`. This identifies the asymptotic
growth of integral clique covers with the fractional clique cover number. -/
theorem tendsto_chromaticNumber_compl_strongPow_rpow (G : FinGraph) :
    Tendsto (fun n : ℕ ↦ ((G.G.strongPow n)ᶜ.chromaticNumber.toNat : ℝ) ^ (n : ℝ)⁻¹) atTop
      (𝓝 G.Gᶜ.fractionalChromaticNumber) := by
  have hrank (n : ℕ) :
      (G.G.strongPow n)ᶜ.chromaticNumber.toNat = abstractRank cohomLE (npowRec n G) := by
    rw [← abstractRank_cohomLE_npowRec, ENat.toNat_natCast]
  simp_rw [hrank]
  simpa [asympRank_cohomLE] using
    tendsto_abstractRank_npowRec_rpow isStrassenPreorder_cohomLE G

end TauCeti
