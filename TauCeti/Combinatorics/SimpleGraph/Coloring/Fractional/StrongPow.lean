/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Bounds
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Operations

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.Harmonic.Basic

/-!
# Clique covers of strong powers of a graph

The `n`-th power of a finite graph `G` is the strong power `G^⊠n`, whose fractional clique
cover number is the `n`-th power of that of `G`. The greedy harmonic bound therefore gives
`χ((G^⊠n)ᶜ) ≤ H_{|V|ⁿ} χ_f(Gᶜ)ⁿ`, while
`χ_f(Gᶜ)ⁿ ≤ χ((G^⊠n)ᶜ)`. Taking `n`-th roots and letting `n → ∞`, the harmonic factor tends to
`1`, so `χ((G^⊠n)ᶜ)^{1/n}` tends to `χ_f(Gᶜ)` for every finite simple graph, including the empty
graph.

## Main results

* `SimpleGraph.chromaticNumber_compl_strongPow_toNat_le_harmonic_mul`: the harmonic upper bound
  for the clique cover number of a strong power.
* `SimpleGraph.chromaticNumber_compl_strongPow_toNat_rpow_le`: the corresponding bound on its
  `n`-th root.
* `SimpleGraph.tendsto_chromaticNumber_compl_strongPow_rpow`: `χ((G^⊠n)ᶜ)^{1/n}` tends to
  `χ_f(Gᶜ)`.

## References

* R. J. McEliece and E. C. Posner, *Hide and seek, data storage, and entropy*, Ann. Math.
  Statist. 42 (1971), 1706–1716.
-/

public section

open Filter Topology SimpleGraph

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The clique cover number of the `n`-th strong power of `G` is at most `H_d χ_f(Gᶜ)ⁿ`, where
`d = |V|ⁿ` is the number of vertices of the strong power. -/
theorem chromaticNumber_compl_strongPow_toNat_le_harmonic_mul (G : SimpleGraph V) (n : ℕ) :
    ((G.strongPow n)ᶜ.chromaticNumber.toNat : ℝ) ≤
      harmonic (Fintype.card V ^ n) * Gᶜ.fractionalChromaticNumber ^ n := by
  have hcard : Fintype.card (Fin n → V) = Fintype.card V ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hα : (G.strongPow n)ᶜ.indepNum ≤ Fintype.card (Fin n → V) := by
    obtain ⟨T, hT⟩ := (G.strongPow n)ᶜ.exists_isNIndepSet_indepNum
    exact hT.card_eq ▸ Finset.card_le_univ T
  have hχ := (chromaticNumber_toNat_le_harmonic_mul (G.strongPow n)ᶜ).trans
    (mul_le_mul_of_nonneg_right (Rat.cast_le.2 (TauCeti.harmonic_monotone hα))
      (fractionalChromaticNumber_nonneg _))
  rwa [hcard, fractionalChromaticNumber_compl_strongPow] at hχ

open Classical in
/-- The `n`-th root of the clique cover number of the `n`-th strong power of `G` is at most
`(1 + n log |V|)^{1/n}` times the fractional clique cover number. -/
theorem chromaticNumber_compl_strongPow_toNat_rpow_le (G : SimpleGraph V) {n : ℕ}
    (hn : n ≠ 0) :
    ((G.strongPow n)ᶜ.chromaticNumber.toNat : ℝ) ^ (n : ℝ)⁻¹ ≤
      (1 + n * Real.log (Fintype.card V)) ^ (n : ℝ)⁻¹ *
        Gᶜ.fractionalChromaticNumber := by
  have hχ0 : 0 ≤ Gᶜ.fractionalChromaticNumber := fractionalChromaticNumber_nonneg _
  have hR := chromaticNumber_compl_strongPow_toNat_le_harmonic_mul G n
  have hH0 : (0 : ℝ) ≤ harmonic (Fintype.card V ^ n) :=
    Rat.cast_nonneg.2 (TauCeti.harmonic_nonneg _)
  have hbound :
      ((G.strongPow n)ᶜ.chromaticNumber.toNat : ℝ) ^ (n : ℝ)⁻¹ ≤
        (harmonic (Fintype.card V ^ n) : ℝ) ^ (n : ℝ)⁻¹ *
          Gᶜ.fractionalChromaticNumber := by
    have := Real.rpow_le_rpow (z := (n : ℝ)⁻¹) (Nat.cast_nonneg _) hR
      (inv_nonneg.2 (Nat.cast_nonneg n))
    rwa [Real.mul_rpow hH0 (pow_nonneg hχ0 _), Real.pow_rpow_inv_natCast hχ0 hn] at this
  have hHle : (harmonic (Fintype.card V ^ n) : ℝ) ≤
      1 + n * Real.log (Fintype.card V) := by
    refine (harmonic_le_one_add_log _).trans ?_
    rw [Nat.cast_pow, Real.log_pow]
  have hHpow : (harmonic (Fintype.card V ^ n) : ℝ) ^ (n : ℝ)⁻¹ ≤
      (1 + n * Real.log (Fintype.card V)) ^ (n : ℝ)⁻¹ :=
    Real.rpow_le_rpow hH0 hHle (inv_nonneg.2 (Nat.cast_nonneg n))
  exact hbound.trans (mul_le_mul_of_nonneg_right hHpow hχ0)

open Classical in
/-- **McEliece–Posner.** For every finite graph `G`, the clique cover numbers of the strong
powers `G^⊠n` satisfy `χ((G^⊠n)ᶜ)^{1/n} → χ_f(Gᶜ)` as `n → ∞`. This identifies the asymptotic
growth of integral clique covers with the fractional clique cover number. -/
theorem tendsto_chromaticNumber_compl_strongPow_rpow (G : SimpleGraph V) :
    Tendsto (fun n : ℕ ↦ ((G.strongPow n)ᶜ.chromaticNumber.toNat : ℝ) ^ (n : ℝ)⁻¹) atTop
      (𝓝 Gᶜ.fractionalChromaticNumber) := by
  have hχ0 : 0 ≤ Gᶜ.fractionalChromaticNumber := fractionalChromaticNumber_nonneg _
  have hlog : 0 ≤ Real.log (Fintype.card V) := Real.log_natCast_nonneg _
  have hlimU : Tendsto (fun n : ℕ ↦
      (1 + n * Real.log (Fintype.card V)) ^ (n : ℝ)⁻¹ *
        Gᶜ.fractionalChromaticNumber) atTop
      (𝓝 Gᶜ.fractionalChromaticNumber) := by
    simpa using (Real.tendsto_one_add_natCast_mul_rpow_inv hlog).mul_const _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimU ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hlow : Gᶜ.fractionalChromaticNumber ^ n ≤
        ((G.strongPow n)ᶜ.chromaticNumber.toNat : ℝ) := by
      rw [← fractionalChromaticNumber_compl_strongPow (G := G) n]
      exact (card_div_indepNum_le_fractionalChromaticNumber (G := (G.strongPow n)ᶜ)).2
    have := Real.rpow_le_rpow (z := (n : ℝ)⁻¹) (pow_nonneg hχ0 n) hlow
      (inv_nonneg.2 (Nat.cast_nonneg n))
    rwa [Real.pow_rpow_inv_natCast hχ0 (Nat.pos_iff_ne_zero.1 hn)] at this
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact chromaticNumber_compl_strongPow_toNat_rpow_le G (Nat.pos_iff_ne_zero.1 hn)

end SimpleGraph
