/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.TightBindingCoherencePos

/-!
# Lattice spectral gap, dimensionless mass constant, and unified lattice gap

On the open `N`-site tight-binding chain with `2 ≤ N` the two lowest levels of `H = -t · A(P_N)`
(`t > 0`) are `-2 t cos (π / (N + 1))` and `-2 t cos (2π / (N + 1))` (Brouwer–Haemers, *Spectra
of Graphs*, Springer Universitext (2012), §1.4.4, p. 9), so their difference in units of `t` is
`chainSpectralGap N`. The dimensionless mass constant is `massConstantSq d = C_N(d)² - 1`, where
`coherenceConstantSq d` is a closed form in the size `d` only; for `2 ≤ d` and nonzero hopping it
is the squared energy–position uncertainty ratio of the maximal-current state on the `d`-site open
chain. The unified lattice gap is the smaller of the two.

Every statement is proved here: `1 < C_N(d)²` for `4 ≤ d` is `one_lt_coherenceConstantSq`
(`TightBindingCoherencePos`), which is also `TightBindingChain.one_lt_uncertaintyRatio` in physlib.

## Main results

* `two_mul_cos_two_pi_div_mem_adjSpectrum`, `le_two_mul_cos_two_pi_div_of_mem_adjSpectrum`,
  `chainSpectralGap_eq_largestEigenvalue_sub`: for `2 ≤ N`, `2 cos (2π / (N + 1))` is the greatest
  eigenvalue of `A(P_N)` strictly below `λ₁(P_N)`, and the gap is `λ₁(P_N)` minus it.
* `chainSpectralGap_pos`, `chainSpectralGap_four`: positive for `2 ≤ N`, and `φ - (φ - 1) = 1` at
  `N = 4` (`largestEigenvalue_pathGraph_four`).
* `massConstantSq_two`, `massConstantSq_three`, `massConstantSq_four_eq`: `0`, `0`,
  `(94 - 42 √5) / 5`.
* `massConstantSq_pos`, `massConstantSq_eq_zero_iff`: positive for every `d ≥ 4`, and for `2 ≤ d`
  zero exactly at `d = 2, 3`.
* `latticeUnifiedGap_pos`, `latticeUnifiedGap_four_four`.
* `mandelstamTammRatio_two`, `mandelstamTammRatio_three`, `mandelstamTammRatio_lt_one`,
  `one_sub_mandelstamTammRatio`: the closed form `1 / C_N(d)²` equals `1` at `d = 2, 3`, is below
  `1` for every `d ≥ 4`, and its deficit is `massConstantSq d / C_N(d)²`.

These are size-only closed forms. For at least two sites and nonzero hopping, the ratio
`⟨J⟩² / (4 Var H · Var X)` of the maximal-current state equals `1 / C_N(d)²` in physlib
(`PhyslibAlpha/CondensedMatter/TightBindingChain/MaxCurrentState/MandelstamTamm.lean`,
`TightBindingChain.mandelstamTammRatio_maxCurrentState`), where `⟨J⟩² ≤ 4 Var H · Var X` is both
Mandelstam–Tamm and the quantum Cramér–Rao bound (`Current/MandelstamTamm.lean`,
`TightBindingChain.mandelstam_tamm`, `TightBindingChain.cramer_rao`).
-/

@[expose] public section

namespace TauCeti.TightBinding

open Real

/-- Dimensionless spectral gap `2 cos (π / (N + 1)) - 2 cos (2π / (N + 1))` of the open chain,
in units of the hopping `|t|`; it is the gap between the two largest eigenvalues of `A(P_N)` for
`2 ≤ N` (`chainSpectralGap_eq_largestEigenvalue_sub`). -/
noncomputable def chainSpectralGap (N : ℕ) : ℝ :=
  2 * cos (π / (N + 1)) - 2 * cos (2 * π / (N + 1))

/-- Dimensionless mass constant `C_N(d)² - 1`. -/
noncomputable def massConstantSq (d : ℕ) : ℝ := coherenceConstantSq d - 1

/-- Unified lattice gap: the smaller of the chain spectral gap and the mass constant. -/
noncomputable def latticeUnifiedGap (N d : ℕ) : ℝ := min (chainSpectralGap N) (massConstantSq d)

/-- The open-chain spectral gap is positive for `2 ≤ N`. -/
theorem chainSpectralGap_pos {N : ℕ} (hN : 2 ≤ N) : 0 < chainSpectralGap N := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hle : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h := cos_lt_cos_of_nonneg_of_le_pi (x := π / (N + 1)) (y := 2 * π / (N + 1))
    (by positivity) ((div_le_iff₀ hN1).mpr (by nlinarith [pi_pos]))
    (div_lt_div_of_pos_right (by linarith [pi_pos]) hN1)
  unfold chainSpectralGap
  linarith

/-- The second eigenvalue `2 cos (2π / (N + 1))` of `A(P_N)` lies in its spectrum for `2 ≤ N`
(`adjSpectrum_pathGraph`, `j = 1`). -/
theorem two_mul_cos_two_pi_div_mem_adjSpectrum {N : ℕ} (hN : 2 ≤ N) :
    2 * cos (2 * π / (N + 1)) ∈ (SimpleGraph.pathGraph N).adjSpectrum := by
  rw [SimpleGraph.adjSpectrum_pathGraph]
  refine Multiset.mem_map.2 ⟨1, Multiset.mem_range.2 (by omega), ?_⟩
  push_cast
  ring_nf

/-- For `2 ≤ N`, `2 cos (2π / (N + 1))` is the greatest eigenvalue of `A(P_N)` strictly below
`λ₁(P_N)`. -/
theorem le_two_mul_cos_two_pi_div_of_mem_adjSpectrum {N : ℕ} [Nonempty (Fin N)] {μ : ℝ}
    (hμ : μ ∈ (SimpleGraph.pathGraph N).adjSpectrum)
    (hlt : μ < (SimpleGraph.pathGraph N).largestEigenvalue) :
    μ ≤ 2 * cos (2 * π / (N + 1)) := by
  rw [SimpleGraph.adjSpectrum_pathGraph] at hμ
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hμ
  have hj_lt : j < N := Multiset.mem_range.1 hj
  have hn : (0 : ℝ) < N + 1 := by positivity
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [SimpleGraph.largestEigenvalue_pathGraph] at hlt
    simp at hlt
  · have h1 : (2 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj0
    have hjn : (j : ℝ) + 1 ≤ N + 1 := by exact_mod_cast Nat.succ_le_succ hj_lt.le
    have hle : 2 * π / (N + 1) ≤ π * ((j : ℝ) + 1) / (N + 1) :=
      div_le_div_of_nonneg_right (by nlinarith [pi_pos]) hn.le
    have hπ : π * ((j : ℝ) + 1) / (N + 1) ≤ π := by
      rw [div_le_iff₀ hn]; nlinarith [pi_pos]
    linarith [cos_le_cos_of_nonneg_of_le_pi (by positivity) hπ hle]

/-- For `2 ≤ N`, the chain spectral gap is `λ₁(P_N)` minus the second eigenvalue
`2 cos (2π / (N + 1))` (`two_mul_cos_two_pi_div_mem_adjSpectrum`,
`le_two_mul_cos_two_pi_div_of_mem_adjSpectrum`). -/
theorem chainSpectralGap_eq_largestEigenvalue_sub {N : ℕ} (_hN : 2 ≤ N) [Nonempty (Fin N)] :
    chainSpectralGap N =
      (SimpleGraph.pathGraph N).largestEigenvalue - 2 * cos (2 * π / (N + 1)) := by
  rw [SimpleGraph.largestEigenvalue_pathGraph, chainSpectralGap]

/-- At `N = 4` the spectral gap is `φ - (φ - 1) = 1`. -/
theorem chainSpectralGap_four : chainSpectralGap 4 = 1 := by
  have hφ : 2 * cos (π / 5) = goldenRatio := by
    rw [← SimpleGraph.largestEigenvalue_pathGraph_four, SimpleGraph.largestEigenvalue_pathGraph]
    norm_num
  have h2 : 2 * cos (2 * π / 5) = goldenRatio ^ 2 - 2 := by
    rw [← hφ, show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul]; ring
  have h5 : ((4 : ℕ) : ℝ) + 1 = 5 := by norm_num
  rw [chainSpectralGap, h5, h2, hφ, goldenRatio_sq]
  ring

/-- The mass constant vanishes at `d = 2`. -/
theorem massConstantSq_two : massConstantSq 2 = 0 := by
  rw [massConstantSq, coherenceConstantSq_two, sub_self]

/-- The mass constant vanishes at `d = 3`. -/
theorem massConstantSq_three : massConstantSq 3 = 0 := by
  rw [massConstantSq, coherenceConstantSq_three, sub_self]

/-- Closed form of the mass constant at `d = 4`. -/
theorem massConstantSq_four_eq : massConstantSq 4 = (94 - 42 * √5) / 5 := by
  rw [massConstantSq, coherenceConstantSq_four_eq]
  ring

/-- The mass constant is positive for every `d ≥ 4` (`one_lt_coherenceConstantSq`). -/
theorem massConstantSq_pos {d : ℕ} (hd : 4 ≤ d) : 0 < massConstantSq d :=
  sub_pos.mpr (one_lt_coherenceConstantSq d hd)

/-- For `2 ≤ d`, the mass constant vanishes exactly at `d = 2, 3`. -/
theorem massConstantSq_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) :
    massConstantSq d = 0 ↔ d = 2 ∨ d = 3 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hne
    exact (massConstantSq_pos (by omega)).ne' h
  · rintro (rfl | rfl)
    exacts [massConstantSq_two, massConstantSq_three]

/-- The unified lattice gap is positive for `2 ≤ N` and `4 ≤ d`. -/
theorem latticeUnifiedGap_pos {N d : ℕ} (hN : 2 ≤ N) (hd : 4 ≤ d) :
    0 < latticeUnifiedGap N d :=
  lt_min (chainSpectralGap_pos hN) (massConstantSq_pos hd)

/-- At `N = d = 4` the mass constant is the smaller gap; positivity is `latticeUnifiedGap_pos`. -/
theorem latticeUnifiedGap_four_four : latticeUnifiedGap 4 4 = massConstantSq 4 := by
  have h5 : (2.2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [latticeUnifiedGap, chainSpectralGap_four]
  refine min_eq_right ?_
  rw [massConstantSq_four_eq]
  linarith

/-- The closed form `1 / C_N(d)²`, a function of the size `d` only. For `2 ≤ d` and nonzero
hopping it is the Mandelstam–Tamm / Cramér–Rao ratio `⟨J⟩² / (4 Var H · Var X)` of the
maximal-current state (physlib `TightBindingChain.mandelstamTammRatio_maxCurrentState`). -/
noncomputable def mandelstamTammRatio (d : ℕ) : ℝ := 1 / coherenceConstantSq d

/-- The closed form equals `1` at `d = 2` (with nonzero hopping, Mandelstam–Tamm and Cramér–Rao
are attained). -/
theorem mandelstamTammRatio_two : mandelstamTammRatio 2 = 1 := by
  rw [mandelstamTammRatio, coherenceConstantSq_two, div_one]

/-- The closed form equals `1` at `d = 3` (with nonzero hopping, Mandelstam–Tamm and Cramér–Rao
are attained). -/
theorem mandelstamTammRatio_three : mandelstamTammRatio 3 = 1 := by
  rw [mandelstamTammRatio, coherenceConstantSq_three, div_one]

/-- From `d = 4` on the closed form is below `1` (with nonzero hopping, Mandelstam–Tamm and
Cramér–Rao are both missed). -/
theorem mandelstamTammRatio_lt_one {d : ℕ} (hd : 4 ≤ d) : mandelstamTammRatio d < 1 := by
  have h := one_lt_coherenceConstantSq d hd
  rw [mandelstamTammRatio]
  exact (div_lt_one (by linarith)).mpr h

/-- The deficit of the Mandelstam–Tamm ratio is the mass constant over `C_N(d)²`. -/
theorem one_sub_mandelstamTammRatio {d : ℕ} (hC : coherenceConstantSq d ≠ 0) :
    1 - mandelstamTammRatio d = massConstantSq d / coherenceConstantSq d := by
  simpa only [mandelstamTammRatio, massConstantSq] using (one_sub_div (a := (1 : ℝ)) hC)

end TauCeti.TightBinding

namespace TauCeti.goldenRatio

/-- Spectral discrete lattice gap of the open path: `λ₁(P_N) - λ₂(P_N)`.
Overlap on Mathlib: `Real.cos` and `SimpleGraph.pathGraph`. At `N = 4` the gap equals `1`
because `λ₁(P₄) = Real.goldenRatio` (`SimpleGraph.largestEigenvalue_pathGraph_four`).
Hypothesis in PhyslibAlpha, `CondensedMatter.TightBindingChain`: the open Hamiltonian is
`E0·I - t·A(pathGraph N)` (`inner_openHamiltonian_eq_adjMatrix`, #2096), and the gap is
stated for `2 ≤ N`. -/
noncomputable def spectralDiscreteLatticeGap (N : ℕ) : ℝ :=
  TightBinding.chainSpectralGap N

theorem spectralDiscreteLatticeGap_four : spectralDiscreteLatticeGap 4 = 1 :=
  TightBinding.chainSpectralGap_four

namespace invariant.adimensional

open Real

/-- Dimensionless mass `C_N(d)² - 1`. Overlap on Mathlib: `Real.goldenRatio` through
`mass 4 = (94 - 42 √5) / 5`. Hypothesis in PhyslibAlpha: `one_lt_uncertaintyRatio` of the
maximal-current state. For `2 ≤ d`, `mass d = 0` exactly at `d = 2` or `d = 3`; for
`4 ≤ d`, `0 < mass d`. -/
noncomputable def mass (d : ℕ) : ℝ :=
  TightBinding.massConstantSq d

theorem mass_four_eq : mass 4 = (94 - 42 * √5) / 5 :=
  TightBinding.massConstantSq_four_eq

/-- Mandelstam–Tamm ratio `1 / C_N(d)²`. Equals `1` at `d = 2, 3` and is strictly below `1`
for `4 ≤ d`. Hypothesis: nonzero hopping, as in Physlib
`mandelstamTammRatio_maxCurrentState`. -/
noncomputable def mandelstamTamm (d : ℕ) : ℝ :=
  TightBinding.mandelstamTammRatio d

end invariant.adimensional

end TauCeti.goldenRatio
