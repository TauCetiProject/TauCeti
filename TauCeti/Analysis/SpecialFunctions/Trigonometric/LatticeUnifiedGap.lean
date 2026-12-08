/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum

/-!
# Lattice spectral gap, dimensionless mass constant, and unified lattice gap

On the open `N`-site tight-binding chain the two lowest levels of `H = -t · A(P_N)` (`t > 0`)
are `-2 t cos (π / (N + 1))` and `-2 t cos (2π / (N + 1))` (Brouwer–Haemers, *Spectra of Graphs*,
Springer Universitext (2012), §1.4.4, p. 9), so their difference in units of `t` is
`chainSpectralGap N`. The dimensionless mass constant is `massConstantSq d = C_N(d)² - 1`, where
`coherenceConstantSq d` is the closed form of the squared energy–position uncertainty ratio of the
maximal-current state on the `d`-site open chain, and the unified lattice gap is the smaller of
the two.

The bounds `1 < coherenceConstantSq d < π² / 3 - 2` for `4 ≤ d` are proved over Mathlib in
`leanprover-community/physlib`, `PhyslibAlpha/CondensedMatter/TightBindingChain/MaxCurrentState/`
(`UncertaintyRatio.lean`, `TightBindingChain.one_lt_uncertaintyRatio`, and
`LongChainMonotonicity.lean`, `TightBindingChain.uncertaintyRatio_lt_sqrt_pi_sq_div_three_sub_two`).
The general statements here take them as hypotheses; the values at `d = 2, 3, 4` are proved.

## Main results

* `two_mul_cos_two_pi_div_mem_adjSpectrum`, `chainSpectralGap_eq_largestEigenvalue_sub`: the gap is
  `λ₁(P_N)` minus the second eigenvalue of `adjSpectrum_pathGraph`.
* `chainSpectralGap_pos`, `chainSpectralGap_four`: positive for `2 ≤ N`, and `φ - (φ - 1) = 1` at
  `N = 4` (`largestEigenvalue_pathGraph_four`).
* `massConstantSq_two`, `massConstantSq_three`, `massConstantSq_four_eq`: `0`, `0`,
  `(94 - 42 √5) / 5`.
* `massConstantSq_pos`, `massConstantSq_lt`: from `1 < C_N(d)²` and `C_N(d)² < π² / 3 - 2`.
* `latticeUnifiedGap_pos`, `latticeUnifiedGap_four_four`.
* `mandelstamTammRatio_two`, `mandelstamTammRatio_three`, `mandelstamTammRatio_lt_one`,
  `one_sub_mandelstamTammRatio`: the Mandelstam–Tamm / Cramér–Rao ratio `1 / C_N(d)²` of the
  maximal-current state is attained at `d = 2, 3`, missed once `1 < C_N(d)²`, and its deficit is
  `massConstantSq d / C_N(d)²`.

The ratio `⟨J⟩² / (4 Var H · Var X)` of the maximal-current state equals `1 / C_N(d)²` in physlib
(`PhyslibAlpha/CondensedMatter/TightBindingChain/MaxCurrentState/MandelstamTamm.lean`,
`TightBindingChain.mandelstamTammRatio_maxCurrentState`), where `⟨J⟩² ≤ 4 Var H · Var X` is both
Mandelstam–Tamm and the quantum Cramér–Rao bound (`Current/MandelstamTamm.lean`,
`TightBindingChain.mandelstam_tamm`, `TightBindingChain.cramer_rao`).
-/

@[expose] public section

namespace TauCeti.TightBinding

open Real

/-- The angle `θ_d = π / (d + 1)`. -/
noncomputable def theta (d : ℕ) : ℝ := π / ((d : ℝ) + 1)

/-- Closed form of `C_N(d)²`, the squared energy–position uncertainty ratio of the
maximal-current state on the `d`-site open chain. -/
noncomputable def coherenceConstantSq (d : ℕ) : ℝ :=
  2 * ((d : ℝ) - 1) / (((d : ℝ) + 1) * cos (theta d) ^ 2) *
    (((((d : ℝ) + 1) ^ 2 + 2) / 6) * sin (theta d) ^ 2 - 1)

/-- Dimensionless spectral gap `2 cos (π / (N + 1)) - 2 cos (2π / (N + 1))` of the open chain,
in units of the hopping `|t|`. -/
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

/-- The chain spectral gap is `λ₁(P_N)` minus the second eigenvalue. -/
theorem chainSpectralGap_eq_largestEigenvalue_sub (N : ℕ) [Nonempty (Fin N)] :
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
  simp only [massConstantSq, coherenceConstantSq, theta, Nat.cast_ofNat]
  rw [show (2 : ℝ) + 1 = 3 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num]
  rw [cos_pi_div_three, sin_pi_div_three]
  have h3 : (√3) ^ 2 = (3 : ℝ) := sq_sqrt (by norm_num)
  have hs : (√3 / 2) ^ 2 = (3 : ℝ) / 4 := by rw [div_pow, h3]; norm_num
  simp [hs]; norm_num

/-- The mass constant vanishes at `d = 3`. -/
theorem massConstantSq_three : massConstantSq 3 = 0 := by
  simp only [massConstantSq, coherenceConstantSq, theta, Nat.cast_ofNat]
  rw [show (3 : ℝ) + 1 = 4 by norm_num, show (3 : ℝ) - 1 = 2 by norm_num]
  rw [cos_pi_div_four, sin_pi_div_four]
  have h2 : (√2) ^ 2 = (2 : ℝ) := sq_sqrt (by norm_num)
  have hs : (√2 / 2) ^ 2 = (2 : ℝ) / 4 := by rw [div_pow, h2]; norm_num
  simp [hs]; norm_num

/-- Closed form of the mass constant at `d = 4`. -/
theorem massConstantSq_four_eq : massConstantSq 4 = (94 - 42 * √5) / 5 := by
  simp only [massConstantSq, coherenceConstantSq, theta, Nat.cast_ofNat]
  rw [show (4 : ℝ) + 1 = 5 by norm_num, show (4 : ℝ) - 1 = 3 by norm_num]
  have hc0 : cos (π / 5) = (1 + √5) / 4 := cos_pi_div_five
  have hs5 : (√5) ^ 2 = (5 : ℝ) := sq_sqrt (by norm_num)
  have hcos2 : cos (π / 5) ^ 2 = (3 + √5) / 8 := by
    rw [hc0]; ring_nf; simp [hs5]; ring
  have hsin2 : sin (π / 5) ^ 2 = (5 - √5) / 8 := by
    have : sin (π / 5) ^ 2 = 1 - cos (π / 5) ^ 2 := by
      rw [← sin_sq_add_cos_sq (π / 5)]; ring
    rw [this, hcos2]; ring
  rw [hcos2, hsin2]
  ring_nf; field_simp; ring_nf; simp [hs5]; ring

/-- If `1 < C_N(d)²` (physlib `TightBindingChain.one_lt_uncertaintyRatio`, `4 ≤ d`), the mass
constant is positive. -/
theorem massConstantSq_pos {d : ℕ} (hC : 1 < coherenceConstantSq d) : 0 < massConstantSq d :=
  sub_pos.mpr hC

/-- If `C_N(d)² < π² / 3 - 2` (physlib
`TightBindingChain.uncertaintyRatio_lt_sqrt_pi_sq_div_three_sub_two`, `4 ≤ d`), the mass constant
is below `π² / 3 - 3`. -/
theorem massConstantSq_lt {d : ℕ} (hC : coherenceConstantSq d < π ^ 2 / 3 - 2) :
    massConstantSq d < π ^ 2 / 3 - 3 := by
  unfold massConstantSq
  linarith

/-- The unified lattice gap is positive for `2 ≤ N` once `1 < C_N(d)²`
(physlib `TightBindingChain.one_lt_uncertaintyRatio`, `4 ≤ d`). -/
theorem latticeUnifiedGap_pos {N d : ℕ} (hN : 2 ≤ N) (hC : 1 < coherenceConstantSq d) :
    0 < latticeUnifiedGap N d :=
  lt_min (chainSpectralGap_pos hN) (massConstantSq_pos hC)

/-- At `N = d = 4` the mass constant is the smaller gap, and the unified gap is positive. -/
theorem latticeUnifiedGap_four_four :
    latticeUnifiedGap 4 4 = massConstantSq 4 ∧ 0 < latticeUnifiedGap 4 4 := by
  have h5 : (2.2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h6 : √5 < (2.237 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hm : latticeUnifiedGap 4 4 = massConstantSq 4 := by
    rw [latticeUnifiedGap, chainSpectralGap_four]
    refine min_eq_right ?_
    rw [massConstantSq_four_eq]
    linarith
  refine ⟨hm, ?_⟩
  rw [hm, massConstantSq_four_eq]
  linarith

/-- The Mandelstam–Tamm / Cramér–Rao ratio `⟨J⟩² / (4 Var H · Var X) = 1 / C_N(d)²` of the
maximal-current state (physlib `TightBindingChain.mandelstamTammRatio_maxCurrentState`). -/
noncomputable def mandelstamTammRatio (d : ℕ) : ℝ := 1 / coherenceConstantSq d

/-- Mandelstam–Tamm and Cramér–Rao are attained at `d = 2`. -/
theorem mandelstamTammRatio_two : mandelstamTammRatio 2 = 1 := by
  have h := massConstantSq_two
  rw [massConstantSq, sub_eq_zero] at h
  rw [mandelstamTammRatio, h, div_one]

/-- Mandelstam–Tamm and Cramér–Rao are attained at `d = 3`. -/
theorem mandelstamTammRatio_three : mandelstamTammRatio 3 = 1 := by
  have h := massConstantSq_three
  rw [massConstantSq, sub_eq_zero] at h
  rw [mandelstamTammRatio, h, div_one]

/-- Once `1 < C_N(d)²` (physlib `TightBindingChain.one_lt_uncertaintyRatio`, `4 ≤ d`), both bounds
are missed. -/
theorem mandelstamTammRatio_lt_one {d : ℕ} (hC : 1 < coherenceConstantSq d) :
    mandelstamTammRatio d < 1 := by
  rw [mandelstamTammRatio]
  exact (div_lt_one (by linarith)).mpr hC

/-- The deficit of the Mandelstam–Tamm ratio is the mass constant over `C_N(d)²`. -/
theorem one_sub_mandelstamTammRatio {d : ℕ} (hC : coherenceConstantSq d ≠ 0) :
    1 - mandelstamTammRatio d = massConstantSq d / coherenceConstantSq d := by
  rw [mandelstamTammRatio, massConstantSq]
  field_simp

end TauCeti.TightBinding
