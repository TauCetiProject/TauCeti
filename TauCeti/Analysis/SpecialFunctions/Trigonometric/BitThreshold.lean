/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum

/-!

# Dimensional bit-gate availability threshold

Connects the dimensional threshold factor `bitsAvailable d cm = ((d : ℝ) - 3) * cm + 1`
to the path-graph spectral coherence factor `(SimpleGraph.pathGraph N).largestEigenvalue / 2`
established in `TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum`.

At `d = 3`, the dimensional excess `((d : ℝ) - 3) * cm` vanishes identically and
`bitsAvailable 3 cm = 1`, whereas for `d ≥ 4` (the minimal dimension supporting four-dimensional
Dirac gamma representations and Minkowski `3 + 1` causal structure), any positive spectral
invariant `cm > 0` yields `1 < bitsAvailable d cm`. Evaluating at the four-site chain `P₄`
specializes `cm` to `Real.goldenRatio / 2` via `SimpleGraph.largestEigenvalue_pathGraph_four`.

## Main results

* `TightBinding.pathCoherenceFactor`: `(SimpleGraph.pathGraph N).largestEigenvalue / 2`.
* `TightBinding.pathCoherenceFactor_four`: equals `Real.goldenRatio / 2`.
* `TightBinding.pathCoherenceFactor_pos`: positivity for `2 ≤ N`.
* `TightBinding.bitsAvailable`: `((d : ℝ) - 3) * cm + 1`.
* `TightBinding.bitsAvailable_three`: collapses to `1` at `d = 3` for all `cm`.
* `TightBinding.one_le_bitsAvailable_iff`: `1 ≤ bitsAvailable d cm ↔ 0 ≤ cm` for `4 ≤ d`.
* `TightBinding.one_le_bitsAvailable`: `1 ≤ bitsAvailable d cm` for `3 ≤ d`, `0 ≤ cm`.
* `TightBinding.one_lt_bitsAvailable`: `1 < bitsAvailable d cm` for `4 ≤ d`, `0 < cm`.
* `TightBinding.one_lt_bitsAvailable_pathGraph`: `1 < bitsAvailable d (pathCoherenceFactor N)`
  for `2 ≤ N`, `4 ≤ d`.
* `TightBinding.one_lt_bitsAvailable_pathFour`: specialization to `P₄` and `Real.goldenRatio / 2`.

## References

* TauCeti `PathGraph/AdjSpectrum.lean` (PR `#54850`):
  `SimpleGraph.largestEigenvalue_pathGraph` and `SimpleGraph.largestEigenvalue_pathGraph_four`.
* Physlib `Physlib/Relativity/Fermions/Dirac/GammaMatrices.lean` (PR `#1768`):
  Gamma-matrix representations require at least four dimensions (`d ≥ 4`).
* Physlib `Physlib/CondensedMatter/TightBindingChain/VelocityBand/Width.lean` (PRs `#1745`,
  `#2122`, `#2127`): velocity band and four-site threshold `3 / 2 * |a * t|`.
* J. D. Bekenstein, *Black holes and entropy*, Phys. Rev. D 7 (1973), 2333–2346;
  *Universal upper bound on the entropy-to-energy ratio for bounded systems*,
  Phys. Rev. D 23 (1981), 287–298.
-/

@[expose] public section

namespace TightBinding

open Real SimpleGraph

/-! ## Path-graph spectral coherence factor -/

/-- Dimensionless coherence factor of the `N`-site open tight-binding path, defined as
half the largest adjacency eigenvalue `(pathGraph N).largestEigenvalue / 2`. -/
noncomputable def pathCoherenceFactor (N : ℕ) [Nonempty (Fin N)] : ℝ :=
  (pathGraph N).largestEigenvalue / 2

/-- For the four-site path `P₄`, the coherence factor equals `Real.goldenRatio / 2`. -/
lemma pathCoherenceFactor_four : pathCoherenceFactor 4 = Real.goldenRatio / 2 := by
  unfold pathCoherenceFactor
  rw [largestEigenvalue_pathGraph_four]

/-- For `2 ≤ N`, the path coherence factor `cos (π / (N + 1))` is strictly positive. -/
lemma pathCoherenceFactor_pos {N : ℕ} [Nonempty (Fin N)] (hN : 2 ≤ N) :
    0 < pathCoherenceFactor N := by
  unfold pathCoherenceFactor
  rw [largestEigenvalue_pathGraph]
  have hden : (3 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlt : π / ((N : ℝ) + 1) < π / 2 := by
    apply div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hpos : 0 < π / ((N : ℝ) + 1) := div_pos Real.pi_pos (by linarith)
  have hneg : -(π / 2) < π / ((N : ℝ) + 1) := by linarith [Real.pi_pos]
  have hcos : 0 < cos (π / ((N : ℝ) + 1)) :=
    cos_pos_of_mem_Ioo ⟨hneg, hlt⟩
  linarith

/-! ## Dimensional bit-gate threshold -/

/-- Normalized dimensional bit-gate availability factor at dimension `d` over a spectral
mass/coherence invariant `cm`: `((d : ℝ) - 3) * cm + 1`. -/
noncomputable def bitsAvailable (d : ℕ) (cm : ℝ) : ℝ := ((d : ℝ) - 3) * cm + 1

/-- At `d = 3`, the dimensional excess vanishes and the factor collapses to `1`. -/
lemma bitsAvailable_three (cm : ℝ) : bitsAvailable 3 cm = 1 := by
  unfold bitsAvailable
  ring

/-- When the invariant vanishes, the factor collapses to `1` in every dimension. -/
lemma bitsAvailable_eq_one_of_cm_zero (d : ℕ) : bitsAvailable d 0 = 1 := by
  unfold bitsAvailable
  ring

/-- Threshold gate at `d ≥ 4`: exceeding or matching the unit baseline is equivalent to
nonnegativity of `cm` (this fails at `d = 3`, where `bitsAvailable 3 cm = 1` for all `cm`). -/
lemma one_le_bitsAvailable_iff {d : ℕ} {cm : ℝ} (hd : 4 ≤ d) :
    1 ≤ bitsAvailable d cm ↔ 0 ≤ cm := by
  unfold bitsAvailable
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm : (0 : ℝ) < (d : ℝ) - 3 := by linarith
  constructor
  · intro h
    have hnn : (0 : ℝ) ≤ ((d : ℝ) - 3) * cm := by linarith
    exact nonneg_of_mul_nonneg_right hnn hm
  · intro h
    have hnn : (0 : ℝ) ≤ ((d : ℝ) - 3) * cm := mul_nonneg hm.le h
    linarith

/-- At `d ≥ 3` with nonnegative invariant, the unit baseline `1 ≤ bitsAvailable d cm` holds. -/
lemma one_le_bitsAvailable {d : ℕ} {cm : ℝ} (hd : 3 ≤ d) (hcm : 0 ≤ cm) :
    1 ≤ bitsAvailable d cm := by
  unfold bitsAvailable
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnn : (0 : ℝ) ≤ ((d : ℝ) - 3) * cm := mul_nonneg (by linarith) hcm
  linarith

/-- At `d ≥ 4` with strictly positive invariant, `1 < bitsAvailable d cm` holds strictly. -/
lemma one_lt_bitsAvailable {d : ℕ} {cm : ℝ} (hd : 4 ≤ d) (hcm : 0 < cm) :
    1 < bitsAvailable d cm := by
  unfold bitsAvailable
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < ((d : ℝ) - 3) * cm := mul_pos (by linarith) hcm
  linarith

/-- Monotonicity in the dimension at fixed nonnegative invariant. -/
lemma bitsAvailable_mono_dimension {d₁ d₂ : ℕ} {cm : ℝ} (hcm : 0 ≤ cm)
    (h : d₁ ≤ d₂) : bitsAvailable d₁ cm ≤ bitsAvailable d₂ cm := by
  unfold bitsAvailable
  have hcast : (d₁ : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast h
  have hmul : ((d₁ : ℝ) - 3) * cm ≤ ((d₂ : ℝ) - 3) * cm :=
    mul_le_mul_of_nonneg_right (by linarith) hcm
  linarith

/-- Positivity of the factor at `d ≥ 3` with nonnegative invariant. -/
lemma bitsAvailable_pos {d : ℕ} {cm : ℝ} (hd : 3 ≤ d) (hcm : 0 ≤ cm) :
    0 < bitsAvailable d cm :=
  lt_of_lt_of_le zero_lt_one (one_le_bitsAvailable hd hcm)

/-! ## Instantiation on the tight-binding path spectrum -/

/-- For any path of length `N ≥ 2` and dimension `d ≥ 4`, the path coherence factor
strictly exceeds the unit threshold: `1 < bitsAvailable d (pathCoherenceFactor N)`. -/
lemma one_lt_bitsAvailable_pathGraph {N d : ℕ} [Nonempty (Fin N)] (hN : 2 ≤ N) (hd : 4 ≤ d) :
    1 < bitsAvailable d (pathCoherenceFactor N) :=
  one_lt_bitsAvailable hd (pathCoherenceFactor_pos hN)

/-- Exact evaluation on the four-site chain `P₄` in terms of `Real.goldenRatio`. -/
lemma bitsAvailable_pathFour (d : ℕ) :
    bitsAvailable d (pathCoherenceFactor 4) = ((d : ℝ) - 3) * (Real.goldenRatio / 2) + 1 := by
  rw [pathCoherenceFactor_four]
  rfl

/-- On the four-site chain `P₄`, `1 < bitsAvailable d (pathCoherenceFactor 4)` for `4 ≤ d`. -/
lemma one_lt_bitsAvailable_pathFour {d : ℕ} (hd : 4 ≤ d) :
    1 < bitsAvailable d (pathCoherenceFactor 4) :=
  one_lt_bitsAvailable_pathGraph (N := 4) (by norm_num) hd

end TightBinding
