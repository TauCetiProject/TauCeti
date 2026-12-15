/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Order.Field

/-!

# Boundary-bit cosmological constant

Defines the boundary-bit cosmological constant `Λ = 3π / (ℓ² N log 2)`, proves its
positivity for `1 ≤ N` and `ℓ ≠ 0`, and shows that the de Sitter horizon area `12π / Λ`
equals `N * (4ℓ² log 2)`.

## Main results

* `TauCeti.TightBinding.cosmologicalConstantBits`: boundary-bit cosmological constant `Λ`.
* `TauCeti.TightBinding.cosmologicalConstantBits_pos`: positivity for `1 ≤ N`, `ℓ ≠ 0`.
* `TauCeti.TightBinding.horizonArea_cosmologicalConstantBits`: `12π / Λ = N * (4ℓ² log 2)`.

## References

* W. Boucher and G. W. Gibbons, *Cosmic Baldness*, arXiv:1109.3535 (2011), Eq. (2),
  <https://arxiv.org/abs/1109.3535>.
* J. D. Bekenstein, *Black Holes and Entropy*, Phys. Rev. D 7, 2333–2346 (1973),
  DOI `10.1103/PhysRevD.7.2333`, <https://doi.org/10.1103/PhysRevD.7.2333>.
-/

@[expose] public section

namespace TauCeti.TightBinding

open Real

/-! ## Cosmological constant from boundary bits -/

/-- Boundary-bit cosmological constant `Λ = 3π / (ℓ² N log 2)`. -/
noncomputable def cosmologicalConstantBits (N : ℕ) (ℓ : ℝ) : ℝ :=
  3 * π / (ℓ ^ 2 * ((N : ℝ) * log 2))

/-- The boundary-bit cosmological constant is positive for `1 ≤ N` and `ℓ ≠ 0`. -/
lemma cosmologicalConstantBits_pos {N : ℕ} (hN : 1 ≤ N) {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    0 < cosmologicalConstantBits N ℓ := by
  have : 0 < log 2 := log_pos one_lt_two
  unfold cosmologicalConstantBits
  positivity

/-- The de Sitter horizon area `12π / Λ` matches `N` bit areas.
Holds for all `N`, `ℓ` (both sides vanish together at the junk values). -/
lemma horizonArea_cosmologicalConstantBits (N : ℕ) (ℓ : ℝ) :
    12 * π / cosmologicalConstantBits N ℓ
      = (N : ℝ) * (4 * ℓ ^ 2 * log 2) := by
  unfold cosmologicalConstantBits
  rw [div_div_eq_mul_div]
  field_simp [pi_ne_zero]
  ring

end TauCeti.TightBinding
