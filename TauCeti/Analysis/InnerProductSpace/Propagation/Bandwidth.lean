/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Int
public import TauCeti.Analysis.InnerProductSpace.Propagation

/-!
# Bandwidth of scalar operators on the integer line

Testing unit coordinate vectors on the integer line gives the matrix bandwidth criterion, including
the case of a diagonal operator. Finite propagation is equivalent to a single finite band containing
all nonzero entries.
-/

public section

open scoped ENNReal InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜]

variable {T : lp (fun _ : ℤ => 𝕜) 2 →L[𝕜] lp (fun _ : ℤ => 𝕜) 2}

/-- On the integer line, a propagation bound is a bandwidth bound on the scalar matrix. -/
theorem propagation_le_natCast_iff_bandwidth {N : ℕ} :
    T.propagation ≤ N ↔ ∀ i j : ℤ, N < (i - j).natAbs →
      ⟪lp.single 2 i (1 : 𝕜), T (lp.single 2 j 1)⟫_𝕜 = 0 := by
  have hd (i j : ℤ) : edist j i = ((i - j).natAbs : ℝ≥0∞) := by
    rw [edist_comm, edist_dist, dist_eq_norm, ← coe_nnNorm, ← NNReal.natCast_natAbs]
    rw [NNReal.coe_natCast, ENNReal.ofReal_natCast]
  simp only [propagation_le_iff_inner_single_eq_zero, hd, Nat.cast_lt]
  congr!

/-- An operator on scalar square-summable sequences has finite propagation if and only
if its matrix is supported on finitely many diagonals. -/
theorem propagation_lt_top_iff_exists_bandwidth :
    T.propagation < ⊤ ↔ ∃ N : ℕ, ∀ i j : ℤ, N < (i - j).natAbs →
      ⟪lp.single 2 i (1 : 𝕜), T (lp.single 2 j 1)⟫_𝕜 = 0 := by
  simp only [← propagation_le_natCast_iff_bandwidth]
  constructor
  · intro h
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt h.ne
    exact ⟨N, hN.le⟩
  · rintro ⟨N, hN⟩
    exact hN.trans_lt (ENNReal.natCast_lt_top N)

end ContinuousLinearMap
