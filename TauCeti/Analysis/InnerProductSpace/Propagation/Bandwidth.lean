/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.Int
public import TauCeti.Analysis.Normed.Lp.Propagation

/-!
# Bandwidth of scalar operators on the integer line

For scalar Hilbert sums it suffices to test propagation against unit coordinate vectors.
On the integer line this gives the matrix bandwidth criterion, including the case of a
diagonal operator. Finite propagation is equivalent to a single finite band containing
all nonzero entries.
-/

public section

open scoped ENNReal InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜]

open Classical in
/-- A scalar operator has propagation at most a given radius exactly when its matrix
coefficients vanish beyond that radius. The input index is the column index. -/
theorem propagation_le_iff_inner_single_eq_zero {X : Type*} [EDist X]
    {T : lp (fun _ : X => 𝕜) 2 →L[𝕜] lp (fun _ : X => 𝕜) 2} {r : ℝ≥0∞} :
    T.propagation ≤ r ↔ ∀ i j : X, r < edist j i →
      ⟪lp.single 2 i (1 : 𝕜), T (lp.single 2 j 1)⟫_𝕜 = 0 := by
  simp only [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
  rw [propagation_le_iff]
  constructor
  · exact fun h i j => h j i 1
  · intro h j i v hij
    have hv : lp.single (E := fun _ : X => 𝕜) 2 j v = v • lp.single 2 j 1 := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hv, map_smul, FunLike.coe_smul, Pi.smul_apply, h i j hij, smul_zero]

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
