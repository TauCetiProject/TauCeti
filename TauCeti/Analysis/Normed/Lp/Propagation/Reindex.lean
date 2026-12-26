/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Int
public import TauCeti.Analysis.Normed.Lp.Propagation
public import TauCeti.Analysis.Normed.Lp.LeftTranslation

/-!
# Propagation of coordinate permutations

A permutation moves the entire fibre at each index to its image. For nontrivial fibres
the propagation therefore detects exactly the supremum of the displacements, even at
infinite exponent. On the integers this computes all positive and negative powers of the
bilateral shift sending the coordinate at `n` to the coordinate at `n + 1`.
-/

public section

open scoped ENNReal
open LinearIsometryEquiv

namespace ContinuousLinearMap

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 E : Type*) [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]

/-- The propagation of reindexing is the supremum of the distances moved by the permutation. -/
theorem propagation_lpCongrLeft {X : Type*} [EDist X] (e : Equiv.Perm X) :
    propagation (lpCongrLeft p 𝕜 E e : lp (fun _ : X ↦ E) p →L[𝕜] _) =
      ⨆ x, edist x (e x) := by
  classical
  apply le_antisymm
  · refine propagation_le_iff.mpr fun x y v h ↦ ?_
    have hy : y ≠ e x := by
      rintro rfl
      exact h.not_ge (le_iSup (fun z ↦ edist z (e z)) x)
    simp [lp.single_apply, hy]
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine iSup_le fun x ↦ edist_le_propagation (v := v) ?_
    simpa [LinearIsometryEquiv.coe_coe''] using hv

/-- The integer powers of the bilateral shift have propagation equal to the absolute
value of the exponent. The power is taken in the group of linear isometries. -/
theorem propagation_lpCongrLeft_addLeft_zpow (k : ℤ) :
    propagation ((lpCongrLeft p 𝕜 E (Equiv.addLeft (1 : ℤ))) ^ k :
      lp (fun _ : ℤ ↦ E) p →L[𝕜] _) = k.natAbs := by
  have h (n : ℤ) : Equiv.addLeft n =
      MulAction.toPermHom (Multiplicative ℤ) ℤ (.ofAdd n) := by
    ext
    rfl
  rw [← lpCongrLeft_zpow, h, ← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, mul_one,
    ← h, propagation_lpCongrLeft]
  simp [eDist_nnDist, nnDist_eq_nnNorm_sub, ← NNReal.natCast_natAbs]

end ContinuousLinearMap
