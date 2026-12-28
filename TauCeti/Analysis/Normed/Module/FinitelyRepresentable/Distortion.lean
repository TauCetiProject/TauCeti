/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
import TauCeti.Topology.Instances.ENNReal

/-!
# Removing distortion from finite-dimensional tests

Suppose an estimate on a finite-dimensional subspace holds with a loss of at most
the distortion of any linear embedding into a second space. Finite representability
then removes this loss via `TauCeti.FinitelyRepresentable.exists_banachMazurDist_lt`.
This applies in particular to mixed norms, where the inner and outer exponents of a
martingale inequality need not agree.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 E G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- On a finite-dimensional subspace of a space finitely representable in `G`, a comparison
that holds up to the distortion of every linear embedding into `G` holds without loss.
Both quantities may be infinite. -/
theorem FinitelyRepresentable.le_of_forall_antilipschitz (h : FinitelyRepresentable 𝕜 E G)
    (S : Submodule 𝕜 E) [FiniteDimensional 𝕜 S] {a b : ℝ≥0∞}
    (hcomp : ∀ (T : S →L[𝕜] G) (K : ℝ≥0), AntilipschitzWith K T → a ≤ K * ‖T‖ₑ * b) :
    a ≤ b := by
  refine ENNReal.le_of_forall_one_lt_le_ofReal_pow_mul 1 fun D hD ↦ ?_
  obtain ⟨R, hR, hd⟩ := h.exists_banachMazurDist_lt S (sub_pos.mpr hD)
  obtain ⟨e, he⟩ := banachMazurDist_lt_iff.mp hd
  let T := R.subtypeₗᵢ.toContinuousLinearMap.comp (e : S →L[𝕜] R)
  have hT := R.subtypeₗᵢ.antilipschitzWith.comp e.antilipschitzWith
  rw [mul_one] at hT
  refine (hcomp T _ hT).trans (mul_le_mul_left ?_ b)
  have hnorm : ‖T‖ = ‖(e : S →L[𝕜] R)‖ := R.subtypeₗᵢ.norm_toContinuousLinearMap_comp
  simp only [pow_one, ← eNorm_eq_nnNorm, ← ofReal_norm, hnorm]
  rw [← ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end TauCeti
