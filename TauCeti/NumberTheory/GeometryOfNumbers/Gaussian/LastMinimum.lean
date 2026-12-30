/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import TauCeti.NumberTheory.GeometryOfNumbers.Gaussian.Transference

/-!
# Euclidean successive minima from a lower bound on the dual

If every nonzero vector of the inner-product dual of a discrete subgroup has norm at least `ρ > 0`,
the subgroup spans, and every Euclidean successive minimum of it is at most `dim / ρ`
(`ZLattice.successiveMin_le_finrank_div_of_le_norm_dual`). This follows from Banaszczyk's
transference theorem (`ZLattice.successiveMin_mul_successiveMin_dual_rev_le_finrank`).
-/

open Module Real Submodule
open scoped Pointwise RealInnerProductSpace

namespace ZLattice

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If every nonzero vector of the inner-product dual of a discrete subgroup has norm at least
`ρ > 0`, every Euclidean successive minimum of the subgroup is at most `dim / ρ`. The lower bound
forces the subgroup to span. -/
theorem successiveMin_le_finrank_div_of_le_norm_dual (L : Submodule ℤ E)
    [DiscreteTopology L] {ρ : ℝ} (hρ : 0 < ρ)
    (hdual : ∀ u ∈ dual L, u ≠ 0 → ρ ≤ ‖u‖) (i : Fin (finrank ℝ E)) :
    successiveMin L (ConvexBody.closedUnitBall E) i ≤ finrank ℝ E / ρ := by
  have : IsZLattice ℝ L := ⟨span_eq_top_of_forall_mem_dual_le_norm hρ hdual⟩
  have hK : 0 ∈ interior (ConvexBody.closedUnitBall E : Set E) :=
    ConvexBody.zero_mem_interior_closedUnitBall
  have hn : 0 < finrank ℝ E := i.pos
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  have hlower : ρ ≤ successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, by omega⟩ :=
    le_firstMinimum_of_forall_le_norm _ (IsZLattice.ne_bot ℝ _) (by omega) hdual
  rw [le_div_iff₀ hρ]
  exact (mul_le_mul_of_nonneg_left
    (hlower.trans (monotone_successiveMin (dual L) hK (Fin.le_def.mpr (Nat.zero_le _))))
    (successiveMin_nonneg L _ _)).trans (successiveMin_mul_successiveMin_dual_rev_le_finrank L i)

end

end ZLattice
