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
# Transference for the last Euclidean successive minimum

The last minimum of a full lattice times the first minimum of its dual is at most the dimension.
This is the endpoint case of Banaszczyk's transference theorem
(`ZLattice.successiveMin_mul_successiveMin_dual_rev_le_finrank`). It also holds for a discrete
subgroup that does not span, whose last minimum is zero.
Hence a lower bound `ρ` on the nonzero vectors of the dual bounds every minimum of the lattice
by `dim / ρ` (`ZLattice.successiveMin_le_finrank_div_of_le_norm_dual`); such a bound forces the
discrete subgroup to span.
-/

open Module Real Submodule
open scoped Pointwise RealInnerProductSpace

namespace ZLattice

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The last Euclidean successive minimum of a discrete subgroup times the first Euclidean
successive minimum of its inner-product dual is at most the dimension. If the subgroup does not
span, its last minimum is zero. -/
theorem successiveMin_last_mul_successiveMin_dual_zero_le_finrank (L : Submodule ℤ E)
    [DiscreteTopology L] (hn : 0 < finrank ℝ E) :
    successiveMin L (ConvexBody.closedUnitBall E) ⟨finrank ℝ E - 1, by omega⟩ *
      successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, by omega⟩ ≤ finrank ℝ E := by
  by_cases hspan : span ℝ (L : Set E) = ⊤
  · have : IsZLattice ℝ L := ⟨hspan⟩
    have hrev : (⟨finrank ℝ E - 1, by omega⟩ : Fin (finrank ℝ E)).rev = ⟨0, hn⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    exact hrev ▸ successiveMin_mul_successiveMin_dual_rev_le_finrank L ⟨finrank ℝ E - 1, by omega⟩
  · -- The real rank of `L` is at most `finrank ℝ E - 1`, so its last minimum vanishes.
    have h : Set.finrank ℝ (L : Set E) ≤ finrank ℝ E - 1 := by
      have := Submodule.finrank_lt hspan
      rw [Set.finrank]
      omega
    rw [← MeasureTheory.coe_successiveMin, MeasureTheory.successiveMin_of_setFinrank_le h,
      NNReal.coe_zero, zero_mul]
    positivity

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
  refine (monotone_successiveMin L hK
    (Fin.le_def.mpr (by simp only; omega) : i ≤ ⟨finrank ℝ E - 1, by omega⟩)).trans ?_
  rw [le_div_iff₀ hρ]
  exact (mul_le_mul_of_nonneg_left hlower (successiveMin_nonneg L _ _)).trans
    (successiveMin_last_mul_successiveMin_dual_zero_le_finrank L hn)

end

end ZLattice
