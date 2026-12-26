/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import TauCeti.NumberTheory.GeometryOfNumbers.Covering
import TauCeti.NumberTheory.GeometryOfNumbers.PlanarTransference
import TauCeti.Algebra.Module.ZLattice.ShortVectorSpan

/-!
# Transference for the last Euclidean successive minimum

In dimension at least three, the last minimum of a full lattice times the first minimum
of its dual is at most the dimension. The covering bound `dim / (2 * λ₁(Lᵛ))` of
`TauCeti.NumberTheory.GeometryOfNumbers.Covering`, from Gaussian tails, is tested along a normal
to the span of the short primal vectors, which gives the endpoint bound. In the plane the bound
of `PlanarTransference.lean` is stronger, so the endpoint bound holds in every dimension at
least two.
Hence a lower bound `ρ` on the nonzero vectors of the dual bounds every minimum of the lattice
by `dim / ρ` (`ZLattice.successiveMin_le_finrank_div_of_le_norm_dual`).
-/

open Module Real Submodule
open scoped Pointwise RealInnerProductSpace

namespace ZLattice

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The last Euclidean successive minimum of a full lattice times the first Euclidean
successive minimum of its inner-product dual is at most the dimension, in dimension at
least two. -/
theorem successiveMin_last_mul_successiveMin_dual_zero_le_finrank (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hn : 2 ≤ finrank ℝ E) :
    successiveMin L (ConvexBody.closedUnitBall E) ⟨finrank ℝ E - 1, by omega⟩ *
      successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, by omega⟩ ≤ finrank ℝ E := by
  rcases hn.eq_or_lt with h2 | hn
  · -- In the plane the product is at most `2 / √3`.
    have hrev : (⟨finrank ℝ E - 1, by omega⟩ : Fin (finrank ℝ E)).rev = ⟨0, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have h := successiveMin_mul_successiveMin_dual_rev_le_of_finrank_eq_two L h2.symm
      ⟨finrank ℝ E - 1, by omega⟩
    rw [hrev] at h
    refine h.trans ?_
    rw [← h2, Nat.cast_ofNat]
    exact div_le_self zero_le_two (one_le_sqrt.mpr (by norm_num))
  let d := successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, by omega⟩
  have hd : 0 < d := successiveMin_pos (dual L)
    (ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall) _
  have hmax := successiveMin_last_le_two_mul_of_cover (by omega)
    (L.exists_mem_norm_sub_le_finrank_div_two_mul_successiveMin_dual hn)
  calc
    _ ≤ 2 * ((finrank ℝ E : ℝ) / (2 * d)) * d := mul_le_mul_of_nonneg_right hmax hd.le
    _ = _ := by field_simp [hd.ne']

/-- If every nonzero vector of the inner-product dual of a full lattice has norm at least
`ρ > 0`, every Euclidean successive minimum of the lattice is at most `dim / ρ`, in dimension
at least two. -/
theorem successiveMin_le_finrank_div_of_le_norm_dual (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hn : 2 ≤ finrank ℝ E) {ρ : ℝ} (hρ : 0 < ρ)
    (hdual : ∀ u ∈ dual L, u ≠ 0 → ρ ≤ ‖u‖) (i : Fin (finrank ℝ E)) :
    successiveMin L (ConvexBody.closedUnitBall E) i ≤ finrank ℝ E / ρ := by
  have hK : 0 ∈ interior (ConvexBody.closedUnitBall E : Set E) :=
    ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) i.pos
  have hlower : ρ ≤ successiveMin (dual L) (ConvexBody.closedUnitBall E) ⟨0, by omega⟩ :=
    le_firstMinimum_of_forall_le_norm _ (IsZLattice.ne_bot ℝ _) (by omega) hdual
  refine (monotone_successiveMin L hK
    (Fin.le_def.mpr (by simp only; omega) : i ≤ ⟨finrank ℝ E - 1, by omega⟩)).trans ?_
  rw [le_div_iff₀ hρ]
  exact (mul_le_mul_of_nonneg_left hlower (successiveMin_nonneg L _ _)).trans
    (successiveMin_last_mul_successiveMin_dual_zero_le_finrank L hn)

end

end ZLattice
