/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Matrix
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Rank

/-!
# Projective `K₀` of a matrix ring over a division ring

For a division ring `D` and a finite nonempty index type `ι` with decidable equality, Morita
invariance (`TauCeti.KZero.matrixEquiv`) combines with the division-ring rank isomorphism
(`TauCeti.kZero_divisionRing`) to give `KZero (Matrix ι ι D) ≃+ ℤ`, sending each corner right
ideal `e_{ii} Matrix ι ι D` to `1` and `[Matrix ι ι D]` to `card ι`.

## Main results

* `TauCeti.kZero_matrix_divisionRing`: for nonempty `ι`, `KZero (Matrix ι ι D) ≃+ ℤ` with the
  corner classes going to `1` and the regular class to `card ι`.
-/

public section

namespace TauCeti

universe u

/-- For nonempty `ι`, `K₀` of a matrix ring over a division ring `D` is `ℤ`, with every corner
right ideal `e_{ii} Matrix ι ι D` going to `1` and the free right module of rank one going to
`card ι`. -/
theorem kZero_matrix_divisionRing (D : Type u) [DivisionRing D] (ι : Type) [Fintype ι]
    [DecidableEq ι] [Nonempty ι] :
    ∃ e : KZero (Matrix ι ι D) ≃+ ℤ, (∀ i, e (SplitK0.of (KZero.matrixCorner D ι i)) = 1) ∧
      e (SplitK0.of (finiteProjectiveModulesRegular (Matrix ι ι D)ᵐᵒᵖ)) = Fintype.card ι := by
  obtain ⟨e, he⟩ := kZero_divisionRing D
  refine ⟨(KZero.matrixEquiv D ι).symm.trans e, fun i ↦ ?_, by simp [map_nsmul, he]⟩
  simp [← KZero.of_matrixRow_eq_of_matrixCorner, he]

end TauCeti
