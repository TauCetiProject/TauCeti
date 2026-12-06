/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Current.CentralExtension
public import TauCeti.Algebra.DirectSum.Internal

/-!
# Natural-degree grading of negative currents

The mode `-n-1` has degree `n+1`. Coefficient extraction identifies the negative-current
Lie algebra with the direct sum of its individual modes over any commutative ring.
The degree-zero Lie piece is zero, and bracketing modes adds their positive natural degrees.
This is the negative-current grading used in Popov's complex affine-vacuum argument in
`VOA/Foundations/AffineLie.lean`, revision faedf8eb9e3fe275d3ac09e645aac694e496e965.
Fedor Popov supplied the formal source; Leonardo Rastelli supplied informal mathematics.
-/

public section
noncomputable section

open scoped LaurentSeries TensorProduct DirectSum
open LieAlgebra LieModule.Cohomology
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

section Ring

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)

local notation "N" => negativeLieSubalgebra Φ hΦ hΦs
local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs

/-- The range of the natural-indexed negative mode. -/
def negativeModePiece (n : ℕ) : Submodule R N := LinearMap.range (negativeMode Φ hΦ hΦs n)

/-- Membership in an individual negative mode range. -/
theorem mem_negativeModePiece_iff (n : ℕ) (z : N) :
    z ∈ negativeModePiece Φ hΦ hΦs n ↔ ∃ x : L, negativeMode Φ hΦ hΦs n x = z := Iff.rfl

/-- The individual mode ranges form an internal direct sum. -/
theorem isInternal_negativeModePiece : DirectSum.IsInternal (negativeModePiece Φ hΦ hΦs) := by
  apply TauCeti.DirectSum.isInternal_of_lof
    (e := fun n ↦ LinearEquiv.ofInjective (negativeMode Φ hΦ hΦs n)
      (by
        intro x y h
        have hc := congrArg (negativeModeCoeff Φ hΦ hΦs n) h
        simpa only [negativeModeCoeff_negativeMode, ite_eq_left rfl] using hc))
    (E := negativeModeEquiv Φ hΦ hΦs)
  intro n x
  rw [negativeModeEquiv_lof]
  exact (LinearEquiv.ofInjective_apply _ x).symm

/-- The natural degree-zero component is zero; degree `n+1` is mode `-n-1`. -/
def negativeDegreePiece : ℕ → Submodule R N
  | 0 => ⊥
  | n + 1 => negativeModePiece Φ hΦ hΦs n

/-- The negative-current degree-zero piece is zero. -/
@[simp]
theorem negativeDegreePiece_zero : negativeDegreePiece Φ hΦ hΦs 0 = ⊥ := (rfl)

/-- Positive degree is the corresponding negative-current mode range. -/
@[simp]
theorem negativeDegreePiece_succ (n : ℕ) :
    negativeDegreePiece Φ hΦ hΦs (n + 1) = negativeModePiece Φ hΦ hΦs n := (rfl)

/-- Negative currents have an internal natural degree decomposition, with zero piece zero. -/
theorem isInternal_negativeDegreePiece : DirectSum.IsInternal (negativeDegreePiece Φ hΦ hΦs) :=
  (isInternal_negativeModePiece Φ hΦ hΦs).nat_cons_bot

/-- Bracketing creation modes adds their positive natural degrees. -/
theorem lie_negativeMode_negativeMode (i j : ℕ) (x y : L) :
    ⁅negativeMode Φ hΦ hΦs i x, negativeMode Φ hΦ hΦs j y⁆ =
      negativeMode Φ hΦ hΦs (i + j + 1) ⁅x, y⁆ := by
  have hi := single_tmul_mem_truncSubmodule R L (by omega : -(i : ℤ) - 1 < 0) 1 x
  have hj := single_tmul_mem_truncSubmodule R L (by omega : -(j : ℤ) - 1 < 0) 1 y
  have hz := residuePairing_eq_zero_of_mem_truncSubmodule R L Φ hi hj (by omega)
  have hexp : -(i : ℤ) - 1 + (-(j : ℤ) - 1) = -((i + j + 1 : ℕ) : ℤ) - 1 := by
    push_cast
    ring
  apply Subtype.ext
  -- The subalgebra bracket is the ambient central-extension bracket on the same elements.
  change ⁅(negativeMode Φ hΦ hΦs i x : ofTwoCocycle c),
      (negativeMode Φ hΦ hΦs j y : ofTwoCocycle c)⁆ = _
  simp only [negativeMode_apply, coe_negativeSingle_apply]
  simp [bracket_ofTwoCocycle, twoCochainOfBilinear_apply_apply, hz,
    LieAlgebra.ExtendScalars.bracket_tmul, HahnSeries.single_mul_single, hexp]

/-- The negative-current bracket respects positive natural degree. -/
instance gradedBracket_negativeDegreePiece : SetLike.GradedBracket
    (negativeDegreePiece Φ hΦ hΦs) (negativeDegreePiece Φ hΦ hΦs) where
  bracket_mem := by
    intro i j x y hx hy
    simp only [vadd_eq_add]
    cases i with
    | zero =>
      have hx0 : x = 0 := by simpa only [negativeDegreePiece_zero, Submodule.mem_bot] using hx
      subst x
      simpa only [zero_lie] using (Submodule.zero_mem (negativeDegreePiece Φ hΦ hΦs (0 + j)))
    | succ i =>
      cases j with
      | zero =>
        have hy0 : y = 0 := by simpa only [negativeDegreePiece_zero, Submodule.mem_bot] using hy
        subst y
        simpa only [lie_zero] using (Submodule.zero_mem (negativeDegreePiece Φ hΦ hΦs (i + 1 + 0)))
      | succ j =>
        rw [negativeDegreePiece_succ, mem_negativeModePiece_iff] at hx hy
        obtain ⟨x, rfl⟩ := hx
        obtain ⟨y, rfl⟩ := hy
        rw [show i + 1 + (j + 1) = (i + j + 1) + 1 by omega,
          negativeDegreePiece_succ, mem_negativeModePiece_iff, lie_negativeMode_negativeMode]
        exact ⟨⁅x, y⁆, rfl⟩

/-- The canonical direct-sum decomposition and bracket give an internal Lie grading. -/
noncomputable instance gradedLieAlgebraNegativeDegreePiece :
    GradedLieAlgebra (negativeDegreePiece Φ hΦ hΦs) where
  toGradedBracket := gradedBracket_negativeDegreePiece Φ hΦ hΦs
  toDecomposition := (isInternal_negativeDegreePiece Φ hΦ hΦs).chooseDecomposition

end Ring

end TauCeti.CurrentAlgebra
