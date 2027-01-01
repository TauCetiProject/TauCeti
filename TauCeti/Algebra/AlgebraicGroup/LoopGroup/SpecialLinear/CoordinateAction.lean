/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.CoordinateAction.Loop
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic

/-!
# The action of formal coordinate changes on loops of `SLₙ`

A formal coordinate `φ` over a commutative ring `R` acts on the matrices in `SL_ι(R⸨X⸩)` by
substituting the inverse coordinate `φ⁻¹` in every entry. For `ι = Fin n` this is the action
`φ • g = σ_(φ⁻¹) ∘ g` of `TauCeti.Algebra.AlgebraicGroup.LoopGroup.CoordinateAction.Loop` on the
loops of the affine group `SLₙ`, read on matrices.

## Main definitions

* `TauCeti.SpecialLinear.loopCoordinateAut`: the action of formal coordinates on `SL_ι(R⸨X⸩)` by
  group automorphisms.

## Main results

* `TauCeti.SpecialLinear.pointsMulEquiv_smul`: the identification of the loops of the affine group
  `SLₙ` with matrices is equivariant.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge University Press (2007),
  §1.3.1 for the loop group, §§3.5.3–3.5.4 for the group of coordinate changes.
-/

public section

open Matrix WithConv
open scoped LaurentSeries

-- The coefficientwise algebra structure on Laurent series, as in `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.SpecialLinear

variable {R : Type*} [CommRing R]

section Matrix

variable (R) (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The action of formal coordinates on `SL_ι(R⸨X⸩)` by group automorphisms: `φ` substitutes the
inverse coordinate `φ⁻¹` in every matrix entry. -/
noncomputable def loopCoordinateAut :
    FormalCoordinate R →* MulAut (SpecialLinearGroup ι R⸨X⸩) where
  toFun φ := SpecialLinearGroup.mapEquiv ι (LaurentSeries.substAlgEquiv φ⁻¹).toRingEquiv
  map_one' := by ext; simp
  map_mul' φ ψ := by ext; simp [LaurentSeries.substAlgEquiv_mul]

variable {R ι}

/-- The entries of a matrix after a change of coordinate. -/
@[simp]
theorem loopCoordinateAut_apply_apply (φ : FormalCoordinate R) (g : SpecialLinearGroup ι R⸨X⸩)
    (i j : ι) :
    (loopCoordinateAut R ι φ g : Matrix ι ι R⸨X⸩) i j = LaurentSeries.substAlgEquiv φ⁻¹ (g i j) :=
  (rfl)

end Matrix

/-- The matrix of the loop `φ • g` is the matrix of `g` with `φ⁻¹` substituted in the entries. -/
theorem pointsMulEquiv_smul {k : Type*} [CommRing k] [Algebra k R] {n : ℕ} (φ : FormalCoordinate R)
    (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] R⸨X⸩)) :
    pointsMulEquiv (A := R⸨X⸩) k n (φ • g) =
      loopCoordinateAut R (Fin n) φ (pointsMulEquiv (A := R⸨X⸩) k n g) := by
  rw [LaurentSeries.smul_def, pointsMulEquiv_mapValue]
  ext i j
  simp

end TauCeti.SpecialLinear
