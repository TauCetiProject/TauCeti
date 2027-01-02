/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MatrixHom
import TauCeti.Analysis.Matrix.GeneralLinearGroup.RealOrbit

/-!
# Real orbits of algebraic representations of `GLₙ`

Let `φ` be a representation of `GLₙ` on `Rᵐ` over a commutative ring `R` with a homomorphism to `ℝ`,
such as `ℤ` or `ℚ`. It gives compatible representations of `GLₙ(ℝ)` on `ℝᵐ` and of `GLₙ(ℂ)` on
`ℂᵐ`, and the second commutes with complex conjugation. So a real vector whose orbit under `GLₙ(ℂ)`
is closed has a closed orbit under `GLₙ(ℝ)`, by the general result
`TauCeti.isClosed_range_mulVec_of_isClosed_range_complex` for continuous representations. In
arithmetic applications closedness is known for the complex orbit, and reduction theory uses the
real one.

## Main results

* `TauCeti.GeneralLinear.map_starRingEnd_matrixHom`: the homomorphism `GLₙ(ℂ) → GLₘ(ℂ)` commutes
  with entrywise complex conjugation.
* `TauCeti.GeneralLinear.isClosed_range_matrixHom_mulVec_of_isClosed_range_complex`: if the orbit of
  a real vector under `GLₙ(ℂ)` is closed, then so is its orbit under `GLₙ(ℝ)`.
-/

public section

open Matrix Set

namespace TauCeti.GeneralLinear

/-- For a homomorphism `GLₙ → GLₘ` over a commutative ring `R` with a homomorphism to `ℝ`, the map
`GLₙ(ℂ) → GLₘ(ℂ)` commutes with entrywise complex conjugation. -/
theorem map_starRingEnd_matrixHom {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
    [IsScalarTower R ℝ ℂ] {m n : ℕ}
    (φ : coordinateHopfAlgebra R m →ₐc[R] coordinateHopfAlgebra R n) (g : GL (Fin n) ℂ) :
    GeneralLinearGroup.map (starRingEnd ℂ) (matrixHom φ ℂ g) =
      matrixHom φ ℂ (GeneralLinearGroup.map (starRingEnd ℂ) g) := by
  have hconj : ((Complex.conjAe.toAlgHom.restrictScalars R : ℂ →ₐ[R] ℂ) : ℂ →+* ℂ) =
      starRingEnd ℂ := RingHom.ext fun x ↦ by simp
  rw [← hconj, map_matrixHom]

/-- **Closed complex orbits of algebraic representations have closed real orbits.** Let `φ` be a
representation of `GLₙ` on `Rᵐ` for a commutative ring `R` with a homomorphism to `ℝ`. If the orbit
of a real vector `w` under `GLₙ(ℂ)` is closed in `ℂᵐ`, then its orbit under `GLₙ(ℝ)` is closed in
`ℝᵐ`. -/
theorem isClosed_range_matrixHom_mulVec_of_isClosed_range_complex {R : Type*}
    [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ] {m n : ℕ}
    (φ : coordinateHopfAlgebra R m →ₐc[R] coordinateHopfAlgebra R n) {w : Fin m → ℝ}
    (h : IsClosed (range fun g ↦
      (matrixHom φ ℂ g : Matrix (Fin m) (Fin m) ℂ) *ᵥ (Complex.ofReal ∘ w))) :
    IsClosed (range fun g ↦ (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w) := by
  have hreal : algebraMap ℝ ℂ = Complex.ofRealHom := RingHom.ext fun x ↦ by simp
  refine isClosed_range_mulVec_of_isClosed_range_complex (continuous_matrixHom φ)
    (fun g ↦ ?_) (fun g ↦ ?_) h
  · rw [map_starRingEnd_matrixHom]
  · rw [← hreal, map_algebraMap_matrixHom]

end TauCeti.GeneralLinear
