/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation.Determinant
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.RepresentationBounded.Basic

/-!
# Loops of `GLₙ` with bounded determinant

The determinant representation of `GLₙ` has rank one, and its matrix coefficients are the multiples
of the determinant. So a bound on the poles of a loop of `GLₙ` in this representation is a bound on
its determinant.

## Main results

* `TauCeti.HopfAlgebra.mem_representationBoundedLoops_determinantComodule_iff`: a loop of `GLₙ` has
  the bound `a` on the determinant representation exactly when its determinant lies in `tᵃ R⟦t⟧`.
-/

public section

open TauCeti.Comodule TauCeti.LaurentSeries WithConv
open scoped LaurentSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

universe u x

variable {k : Type u} [CommRing k] {R : Type x} [CommRing R] [Algebra k R]

attribute [local instance] GeneralLinear.determinantComodule

/-- A loop `g` of `GLₙ` has the bound `a` on the determinant representation exactly when its
determinant lies in `tᵃ R⟦t⟧`. -/
theorem mem_representationBoundedLoops_determinantComodule_iff {n : ℕ} {a : ℤ}
    {g : WithConv (GeneralLinear.coordinateHopfAlgebra k n →ₐ[k] R⸨X⸩)} :
    g ∈ representationBoundedLoops k (GeneralLinear.coordinateHopfAlgebra k n) k R a ↔
      (GeneralLinear.pointToGeneralLinear n g : Matrix (Fin n) (Fin n) R⸨X⸩).det ∈
        lattice k R a := by
  rw [← GeneralLinear.point_apply_determinantGroupLike, mem_representationBoundedLoops_iff]
  have h (φ : Module.Dual k k) (v : k) : g.ofConv (matrixCoefficient φ v) =
      φ v • g.ofConv (GeneralLinear.determinantGroupLike k n :
        GeneralLinear.coordinateHopfAlgebra k n) := by
    rw [matrixCoefficient_def, GeneralLinear.determinantComodule_coact]
    simp
  exact ⟨fun hg ↦ by simpa [h] using hg LinearMap.id 1,
    fun hg φ v ↦ h φ v ▸ Submodule.smul_mem _ _ hg⟩

end TauCeti.HopfAlgebra
