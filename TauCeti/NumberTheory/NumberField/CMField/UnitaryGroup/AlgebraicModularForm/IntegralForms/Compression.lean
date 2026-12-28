/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.InnerProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.Lattice
import TauCeti.Analysis.InnerProductSpace.Projection.FullLattice

/-!
# Compression determinants for integral algebraic modular forms

Let `E` be a CM field with CM type `Φ`, and let `j : ℂ →+* F` be an embedding into an ultrametric
normed field over `ℚ_[p]`. On the standard definite hermitian space of `E`, the gauge-based
integral algebraic modular forms `Φ.integralFormsOfLevel μ e p j K χ` of an open level `K` with a
character `χ` form a full lattice over the valuation ring `j.integralScalarSubring`
(`TauCeti.CMType.isFullLattice_integralFormsOfLevel`).

This file applies the full-lattice orthogonal-compression determinant bound
(`RingHom.norm_det_orthogonalCompression_le_of_isFullLattice`) to `Φ.integralFormsOfLevel`
equipped with the class inner product (`TauCeti.FramedHermitianSpace.levelClassInnerProductSpace`):

* `TauCeti.CMType.norm_det_orthogonalCompression_le_of_integralFormsOfLevel`: if an auxiliary
  endomorphism `Λ` on a subspace `Z` clears `Z.orthogonalProjectionOnto (U z)` into
  `Φ.integralFormsOfLevel μ e p j K χ` for all integral `z ∈ Z`, then `exp (-c) ≤ ‖j (det Λ)‖`
  bounds `‖j (det (Z.orthogonalCompression U))‖` by `exp c`.

## Attribution

Adapted from `New.Data.IsComparisonOperator.norm_padic_det_liftCompression_le` in
`src/New/OneLift/LiftVolumeHeight.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from `lsernau/grh-lean`, Copyright 2026 Anthropic, PBC).
-/

public section

open Module NumberField TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] {F : Type*} [NormedField F] [IsUltrametricDist F]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)
  {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
  [Fintype (DoubleCoset.Quotient
    ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin n)))
    (K : Set (finiteAdelicUnitaryGroup E (Fin n))))]

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => Φ.schurWeightRep n μ e

/-- If an auxiliary operator `Λ` on a subspace `Z` clears the orthogonal projection of `U z` into
the gauge-based integral forms `Φ.integralFormsOfLevel μ e p j K χ` for all integral `z ∈ Z`, then
`exp (-c) ≤ ‖j (det Λ)‖` bounds `‖j (det (Z.orthogonalCompression U))‖` by `exp c`. -/
theorem norm_det_orthogonalCompression_le_of_integralFormsOfLevel
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E (Fin n)))) (χ : K →* ℂ)
    (Z : Submodule ℂ ((X).algebraicModularFormsOfLevel ρ K χ)) :
    letI := (X).levelClassNormedAddCommGroup ρ K χ
    letI := (X).levelClassInnerProductSpace ρ K χ
    ∀ [Z.HasOrthogonalProjection] (U : Module.End ℂ ((X).algebraicModularFormsOfLevel ρ K χ))
      (Λ : Module.End ℂ Z) (c : ℝ), Real.exp (-c) ≤ ‖j (LinearMap.det Λ)‖ →
      (∀ z : Z, (z : (X).algebraicModularFormsOfLevel ρ K χ) ∈
          Φ.integralFormsOfLevel μ e p j K χ →
        ((Λ (Z.orthogonalProjectionOnto (U z)) : Z) :
            (X).algebraicModularFormsOfLevel ρ K χ) ∈
          Φ.integralFormsOfLevel μ e p j K χ) →
      ‖j (LinearMap.det (Z.orthogonalCompression U))‖ ≤ Real.exp c :=
  let := (X).levelClassNormedAddCommGroup ρ K χ
  let := (X).levelClassInnerProductSpace ρ K χ
  fun U Λ c hdet hΛ ↦
    have := Φ.isFullLattice_integralFormsOfLevel μ e p j hK χ
    j.norm_det_orthogonalCompression_le_of_isFullLattice
      (E := (X).algebraicModularFormsOfLevel ρ K χ)
      (Φ.integralFormsOfLevel μ e p j K χ) Z U Λ c hdet hΛ

end TauCeti.CMType
