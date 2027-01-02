/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.FullLattice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FiniteDimensional
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.InnerProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.Lattice

/-!
# Compression determinants for gauge-integral forms

Let `E` be a CM field with a CM type `Φ`, and let `j : ℂ → F` be an embedding into an ultrametric
normed field over `ℚ_[p]`, with valuation ring `𝒪 = j.integralScalarSubring`. On the standard
definite hermitian space `X` of `E`, for a level `(K, χ)` with finitely many double coset classes,
the space of algebraic modular forms is finite-dimensional, so its gauge-integral forms
(`TauCeti.CMType.integralFormsOfLevel`) form a full `𝒪`-lattice
(`TauCeti.CMType.isFullLattice_integralFormsOfLevel_of_finiteDimensional`).

Equipped with the class inner product (`TauCeti.FramedHermitianSpace.levelClassInnerProductSpace`),
if an auxiliary endomorphism `Λ` of a subspace `Z` satisfies `exp (-c) ≤ ‖j (det Λ)‖` and sends
`Z.orthogonalProjectionOnto (U z)` into the gauge-integral forms whenever `z ∈ Z` is
gauge-integral, then `‖j (det (Z.orthogonalCompression U))‖ ≤ exp c`
(`TauCeti.CMType.norm_det_orthogonalCompression_le_of_integralFormsOfLevel`).

## Main results

* `TauCeti.CMType.norm_det_orthogonalCompression_le_of_integralFormsOfLevel`: determinant bound
  for an orthogonal compression cleared into `integralFormsOfLevel`.

## Provenance

Adapted from `New.Data.IsComparisonOperator.norm_padic_det_liftCompression_le` in
`src/New/OneLift/LiftVolumeHeight.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC). Here the
space of forms is `algebraicModularFormsOfLevel` for any level `(K, χ)` with a finite double coset
class set and its class inner product, and the determinant bound passes through the full-lattice
structure of `integralFormsOfLevel` rather than a basis-coordinate lattice.
-/

public section

open NumberField TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup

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

/-- If an auxiliary endomorphism `Λ` of a subspace `Z` of algebraic modular forms of a level
`(K, χ)` with finitely many double coset classes satisfies `exp (-c) ≤ ‖j (det Λ)‖` and sends
`Z.orthogonalProjectionOnto (U z)` into the gauge-integral forms whenever `z ∈ Z` is
gauge-integral, then `‖j (det (Z.orthogonalCompression U))‖ ≤ exp c`. -/
theorem norm_det_orthogonalCompression_le_of_integralFormsOfLevel
    (χ : K →* ℂ)
    (Z : Submodule ℂ ((X).algebraicModularFormsOfLevel ρ K χ))
    (U : Module.End ℂ ((X).algebraicModularFormsOfLevel ρ K χ)) (Λ : Module.End ℂ Z)
    (c : ℝ) :
    letI := (X).levelClassNormedAddCommGroup ρ K χ
    letI := (X).levelClassInnerProductSpace ρ K χ
    Real.exp (-c) ≤ ‖j (LinearMap.det Λ)‖ →
    (∀ z : Z, (z : (X).algebraicModularFormsOfLevel ρ K χ) ∈
        Φ.integralFormsOfLevel μ e p j K χ →
      ((Λ (Z.orthogonalProjectionOnto (U z)) : Z) : (X).algebraicModularFormsOfLevel ρ K χ) ∈
        Φ.integralFormsOfLevel μ e p j K χ) →
    ‖j (LinearMap.det (Z.orthogonalCompression U))‖ ≤ Real.exp c := by
  have := Φ.isFullLattice_integralFormsOfLevel_of_finiteDimensional μ e p j χ
  let := (X).levelClassNormedAddCommGroup ρ K χ
  let := (X).levelClassInnerProductSpace ρ K χ
  intro hdet hΛ
  exact j.norm_det_orthogonalCompression_le
    (Φ.integralFormsOfLevel μ e p j K χ) Z U Λ c hdet hΛ

end TauCeti.CMType
