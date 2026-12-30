/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.Analysis.InnerProductSpace.Projection.FullLattice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FiniteDimensional
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.InnerProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.Lattice

/-!
# Compression determinants and maximal scaling for gauge-integral forms

Let `E` be a CM field with a CM type `Φ`, and let `j : ℂ → F` be an embedding into an ultrametric
normed field over `ℚ_[p]`, with valuation ring `𝒪 = j.integralScalarSubring`. On the standard
definite hermitian space `X` of `E`, the algebraic modular forms of a weight `(μ, e)` and an open
level `(K, χ)` that are integral for the Weyl gauge (`TauCeti.CMType.integralFormsOfLevel`) form a
full `𝒪`-lattice (`TauCeti.CMType.isFullLattice_integralFormsOfLevel`).

Two consequences follow for the space of forms with its class inner product
(`TauCeti.FramedHermitianSpace.levelClassInnerProductSpace`):

* every nonzero form scales to a maximal gauge-integral form
  (`TauCeti.CMType.exists_smul_mem_integralFormsOfLevel_maximal`);
* if an operator `U` sends gauge-integral vectors of a subspace `Z` into gauge-integral forms
  satisfying an admissibility predicate `P` (such as orthogonality to the false lifts), and an
  auxiliary endomorphism `Λ` of `Z` with `exp (-c) ≤ ‖j (det Λ)‖` clears the orthogonal projection
  to `Z` of every gauge-integral form satisfying `P`, then
  `‖j (det (Z.orthogonalCompression U))‖ ≤ exp c`
  (`TauCeti.CMType.norm_det_orthogonalCompression_le_of_clearsProjection`).

## Main results

* `TauCeti.CMType.exists_smul_mem_integralFormsOfLevel_maximal`: scaling a nonzero form to a
  maximal gauge-integral form.
* `TauCeti.CMType.norm_det_orthogonalCompression_le_of_integralFormsOfLevel`: determinant bound
  for an orthogonal compression cleared into `integralFormsOfLevel`.
* `TauCeti.CMType.norm_det_orthogonalCompression_le_of_clearsProjection`: determinant bound when
  `U` sends gauge-integral forms of `Z` into gauge-integral forms satisfying `P` and `Λ` clears
  the projection on gauge-integral forms satisfying `P`.

## Provenance

Adapted from `New.DescentPair.exists_smul_mem_integralForms_maximal` and
`New.Data.IsComparisonOperator.norm_padic_det_liftCompression_le` in
`src/New/OneLift/LiftVolumeHeight.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC). Here the
space of forms is `algebraicModularFormsOfLevel` for any open level `(K, χ)` with its class inner
product, and the determinant bound passes through the full-lattice structure of
`integralFormsOfLevel` rather than a basis-coordinate lattice.
-/

public section

open NumberField TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] {F : Type*} [NormedField F] [IsUltrametricDist F]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)
  {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => Φ.schurWeightRep n μ e

/-- Every nonzero algebraic modular form of an open level `(K, χ)` can be scaled to a maximal
gauge-integral form: there is `c ≠ 0` such that `c • φ` is integral at `j`, and `α • c • φ` is
integral at `j` only when `‖j α‖ ≤ 1`. -/
theorem exists_smul_mem_integralFormsOfLevel_maximal
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E (Fin n)))) (χ : K →* ℂ)
    {φ : (X).algebraicModularFormsOfLevel ρ K χ} (hφ : φ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ c • φ ∈ Φ.integralFormsOfLevel μ e p j K χ ∧
      ∀ α : ℂ, α • c • φ ∈ Φ.integralFormsOfLevel μ e p j K χ → ‖j α‖ ≤ 1 := by
  have := Φ.isFullLattice_integralFormsOfLevel μ e p j hK χ
  exact j.exists_smul_mem_isFullLattice_maximal (V := (X).algebraicModularFormsOfLevel ρ K χ)
    (Φ.integralFormsOfLevel μ e p j K χ) hφ

variable [Fintype (DoubleCoset.Quotient
  ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
    Set (finiteAdelicUnitaryGroup E (Fin n)))
  (K : Set (finiteAdelicUnitaryGroup E (Fin n))))]

/-- If an auxiliary endomorphism `Λ` of a subspace `Z` of algebraic modular forms of an open level
`(K, χ)` satisfies `exp (-c) ≤ ‖j (det Λ)‖` and sends `Z.orthogonalProjectionOnto (U z)` into the
gauge-integral forms whenever `z ∈ Z` is gauge-integral, then
`‖j (det (Z.orthogonalCompression U))‖ ≤ exp c`. -/
theorem norm_det_orthogonalCompression_le_of_integralFormsOfLevel
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E (Fin n)))) (χ : K →* ℂ)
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
  let := (X).levelClassNormedAddCommGroup ρ K χ
  let := (X).levelClassInnerProductSpace ρ K χ
  intro hdet hΛ
  have := Φ.isFullLattice_integralFormsOfLevel μ e p j hK χ
  exact j.norm_det_orthogonalCompression_le_of_isFullLattice
    (Φ.integralFormsOfLevel μ e p j K χ) Z U Λ c hdet hΛ

/-- **Gauge-based p-adic bound for the compression determinant.** Let `Z` be a subspace of
algebraic modular forms of an open level `(K, χ)` and `P` a predicate on forms (such as
orthogonality to the false lifts). Suppose `U` sends gauge-integral forms of `Z` into
gauge-integral forms satisfying `P`, and `Λ` clears the orthogonal projection to `Z` of every
gauge-integral form satisfying `P` with `exp (-c) ≤ ‖j (det Λ)‖`. Then
`‖j (det (Z.orthogonalCompression U))‖ ≤ exp c`. -/
theorem norm_det_orthogonalCompression_le_of_clearsProjection
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E (Fin n)))) (χ : K →* ℂ)
    (Z : Submodule ℂ ((X).algebraicModularFormsOfLevel ρ K χ))
    (P : (X).algebraicModularFormsOfLevel ρ K χ → Prop)
    (U : Module.End ℂ ((X).algebraicModularFormsOfLevel ρ K χ))
    (hU : ∀ z : Z, (z : (X).algebraicModularFormsOfLevel ρ K χ) ∈
        Φ.integralFormsOfLevel μ e p j K χ →
      U z ∈ Φ.integralFormsOfLevel μ e p j K χ ∧ P (U z))
    (Λ : Module.End ℂ Z) (c : ℝ) :
    letI := (X).levelClassNormedAddCommGroup ρ K χ
    letI := (X).levelClassInnerProductSpace ρ K χ
    Real.exp (-c) ≤ ‖j (LinearMap.det Λ)‖ →
    (∀ y ∈ Φ.integralFormsOfLevel μ e p j K χ, P y →
      ((Λ (Z.orthogonalProjectionOnto y) : Z) : (X).algebraicModularFormsOfLevel ρ K χ) ∈
        Φ.integralFormsOfLevel μ e p j K χ) →
    ‖j (LinearMap.det (Z.orthogonalCompression U))‖ ≤ Real.exp c :=
  fun hdet hΛ ↦ Φ.norm_det_orthogonalCompression_le_of_integralFormsOfLevel μ e p j hK χ Z U Λ c
    hdet fun z hz ↦ hΛ (U z) (hU z hz).1 (hU z hz).2

end TauCeti.CMType
