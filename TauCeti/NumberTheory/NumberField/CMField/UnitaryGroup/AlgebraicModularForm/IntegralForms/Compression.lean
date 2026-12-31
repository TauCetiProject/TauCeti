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
the space of algebraic modular forms is finite-dimensional, so a finite basis is fixed by a common
open level; pulling back `TauCeti.CMType.isFullLattice_integralFormsOfLevel` shows that the
gauge-integral forms (`TauCeti.CMType.integralFormsOfLevel`) form a full `𝒪`-lattice.

Equipped with the class inner product (`TauCeti.FramedHermitianSpace.levelClassInnerProductSpace`),
if an operator `U` sends gauge-integral vectors of a subspace `Z` into gauge-integral forms
satisfying an admissibility predicate `P` (such as orthogonality to the false lifts), and an
auxiliary endomorphism `Λ` of `Z` with `exp (-c) ≤ ‖j (det Λ)‖` clears the orthogonal projection
to `Z` of every gauge-integral form satisfying `P`, then
`‖j (det (Z.orthogonalCompression U))‖ ≤ exp c`
(`TauCeti.CMType.norm_det_orthogonalCompression_le_of_clearsProjection`).

## Main results

* `TauCeti.CMType.norm_det_orthogonalCompression_le_of_integralFormsOfLevel`: determinant bound
  for an orthogonal compression cleared into `integralFormsOfLevel`.
* `TauCeti.CMType.norm_det_orthogonalCompression_le_of_clearsProjection`: determinant bound when
  `U` sends gauge-integral forms of `Z` into gauge-integral forms satisfying `P` and `Λ` clears
  the projection on gauge-integral forms satisfying `P`.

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
  let b := Module.Basis.ofVectorSpace ℂ ((X).algebraicModularFormsOfLevel ρ K χ)
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex ℂ
    ((X).algebraicModularFormsOfLevel ρ K χ))
  choose L hL hfix using fun i ↦
    ((X).mem_algebraicModularForms_iff_exists_isUnitaryLevel ρ).1
      (((X).mem_algebraicModularFormsOfLevel_iff ρ).1 (b i).property).1
  let L₀ : Subgroup (finiteAdelicUnitaryGroup E (Fin n)) := ⨅ i, L i
  have hL₀ : IsOpen (L₀ : Set (finiteAdelicUnitaryGroup E (Fin n))) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i ↦ (hL i).isOpen
  have hle : (X).algebraicModularFormsOfLevel ρ K χ ≤ (X).algebraicModularFormsOfLevel ρ L₀ 1 := by
    intro φ hφ
    have hval : φ = ∑ i, b.repr ⟨φ, hφ⟩ i • (b i).val := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨φ, hφ⟩).symm
    rw [hval]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ <|
      (X).algebraicModularFormsOfLevel_mono ρ (iInf_le L i) 1 (hfix i)
  have := Φ.isFullLattice_integralFormsOfLevel μ e p j hL₀ 1
  have : Submodule.IsFullLattice (V := (X).algebraicModularFormsOfLevel ρ K χ) ℂ
      (Φ.integralFormsOfLevel μ e p j K χ) := by
    convert Submodule.isFullLattice_comap_of_valuationRing
      (V := (X).algebraicModularFormsOfLevel ρ L₀ 1)
      (W := (X).algebraicModularFormsOfLevel ρ K χ)
      (Φ.integralFormsOfLevel μ e p j L₀ 1) (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle) using 1
    ext φ
    exact (Φ.inclusion_mem_integralFormsOfLevel_iff μ e p j hle).symm
  let := (X).levelClassNormedAddCommGroup ρ K χ
  let := (X).levelClassInnerProductSpace ρ K χ
  intro hdet hΛ
  exact j.norm_det_orthogonalCompression_le
    (Φ.integralFormsOfLevel μ e p j K χ) Z U Λ c hdet hΛ

/-- **Gauge-based p-adic bound for the compression determinant.** Let `Z` be a subspace of
algebraic modular forms of a level `(K, χ)` with finitely many double coset classes and `P` a
predicate on forms (such as orthogonality to the false lifts). Suppose `U` sends gauge-integral
forms of `Z` into gauge-integral forms satisfying `P`, and `Λ` clears the orthogonal projection to
`Z` of every gauge-integral form satisfying `P` with `exp (-c) ≤ ‖j (det Λ)‖`. Then
`‖j (det (Z.orthogonalCompression U))‖ ≤ exp c`. -/
theorem norm_det_orthogonalCompression_le_of_clearsProjection
    (χ : K →* ℂ)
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
  fun hdet hΛ ↦ Φ.norm_det_orthogonalCompression_le_of_integralFormsOfLevel μ e p j χ Z U Λ c
    hdet fun z hz ↦ hΛ (U z) (hU z hz).1 (hU z hz).2

end TauCeti.CMType
