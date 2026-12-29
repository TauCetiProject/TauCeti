/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.Lattice
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Normed.Module.Bases.FullLattice

/-!
# Compression determinants for integral algebraic modular forms

Let `E` be a CM field with CM type `Φ`, and let `j : ℂ →+* F` be an embedding into an ultrametric
normed field over `ℚ_[p]`. On the standard definite hermitian space of `E`, every nonzero algebraic
modular form of level `(K, χ)` can be scaled to gauge valuation `0` in the gauge-based integral
algebraic modular forms `Φ.integralFormsOfLevel μ e p j K χ`
(`TauCeti.CMType.exists_smul_mem_integralFormsOfLevel_maximal`).

This file derives the orthogonal-compression determinant bound for `Φ.integralFormsOfLevel`
for any inner product space structure on the space of algebraic modular forms (for instance, the
stabilizer-weighted class-sum inner product or the unweighted class inner product at a free level)
without requiring `K` to be open:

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

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => Φ.schurWeightRep n μ e

/-- For any inner product on the space of algebraic modular forms of level `(K, χ)`, if an
auxiliary operator `Λ` on a subspace `Z` clears the orthogonal projection of `U z` into the
gauge-based integral forms `Φ.integralFormsOfLevel μ e p j K χ` for all integral `z ∈ Z`, then
`exp (-c) ≤ ‖j (det Λ)‖` bounds `‖j (det (Z.orthogonalCompression U))‖` by `exp c`. -/
theorem norm_det_orthogonalCompression_le_of_integralFormsOfLevel
    (χ : K →* ℂ)
    (hI : InnerProductSpace.Core ℂ ((X).algebraicModularFormsOfLevel ρ K χ))
    (Z : Submodule ℂ ((X).algebraicModularFormsOfLevel ρ K χ)) :
    letI := hI.toNormedAddCommGroup
    letI := InnerProductSpace.ofCore hI.toCore
    ∀ [Z.HasOrthogonalProjection] (U : Module.End ℂ ((X).algebraicModularFormsOfLevel ρ K χ))
      (Λ : Module.End ℂ Z) (c : ℝ), Real.exp (-c) ≤ ‖j (LinearMap.det Λ)‖ →
      (∀ z : Z, (z : (X).algebraicModularFormsOfLevel ρ K χ) ∈
          Φ.integralFormsOfLevel μ e p j K χ →
        ((Λ (Z.orthogonalProjectionOnto (U z)) : Z) :
            (X).algebraicModularFormsOfLevel ρ K χ) ∈
          Φ.integralFormsOfLevel μ e p j K χ) →
      ‖j (LinearMap.det (Z.orthogonalCompression U))‖ ≤ Real.exp c :=
  let := hI.toNormedAddCommGroup
  let := InnerProductSpace.ofCore hI.toCore
  fun U Λ c hdet hΛ ↦ by
    have hle := j.norm_det_le_inv_of_comp_preserves_of_exists_smul_mem_maximal
      (E := Z) (L := {z : Z | (z : (X).algebraicModularFormsOfLevel ρ K χ) ∈
        Φ.integralFormsOfLevel μ e p j K χ})
      (fun z hz ↦ by
        obtain ⟨s, -, hs_mem, hs_max⟩ :=
          Φ.exists_smul_mem_integralFormsOfLevel_maximal μ e p j χ
            (ZeroMemClass.coe_eq_zero.not.mpr hz)
        exact ⟨s, by simpa only [Set.mem_ofPred_eq, Submodule.coe_smul] using hs_mem,
          fun α hα ↦ hs_max α (by simpa only [Set.mem_ofPred_eq, Submodule.coe_smul] using hα)⟩)
      (Z.orthogonalCompression U) Λ (Real.exp_pos (-c)) hdet fun z hz ↦ by
        simpa only [Set.mem_ofPred_eq, Submodule.orthogonalCompression_apply] using hΛ z hz
    simpa only [Real.exp_neg, inv_inv] using hle

end TauCeti.CMType
