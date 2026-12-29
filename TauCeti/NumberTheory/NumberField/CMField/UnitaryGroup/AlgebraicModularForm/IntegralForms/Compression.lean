/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.Lattice
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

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
    have hcomp_det : ‖j (LinearMap.det (Λ ∘ₗ Z.orthogonalCompression U))‖ ≤ 1 := by
      by_cases hfin : Module.Finite ℂ Z
      · rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _),
          ← RingHom.mem_integralScalarSubring]
        refine j.integralScalarSubring.multiset_prod_mem _ fun a ha ↦ ?_
        rw [RingHom.mem_integralScalarSubring]
        have heig : Module.End.HasEigenvalue (Λ ∘ₗ Z.orthogonalCompression U) a :=
          (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
            (Polynomial.isRoot_of_mem_roots ha)
        obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
        obtain ⟨s, -, hs_mem, hs_max⟩ :=
          Φ.exists_smul_mem_integralFormsOfLevel_maximal μ e p j χ
            (ZeroMemClass.coe_eq_zero.not.mpr hv.2)
        refine hs_max a ?_
        simpa only [← Submodule.orthogonalCompression_apply, ← LinearMap.comp_apply,
          map_smul, hv.apply_eq_smul, smul_comm s a, Submodule.coe_smul] using hΛ (s • v) hs_mem
      · rw [LinearMap.det_eq_one_of_not_module_finite hfin, map_one, norm_one]
    have hmul : Real.exp (-c) * ‖j (LinearMap.det (Z.orthogonalCompression U))‖ ≤ 1 := by
      calc Real.exp (-c) * ‖j (LinearMap.det (Z.orthogonalCompression U))‖
          ≤ ‖j (LinearMap.det Λ)‖ * ‖j (LinearMap.det (Z.orthogonalCompression U))‖ :=
            mul_le_mul_of_nonneg_right hdet (norm_nonneg _)
        _ = ‖j (LinearMap.det (Λ ∘ₗ Z.orthogonalCompression U))‖ := by
            rw [LinearMap.det_comp, map_mul, norm_mul]
        _ ≤ 1 := hcomp_det
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos c)] at hmul
    simpa only [mul_one] using hmul

end TauCeti.CMType
