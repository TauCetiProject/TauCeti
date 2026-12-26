/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Almost.Pure.Basic
import TauCeti.RingTheory.Almost.ValuationRing

/-!
# Examples of almost pure maps

These examples test `TauCeti.Almost.BasicSetup.IsAlmostPure` on the degenerate setups and on the
basic setup `TauCeti.Almost.BasicSetup.ofValuationRing` of a valuation domain `V` whose maximal
ideal `m` is not finitely generated:

* for the classical setup `(ℤ, ℤ)`, multiplication by `2` on `ℤ` is not almost pure, although it
  is injective, while for the zero setup every map is almost pure;
* the inclusion `m → V` is almost pure, being an almost isomorphism, but it is not pure: its
  cokernel, the residue field, is torsion and so not flat.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), Annexe A.4.
-/

open IsLocalRing TauCeti.Almost TauCeti.Almost.BasicSetup

/-! ### The classical and the zero setups -/

-- Multiplication by `2` on `ℤ` is injective but not almost pure for the classical setup: after
-- tensoring with `ℤ ⧸ 2` it becomes the zero map on the nonzero module `(ℤ ⧸ 2) ⊗ ℤ`.
example : ¬ (classical ℤ).IsAlmostPure ((2 : ℤ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ) := by
  rw [isAlmostPure_classical_iff]
  intro h
  have hne : ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (TensorProduct.rid ℤ (ZMod 2)) h0
  apply hne
  apply h.lTensor_injective (ZMod 2)
  simp [TensorProduct.smul_tmul', -smul_eq_mul, -zsmul_eq_mul,
    show (2 : ℤ) • (1 : ZMod 2) = 0 by decide]

-- For the zero setup every map, for instance multiplication by `2` on `ℤ`, is almost pure.
example : (zero ℤ).IsAlmostPure ((2 : ℤ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ) :=
  isAlmostPure_zero _

/-! ### The maximal ideal of a valuation domain -/

variable {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V] (h : ¬ (maximalIdeal V).FG)

-- The inclusion `m → V` is almost pure but not pure: if it were pure, `V ⧸ m` would be flat, so
-- multiplication by a nonzero `ϖ ∈ m` would be injective on it, although it kills `1`.
example {ϖ : V} (hϖ : ϖ ≠ 0) (hm : ϖ ∈ maximalIdeal V) :
    (ofValuationRing h).IsAlmostPure (ofValuationRing h).ideal.subtype ∧
      ¬ (ofValuationRing h).ideal.subtype.IsPure := by
  refine ⟨(ofValuationRing h).isAlmostIso_subtype.isAlmostPure, fun hpure ↦ ?_⟩
  have := (Submodule.isPure_subtype_iff_flat _).mp hpure
  have hreg := Module.Flat.isSMulRegular_of_isRegular (M := V ⧸ (ofValuationRing h).ideal)
    (IsRegular.of_ne_zero hϖ)
  have h1 : (Ideal.Quotient.mk (ofValuationRing h).ideal 1) = 0 := hreg <| by
    dsimp only
    rw [smul_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_one,
      Ideal.Quotient.eq_zero_iff_mem, ofValuationRing_ideal]
    exact hm
  rw [Ideal.Quotient.eq_zero_iff_mem, ofValuationRing_ideal] at h1
  exact (maximalIdeal.isMaximal V).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
