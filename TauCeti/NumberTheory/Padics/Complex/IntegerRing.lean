/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.LocalField.Padic

import TauCeti.NumberTheory.LocalField.IntegerRing.Basic
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Integers of finite `p`-adic fields in `𝓞_ℂ_[p]`

A finite extension `K / ℚ_[p]` inside `PadicAlgCl p` embeds into `ℂ_[p]`. Its ring of integers
`𝒪[K]` is integral over `ℤ_[p]`, and `𝓞_ℂ_[p]` is integrally closed, so `𝒪[K]` lands in `𝓞_ℂ_[p]`.

## Main results

* `TauCeti.PadicComplexInt.coe_algebraMap_mem_of_mem_integerRing`: `𝒪[K]` lies in `𝓞_ℂ_[p]`.
-/

public section

open ValuativeRel

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- The ring of integers of a finite `p`-adic field inside `PadicAlgCl p` maps to `𝓞_ℂ_[p]`. -/
theorem coe_algebraMap_mem_of_mem_integerRing {y : K} (hy : y ∈ 𝒪[K]) :
    ((algebraMap K (PadicAlgCl p) y : PadicAlgCl p) : ℂ_[p]) ∈ 𝓞_ℂ_[p] := by
  have hint := (Algebra.IsIntegral.isIntegral (R := 𝒪[ℚ_[p]]) (⟨y, hy⟩ : 𝒪[K])).map_of_comp_eq
    ((PadicComplex.integralCoefficientMap p).comp (Padic.integerRingEquiv p).toRingHom)
    (((algebraMap (PadicAlgCl p) ℂ_[p]).comp (algebraMap K (PadicAlgCl p))).comp
      (algebraMap 𝒪[K] K)) <| by
    ext x
    simp [Algebra.algebraMap_ofSubsemiring_apply,
      ← IsScalarTower.algebraMap_apply ℚ_[p] K (PadicAlgCl p),
      ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [RingHom.comp_apply, RingHom.comp_apply, ← PadicComplex.coe_eq] at hz
  exact hz ▸ z.property

end TauCeti.PadicComplexInt
