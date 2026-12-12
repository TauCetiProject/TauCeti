/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
import TauCeti.Analysis.Normed.Field.Approximation
import TauCeti.FieldTheory.IsAlgClosed.Factor
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic

/-!
# Continuity of automorphisms of `ℚ_pᵃˡᵍ` and dense subfields of `ℚ_pᵃˡᵍ`

The automorphisms of `ℚ_pᵃˡᵍ = PadicAlgCl p` over `ℚ_p` are continuous, being isometries. An
embedding of an algebraically closed field in `ℚ_pᵃˡᵍ` has dense image.

## Main results

* `AlgEquiv.continuous_padicAlgCl`: an automorphism of `ℚ_pᵃˡᵍ` over `ℚ_p` is continuous.
* `RingHom.denseRange_padicAlgCl`: an embedding of an algebraically closed field in `ℚ_pᵃˡᵍ` has
  dense image.

## Provenance

`RingHom.denseRange_padicAlgCl` is the counterpart, for any algebraically closed field, of
`New.denseRange_emb_padicAlgCl` in leanprover-community/riemann-hypothesis at commit bc0e48a9c6
(`src/Lib/ClassField/Places/DecompositionCompletion.lean`), which descends from grh-lean
(https://github.com/lsernau/grh-lean), Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

variable {p : ℕ} [Fact p.Prime]

/-- An automorphism of `ℚ_pᵃˡᵍ` over `ℚ_p` is continuous, being an isometry. -/
theorem AlgEquiv.continuous_padicAlgCl (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    Continuous g :=
  (AddMonoidHomClass.isometry_of_norm g (AlgEquiv.norm_apply g)).continuous

/-- **An embedding of an algebraically closed field in `ℚ_pᵃˡᵍ` has dense image.** The image
contains every element of `ℚ_pᵃˡᵍ` algebraic over `ℚ`, and these are dense since `ℚ` is dense in
`ℚ_p`. -/
theorem RingHom.denseRange_padicAlgCl {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (e : Ω →+* PadicAlgCl p) : DenseRange e := by
  have : CharZero Ω := (RingHom.charZero_iff e.injective).mpr inferInstance
  let := e.toAlgebra
  have : IsScalarTower ℚ Ω (PadicAlgCl p) := .of_algebraMap_eq fun q ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have h_range : {y : PadicAlgCl p | IsAlgebraic ℚ y} ⊆ Set.range e := fun y hy ↦
    (TauCeti.IsAlgClosed.isIntegral_iff_mem_range (K := Ω)).mp hy.isIntegral.tower_top
  intro x
  exact closure_mono h_range ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) x)
    |>.mem_closure_setOf_isAlgebraic (Padic.denseRange_ratCast p))
