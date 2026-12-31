/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.Padics.Complex.Basic

import TauCeti.NumberTheory.Padics.AlgebraicClosure.IntermediateField

/-!
# The integers of an extension of `ℚ_[p]` inside `𝓞_ℂ_[p]`

Let `K` be an extension of `ℚ_[p]` embedded in the algebraic closure `PadicAlgCl p`, with a
valuative relation extending that of `ℚ_[p]`. The norm of `PadicAlgCl p` induces the order of the
valuation of `K`, so the embedding of `K` into `ℂ_[p]` maps the ring of integers `𝒪[K]` into
`𝓞_ℂ_[p]`.

## Main definitions

* `TauCeti.PadicComplexInt.integerEmbedding`: the ring homomorphism `𝒪[K] →+* 𝓞_ℂ_[p]`.

## Main results

* `TauCeti.PadicComplexInt.norm_integerEmbedding_lt_one_iff`: the image of `x` has norm less than
  one exactly when `x` has valuation less than one.
-/

public section

open ValuativeRel

namespace TauCeti.PadicComplexInt

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [ValuativeRel K] [Algebra ℚ_[p] K]
  [ValuativeExtension ℚ_[p] K] [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- The embedding of `𝒪[K]` into `𝓞_ℂ_[p]` induced by an embedding of `K` into `PadicAlgCl p`. -/
noncomputable def integerEmbedding : 𝒪[K] →+* 𝓞_ℂ_[p] :=
  ((algebraMap (PadicAlgCl p) ℂ_[p]).comp ((algebraMap K (PadicAlgCl p)).comp
    (𝒪[K]).subtype)).codRestrict 𝓞_ℂ_[p] fun x ↦ PadicComplexInt.mem_iff_norm_le_one.2 <| by
      have hx : valuation K (x : K) ≤ valuation K 1 := by
        rw [map_one]
        exact (Valuation.mem_integer_iff _ _).1 x.property
      simpa [← PadicComplex.coe_eq] using
        (PadicAlgCl.norm_algebraMap_le_norm_algebraMap_iff (p := p) (x : K) 1).2 hx

variable {K}

/-- `integerEmbedding p K` is the embedding of `K` into `ℂ_[p]` on the underlying elements. -/
@[simp]
theorem coe_integerEmbedding (x : 𝒪[K]) :
    (integerEmbedding p K x : ℂ_[p]) =
      ((algebraMap K (PadicAlgCl p) x : PadicAlgCl p) : ℂ_[p]) := by
  simp only [integerEmbedding, RingHom.codRestrict_apply, RingHom.comp_apply, Subring.subtype_apply,
    PadicComplex.coe_eq]

/-- The image of `x : 𝒪[K]` in `𝓞_ℂ_[p]` has norm less than one exactly when the valuation of `x`
is less than one. -/
theorem norm_integerEmbedding_lt_one_iff {x : 𝒪[K]} :
    ‖(integerEmbedding p K x : ℂ_[p])‖ < 1 ↔ valuation K (x : K) < 1 := by
  simpa using lt_iff_lt_of_le_iff_le
    (PadicAlgCl.norm_algebraMap_le_norm_algebraMap_iff (p := p) 1 (x : K))

end TauCeti.PadicComplexInt
