/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.BaseChange.BalancedExtension

/-!
# Reduction of representations over the quotient ring

For a representation `ρ` over `R`, `ρ.reduceModIdeal I` is the action on `V / IV` over
`R / I`. It has the same operators as `ρ.quotientSMulTop I`, which is defined over `R`.
The comparison with scalar extension identifies the action induced by `Ideal.endMapQuot`
with that on `(R / I) ⊗[R] V` as representations over the quotient ring.

By `Representation.flat_asModule_baseChange`, flatness over the monoid algebra of a
commutative monoid passes to the quotient over `(R / I)[G]` even when the coefficient
map is not flat.
-/

public section

open TensorProduct
open scoped MonoidAlgebra

namespace Representation

variable {R G V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

section Reduction

variable [Monoid G] (ρ : Representation R G V) (I : Ideal R)

/-- Extending coefficients to `R / I` gives the representation on `V / IV`. -/
noncomputable def baseChangeReduceModIdealEquiv :
    (ρ.baseChange (R ⧸ I)).Equiv (ρ.reduceModIdeal I) :=
  .mk (I.isBaseChange_mkQ_smul_top V).equiv fun g ↦ by
    ext v
    simp

@[simp]
theorem baseChangeReduceModIdealEquiv_tmul (a : R ⧸ I) (v : V) :
    ρ.baseChangeReduceModIdealEquiv I (a ⊗ₜ[R] v) = a • Submodule.Quotient.mk v :=
  (I.isBaseChange_mkQ_smul_top V).equiv_tmul a v

@[simp]
theorem baseChangeReduceModIdealEquiv_symm_mk (v : V) :
    (ρ.baseChangeReduceModIdealEquiv I).symm (Submodule.Quotient.mk v) = 1 ⊗ₜ[R] v :=
  (I.isBaseChange_mkQ_smul_top V).equiv_symm_apply v

end Reduction

variable [CommMonoid G] (ρ : Representation R G V) [Module.Flat R[G] ρ.asModule]

/-- If `V` is flat over `R[G]`, then `V / IV` is flat over `(R / I)[G]`. -/
theorem flat_asModule_reduceModIdeal (I : Ideal R) :
    Module.Flat (MonoidAlgebra (R ⧸ I) G) (ρ.reduceModIdeal I).asModule :=
  (Module.Flat.equiv_iff (TauCeti.Representation.asModuleLinearEquivOfEquiv
    (ρ.baseChangeReduceModIdealEquiv I))).mp (ρ.flat_asModule_baseChange _)

end Representation
