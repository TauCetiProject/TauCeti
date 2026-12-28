/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.Algebra.Module.LinearMap.EndQuotient
import Mathlib.RingTheory.Flat.Stability
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.BaseChange.BalancedExtension

/-!
# Reduction of representations over the quotient ring

For a representation `ρ` over `R`, `ρ.reduceModIdeal I` is the action on `V / IV` over
`R / I`. It has the same operators as `ρ.quotientSMulTop I`, which is defined over `R`.
The comparison with scalar extension identifies the action induced by `Ideal.endMapQuot`
with that on `(R / I) ⊗[R] V` as representations over the quotient ring.

Flatness over the monoid algebra survives any coefficient extension for a commutative
monoid. This uses `TauCeti.balancedExtensionMonoidAlgebraEquiv` to change scalars on
the monoid algebra itself. In particular the literal quotient is flat over `(R / I)[G]`
even when the coefficient map is not flat.
-/

public section

open TensorProduct
open scoped MonoidAlgebra

namespace Representation

variable {R G V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

section Reduction

variable [Monoid G] (ρ : Representation R G V) (I : Ideal R)

/-- The action on the quotient by `IV`, linear over the quotient ring. -/
noncomputable def reduceModIdeal : Representation (R ⧸ I) G (V ⧸ I • (⊤ : Submodule R V)) :=
  (I.endMapQuot V).toMonoidHom.comp ρ

theorem reduceModIdeal_apply (g : G) :
    ρ.reduceModIdeal I g = I.endMapQuot V (ρ g) :=
  (rfl)

@[simp]
theorem reduceModIdeal_apply_mk (g : G) (v : V) :
    ρ.reduceModIdeal I g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ g v) := by
  simp [reduceModIdeal_apply, Ideal.endMapQuot_eq_mapQSMulTop]

/-- Forgetting quotient-ring linearity recovers the quotient representation over `R`. -/
@[simp]
theorem restrictScalars_reduceModIdeal :
    (ρ.reduceModIdeal I).restrictScalars R = ρ.quotientSMulTop I := by
  ext g v
  simp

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

/-- Flatness over the monoid algebra is preserved under extension of coefficients. -/
theorem flat_asModule_baseChange (S : Type*) [CommRing S] [Algebra R S] :
    Module.Flat S[G] (ρ.baseChange S).asModule := by
  let : Algebra R[G] S[G] := (MonoidAlgebra.mapRingHom G (algebraMap R S)).toAlgebra
  let e : (ofModule' (k := R) (G := G) ρ.asModule).Equiv ρ :=
    .mk ρ.asModuleEquiv fun g ↦ by
      ext x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TauCeti.Representation.ofModule'_apply,
        asModuleEquiv_map_smul, asAlgebraHom_single_one]
  let t := (TauCeti.BalancedExtension.tensorProductEquiv R[G] S[G] ρ.asModule).symm ≪≫ₗ
    TauCeti.balancedExtensionMonoidAlgebraEquiv (G := G) (k := R) S (M := ρ.asModule) ≪≫ₗ
    TauCeti.Representation.asModuleLinearEquivOfEquiv (e.baseChange S)
  exact (Module.Flat.equiv_iff t).mp inferInstance

/-- If `V` is flat over `R[G]`, then `V / IV` is flat over `(R / I)[G]`. -/
theorem flat_asModule_reduceModIdeal (I : Ideal R) :
    Module.Flat (MonoidAlgebra (R ⧸ I) G) (ρ.reduceModIdeal I).asModule :=
  (Module.Flat.equiv_iff (TauCeti.Representation.asModuleLinearEquivOfEquiv
    (ρ.baseChangeReduceModIdealEquiv I))).mp (ρ.flat_asModule_baseChange _)

end Representation
