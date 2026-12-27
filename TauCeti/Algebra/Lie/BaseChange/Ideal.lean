/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.RingTheory.Flat.Basic

import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Killing.BaseChange

/-!
# Extension of scalars of a Lie ideal

For a Lie ideal `I` of a Lie algebra `L` over `R` and a flat commutative `R`-algebra `A`, the Lie
algebra `A ⊗[R] I` is isomorphic to the ideal `I.baseChange A` of `A ⊗[R] L`. If moreover `I` is
free over `R`, the map `R → A` is injective and `A` is an integral domain, for example for an
extension of fields, then `I.baseChange A` is Killing exactly when `I` is.

With Mathlib's `LieAlgebra.derivedSeries_baseChange` this applies to the ideals of the derived
series.

## Main definitions

* `LieIdeal.baseChangeEquiv`: the isomorphism from `A ⊗[R] I` to `I.baseChange A`.

## Main results

* `LieIdeal.isKilling_baseChange_iff`: under these hypotheses, `I.baseChange A` is Killing exactly
  when `I` is.
-/

public section

open LieAlgebra TensorProduct

namespace LieIdeal

variable {R L : Type*} (A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
  [LieRing L] [LieAlgebra R L] (I : LieIdeal R L)

/-- For a flat `R`-algebra `A`, the extension of scalars `A ⊗[R] I` of a Lie ideal `I` of `L` is the
ideal `I.baseChange A` of `A ⊗[R] L`. -/
noncomputable def baseChangeEquiv : A ⊗[R] I ≃ₗ⁅A⁆ I.baseChange A where
  __ := (Submodule.toBaseChange.toLinearEquiv A I.toSubmodule).trans
    (LinearEquiv.ofEq _ _ (LieSubmodule.coe_baseChange R A L L I).symm)
  map_lie' {x y} := by
    have h (z : A ⊗[R] I) :
        (I.toSubmodule.toBaseChange A z : A ⊗[R] L) = I.incl.baseChange A z := by
      induction z with
      | tmul a x =>
        rw [LieHom.baseChange_tmul, LieIdeal.incl_apply, Submodule.coe_toBaseChange_tmul]
      | add x y hx hy => rw [map_add, map_add, Submodule.coe_add, hx, hy]
    refine Subtype.ext ?_
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap,
      LieIdeal.coe_bracket_of_module, LieSubmodule.coe_bracket, LinearEquiv.trans_apply,
      LinearEquiv.coe_ofEq_apply, Submodule.toBaseChange.toLinearEquiv_apply, h, LieHom.map_lie]

@[simp]
theorem coe_baseChangeEquiv_tmul (a : A) (x : I) :
    (I.baseChangeEquiv A (a ⊗ₜ[R] x) : A ⊗[R] L) = a ⊗ₜ[R] (x : L) :=
  (rfl)

@[simp]
theorem baseChangeEquiv_symm_tmul (a : A) (x : I) :
    (I.baseChangeEquiv A).symm
      ⟨a ⊗ₜ[R] (x : L), LieSubmodule.tmul_mem_baseChange_of_mem a x.property⟩ = a ⊗ₜ[R] x :=
  (I.baseChangeEquiv A).symm_apply_eq.2 <| Subtype.ext (coe_baseChangeEquiv_tmul A I a x).symm

/-- **The Killing property of a Lie ideal under extension of scalars.** Let `A` be an integral
domain that is flat over `R`, with injective structure map, and let `I` be a Lie ideal that is free
over `R`. Then `I.baseChange A` is Killing exactly when `I` is. -/
@[simp]
theorem isKilling_baseChange_iff [IsDomain A] [FaithfulSMul R A] [Module.Free R I] :
    IsKilling A (I.baseChange A) ↔ IsKilling R I := by
  rw [← TauCeti.isKilling_baseChange_iff R A I]
  exact ⟨fun _ ↦ (I.baseChangeEquiv A).symm.isKilling, fun _ ↦ (I.baseChangeEquiv A).isKilling⟩

end LieIdeal
