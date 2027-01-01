/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.ExtendedPureInnerTwist.KottwitzSet
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.TwistedConj

/-!
# Examples of extended pure inner twists

These examples test `TauCeti.ExtendedPureInnerTwist` for the multiplicative group `𝔾ₘ` over a
nonarchimedean local field `E`. For `u ∈ Eˣ` there is the extended pure inner twist `(𝔾ₘ, id, u)`.

* It is trivial exactly when `u` has valuation `1`. For example, over `ℚ₃` the twists for `u = 1`
  and `u = 4` are isomorphic, although `4` is not of the form `g / σ g` with `g` in the maximal
  unramified extension.
* The twist for a uniformizer is not trivial, although its underlying group is `𝔾ₘ`.
-/

open CategoryTheory LaurentPolynomial TauCeti TauCeti.MaxUnramifiedCompletion ValuativeRel

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

example (u : Eˣ) : Nonempty (ExtendedPureInnerTwist.ofIsCentralPoint (E := E) (H := .of E E[T;T⁻¹])
      (GaloisPoints.ofRational E _ (Unramified E) (MultiplicativeGroup.pointsMulEquiv.symm u))
      (HopfAlgebra.isCentralPoint_of_isCocomm _) ≅ ExtendedPureInnerTwist.trivial) ↔
        valuation E u = 1 := by
  -- The class of the twist is the class of `u` in `B(𝔾ₘ)`.
  have hmk : (GaloisPoints.equiv E E[T;T⁻¹] (Breve E)).symm
      (GaloisPoints.mapValue _ (IsScalarTower.toAlgHom E (Unramified E) (Breve E))
        (GaloisPoints.ofRational E _ (Unramified E) (MultiplicativeGroup.pointsMulEquiv.symm u))) =
      (MultiplicativeGroup.pointsMulEquiv (R := E)).symm
        (Units.map (algebraMap E (Breve E) : E →* Breve E) u) := by
    rw [GaloisPoints.mapValue_ofRational, GaloisPoints.ofRational_apply,
      MulEquiv.symm_apply_apply, ← Algebra.toRingHom_ofId, AlgHom.toRingHom_toMonoidHom]
    exact MultiplicativeGroup.mapValue_pointsMulEquiv_symm_apply (Algebra.ofId E (Breve E)) u
  rw [ExtendedPureInnerTwist.nonempty_iso_trivial_iff,
    ExtendedPureInnerTwist.kottwitzClass_ofIsCentralPoint, hmk,
    ← (MultiplicativeGroup.twistedConjClassesEquiv _).injective.eq_iff,
    MultiplicativeGroup.twistedConjClassesEquiv_mk,
    MultiplicativeGroup.twistedConjClassesEquiv_mk, MulEquiv.apply_symm_apply, map_one]
  refine (MonoidHom.TwistedConjClasses.mk_eq_mk_iff_div_mem_range (A := (Breve E)ˣ)).trans ?_
  rw [div_one, ← Valuation.HasExtension.val_map_eq_one_iff (valuation E) (valuation (Breve E))]
  constructor
  · rintro ⟨x, hx⟩
    have hv := congrArg (fun u : (Breve E)ˣ ↦ valuation (Breve E) u) hx
    have hx0 : valuation (Breve E) (x : Breve E) ≠ 0 := by simp
    simpa [MonoidHom.commutatorMap_apply, frobenius_valuation_eq, hx0] using hv.symm
  · intro h
    rw [← Function.iterate_one (MonoidHom.commutatorMap _)]
    exact ker_normalizedValuation_subset_range_commutatorMap_iterate one_ne_zero
      ((valuation (Breve E)).normalizedValuation_eq_one_iff.mpr h)
