/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Surface.Period.Map
public import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.LinearAlgebra.Dual.Basic
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Submodule.Primitive

/-!
# Translating toric periods by moving centres

The signed inverse coordinates give a negative exponent for the change in period along a
one-parameter subgroup. If the rays span a torsion-free group, every translation along a
distinguished relation is realized on periods by such a subgroup, evaluated at the period
of the relation. The same integral exponents work for every tuple of centres.
-/

public section

open Multiplicative

namespace TauCeti.SplitTorus

variable {N : Type*} [AddCommGroup N] {ι : Type*} [Fintype ι] (v : ι → N)
  {A : Type*} [CommRing A]

local notation "V" => Fintype.linearCombination ℤ v

/-- Translating the centres along a one-parameter subgroup changes the period by
the negative pairing of its cocharacter with the relation. -/
theorem periodMap_zpow_mul (t : ι → Aˣ) (q : Aˣ) (h : ι → ℤ) (x : LinearMap.ker V) :
    periodMap v ((fun i ↦ q ^ h i) * t) (ofAdd x) =
      periodMap v t (ofAdd x) * q ^ (-(h ⬝ᵥ x.val)) := by
  rw [periodMap_eq_signChar_mul_inv, periodMap_eq_signChar_mul_inv, map_mul]
  simp only [mul_apply, inv_apply, relationCharHom_apply, toAdd_ofAdd,
    torusCharacter_zpow, dotProduct, mul_inv_rev, zpow_neg, mul_assoc]

/-- Every functional on the relation lattice modulo the null direction is realized by
an integral centre shift orthogonal to that direction. -/
theorem exists_periodMap_zpow_mul_eq_translation
    [Module.IsTorsionFree ℤ (LinearMap.range V)] (d : LinearMap.ker V)
    (f : Module.Dual ℤ (LinearMap.ker V ⧸ ℤ ∙ d)) :
    ∃ h : ι → ℤ, h ⬝ᵥ d.val = 0 ∧ ∀ (t : ι → Aˣ) (x : LinearMap.ker V),
      periodMap v ((fun i ↦ periodMap v t (ofAdd d) ^ h i) * t) (ofAdd x) =
        periodMap v t (ofAdd (x + f (Submodule.Quotient.mk x) • d)) := by
  classical
  -- Adapt the extension argument of relationCharHom_surjective to integral functionals.
  have : Module.IsTorsionFree ℤ ((ι → ℤ) ⧸ LinearMap.ker V) := by
    rw [← LinearMap.ker_rangeRestrict (V)]
    exact
      LinearMap.isTorsionFree_quotient_ker (V).rangeRestrict
  have hc := (LinearMap.ker V).exists_isCompl_iff_isTorsionFree_quotient.mpr inferInstance
  obtain ⟨h, hh⟩ := ((Submodule.dualRestrict_surjective_of_isComplemented hc).comp
    (dotProductEquiv ℤ ι).surjective) (-(f.comp (ℤ ∙ d).mkQ))
  have hp (x : LinearMap.ker V) : h ⬝ᵥ x.val = -f (Submodule.Quotient.mk x) := by
    exact LinearMap.congr_fun hh x
  refine ⟨h, ?_, fun t x ↦ ?_⟩
  · rw [hp, (Submodule.Quotient.mk_eq_zero (ℤ ∙ d)).mpr (Submodule.mem_span_singleton_self d),
      map_zero, neg_zero]
  rw [periodMap_zpow_mul, hp, neg_neg, ofAdd_add, map_mul, ofAdd_zsmul, map_zpow]

end TauCeti.SplitTorus
