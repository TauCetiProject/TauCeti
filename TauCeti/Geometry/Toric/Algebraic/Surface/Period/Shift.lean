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

/-- Translating the centres along a one-parameter subgroup multiplies the period by
`q` raised to minus the pairing `h ⬝ᵥ x.val`. -/
theorem periodMap_zpow_mul (t : ι → Aˣ) (q : Aˣ) (h : ι → ℤ) (x : LinearMap.ker V) :
    periodMap v ((fun i ↦ q ^ h i) * t) (ofAdd x) =
      periodMap v t (ofAdd x) * q ^ (-(h ⬝ᵥ x.val)) := by
  rw [periodMap_mul]
  simp only [mul_apply, inv_apply, relationCharHom_apply, toAdd_ofAdd,
    torusCharacter_zpow, dotProduct, zpow_neg]

/-- Given a relation `d` and a functional `f` on the relation lattice modulo `ℤ ∙ d`,
there is an integral shift `h` orthogonal to `d`. For every tuple `t`, multiplying each centre
by the period of `d` raised to the corresponding entry of `h` pulls the period back along
`x ↦ x + f [x] • d`. -/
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
    simpa [Submodule.dualRestrict_apply, dotProductEquiv_apply_apply] using
      LinearMap.congr_fun hh x
  refine ⟨h, ?_, fun t x ↦ ?_⟩
  · rw [hp, (Submodule.Quotient.mk_eq_zero (ℤ ∙ d)).mpr (Submodule.mem_span_singleton_self d),
      map_zero, neg_zero]
  rw [periodMap_zpow_mul, hp, neg_neg, ofAdd_add, map_mul, ofAdd_zsmul, map_zpow]

end TauCeti.SplitTorus
