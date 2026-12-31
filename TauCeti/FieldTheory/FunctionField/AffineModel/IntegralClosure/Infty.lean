/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.RatFunc

/-!
# The integral closure of `𝒪_∞`

Let `F / k` be an algebraic function field with a `k(x)`-algebra structure, and let `𝒪_∞` be the
valuation ring of the place at infinity of `k(x)`. The integral closure of `𝒪_∞` in `F` is the
ring of functions regular at every pole of `x`: the semilocal ring of the poles of `x`. This is the
counterpart at infinity of `TauCeti.mem_integralClosure_adjoin_iff`, which identifies the integral
closure of `k[x]` with the functions regular wherever `x` is.

## Main results

* `TauCeti.isIntegral_integers_infty_iff`: a function is integral over `𝒪_∞` exactly when it is
  regular at every pole of `x`.
-/

public section

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F]

/-- **The integral closure of `𝒪_∞` in `F`** consists of the functions regular at every pole of
`x`: it is the semilocal ring of the poles of `x`. -/
theorem isIntegral_integers_infty_iff (hF : IsFunctionField k F) {g : F} :
    IsIntegral (Place.infty k).integers g ↔
      ∀ P : Place k F, algebraMap (RatFunc k) F RatFunc.X ∉ P.integers → g ∈ P.integers := by
  have : FiniteDimensional (RatFunc k) F := isFunctionField_iff_functionField.mp hF
  refine ⟨fun h P hP ↦ P.mem_integers_of_isIntegral (fun c ↦ ?_) h, fun hg ↦ ?_⟩
  · rw [IsScalarTower.algebraMap_apply (Place.infty k).integers (RatFunc k) F,
      ValuationSubring.algebraMap_apply]
    exact Place.algebraMap_mem_integers_of_X_notMem hP c
  -- `g` lies in the holomorphy ring of the places where the image of `𝒪_∞` is regular, which are
  -- poles of `x`, so `g` is integral over that image (Stichtenoth, Theorem 3.2.6)
  have : IsScalarTower k (Place.infty k).integers F := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) F,
      IsScalarTower.algebraMap_apply (Place.infty k).integers (RatFunc k) F,
      ValuationSubring.algebraMap_apply, Place.coe_algebraMap_constants]
  let φ := IsScalarTower.toAlgHom k (Place.infty k).integers F
  have hmem : g ∈ (integralClosure φ.range F).restrictScalars k := by
    rw [restrictScalars_integralClosure_eq_holomorphyRing hF]
    refine mem_holomorphyRing_iff.mpr fun P hP ↦ hg P fun hx ↦ ?_
    have hQ : Place.infty k = P.restrict k (RatFunc k) := Place.eq_of_integers_le fun c hc ↦ by
      rw [← Place.integers_comap_restrict]
      exact hP ⟨⟨c, hc⟩, rfl⟩
    exact (Place.algebraMap_X_mem_integers_iff P).mp hx hQ.symm
  let : Algebra (Place.infty k).integers φ.range := φ.rangeRestrict.toRingHom.toAlgebra
  have : IsScalarTower (Place.infty k).integers φ.range F := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral (Place.infty k).integers φ.range :=
    .of_surjective (Algebra.ofId _ _) φ.rangeRestrict_surjective
  exact isIntegral_trans g hmem

end TauCeti
