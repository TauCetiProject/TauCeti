/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Power
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.BaseChange
import TauCeti.LinearAlgebra.Alternating.BaseChange

/-!
# Points acting on an exterior power of a comodule

The exterior power `⋀ⁿ M` of a comodule `M` over a commutative Hopf algebra `H` is a comodule
(`TauCeti.Comodule.exteriorPower`). A base-valued point `g` of `H` acts on it by
`g • (m₁ ∧ ⋯ ∧ mₙ) = g • m₁ ∧ ⋯ ∧ g • mₙ`, because `g` is multiplicative.

## Main results

* `TauCeti.Comodule.basePointsRepresentation_exteriorPower`: a base-valued point acts on `⋀ⁿ M` by
  the exterior power of its action on `M`.
* `TauCeti.Comodule.semilinearEndOfPoint_baseChangeEquiv_symm_ιMulti`: for a point `b` with values
  in an `R`-algebra `A` with an endomorphism `σ`, the semilinear map `b ∘ (σ ⊗ id)` acts on a wedge
  of vectors of `A ⊗ M` factor by factor.

## References

* J. S. Milne, *Algebraic Groups* (2017), Lemma 4.28.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R H M : Type*} [CommRing R] [CommSemiring H] [HopfAlgebra R H] [AddCommGroup M]
  [Module R M] [Comodule R H M]

attribute [local instance] exteriorPower

/-- A base-valued point acts on an exterior power of a representation by the exterior power of its
action on the representation. -/
theorem basePointsRepresentation_exteriorPower (n : ℕ) (g : WithConv (H →ₐ[R] R)) :
    basePointsRepresentation (⋀[R]^n M) g =
      _root_.exteriorPower.map n (basePointsRepresentation M g) := by
  refine _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦
    (TensorProduct.lid R (⋀[R]^n M)).symm.injective ?_)
  have h := TauCeti.exteriorPower.baseChangeEquiv_symm_map_endOfPoint n g.ofConv
    (_root_.exteriorPower.ιMulti R n fun i ↦ (1 : R) ⊗ₜ[R] v i)
  simp only [_root_.exteriorPower.map_apply_ιMulti, Function.comp_def, endOfPoint_tmul, one_smul,
    endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation,
    exteriorPower.baseChangeEquiv_symm_ιMulti_one_tmul] at h
  simpa [Function.comp_def] using h.symm

/-- **The semilinear map of a point on a wedge.** The map `b ∘ (σ ⊗ id)` of `A ⊗[R] ⋀[R]^n M` sends
the wedge over `A` of vectors `x i` of `A ⊗[R] M` to the wedge of their images under the map
`b ∘ (σ ⊗ id)` of `A ⊗[R] M`. -/
theorem semilinearEndOfPoint_baseChangeEquiv_symm_ιMulti {R H M A : Type*} [CommRing R]
    [CommSemiring H] [Bialgebra R H] [AddCommGroup M] [Module R M] [Comodule R H M] [CommRing A]
    [Algebra R A] (σ : A →ₐ[R] A) (b : WithConv (H →ₐ[R] A)) (n : ℕ) (x : Fin n → A ⊗[R] M) :
    semilinearEndOfPoint (⋀[R]^n M) σ b ((_root_.exteriorPower.baseChangeEquiv R M A n).symm
        (_root_.exteriorPower.ιMulti A n x)) =
      (_root_.exteriorPower.baseChangeEquiv R M A n).symm
        (_root_.exteriorPower.ιMulti A n (semilinearEndOfPoint M σ b ∘ x)) := by
  rw [semilinearEndOfPoint_apply, TauCeti.exteriorPower.rTensor_baseChangeEquiv_symm_ιMulti,
    ← TauCeti.exteriorPower.baseChangeEquiv_symm_map_endOfPoint,
    _root_.exteriorPower.map_apply_ιMulti]
  simp only [Function.comp_def, semilinearEndOfPoint_apply]

end TauCeti.Comodule
