/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Power

/-!
# Points acting on an exterior power of a comodule

The exterior power `⋀ⁿ M` of a comodule `M` over a commutative Hopf algebra `H` is a comodule
(`TauCeti.Comodule.exteriorPower`). A base-valued point `g` of `H` acts on it by
`g • (m₁ ∧ ⋯ ∧ mₙ) = g • m₁ ∧ ⋯ ∧ g • mₙ`, because `g` is multiplicative.

## Main results

* `TauCeti.Comodule.basePointsRepresentation_exteriorPower`: a base-valued point acts on `⋀ⁿ M` by
  the exterior power of its action on `M`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Lemma 4.28.
-/

public section

namespace TauCeti.Comodule

variable {R H M : Type*} [CommRing R] [CommSemiring H] [HopfAlgebra R H] [AddCommGroup M]
  [Module R M] [Comodule R H M]

attribute [local instance] exteriorPower

/-- A base-valued point acts on an exterior power of a representation by the exterior power of its
action on the representation. -/
theorem basePointsRepresentation_exteriorPower (n : ℕ) (g : WithConv (H →ₐ[R] R)) :
    basePointsRepresentation (⋀[R]^n M) g =
      _root_.exteriorPower.map n (basePointsRepresentation M g) := by
  refine _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ Subtype.ext ?_)
  have h := baseChange_subtype_endOfPoint_ιMulti n g.ofConv (1 : R) v
  have hprod := map_list_prod (Algebra.TensorProduct.includeRight (R := R) (A := R)
    (B := ExteriorAlgebra R M))
    (List.ofFn fun i ↦ ExteriorAlgebra.ι R (basePointsRepresentation M g (v i)))
  simp only [endOfPoint_tmul, endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation,
    LinearMap.baseChange_tmul, one_smul, List.map_ofFn, Function.comp_def,
    Algebra.TensorProduct.includeRight_apply] at h hprod
  rw [← hprod] at h
  simpa [ExteriorAlgebra.ιMulti_apply] using congrArg (TensorProduct.lid R _) h

end TauCeti.Comodule
