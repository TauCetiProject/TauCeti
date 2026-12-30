/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic

/-!
# Rational points of a diagonalizable group act on weight spaces by characters

Let `D(X) → G` be a homomorphism from the diagonalizable group on `X`, and let `V` be a
representation of `G`. The image in `G` of a rational point `t` of `D(X)` preserves every weight
space of `V`, and acts on the weight space of `x` by the unit `x(t)`
(`TauCeti.DiagonalizableGroup.basePointsRepresentation_mapDomain_of_mem_weightSpace`). This is the
action on `V` itself; for points with values in an `R`-algebra `A`, acting on `A ⊗ V`, see
`TauCeti.DiagonalizableGroup.endOfPoint_tmul_of_mem_weightSpace`. The value at the image of `t` of a
function `h` on `G` of weight `x` is `h(1) • x(t)`
(`TauCeti.DiagonalizableGroup.ofConv_mapDomain_of_mem_weightSpace`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.c.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

/-- **A rational point `t` of `D(X)` acts on the weight space of a character `x` by the value
`x(t)`**, in every representation of a group `G` with a homomorphism `D(X) → G`. -/
theorem basePointsRepresentation_mapDomain_of_mem_weightSpace
    {R H X V : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Group X]
    [AddCommMonoid V] [Module R V] [Comodule R H V] (π : H →ₐc[R] MonoidAlgebra R X)
    (t : WithConv (MonoidAlgebra R X →ₐ[R] R)) {x : X} {v : V}
    (hv : v ∈ weightSpace V π.toCoalgHom x) :
    Comodule.basePointsRepresentation (H := H) V (BialgHom.mapDomain π t) v =
      charOfPoint t.ofConv x • v := by
  rw [Comodule.basePointsRepresentation_apply, BialgHom.mapDomain_apply, ofConv_toConv,
    endOfPoint_tmul_of_mem_weightSpace V π t.ofConv 1 hv, one_mul, TensorProduct.lid_tmul,
    Units.smul_def, charOfPoint_apply_coe]

/-- The value of a function `h` of weight `x` on `G` at the image of a point `t` of `D(X)` is
`h(1) • x(t)`. -/
theorem ofConv_mapDomain_of_mem_weightSpace {R H X A : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] [Group X] [CommSemiring A] [Algebra R A] (π : H →ₐc[R] MonoidAlgebra R X)
    (t : WithConv (MonoidAlgebra R X →ₐ[R] A)) {x : X} {h : H}
    (hh : h ∈ weightSpace H π.toCoalgHom x) :
    (BialgHom.mapDomain π t).ofConv h =
      Coalgebra.counit (R := R) h • (charOfPoint t.ofConv x : A) := by
  have hπ := map_eq_counit_smul_single_of_mem_weightSpace π.toCoalgHom hh
  rw [BialgHom.toCoalgHom_apply] at hπ
  rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom, hπ,
    map_smul, charOfPoint_apply_coe]

end TauCeti.DiagonalizableGroup
