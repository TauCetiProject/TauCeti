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
`TauCeti.DiagonalizableGroup.endOfPoint_tmul_of_mem_weightSpace`.

Translation by the image of a point `t` of `D(X)` multiplies a function on `G` of weight `x` by
`x(t)` (`TauCeti.DiagonalizableGroup.ofConv_mul_mapDomain_apply_of_mem_weightSpace`). In particular
functions of weight `1` are invariant, and the value at the image of `t` of a function `h` of weight
`x` is `h(1) • x(t)` (`TauCeti.DiagonalizableGroup.ofConv_mapDomain_of_mem_weightSpace`).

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

/-- **Translation of functions of weight `x`.** For a homomorphism `D(X) → G` of affine groups,
translating a function on `G` of weight `x` by the image of a point `t` of `D(X)` multiplies it by
the value of the character `x` at `t`. -/
theorem ofConv_mul_mapDomain_apply_of_mem_weightSpace {R C X A : Type*}
    [CommSemiring R] [Semiring C] [Bialgebra R C] [Monoid X] [CommSemiring A] [Algebra R A]
    {π : C →ₐc[R] MonoidAlgebra R X} {x : X} {c : C}
    (hc : c ∈ weightSpace C π.toCoalgHom x) (g : WithConv (C →ₐ[R] A))
    (t : WithConv (MonoidAlgebra R X →ₐ[R] A)) :
    (g * BialgHom.mapDomain π t).ofConv c =
      g.ofConv c * t.ofConv (MonoidAlgebra.single x 1) := by
  have hc' : (π : C →ₐ[R] MonoidAlgebra R X).toLinearMap.lTensor C (Coalgebra.comul (R := R) c) =
      c ⊗ₜ[R] MonoidAlgebra.single x 1 := by
    rw [mem_weightSpace, Comodule.instSelf_coact] at hc
    -- The linear maps that underlie `π` as a morphism of algebras and of coalgebras agree by
    -- definition.
    rw [LinearMap.lTensor_def]
    exact hc
  rw [BialgHom.mapDomain_apply, ← toConv_ofConv g, AlgHom.convMul_toConv_comp_apply, hc',
    Algebra.TensorProduct.lift_tmul]

/-- **Functions of weight `1` are invariant under translation.** For a homomorphism `D(X) → G` of
affine groups, a function on `G` of weight `1` takes the same value at a point `g` of `G` and at its
product with the image of a point `t` of `D(X)`. -/
theorem ofConv_mul_mapDomain_apply_of_mem_weightSpace_one {R C X A : Type*}
    [CommSemiring R] [Semiring C] [Bialgebra R C] [Monoid X] [CommSemiring A] [Algebra R A]
    {π : C →ₐc[R] MonoidAlgebra R X} {c : C} (hc : c ∈ weightSpace C π.toCoalgHom 1)
    (g : WithConv (C →ₐ[R] A)) (t : WithConv (MonoidAlgebra R X →ₐ[R] A)) :
    (g * BialgHom.mapDomain π t).ofConv c = g.ofConv c := by
  rw [ofConv_mul_mapDomain_apply_of_mem_weightSpace hc, ← MonoidAlgebra.one_def, map_one, mul_one]

/-- The value of a function `h` of weight `x` on `G` at the image of a point `t` of `D(X)` is
`h(1) • x(t)`. -/
theorem ofConv_mapDomain_of_mem_weightSpace {R H X A : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] [Group X] [CommSemiring A] [Algebra R A] (π : H →ₐc[R] MonoidAlgebra R X)
    (t : WithConv (MonoidAlgebra R X →ₐ[R] A)) {x : X} {h : H}
    (hh : h ∈ weightSpace H π.toCoalgHom x) :
    (BialgHom.mapDomain π t).ofConv h =
      Coalgebra.counit (R := R) h • (charOfPoint t.ofConv x : A) := by
  rw [← one_mul (BialgHom.mapDomain π t), ofConv_mul_mapDomain_apply_of_mem_weightSpace hh,
    AlgHom.convOne_apply, charOfPoint_apply_coe, Algebra.smul_def]

end TauCeti.DiagonalizableGroup
