/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.AlgebraicTopology.Singular.Graded
public import TauCeti.AlgebraicTopology.Singular.Pontryagin.CompactlyGenerated
public import TauCeti.CategoryTheory.GradedObject.MonObj

/-!
# The graded algebra structure on the homology of a monoid

Let `M` be a monoid with a topology for which the multiplication is continuous on compactly
generated spaces (`TauCeti.KContinuousMul`), and `k` a commutative ring. The Pontryagin product
`TauCeti.KContinuousMul.pontryaginMul` makes the graded module `H_*(M; k)`
(`TauCeti.gradedSingularHomology`) a graded `k`-algebra, that is, a monoid object in graded
`k`-modules. Its unit is the class of the point `1`. Continuous monoid homomorphisms induce
morphisms of graded algebras.

## Main definitions

* `TauCeti.KContinuousMul.gradedSingularHomologyMonObj`: the graded algebra `H_*(M; k)`.

## Main results

* `TauCeti.KContinuousMul.gradedSingularHomology_one_zero`,
  `TauCeti.KContinuousMul.ιTensorObj_gradedSingularHomology_mul`: its unit and its product.
* `TauCeti.KContinuousMul.isMonHom_gradedSingularHomology_map`: the map induced by a continuous
  monoid homomorphism is a morphism of graded algebras.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.C.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open scoped MonObj

universe u

namespace TauCeti

namespace KContinuousMul

variable (k : Type u) [CommRing k] (M : Type u) [TopologicalSpace M]

variable {k M} in
/-- The Pontryagin product is compatible with transport along equalities of degrees. -/
theorem eqToHom_pontryaginMul [Mul M] [KContinuousMul M] {p q n n' : ℕ} (h : p + q = n)
    (hn : n = n')
    (a : ((singularChains k).obj (TopCat.of M)).homology p)
    (b : ((singularChains k).obj (TopCat.of M)).homology q) :
    eqToHom (congrArg ((gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of M)) hn)
        (pontryaginMul k M p q n h a b) =
      pontryaginMul k M p q n' (h.trans hn) a b := by
  subst hn
  rfl

variable [Monoid M] [KContinuousMul M]

/-- **The Pontryagin algebra**: the graded `k`-module `H_*(M; k)` is a graded algebra under the
Pontryagin product, with unit the class of the point `1`. -/
instance gradedSingularHomologyMonObj :
    MonObj ((gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of M)) :=
  GradedObject.monObjOfHomogeneous _
    (singularHomology₀Section (ModuleCat.of k k) (X := TopCat.of M) 1)
    (fun i j ↦ ModuleCat.ofHom (TensorProduct.lift (pontryaginMul k M i j (i + j) rfl)))
    (fun n ↦ ModuleCat.hom_ext (TensorProduct.ext' fun r b ↦
      (eqToHom_pontryaginMul (zero_add n) (zero_add n).symm _ b).symm.trans
        (congrArg _ (singularHomology₀Section_one_pontryaginMul n r b))))
    (fun n ↦ ModuleCat.hom_ext (TensorProduct.ext' fun a r ↦
      (eqToHom_pontryaginMul (add_zero n) (add_zero n).symm a _).symm.trans
        (congrArg _ (pontryaginMul_singularHomology₀Section_one n a r))))
    (fun i j l ↦ ModuleCat.hom_ext (TensorProduct.ext_threefold fun a b c ↦
      (pontryaginMul_assoc rfl rfl rfl (add_assoc i j l).symm a b c).trans
        (eqToHom_pontryaginMul rfl (add_assoc i j l).symm a
          (pontryaginMul k M j l (j + l) rfl b c)).symm))

/-- In degree zero, the unit of `H_*(M; k)` is the class of the point `1`. -/
@[simp]
theorem gradedSingularHomology_one_zero :
    η[(gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of M)] 0 =
      GradedObject.Monoidal.tensorUnit₀.hom ≫
        singularHomology₀Section (ModuleCat.of k k) (X := TopCat.of M) 1 :=
  GradedObject.Monoidal.oneOfDegreeZero_zero _ _

variable {k M}

/-- The product of the graded algebra `H_*(M; k)` is the Pontryagin product. -/
@[reassoc (attr := simp)]
theorem ιTensorObj_gradedSingularHomology_mul {p q n : ℕ} (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj
        ((gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of M))
        ((gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of M)) p q n h ≫
          μ[(gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of M)] n =
      ModuleCat.ofHom (TensorProduct.lift (pontryaginMul k M p q n h)) :=
  (GradedObject.Monoidal.ιTensorObj_mulOfHomogeneous
    ((gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of M))
    (fun i j ↦ ModuleCat.ofHom (TensorProduct.lift (pontryaginMul k M i j (i + j) rfl)))
      p q n h).trans
    (ModuleCat.hom_ext (TensorProduct.ext' fun a b ↦ eqToHom_pontryaginMul rfl h a b))

variable (k) in
/-- A continuous monoid homomorphism induces a morphism of graded algebras `H_*(M; k) ⟶ H_*(N; k)`.
-/
instance isMonHom_gradedSingularHomology_map {N : Type u} [TopologicalSpace N] [Monoid N]
    [KContinuousMul N] (f : M →ₜ* N) :
    IsMonHom ((gradedSingularHomology (ModuleCat.of k k)).map
      (TopCat.ofHom f.toContinuousMap)) := by
  refine GradedObject.isMonHom_of_homogeneous _ ?_ fun i j ↦ ?_
  · have h := singularHomology₀Section_naturality (ModuleCat.of k k)
      (TopCat.ofHom f.toContinuousMap) (1 : M)
    rw [gradedSingularHomology_one_zero, gradedSingularHomology_one_zero, Category.assoc]
    exact congrArg (_ ≫ ·) (h.trans (congrArg _ (map_one f)))
  · rw [ιTensorObj_gradedSingularHomology_mul_assoc, ιTensorObj_gradedSingularHomology_mul]
    refine ModuleCat.hom_ext (TensorProduct.ext' fun a b ↦ ?_)
    have h := singularHomologyMap_pontryaginMul f.toContinuousMap (map_mul f) rfl a b
    rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map,
      ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map,
      ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map] at h
    -- Both sides are composites applied to `a ⊗ b`: `h` computes them one map at a time.
    exact h

end KContinuousMul

end TauCeti
