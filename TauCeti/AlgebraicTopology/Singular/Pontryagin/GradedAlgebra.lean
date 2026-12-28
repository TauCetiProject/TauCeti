/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.GradedRing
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
/-- Naturality of the Pontryagin product, as morphisms. -/
private theorem ofHom_lift_pontryaginMul_naturality {N : Type u} [TopologicalSpace N] [Mul M]
    [KContinuousMul M] [Mul N] [KContinuousMul N] (f : C(M, N)) (hf : ∀ x y, f (x * y) = f x * f y)
    {p q n : ℕ} (h : p + q = n) :
    ModuleCat.ofHom (TensorProduct.lift (pontryaginMul k M p q n h)) ≫
        HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom f)) n =
      (HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom f)) p ⊗ₘ
        HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom f)) q) ≫
          ModuleCat.ofHom (TensorProduct.lift (pontryaginMul k N p q n h)) := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.ofHom_lift_hom_tmul, ModuleCat.MonoidalCategory.tensorHom_tmul]
  exact singularHomologyMap_pontryaginMul f hf h a b

variable [Monoid M] [KContinuousMul M]

/-- **The Pontryagin algebra**: the graded `k`-module `H_*(M; k)` is a graded algebra under the
Pontryagin product, with unit the class of the point `1`. -/
instance gradedSingularHomologyMonObj :
    MonObj ((gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of M)) :=
  GradedObject.monObjOfHomogeneous _
    (singularHomology₀Section (ModuleCat.of k k) (X := TopCat.of M) 1)
    (fun i j ↦ ModuleCat.ofHom (TensorProduct.lift (pontryaginMul k M i j (i + j) rfl)))
    -- The components of the graded homology are the homology of the singular chains, by definition.
    (fun _ ↦ ModuleCat.one_mul_of_bilinear
      (M := fun n ↦ ((singularChains k).obj (TopCat.of M)).homology n) _ (pontryaginMul k M)
        fun b ↦ (singularHomology₀Section_one_pontryaginMul _ 1 b).trans (one_smul k b))
    (fun _ ↦ ModuleCat.mul_one_of_bilinear
      (M := fun n ↦ ((singularChains k).obj (TopCat.of M)).homology n) _ (pontryaginMul k M)
        fun a ↦ (pontryaginMul_singularHomology₀Section_one _ a 1).trans (one_smul k a))
    (fun _ _ _ ↦ ModuleCat.mul_assoc_of_bilinear
      (M := fun n ↦ ((singularChains k).obj (TopCat.of M)).homology n) (pontryaginMul k M)
        (pontryaginMul_assoc _ _ _ _))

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
    (ModuleCat.ofHom_lift_comp_eqToHom
      (M := fun n ↦ ((singularChains k).obj (TopCat.of M)).homology n) (pontryaginMul k M) rfl h _)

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
    exact ofHom_lift_pontryaginMul_naturality f.toContinuousMap (map_mul f) rfl

end KContinuousMul

end TauCeti
