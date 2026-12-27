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

/-- The Pontryagin product as a morphism out of the tensor product. -/
private abbrev pontryaginMulHom [Mul M] [KContinuousMul M] (p q n : ℕ) (h : p + q = n) :
    ((singularChains k).obj (TopCat.of M)).homology p ⊗
        ((singularChains k).obj (TopCat.of M)).homology q ⟶
      ((singularChains k).obj (TopCat.of M)).homology n :=
  ModuleCat.ofHom (TensorProduct.lift (pontryaginMul k M p q n h))

/-- The class of the point `1`, as a morphism `k ⟶ H₀(M; k)`. -/
private abbrev pontryaginOneHom [One M] :
    𝟙_ (ModuleCat.{u} k) ⟶ ((singularChains k).obj (TopCat.of M)).homology 0 :=
  singularHomology₀Section (ModuleCat.of k k) (X := TopCat.of M) 1

section Laws

variable {k M}

/-- The morphism `pontryaginMulHom` sends `a ⊗ b` to the Pontryagin product of `a` and `b`. -/
private theorem pontryaginMulHom_tmul [Mul M] [KContinuousMul M] {p q n : ℕ} (h : p + q = n)
    (a : ((singularChains k).obj (TopCat.of M)).homology p)
    (b : ((singularChains k).obj (TopCat.of M)).homology q) :
    (pontryaginMulHom k M p q n h).hom (a ⊗ₜ b) = pontryaginMul k M p q n h a b :=
  TensorProduct.lift.tmul (R := k) (R₂ := k) (f' := pontryaginMul k M p q n h) a b

/-- Transport of the Pontryagin product along an equality of degrees, as morphisms. -/
private theorem pontryaginMulHom_comp_eqToHom [Mul M] [KContinuousMul M] {p q n n' : ℕ}
    (h : p + q = n) (h' : p + q = n')
    (e : ((singularChains k).obj (TopCat.of M)).homology n =
      ((singularChains k).obj (TopCat.of M)).homology n') :
    pontryaginMulHom k M p q n h ≫ eqToHom e = pontryaginMulHom k M p q n' h' := by
  obtain rfl : n = n' := h.symm.trans h'
  rw [eqToHom_refl, Category.comp_id]

/-- The left unit law of the Pontryagin product, as morphisms. -/
private theorem pontryaginOneHom_whiskerRight_pontryaginMulHom [MulOneClass M] [KContinuousMul M]
    {q n : ℕ} (h : 0 + q = n) (e : ((singularChains k).obj (TopCat.of M)).homology q =
      ((singularChains k).obj (TopCat.of M)).homology n) :
    (pontryaginOneHom k M ▷ _) ≫ pontryaginMulHom k M 0 q n h = (λ_ _).hom ≫ eqToHom e := by
  obtain rfl : q = n := (zero_add q).symm.trans h
  refine ModuleCat.MonoidalCategory.tensor_ext fun r b ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, pontryaginMulHom_tmul, eqToHom_refl,
    ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  exact singularHomology₀Section_one_pontryaginMul q r b

/-- The right unit law of the Pontryagin product, as morphisms. -/
private theorem whiskerLeft_pontryaginOneHom_pontryaginMulHom [MulOneClass M] [KContinuousMul M]
    {p n : ℕ} (h : p + 0 = n) (e : ((singularChains k).obj (TopCat.of M)).homology p =
      ((singularChains k).obj (TopCat.of M)).homology n) :
    (_ ◁ pontryaginOneHom k M) ≫ pontryaginMulHom k M p 0 n h = (ρ_ _).hom ≫ eqToHom e := by
  obtain rfl : p = n := (add_zero p).symm.trans h
  refine ModuleCat.MonoidalCategory.tensor_ext fun a r ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, pontryaginMulHom_tmul, eqToHom_refl,
    ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  exact pontryaginMul_singularHomology₀Section_one p a r

/-- Associativity of the Pontryagin product, as morphisms. -/
private theorem pontryaginMulHom_assoc [Semigroup M] [KContinuousMul M] {p q r pq qr n n' : ℕ}
    (hpq : p + q = pq) (hqr : q + r = qr) (hn : pq + r = n) (hn' : p + qr = n')
    (e : ((singularChains k).obj (TopCat.of M)).homology n' =
      ((singularChains k).obj (TopCat.of M)).homology n) :
    (pontryaginMulHom k M p q pq hpq ▷ _) ≫ pontryaginMulHom k M pq r n hn =
      (α_ _ _ _).hom ≫ (_ ◁ pontryaginMulHom k M q r qr hqr) ≫ pontryaginMulHom k M p qr n' hn' ≫
        eqToHom e := by
  rw [pontryaginMulHom_comp_eqToHom hn' (by omega) e]
  refine ModuleCat.MonoidalCategory.tensor_ext₃' fun a b c ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.associator_hom_apply]
  -- `simp` does not apply `whiskerLeft_apply` to the nested tensor `a ⊗ₜ (b ⊗ₜ c)`; `rw` does.
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
  simpa [pontryaginMulHom_tmul] using pontryaginMul_assoc hpq hqr hn (by omega) a b c

/-- Naturality of the Pontryagin product, as morphisms. -/
private theorem pontryaginMulHom_naturality {N : Type u} [TopologicalSpace N] [Mul M]
    [KContinuousMul M] [Mul N] [KContinuousMul N] (f : C(M, N)) (hf : ∀ x y, f (x * y) = f x * f y)
    {p q n : ℕ} (h : p + q = n) :
    pontryaginMulHom k M p q n h ≫
        HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom f)) n =
      (HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom f)) p ⊗ₘ
        HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom f)) q) ≫
          pontryaginMulHom k N p q n h := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, pontryaginMulHom_tmul,
    ModuleCat.MonoidalCategory.tensorHom_tmul]
  exact singularHomologyMap_pontryaginMul f hf h a b

end Laws

variable [Monoid M] [KContinuousMul M]

/-- **The Pontryagin algebra**: the graded `k`-module `H_*(M; k)` is a graded algebra under the
Pontryagin product, with unit the class of the point `1`. -/
instance gradedSingularHomologyMonObj :
    MonObj ((gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of M)) :=
  GradedObject.monObjOfHomogeneous _
    (singularHomology₀Section (ModuleCat.of k k) (X := TopCat.of M) 1)
    (fun i j ↦ ModuleCat.ofHom (TensorProduct.lift (pontryaginMul k M i j (i + j) rfl)))
    -- The components of the graded homology are the homology of the singular chains, by definition.
    -- The laws are tactic blocks so that they may use this file's private lemmas.
    (fun n ↦ by exact pontryaginOneHom_whiskerRight_pontryaginMulHom _ _)
    (fun n ↦ by exact whiskerLeft_pontryaginOneHom_pontryaginMulHom _ _)
    (fun i j l ↦ by exact pontryaginMulHom_assoc _ _ _ _ _)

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
    (by exact pontryaginMulHom_comp_eqToHom rfl h _)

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
    exact pontryaginMulHom_naturality f.toContinuousMap (map_mul f) rfl

end KContinuousMul

end TauCeti
