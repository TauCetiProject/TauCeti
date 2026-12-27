/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.TensorAlgebra
public import TauCeti.AlgebraicTopology.Singular.Pontryagin.GradedAlgebra
public import TauCeti.CategoryTheory.GradedObject.PreservesColimits
public import TauCeti.CategoryTheory.Monoidal.TensorAlgebra.Lift

/-!
# The homology algebra of the James reduced product

Let `(X, x₀)` be a pointed space and `k` a commutative ring. The multiplication of the James reduced
product `J X` is continuous on compactly generated spaces, so `H_*(J X; k)` is a graded algebra
under the Pontryagin product (`TauCeti.KContinuousMul.gradedSingularHomologyMonObj`). This file
shows that the map

`T(H_*(X, x₀; k)) ⟶ H_*(J X; k)`

from the tensor algebra that multiplies letters
(`TauCeti.JamesReducedProduct.tensorAlgebraToHomology`) is the morphism of graded algebras extending
the map `H_*(X, x₀; k) ⟶ H_*(J X; k)` given by the letters `X → J X`
(`TauCeti.JamesReducedProduct.tensorAlgebraToHomology_eq_tensorAlgebraLift_hom`). There is no
hypothesis on `X` or `k` for this. If the basepoint is closed and has a neighbourhood that deforms
into it, and `H_*(X, x₀; k)` is projective over `k`, the map is an isomorphism, so **`H_*(J X; k)`
is the tensor algebra of `H_*(X, x₀; k)` as a graded algebra**
(`TauCeti.JamesReducedProduct.tensorAlgebraHomologyMonIso`).

The map was defined by multiplying the letters of a word one at a time, from the left, by means of
the maps `J_r X × X → J_(r+1) X`. On homology such a map is the Pontryagin product with a letter
(`TauCeti.JamesReducedProduct.homologyMulLetter_comp_map_subtypeVal`), so on the `r`-th tensor power
it is the `r`-fold Pontryagin product
(`TauCeti.JamesReducedProduct.tensorPowToHomology_comp_map_subtypeVal`).

A pointed map `g : X → M` to a topological monoid extends to a continuous homomorphism `J X → M`.
On homology the composite of the map above with this extension is the morphism of graded algebras
`T(H_*(X, x₀; k)) ⟶ H_*(M; k)` that extends the map induced by `g`
(`TauCeti.JamesReducedProduct.tensorAlgebraToHomology_comp_map_lift`). For instance, `g` can be the
map from `X` to the Moore loops on its suspension whose extension is the James map
(`TauCeti.JamesReducedProduct.jamesMap`).

## Main definitions

* `TauCeti.JamesReducedProduct.homologyLetter`: the map `H_*(X; R) ⟶ H_*(J X; R)` given by the
  letters.
* `TauCeti.JamesReducedProduct.tensorAlgebraHomologyMonIso`: the isomorphism of graded algebras.

## Main results

* `TauCeti.JamesReducedProduct.isMonHom_tensorAlgebraToHomology`: the map from the tensor algebra
  is a morphism of graded algebras.
* `TauCeti.JamesReducedProduct.tensorAlgebraToHomology_comp_map`,
  `TauCeti.JamesReducedProduct.tensorAlgebraToHomology_comp_map_lift`: its composite with the map
  induced by a continuous homomorphism, and by the extension `J X → M` of a pointed map `X → M` to a
  topological monoid.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Proposition 3C.8.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Topology
open scoped TensorProduct MonObj

universe u v w

namespace TauCeti.JamesReducedProduct

variable {X : Type u} {x₀ : X} [TopologicalSpace X]

section Letter

variable {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C] (R : C)

variable (X x₀) in
/-- **The letters on homology**, `H_*(X; R) ⟶ H_*(J X; R)`: the map
`TauCeti.JamesReducedProduct.letterHomologyMap` followed by the inclusion of `J_1 X`. The map
sending a point to its letter need not be continuous on `X`; when it is, this is the map it induces
(`TauCeti.JamesReducedProduct.homologyLetter_eq_map`). -/
def homologyLetter : (gradedSingularHomology R).obj (TopCat.of X) ⟶
    (gradedSingularHomology R).obj (TopCat.of (JamesReducedProduct X x₀)) :=
  (fun n ↦ letterHomologyMap X x₀ R n) ≫ (gradedSingularHomology R).map
    (TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ (0 + 1))))

variable (X x₀) in
/-- `homologyLetter` is `letterHomologyMap` followed by the inclusion of `J_1 X`. -/
theorem homologyLetter_def : homologyLetter X x₀ R =
    (fun n ↦ letterHomologyMap X x₀ R n) ≫ (gradedSingularHomology R).map
      (TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ (0 + 1)))) :=
  (rfl)

variable (X x₀) in
/-- In degree `n`, `homologyLetter` is the map on homology induced by the continuous map
`k(X) ⟶ J X` that sends a point to its letter. -/
theorem homologyLetter_eq_singularHomologyMapOfGeneratedBy (n : ℕ) : homologyLetter X x₀ R n =
    singularHomologyMapOfGeneratedBy (X := TopCat.of X) R
      (fun K : CompHaus.{u} ↦ K) (TopCat.ofHom (filtrationLetter X x₀) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ (0 + 1)))) n := by
  rw [homologyLetter_def, GradedObject.categoryOfGradedObjects_comp, letterHomologyMap_def,
    Functor.pi'_map]
  exact singularHomologyMapOfGeneratedBy_comp_map (X := TopCat.of X) _ _ _ _ n

/-- If `g : J X → Z` and `ψ : X → Z` are continuous and `g` sends the letter of `x` to `ψ x`, then
the letters on homology followed by the map induced by `g` are the map induced by `ψ`. -/
theorem homologyLetter_comp_map {Z : Type u} [TopologicalSpace Z]
    (g : C(JamesReducedProduct X x₀, Z)) (ψ : C(X, Z)) (h : ∀ x, g (letter x) = ψ x) :
    homologyLetter X x₀ R ≫ (gradedSingularHomology R).map (TopCat.ofHom g) =
      (gradedSingularHomology R).map (TopCat.ofHom ψ) := by
  have hψ : (TopCat.ofHom (filtrationLetter X x₀) ≫
      TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ (0 + 1)))) ≫ TopCat.ofHom g =
        TopCat.ofHom (WithGeneratedByTopology.counit (fun K : CompHaus.{u} ↦ K) X) ≫
          TopCat.ofHom ψ :=
    TopCat.ext fun z ↦ (congrArg g (coe_filtrationLetter_eq_letter_counit (X := X) z)).trans (h _)
  funext n
  rw [GradedObject.categoryOfGradedObjects_comp, homologyLetter_eq_singularHomologyMapOfGeneratedBy,
    Functor.pi'_map, Functor.pi'_map]
  refine (singularHomologyMapOfGeneratedBy_comp_map (X := TopCat.of X) _ _ _ _ n).trans ?_
  rw [hψ]
  exact singularHomologyMapOfGeneratedBy_counit_comp (X := TopCat.of X) _ _ _ n

/-- If the letters `X → J X` are continuous, for instance when `X` is compactly generated, then
`homologyLetter` is the map they induce. -/
theorem homologyLetter_eq_map (h : Continuous (letter : X → JamesReducedProduct X x₀)) :
    homologyLetter X x₀ R = (gradedSingularHomology R).map (TopCat.ofHom ⟨letter, h⟩) := by
  rw [← homologyLetter_comp_map R (ContinuousMap.id _) ⟨letter, h⟩ (by simp), TopCat.ofHom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The letters on homology are natural in pointed maps. -/
@[reassoc]
theorem homologyLetter_naturality {Y : Type u} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y))
    (hf : f x₀ = y₀) :
    (gradedSingularHomology R).map (TopCat.ofHom f) ≫ homologyLetter Y y₀ R =
      homologyLetter X x₀ R ≫ (gradedSingularHomology R).map
        (TopCat.ofHom (map f hf).toContinuousMap) := by
  have h : (gradedSingularHomology R).map (TopCat.ofHom f) ≫
      (fun n ↦ letterHomologyMap Y y₀ R n) =
        (fun n ↦ letterHomologyMap X x₀ R n) ≫
          (gradedSingularHomology R).map
            (TopCat.ofHom (filtrationMap f hf (0 + 1))) :=
    funext fun n ↦ letterHomologyMap_naturality R f hf n
  rw [homologyLetter_def, homologyLetter_def, reassoc_of% h, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp]
  exact congrArg (fun g ↦ _ ≫ (gradedSingularHomology R).map g)
    (TopCat.ext fun w ↦ coe_filtrationMap f hf (0 + 1) w)

/-- The letters on homology followed by the map induced by the extension `J X → M` of a pointed map
`g : X → M` to a topological monoid are the map induced by `g`. -/
@[reassoc (attr := simp)]
theorem homologyLetter_comp_map_lift {M : Type u} [TopologicalSpace M] [Monoid M]
    [ContinuousMul M] (g : C(X, M)) (hg : g x₀ = 1) :
    homologyLetter X x₀ R ≫ (gradedSingularHomology R).map
        (TopCat.ofHom (lift g hg).toContinuousMap) =
      (gradedSingularHomology R).map (TopCat.ofHom g) :=
  homologyLetter_comp_map R _ g (lift_letter g hg)

end Letter

variable (k : Type u) [CommRing k]

/-- **Multiplication by letters on homology is the Pontryagin product**: in `H_*(J X; k)`,
multiplying a class of `J_r X` by a class of `X` is the Pontryagin product of their images. -/
@[reassoc]
theorem homologyMulLetter_comp_map_subtypeVal (r : ℕ) :
    homologyMulLetter X x₀ k r ≫ (gradedSingularHomology (ModuleCat.of k k)).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ (r + 1)))) =
      ((gradedSingularHomology (ModuleCat.of k k)).map
          (TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ r))) ⊗ₘ
        homologyLetter X x₀ (ModuleCat.of k k)) ≫
          μ[(gradedSingularHomology (ModuleCat.of k k)).obj
            (TopCat.of (JamesReducedProduct X x₀))] := by
  let G : CompHaus.{u} → Type u := fun K ↦ K
  rw [GradedObject.tensorHom_eq]
  funext n
  rw [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_comp]
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
  rw [GradedObject.Monoidal.ι_tensorHom_assoc, ← Category.assoc]
  rw [KContinuousMul.ιTensorObj_gradedSingularHomology_mul]
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  let j : TopCat.of (filtration X x₀ r) ⟶ TopCat.of (JamesReducedProduct X x₀) :=
    TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ r))
  let j' : TopCat.of (filtration X x₀ (r + 1)) ⟶ TopCat.of (JamesReducedProduct X x₀) :=
    TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ (r + 1)))
  have h₁ := congrArg (ContinuousMap.singularHomologyMap k n j'.hom)
    (ι_homologyMulLetter_tmul k r p q n hpq a b)
  rw [filtrationProdHomologyMap_def] at h₁
  have h₂ := KContinuousMul.pontryaginMul_singularHomologyMapOfGeneratedBy
    (A := TopCat.of (filtration X x₀ r)) (B := TopCat.of X)
    (TopCat.ofHom (WithGeneratedByTopology.counit G (filtration X x₀ r)) ≫ j)
    (TopCat.ofHom (filtrationLetter X x₀) ≫
      TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ (0 + 1))))
    (TopCat.ofHom (filtrationMulLetter X x₀ r) ≫ j')
    (fun w x ↦ (coe_filtrationMulLetter_equiv_symm (w, x)).trans (congrArg₂ (· * ·)
      (congrArg Subtype.val ((WithGeneratedByTopology.counit_apply G _).trans
        (Equiv.apply_symm_apply _ w)).symm)
      (coe_filtrationLetter_equiv_symm x).symm))
    hpq a b
  rw [← homologyLetter_eq_singularHomologyMapOfGeneratedBy] at h₂
  have h₃ := singularHomologyMapOfGeneratedBy_counit_comp_apply G k
    (X := TopCat.of (filtration X x₀ r)) j p a
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- Evaluate the right-hand side at `a ⊗ b`. The components of the graded homology are the homology
  -- of the singular chains by definition only, so `simp` does not apply these two lemmas here.
  refine Eq.trans ?_ ((congrArg _ (ModuleCat.MonoidalCategory.tensorHom_tmul _ _ a b)).trans
    (ModuleCat.MonoidalCategory.ofHom_lift_hom_tmul _ _ _)).symm
  exact h₁.trans ((singularHomologyMap_singularHomologyMapOfGeneratedBy
    (X := TopCat.of (filtration X x₀ r × X)) G k _ j' n _).trans
      (h₂.symm.trans (congrArg (KContinuousMul.pontryaginMul k _ p q n hpq · _) h₃)))

/-- The map `H_*(X, x₀; k)^{⊗ r} ⟶ H_*(J_r X; k)` followed by the inclusion of `J_r X` is the
`r`-fold Pontryagin product of the letters. -/
theorem tensorPowToHomology_comp_map_subtypeVal (r : ℕ) :
    tensorPowToHomology X x₀ k r ≫ (gradedSingularHomology (ModuleCat.of k k)).map
        (TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ r))) =
      tensorPowLift
        (gradedReducedSingularHomologyι (ModuleCat.of k k) X x₀ ≫
          homologyLetter X x₀ (ModuleCat.of k k)) r := by
  induction r with
  | zero =>
    refine GradedObject.Monoidal.tensorUnit_hom_ext _ _ ?_
    have h := singularHomology₀Section_naturality (ModuleCat.of k k)
      (TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ 0))) ⟨1, one_mem_filtration 0⟩
    rw [tensorPowLift_zero, KContinuousMul.gradedSingularHomology_one_zero,
      GradedObject.categoryOfGradedObjects_comp, tensorPowToHomology_zero_zero, Category.assoc]
    exact congrArg (_ ≫ ·) h
  | succ r ih =>
    rw [tensorPowToHomology_succ, Category.assoc, Category.assoc,
      homologyMulLetter_comp_map_subtypeVal, tensorHom_comp_tensorHom_assoc, ih, Iso.inv_comp_eq,
      tensorPowSuccIso_hom_tensorPowLift]

/-- **The map from the tensor algebra to `H_*(J X; k)` is the extension of the letters to a morphism
of graded algebras.** -/
theorem tensorAlgebraToHomology_eq_tensorAlgebraLift_hom : tensorAlgebraToHomology X x₀ k =
    (tensorAlgebraLift (A := Mon.mk ((gradedSingularHomology (ModuleCat.of k k)).obj
      (TopCat.of (JamesReducedProduct X x₀))))
        (gradedReducedSingularHomologyι (ModuleCat.of k k) X x₀ ≫
          homologyLetter X x₀ (ModuleCat.of k k))).hom :=
  GradedObject.total_hom_ext fun r ↦ by
    rw [ιTotal_tensorAlgebraToHomology, tensorPowToHomology_comp_map_subtypeVal,
      ιTotal_tensorAlgebraLift_hom]

/-- The map from the tensor algebra to `H_*(J X; k)` is a morphism of graded algebras: it sends a
tensor of classes to their Pontryagin product. -/
instance isMonHom_tensorAlgebraToHomology : IsMonHom (tensorAlgebraToHomology X x₀ k) := by
  rw [tensorAlgebraToHomology_eq_tensorAlgebraLift_hom]
  infer_instance

/-- On the generators, the map from the tensor algebra to `H_*(J X; k)` is given by the letters. -/
@[reassoc (attr := simp)]
theorem tensorAlgebraι_tensorAlgebraToHomology :
    tensorAlgebraι (gradedReducedSingularHomology (ModuleCat.of k k) X x₀) ≫
        tensorAlgebraToHomology X x₀ k =
      gradedReducedSingularHomologyι (ModuleCat.of k k) X x₀ ≫
        homologyLetter X x₀ (ModuleCat.of k k) := by
  rw [tensorAlgebraToHomology_eq_tensorAlgebraLift_hom, tensorAlgebraι_tensorAlgebraLift_hom]

/-- **The homology algebra of the James reduced product is a tensor algebra.** If the basepoint of
`X` is closed and has a neighbourhood that deforms into it, and `H_*(X, x₀; k)` is projective, then
the map from the tensor algebra of `H_*(X, x₀; k)` to `H_*(J X; k)` with its Pontryagin product is
an isomorphism of graded algebras. -/
def tensorAlgebraHomologyMonIso (h : IsClosed ({x₀} : Set X))
    (hx₀ : Nonempty (NeighborhoodDeformation ({x₀} : Set X)))
    [∀ q, Projective ((TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology
      (ModuleCat.of k k) q)] :
    Mon.mk (tensorAlgebraObj (gradedReducedSingularHomology (ModuleCat.of k k) X x₀)) ≅
      Mon.mk ((gradedSingularHomology (ModuleCat.of k k)).obj
        (TopCat.of (JamesReducedProduct X x₀))) :=
  have : IsMonHom (tensorAlgebraHomologyIso k h hx₀).hom :=
    (tensorAlgebraHomologyIso_hom k h hx₀).symm ▸ isMonHom_tensorAlgebraToHomology k
  Mon.mkIso' (tensorAlgebraHomologyIso k h hx₀)

/-- The isomorphism of graded algebras is `tensorAlgebraToHomology`, which multiplies letters. -/
@[simp]
theorem tensorAlgebraHomologyMonIso_hom_hom (h : IsClosed ({x₀} : Set X))
    (hx₀ : Nonempty (NeighborhoodDeformation ({x₀} : Set X)))
    [∀ q, Projective ((TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology
      (ModuleCat.of k k) q)] :
    (tensorAlgebraHomologyMonIso k h hx₀).hom.hom = tensorAlgebraToHomology X x₀ k :=
  tensorAlgebraHomologyIso_hom k h hx₀

/-- For a continuous homomorphism `f : J X → M` to a monoid whose multiplication is continuous on
compactly generated spaces, the map from the tensor algebra to `H_*(J X; k)` followed by the map
induced by `f` is the morphism of graded algebras that extends the letters followed by that map. -/
theorem tensorAlgebraToHomology_comp_map {M : Type u} [TopologicalSpace M] [Monoid M]
    [KContinuousMul M] (f : JamesReducedProduct X x₀ →ₜ* M) :
    tensorAlgebraToHomology X x₀ k ≫ (gradedSingularHomology (ModuleCat.of k k)).map
        (TopCat.ofHom f.toContinuousMap) =
      (tensorAlgebraLift (A := Mon.mk ((gradedSingularHomology (ModuleCat.of k k)).obj
        (TopCat.of M))) (gradedReducedSingularHomologyι (ModuleCat.of k k) X x₀ ≫
          homologyLetter X x₀ (ModuleCat.of k k) ≫
            (gradedSingularHomology (ModuleCat.of k k)).map
              (TopCat.ofHom f.toContinuousMap))).hom := by
  refine GradedObject.total_hom_ext fun r ↦ ?_
  rw [tensorAlgebraToHomology_eq_tensorAlgebraLift_hom, ιTotal_tensorAlgebraLift_hom_assoc,
    ιTotal_tensorAlgebraLift_hom, tensorPowLift_comp, Category.assoc]

/-- For a pointed map `g : X → M` to a topological monoid, the map from the tensor algebra to
`H_*(J X; k)` followed by the map induced by the extension `J X → M` of `g` is the morphism of
graded algebras that extends the map `H_*(X, x₀; k) ⟶ H_*(M; k)` induced by `g`. -/
theorem tensorAlgebraToHomology_comp_map_lift {M : Type u} [TopologicalSpace M] [Monoid M]
    [ContinuousMul M] (g : C(X, M)) (hg : g x₀ = 1) :
    tensorAlgebraToHomology X x₀ k ≫ (gradedSingularHomology (ModuleCat.of k k)).map
        (TopCat.ofHom (lift g hg).toContinuousMap) =
      (tensorAlgebraLift (A := Mon.mk ((gradedSingularHomology (ModuleCat.of k k)).obj
        (TopCat.of M))) (gradedReducedSingularHomologyι (ModuleCat.of k k) X x₀ ≫
          (gradedSingularHomology (ModuleCat.of k k)).map (TopCat.ofHom g))).hom := by
  rw [tensorAlgebraToHomology_comp_map, homologyLetter_comp_map_lift]

end TauCeti.JamesReducedProduct
