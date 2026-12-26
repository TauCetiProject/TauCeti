/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.Colimit
public import TauCeti.AlgebraicTopology.JamesReducedProduct.Homology
public import TauCeti.CategoryTheory.GradedObject.MonObj
public import TauCeti.CategoryTheory.Monoidal.TensorAlgebra.Basic
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.CategoryTheory.Limits.Constructions.Countable
import TauCeti.CategoryTheory.Limits.Pi

/-!
# The homology of the James reduced product is a tensor algebra

Let `X` be a space whose basepoint `x₀` is closed and has a neighbourhood that deforms into it
(`TauCeti.NeighborhoodDeformation`), and let `k` be a commutative ring such that the reduced
homology `H_*(X, x₀; k)` is projective, for instance a field. This file computes the homology of
the James reduced product: multiplying letters is an isomorphism of graded modules

`⨁ᵣ H_*(X, x₀; k)^{⊗ r} ≅ H_*(J X; k)`

(`TauCeti.JamesReducedProduct.tensorAlgebraHomologyIso`) from the tensor algebra
`TauCeti.tensorAlgebraObj` of the graded module `H_*(X, x₀; k)`. It is natural in pointed maps.
This file only compares graded modules; `TauCeti.JamesReducedProduct.tensorAlgebraHomologyMonIso`
shows that it is an isomorphism of graded algebras for the Pontryagin product on `H_*(J X; k)`.

The map exists without any hypothesis on `X` or `k`. The constant map `X → {x₀}` splits the
homology sequence of `(X, x₀)`, which makes `H_*(X, x₀; k)` a summand of `H_*(X; k)`
(`TauCeti.gradedReducedSingularHomologyι`). Cross products followed by the multiplication
`J_r X × X → J_(r+1) X` of words by letters give
`H_*(J_r X; k) ⊗ H_*(X; k) ⟶ H_*(J_(r+1) X; k)`
(`TauCeti.JamesReducedProduct.homologyMulLetter`), and iterating this from the class of the empty
word gives `H_*(X, x₀; k)^{⊗ r} ⟶ H_*(J_r X; k)`
(`TauCeti.JamesReducedProduct.tensorPowToHomology`).

Followed by the projection to `H_*(J_(r+1) X, J_r X; k)`, the map from the `(r + 1)`-st tensor
power is the isomorphism `TauCeti.JamesReducedProduct.reducedHomologyTensorPowIso`
(`TauCeti.JamesReducedProduct.tensorPowToHomology_succ_comp_gradedSingularHomologyπ`). So it
splits the homology sequence of `(J_(r+1) X, J_r X)`, and `H_*(J_(r+1) X; k)` is the direct sum of
`H_*(J_r X; k)` and the `(r + 1)`-st tensor power
(`TauCeti.JamesReducedProduct.isColimitHomologyFiltrationSucc`), starting with `J_0 X`, a point
(`TauCeti.JamesReducedProduct.isIso_tensorPowToHomology_zero`). The homology of `J X` is the colimit
of that of the stages (`TauCeti.JamesReducedProduct.isColimitSingularHomologyFiltration`), hence the
direct sum of all the tensor powers (`CategoryTheory.Limits.IsColimit.isColimitCofanOfSequence`).

## Main definitions

* `TauCeti.JamesReducedProduct.homologyMulLetter`: multiplication by letters on homology.
* `TauCeti.JamesReducedProduct.tensorPowToHomology`: the map
  `H_*(X, x₀; k)^{⊗ r} ⟶ H_*(J_r X; k)` multiplying `r` letters.
* `TauCeti.JamesReducedProduct.tensorAlgebraToHomology`: the resulting map from the tensor algebra
  to `H_*(J X; k)`.
* `TauCeti.JamesReducedProduct.tensorAlgebraHomologyIso`: the isomorphism above.

## Main results

* `TauCeti.JamesReducedProduct.isIso_tensorAlgebraToHomology`: the map from the tensor algebra is
  an isomorphism.
* `TauCeti.JamesReducedProduct.tensorPowToHomology_succ_comp_gradedSingularHomologyπ`: on
  relative homology the map from a tensor power is
  `TauCeti.JamesReducedProduct.reducedHomologyTensorPowIso`.
* `TauCeti.JamesReducedProduct.isIso_tensorPowToHomology_zero`,
  `TauCeti.JamesReducedProduct.isColimitHomologyFiltrationSucc`: the homology of `J_0 X` is `k` in
  degree zero, and that of `J_(r+1) X` is the coproduct of the homology of `J_r X` and the
  `(r + 1)`-st tensor power.
* `TauCeti.JamesReducedProduct.tensorAlgebraToHomology_naturality`: the map is natural in pointed
  maps.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Proposition 3C.8. The proof there is also by the filtration `J_r X`, with a Künneth argument.
* G. W. Whitehead, *Elements of Homotopy Theory*, Chapter VII, Section 2.
-/

public section

noncomputable section

open scoped TensorProduct
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Set Topology

universe u

namespace TauCeti.JamesReducedProduct

variable {X : Type u} {x₀ : X} [TopologicalSpace X] (k : Type u) [CommRing k]

variable (X x₀) in
/-- Multiplication of words by letters on homology, the map
`H_*(J_r X; k) ⊗ H_*(X; k) ⟶ H_*(J_(r+1) X; k)` of graded modules: the Künneth map, with the
identification `k ⊗ k ≅ k` of the coefficients, followed by the map `filtrationProdHomologyMap`
induced by `(w, x) ↦ w * x`. -/
def homologyMulLetter (r : ℕ) :
    (gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of (filtration X x₀ r)) ⊗
        (gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of X) ⟶
      (gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of (filtration X x₀ (r + 1))) :=
  fun n ↦ TopCat.singularHomologyKunneth (TopCat.of (filtration X x₀ r)) (TopCat.of X)
      (𝟙_ (ModuleCat.{u} k)) (𝟙_ _) n ≫
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ (𝟙_ _)).hom).app _ ≫
      filtrationProdHomologyMap X x₀ (𝟙_ (ModuleCat.{u} k)) r n

variable (X x₀) in
/-- In degree `n`, `homologyMulLetter` is the Künneth map followed by the identification
`k ⊗ k ≅ k` of the coefficients and by `filtrationProdHomologyMap`. -/
theorem homologyMulLetter_def (r n : ℕ) : homologyMulLetter X x₀ k r n =
    TopCat.singularHomologyKunneth (TopCat.of (filtration X x₀ r)) (TopCat.of X)
        (𝟙_ (ModuleCat.{u} k)) (𝟙_ _) n ≫
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ (𝟙_ _)).hom).app _ ≫
        filtrationProdHomologyMap X x₀ (𝟙_ (ModuleCat.{u} k)) r n :=
  (rfl)

/-- On classes `a` and `b` of degrees `p` and `q`, multiplication by letters is the image of the
cross product `a × b` under `(w, x) ↦ w * x`. -/
theorem ι_homologyMulLetter_tmul (r p q n : ℕ) (hpq : p + q = n)
    (a : ((singularChains k).obj (TopCat.of (filtration X x₀ r))).homology p)
    (b : ((singularChains k).obj (TopCat.of X)).homology q) :
    (GradedObject.Monoidal.ιTensorObj
        ((gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of (filtration X x₀ r)))
        ((gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of X)) p q n hpq ≫
          homologyMulLetter X x₀ k r n).hom
        (a ⊗ₜ b) =
      filtrationProdHomologyMap X x₀ (ModuleCat.of k k) r n
        (TopCat.singularHomologyCrossBilinear k _ _ p q n hpq a b) := by
  have h := ConcreteCategory.congr_hom (TopCat.ι_singularHomologyKunneth_assoc
    (TopCat.of (filtration X x₀ r)) (TopCat.of X) (𝟙_ (ModuleCat.{u} k)) (𝟙_ _) n p q hpq
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ (𝟙_ _)).hom).app _ ≫
      filtrationProdHomologyMap X x₀ (𝟙_ (ModuleCat.{u} k)) r n)) (a ⊗ₜ b)
  rw [homologyMulLetter_def, TopCat.singularHomologyCrossBilinear_apply]
  -- `h` is the goal with its composites applied one map at a time, and with the coefficients
  -- `ModuleCat.of k k` written as the monoidal unit of `ModuleCat k`, which they are by definition.
  exact h

/-- On relative homology, multiplication by letters is the product `filtrationHomologyMul` of the
homology of the pairs `(J_(r+1) X, J_r X)` and `(X, x₀)`. -/
@[reassoc]
theorem homologyMulLetter_comp_gradedSingularHomologyπ (h : IsClosed ({x₀} : Set X))
    (hx₀ : Nonempty (NeighborhoodDeformation ({x₀} : Set X))) (r : ℕ) :
    homologyMulLetter X x₀ k (r + 1) ≫
        gradedSingularHomologyπ (ModuleCat.of k k) (filtrationPair X x₀ (r + 1)) =
      (gradedSingularHomologyπ (ModuleCat.of k k) (filtrationPair X x₀ r) ⊗ₘ
          gradedSingularHomologyπ (ModuleCat.of k k)
            (TopPair.ofSubset (X := TopCat.of X) {x₀})) ≫
        fun n ↦ filtrationHomologyMul h hx₀ k r n := by
  rw [GradedObject.tensorHom_eq]
  funext n
  rw [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_comp]
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
  rw [GradedObject.Monoidal.ι_tensorHom_assoc, ← Category.assoc]
  refine ModuleCat.hom_ext (TensorProduct.ext' fun a b ↦ ?_)
  have h₁ := congrArg
    ((filtrationPair X x₀ (r + 1)).singularHomologyπ (ModuleCat.of k k) n)
    (ι_homologyMulLetter_tmul k (r + 1) p q n hpq a b)
  have h₂ := ι_filtrationHomologyMul_singularHomologyπ_tmul h hx₀ k r p q n hpq a b
  have h₃ := ConcreteCategory.congr_hom
    (filtrationProdHomologyMap_comp_singularHomologyπ (ModuleCat.of k k) h hx₀ r n)
    (TopCat.singularHomologyCrossBilinear k _ _ p q n hpq a b)
  -- Both sides of the goal are composites applied to `a ⊗ b`: `h₁` and `h₂` compute them one map
  -- at a time.
  exact h₁.trans (h₃.trans h₂.symm)

variable (X x₀) in
/-- The map `H_*(X, x₀; k)^{⊗ r} ⟶ H_*(J_r X; k)` that multiplies `r` letters. For `r = 0` it is
the class of the empty word, and `r + 1` letters are multiplied by multiplying the product of the
first `r` by the last one. -/
def tensorPowToHomology : ∀ r : ℕ,
    tensorPow (gradedReducedSingularHomology (ModuleCat.of k k) X x₀) r ⟶
      (gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of (filtration X x₀ r))
  | 0 => GradedObject.Monoidal.oneOfDegreeZero _ (singularHomology₀Section (ModuleCat.of k k)
      (X := TopCat.of (filtration X x₀ 0)) ⟨1, one_mem_filtration 0⟩)
  | r + 1 => (tensorPowSuccIso (gradedReducedSingularHomology (ModuleCat.of k k) X x₀) r).inv ≫
      (tensorPowToHomology r ⊗ₘ gradedReducedSingularHomologyι (ModuleCat.of k k) X x₀) ≫
        homologyMulLetter X x₀ k r

variable (X x₀) in
/-- Multiplying no letters gives the class of the empty word. -/
theorem tensorPowToHomology_zero : tensorPowToHomology X x₀ k 0 =
    GradedObject.Monoidal.oneOfDegreeZero _ (singularHomology₀Section (ModuleCat.of k k)
      (X := TopCat.of (filtration X x₀ 0)) ⟨1, one_mem_filtration 0⟩) :=
  (rfl)

variable (X x₀) in
/-- In degree zero, multiplying no letters sends `1` to the class of the empty word. -/
theorem tensorPowToHomology_zero_zero : tensorPowToHomology X x₀ k 0 0 =
    GradedObject.Monoidal.tensorUnit₀.hom ≫ singularHomology₀Section (ModuleCat.of k k)
      (X := TopCat.of (filtration X x₀ 0)) ⟨1, one_mem_filtration 0⟩ := by
  rw [tensorPowToHomology_zero]
  exact GradedObject.Monoidal.oneOfDegreeZero_zero _ _

variable (X x₀) in
/-- Multiplying `r + 1` letters is multiplying the product of the first `r` by the last one. -/
theorem tensorPowToHomology_succ (r : ℕ) : tensorPowToHomology X x₀ k (r + 1) =
    (tensorPowSuccIso (gradedReducedSingularHomology (ModuleCat.of k k) X x₀) r).inv ≫
      (tensorPowToHomology X x₀ k r ⊗ₘ gradedReducedSingularHomologyι (ModuleCat.of k k) X x₀) ≫
        homologyMulLetter X x₀ k r :=
  (rfl)

section Naturality

variable {Y : Type u} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)

/-- Multiplication by letters on homology is natural in pointed maps. -/
@[reassoc]
theorem homologyMulLetter_naturality (r : ℕ) :
    ((gradedSingularHomology (ModuleCat.of k k)).map (TopCat.ofHom (filtrationMap f hf r)) ⊗ₘ
        (gradedSingularHomology (ModuleCat.of k k)).map (TopCat.ofHom f)) ≫
          homologyMulLetter Y y₀ k r =
      homologyMulLetter X x₀ k r ≫
        (gradedSingularHomology (ModuleCat.of k k)).map
          (TopCat.ofHom (filtrationMap f hf (r + 1))) := by
  rw [GradedObject.tensorHom_eq]
  funext n
  have h := TopCat.singularHomologyKunneth_naturality_assoc
    (TopCat.ofHom (filtrationMap f hf r)) (TopCat.ofHom f) (𝟙_ (ModuleCat.{u} k)) (𝟙_ _) n
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ (𝟙_ _)).hom).app _ ≫
      filtrationProdHomologyMap Y y₀ (𝟙_ (ModuleCat.{u} k)) r n)
  rw [NatTrans.naturality_assoc, filtrationProdHomologyMap_naturality] at h
  rw [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_comp,
    homologyMulLetter_def, homologyMulLetter_def, Category.assoc, Category.assoc, Functor.pi'_map]
  -- The coefficients `ModuleCat.of k k` are by definition the unit `𝟙_` of `h`.
  exact h

end Naturality

/-- Multiplying the class of the empty word by a class `b` of `X` gives the class of `b` in
`J_1 X`. -/
theorem ι_homologyMulLetter_one_tmul (n : ℕ)
    (b : ((singularChains k).obj (TopCat.of X)).homology n) :
    (GradedObject.Monoidal.ιTensorObj
        ((gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of (filtration X x₀ 0)))
        ((gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of X)) 0 n n (zero_add n) ≫
          homologyMulLetter X x₀ k 0 n).hom
        (singularHomology₀Section (ModuleCat.of k k) (X := TopCat.of (filtration X x₀ 0))
          ⟨1, one_mem_filtration 0⟩ 1 ⊗ₜ b) =
      letterHomologyMap X x₀ (ModuleCat.of k k) n b := by
  have h := TopCat.singularHomologyCrossBilinear_singularHomology₀Section_left k n
    (⟨1, one_mem_filtration 0⟩ : filtration X x₀ 0) 1 b
  rw [one_smul, ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map] at h
  refine (ι_homologyMulLetter_tmul k 0 0 n n (zero_add n) _ b).trans ((congrArg _ h).trans ?_)
  -- By definition `x ↦ (1, x)` is the map to the product of `TopCat` with components `1` and `𝟙`.
  exact ConcreteCategory.congr_hom
    (map_lift_one_comp_filtrationProdHomologyMap (ModuleCat.of k k) n) b

/-- On a single letter, `tensorPowToHomology` is the map induced by `X → J_1 X`. -/
theorem tensorPowToHomology_one : tensorPowToHomology X x₀ k 1 =
    (ρ_ (gradedReducedSingularHomology (ModuleCat.of k k) X x₀)).hom ≫
      gradedReducedSingularHomologyι (ModuleCat.of k k) X x₀ ≫
        fun n ↦ letterHomologyMap X x₀ (ModuleCat.of k k) n := by
  rw [tensorPowToHomology_succ, tensorPowSuccIso_zero_inv, Category.assoc,
    GradedObject.leftUnitor_eq, GradedObject.tensorHom_eq]
  refine congrArg (_ ≫ ·) (funext fun n ↦ ?_)
  let t₀ : GradedObject.Monoidal.tensorUnit ⟶
      (gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of (filtration X x₀ 0)) :=
    tensorPowToHomology X x₀ k 0
  have ht₀ : GradedObject.Monoidal.tensorUnit₀.inv ≫ t₀ 0 = singularHomology₀Section
      (ModuleCat.of k k) (X := TopCat.of (filtration X x₀ 0)) ⟨1, one_mem_filtration 0⟩ :=
    (Iso.inv_comp_eq _).2 (tensorPowToHomology_zero_zero X x₀ k)
  have h := GradedObject.Monoidal.ι_tensorHom_assoc t₀
    (gradedReducedSingularHomologyι (ModuleCat.of k k) X x₀) 0 n n (zero_add n)
      (homologyMulLetter X x₀ k 0 n)
  -- In degree `n` the inverse of the left unitor sends `x` to `1 ⊗ x` in bidegree `(0, n)`.
  rw [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_comp,
    GradedObject.Monoidal.leftUnitor_inv_apply, Category.assoc, Category.assoc, h, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, ht₀, Category.id_comp]
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]
  exact ι_homologyMulLetter_one_tmul k n
    (gradedReducedSingularHomologyι (ModuleCat.of k k) X x₀ n x)

/-- Followed by the map to the homology of the pair `(J_(r+1) X, J_r X)`, multiplying `r + 1`
letters is the isomorphism `reducedHomologyTensorPowIso`. -/
@[reassoc]
theorem tensorPowToHomology_succ_comp_gradedSingularHomologyπ (h : IsClosed ({x₀} : Set X))
    (hx₀ : Nonempty (NeighborhoodDeformation ({x₀} : Set X)))
    [∀ q, Projective ((TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology
      (ModuleCat.of k k) q)] (r : ℕ) :
    tensorPowToHomology X x₀ k (r + 1) ≫
      gradedSingularHomologyπ (ModuleCat.of k k) (filtrationPair X x₀ r) =
        (reducedHomologyTensorPowIso h hx₀ k r).hom := by
  induction r with
  | zero =>
    rw [tensorPowToHomology_one, reducedHomologyTensorPowIso_hom_zero, Category.assoc,
      Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (funext fun n ↦
      letterHomologyMap_comp_singularHomologyπ (ModuleCat.of k k) h n)) ?_
    exact gradedReducedSingularHomologyι_comp_gradedSingularHomologyπ_assoc _ X x₀ _
  | succ r ih =>
    rw [tensorPowToHomology_succ, Category.assoc, Category.assoc,
      homologyMulLetter_comp_gradedSingularHomologyπ k h hx₀, tensorHom_comp_tensorHom_assoc, ih,
      gradedReducedSingularHomologyι_comp_gradedSingularHomologyπ,
      reducedHomologyTensorPowIso_hom_succ, tensorHom_id]

variable (X x₀) in
/-- The map `⨁ᵣ H_*(X, x₀; k)^{⊗ r} ⟶ H_*(J X; k)` from the tensor algebra that multiplies the
letters of a word: on the `r`-th tensor power it is `tensorPowToHomology` followed by the
inclusion of `J_r X`. -/
def tensorAlgebraToHomology :
    tensorAlgebraObj (gradedReducedSingularHomology (ModuleCat.of k k) X x₀) ⟶
      (gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of (JamesReducedProduct X x₀)) :=
  GradedObject.descTotal fun r ↦ tensorPowToHomology X x₀ k r ≫
    (gradedSingularHomology (ModuleCat.of k k)).map
      (TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ r)))

variable (X x₀) in
/-- `tensorAlgebraToHomology` on a tensor power. -/
@[reassoc (attr := simp)]
theorem ιTotal_tensorAlgebraToHomology (r : ℕ) :
    GradedObject.ιTotal (tensorPow (gradedReducedSingularHomology (ModuleCat.of k k) X x₀)) r ≫
        tensorAlgebraToHomology X x₀ k =
      tensorPowToHomology X x₀ k r ≫
        (gradedSingularHomology (ModuleCat.of k k)).map
          (TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ r))) :=
  GradedObject.ιTotal_descTotal _ r

section Naturality

variable {Y : Type u} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)

/-- Multiplying `r` letters is natural in pointed maps. -/
@[reassoc]
theorem tensorPowToHomology_naturality (r : ℕ) :
    tensorPowMap (gradedReducedSingularHomologyMap (ModuleCat.of k k) f hf) r ≫
        tensorPowToHomology Y y₀ k r =
      tensorPowToHomology X x₀ k r ≫
        (gradedSingularHomology (ModuleCat.of k k)).map (TopCat.ofHom (filtrationMap f hf r)) := by
  induction r with
  | zero =>
    rw [tensorPowMap_zero, Category.id_comp]
    refine GradedObject.Monoidal.tensorUnit_hom_ext _ _ ?_
    let x : TopCat.of (filtration X x₀ 0) := ⟨1, one_mem_filtration 0⟩
    have hx : TopCat.ofHom (filtrationMap f hf 0) x = ⟨1, one_mem_filtration 0⟩ :=
      Subtype.ext ((coe_filtrationMap f hf 0 x).trans (map_one _))
    have h := singularHomology₀Section_naturality (ModuleCat.of k k)
      (TopCat.ofHom (filtrationMap f hf 0)) x
    rw [hx] at h
    rw [GradedObject.categoryOfGradedObjects_comp, tensorPowToHomology_zero_zero,
      tensorPowToHomology_zero_zero, Functor.pi'_map, Category.assoc, h]
  | succ r ih =>
    have hι := gradedReducedSingularHomologyι_naturality (ModuleCat.of k k) f hf
    -- Both ways around the square of maps before the last multiplication agree.
    have hr : (tensorPowMap (gradedReducedSingularHomologyMap (ModuleCat.of k k) f hf) r ⊗ₘ
          gradedReducedSingularHomologyMap (ModuleCat.of k k) f hf) ≫
        (tensorPowToHomology Y y₀ k r ⊗ₘ
          gradedReducedSingularHomologyι (ModuleCat.of k k) Y y₀) =
      (tensorPowToHomology X x₀ k r ⊗ₘ gradedReducedSingularHomologyι (ModuleCat.of k k) X x₀) ≫
        ((gradedSingularHomology (ModuleCat.of k k)).map (TopCat.ofHom (filtrationMap f hf r)) ⊗ₘ
          (gradedSingularHomology (ModuleCat.of k k)).map (TopCat.ofHom f)) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ih, hι]
    -- Appending a factor is natural, also for the inverse isomorphisms.
    have hs : tensorPowMap (gradedReducedSingularHomologyMap (ModuleCat.of k k) f hf) (r + 1) ≫
          (tensorPowSuccIso _ r).inv =
        (tensorPowSuccIso _ r).inv ≫
          (tensorPowMap (gradedReducedSingularHomologyMap (ModuleCat.of k k) f hf) r ⊗ₘ
            gradedReducedSingularHomologyMap (ModuleCat.of k k) f hf) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, tensorPowSuccIso_hom_naturality]
    simp only [tensorPowToHomology_succ, Category.assoc, reassoc_of% hs, reassoc_of% hr,
      homologyMulLetter_naturality]

/-- The map from the tensor algebra to the homology of `J X` is natural in pointed maps. -/
@[reassoc]
theorem tensorAlgebraToHomology_naturality :
    (GradedObject.total ℕ _).map
        (tensorPowMap (gradedReducedSingularHomologyMap (ModuleCat.of k k) f hf)) ≫
        tensorAlgebraToHomology Y y₀ k =
      tensorAlgebraToHomology X x₀ k ≫
        (gradedSingularHomology (ModuleCat.of k k)).map
          (TopCat.ofHom (map f hf).toContinuousMap) := by
  refine GradedObject.total_hom_ext fun r ↦ ?_
  rw [GradedObject.ιTotal_total_map_assoc, ιTotal_tensorAlgebraToHomology,
    ιTotal_tensorAlgebraToHomology_assoc, tensorPowToHomology_naturality_assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun g ↦ _ ≫ (gradedSingularHomology (ModuleCat.of k k)).map g)
    (TopCat.ext fun w ↦ coe_filtrationMap f hf r w)

end Naturality

private theorem map_filtrationPairSndIso_hom_comp_map (r : ℕ) :
    (gradedSingularHomology (ModuleCat.of k k)).map (filtrationPairSndIso X x₀ r).hom ≫
        (gradedSingularHomology (ModuleCat.of k k)).map (filtrationPair X x₀ r).map =
      (gradedSingularHomology (ModuleCat.of k k)).map
        (TopCat.ofHom (ContinuousMap.inclusion (filtration_monotone r.le_succ))) := by
  rw [← Functor.map_comp, filtrationPairSndIso_hom_comp_map]

variable (X x₀) in
/-- The homology of `J X` is the colimit of the homology of the stages, as a graded module. -/
private def isColimitStageHomology (hx₀ : Nonempty (NeighborhoodDeformation ({x₀} : Set X))) :
    IsColimit ((gradedSingularHomology (ModuleCat.of k k)).mapCocone
      (TopCat.subspaceCocone (filtration_monotone (X := X) (x₀ := x₀)))) :=
  Cocone.isColimitOfPiEval _ fun n ↦
    isColimitSingularHomologyFiltration X x₀ hx₀ (ModuleCat.of k k) n

/-- The homology of `J_0 X`, a point, is `k` in degree zero, generated by the class of the empty
word. -/
instance isIso_tensorPowToHomology_zero : IsIso (tensorPowToHomology X x₀ k 0) := by
  have : Unique (filtration X x₀ 0) := by
    rw [filtration_zero]
    infer_instance
  let Y := TopCat.of (filtration X x₀ 0)
  have : ContractibleSpace Y := inferInstanceAs (ContractibleSpace (filtration X x₀ 0))
  have (n : ℕ) : IsIso (tensorPowToHomology X x₀ k 0 n) := by
    by_cases hn : n = 0
    · subst hn
      let y : Y := ⟨1, one_mem_filtration 0⟩
      have : IsIso (singularHomology₀Section (ModuleCat.of k k) y) :=
        ⟨_, singularHomology₀Section_singularHomology₀ε _ y,
          singularHomology₀ε_singularHomology₀Section _ y⟩
      rw [tensorPowToHomology_zero_zero]
      infer_instance
    · exact (GradedObject.Monoidal.isInitialTensorUnitApply n hn).isZero.isIso
        (isZero_singularHomologyFunctor_of_contractibleSpace _ Y hn) _
  exact GradedObject.isIso_of_isIso_apply _

section Iso

variable (h : IsClosed ({x₀} : Set X))
    (hx₀ : Nonempty (NeighborhoodDeformation ({x₀} : Set X)))
    [∀ q, Projective ((TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology
      (ModuleCat.of k k) q)]

/-- **The homology of a stage**: `H_*(J_(r+1) X; k)` is the direct sum of `H_*(J_r X; k)` and the
`(r + 1)`-st tensor power of `H_*(X, x₀; k)`, through the inclusion of `J_r X` and the
multiplication of `r + 1` letters. -/
def isColimitHomologyFiltrationSucc (r : ℕ) : IsColimit (BinaryCofan.mk
    ((gradedSingularHomology (ModuleCat.of k k)).map
      (TopCat.ofHom (ContinuousMap.inclusion (filtration_monotone (X := X) (x₀ := x₀) r.le_succ))))
    (tensorPowToHomology X x₀ k (r + 1))) := by
  let P := filtrationPair X x₀ r
  let e := reducedHomologyTensorPowIso h hx₀ k r
  let t := tensorPowToHomology X x₀ k (r + 1)
  let π : (gradedSingularHomology (ModuleCat.of k k)).obj P.fst ⟶
      gradedFiltrationHomology X x₀ k r :=
    gradedSingularHomologyπ (ModuleCat.of k k) P
  have hs : (e.inv ≫ t) ≫ π = 𝟙 _ := by
    rw [Category.assoc, show t ≫ π = e.hom from
      tensorPowToHomology_succ_comp_gradedSingularHomologyπ k h hx₀ r, Iso.inv_hom_id]
  have hsn (n : ℕ) : (e.inv ≫ t) n ≫ P.singularHomologyπ (ModuleCat.of k k) n = 𝟙 _ := by
    have h := congrFun hs n
    rw [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_id] at h
    exact h
  have (n : ℕ) : Epi (P.singularHomologyπ (ModuleCat.of k k) n) :=
    (IsSplitEpi.mk' ⟨_, hsn n⟩).epi
  let σ (n : ℕ) := P.singularHomologySplittingOfSection n ((e.inv ≫ t) n) (hsn n)
  -- The splittings in all degrees form a splitting of graded modules.
  let S : ShortComplex (GradedObject ℕ (ModuleCat.{u} k)) :=
    .mk ((gradedSingularHomology (ModuleCat.of k k)).map P.map) π (funext fun n ↦
      (P.singularHomologyShortComplex (ModuleCat.of k k) n).zero)
  let s : S.Splitting :=
    { r := fun n ↦ (σ n).r
      s := e.inv ≫ t
      f_r := by
        funext n
        rw [GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_id]
        exact (σ n).f_r
      s_g := hs
      id := by
        funext n
        have h := (σ n).id
        rw [P.singularHomologySplittingOfSection_s n _ (hsn n)] at h
        rw [GradedObject.add_apply, GradedObject.categoryOfGradedObjects_comp,
          GradedObject.categoryOfGradedObjects_comp, GradedObject.categoryOfGradedObjects_id]
        exact h }
  have hl := map_filtrationPairSndIso_hom_comp_map (X := X) (x₀ := x₀) k r
  have hr : e.hom ≫ e.inv ≫ t = t := Iso.hom_inv_id_assoc e t
  let hS : IsColimit (BinaryCofan.mk ((gradedSingularHomology (ModuleCat.of k k)).map
      (filtrationPairSndIso X x₀ r).hom ≫ (gradedSingularHomology (ModuleCat.of k k)).map P.map)
        (e.hom ≫ e.inv ≫ t)) :=
    BinaryCofan.isColimitCompLeftIso _ _
      (BinaryCofan.isColimitCompRightIso _ e.hom s.isBilimitBinaryBicone.isColimit)
  exact hS.ofIsoColimit (BinaryCofan.ext (Iso.refl _) ((Category.comp_id _).trans hl)
    ((Category.comp_id _).trans hr))

include h hx₀ in
/-- **The homology of the James reduced product.** If the basepoint of `X` is closed and has a
neighbourhood that deforms into it, and `H_*(X, x₀; k)` is projective, then multiplying letters is
an isomorphism of graded modules from the tensor algebra of `H_*(X, x₀; k)` to `H_*(J X; k)`. -/
theorem isIso_tensorAlgebraToHomology : IsIso (tensorAlgebraToHomology X x₀ k) := by
  let F := TopCat.subspaceDiagram (filtration_monotone (X := X) (x₀ := x₀)) ⋙
    gradedSingularHomology (ModuleCat.of k k)
  -- Instance search does not see that `F.obj 0` is by definition the homology of `J_0 X`.
  have : IsIso (Y := F.obj 0) (tensorPowToHomology X x₀ k 0) :=
    inferInstanceAs (IsIso (tensorPowToHomology X x₀ k 0))
  -- The transition maps of `TopCat.subspaceDiagram` are by definition the inclusions of the stages.
  have hc := (isColimitStageHomology X x₀ k hx₀).isColimitCofanOfSequence
    (tensorPowToHomology X x₀ k) fun r ↦ isColimitHomologyFiltrationSucc k h hx₀ r
  let i := (coproductIsCoproduct
    (tensorPow (gradedReducedSingularHomology (ModuleCat.of k k) X x₀))).coconePointUniqueUpToIso hc
  -- By definition `GradedObject.ιTotal` is the injection into the coproduct, and the `r`-th
  -- injection of `hc` is `tensorPowToHomology` followed by the map induced by the inclusion of
  -- `J_r X`.
  have hi : tensorAlgebraToHomology X x₀ k = i.hom := GradedObject.total_hom_ext fun r ↦
    (ιTotal_tensorAlgebraToHomology X x₀ k r).trans
      (IsColimit.comp_coconePointUniqueUpToIso_hom _ hc ⟨r⟩).symm
  exact hi ▸ i.isIso_hom

/-- The isomorphism `⨁ᵣ H_*(X, x₀; k)^{⊗ r} ≅ H_*(J X; k)` of graded modules that multiplies
letters. -/
def tensorAlgebraHomologyIso :
    tensorAlgebraObj (gradedReducedSingularHomology (ModuleCat.of k k) X x₀) ≅
      (gradedSingularHomology (ModuleCat.of k k)).obj (TopCat.of (JamesReducedProduct X x₀)) :=
  have := isIso_tensorAlgebraToHomology k h hx₀
  asIso (tensorAlgebraToHomology X x₀ k)

@[simp]
theorem tensorAlgebraHomologyIso_hom :
    (tensorAlgebraHomologyIso k h hx₀).hom = tensorAlgebraToHomology X x₀ k :=
  (rfl)

end Iso

end TauCeti.JamesReducedProduct
