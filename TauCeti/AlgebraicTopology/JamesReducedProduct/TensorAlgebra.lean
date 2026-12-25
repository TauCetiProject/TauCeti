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
Only the graded modules are compared here: no product on `H_*(J X; k)` is considered.

The map exists without any hypothesis on `X` or `k`. The constant map `X → {x₀}` splits the
homology sequence of `(X, x₀)`, which makes `H_*(X, x₀; k)` a summand of `H_*(X; k)`
(`TauCeti.JamesReducedProduct.reducedHomologyι`). Cross products followed by the multiplication
`J_r X × X → J_(r+1) X` of words by letters give
`H_*(J_r X; k) ⊗ H_*(X; k) ⟶ H_*(J_(r+1) X; k)`
(`TauCeti.JamesReducedProduct.homologyMulLetter`), and iterating this from the class of the empty
word gives `H_*(X, x₀; k)^{⊗ r} ⟶ H_*(J_r X; k)`
(`TauCeti.JamesReducedProduct.tensorPowToHomology`).

Followed by the projection to `H_*(J_(r+1) X, J_r X; k)`, the map from the `(r + 1)`-st tensor
power is the isomorphism `TauCeti.JamesReducedProduct.reducedHomologyTensorPowIso`
(`TauCeti.JamesReducedProduct.tensorPowToHomology_succ_comp`). So it splits the homology sequence
of `(J_(r+1) X, J_r X)`, and `H_*(J_(r+1) X; k)` is the direct sum of `H_*(J_r X; k)` and the
`(r + 1)`-st tensor power. The homology of `J X` is the colimit of that of the stages
(`TauCeti.JamesReducedProduct.isColimitSingularHomologyFiltration`), hence the direct sum of all
the tensor powers (`CategoryTheory.Limits.IsColimit.cofanOfSequence`).

## Main definitions

* `TauCeti.JamesReducedProduct.gradedHomology`: the functor `Y ↦ H_*(Y; k)` to graded modules.
* `TauCeti.JamesReducedProduct.reducedHomologyι`: the inclusion `H_*(X, x₀; k) ⟶ H_*(X; k)`.
* `TauCeti.JamesReducedProduct.homologyMulLetter`: multiplication by letters on homology.
* `TauCeti.JamesReducedProduct.tensorPowToHomology`: the map
  `H_*(X, x₀; k)^{⊗ r} ⟶ H_*(J_r X; k)` multiplying `r` letters.
* `TauCeti.JamesReducedProduct.tensorAlgebraToHomology`: the resulting map from the tensor algebra
  to `H_*(J X; k)`.
* `TauCeti.JamesReducedProduct.tensorAlgebraHomologyIso`: the isomorphism above.

## Main results

* `TauCeti.JamesReducedProduct.isIso_tensorAlgebraToHomology`: the map from the tensor algebra is
  an isomorphism.
* `TauCeti.JamesReducedProduct.tensorPowToHomology_succ_comp`: on relative homology the map from
  a tensor power is `TauCeti.JamesReducedProduct.reducedHomologyTensorPowIso`.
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

/-- Singular homology `H_*(Y; k)` as a functor to graded modules. -/
abbrev gradedHomology : TopCat.{u} ⥤ GradedObject ℕ (ModuleCat.{u} k) :=
  Functor.pi' fun n ↦
    (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)

variable (X x₀) in
/-- Multiplication of words by letters on homology, the map
`H_*(J_r X; k) ⊗ H_*(X; k) ⟶ H_*(J_(r+1) X; k)` of graded modules: the cross product followed by
the map `filtrationProdHomologyMap` induced by `(w, x) ↦ w * x`. -/
def homologyMulLetter (r : ℕ) :
    (gradedHomology k).obj (TopCat.of (filtration X x₀ r)) ⊗
        (gradedHomology k).obj (TopCat.of X) ⟶
      (gradedHomology k).obj (TopCat.of (filtration X x₀ (r + 1))) := fun n ↦
  GradedObject.Monoidal.tensorObjDesc fun p q hpq ↦
    ModuleCat.ofHom (TensorProduct.lift (TopCat.singularHomologyCrossBilinear k
      (TopCat.of (filtration X x₀ r)) (TopCat.of X) p q n hpq)) ≫
        filtrationProdHomologyMap X x₀ (ModuleCat.of k k) r n

/-- On classes `a` and `b` of degrees `p` and `q`, multiplication by letters is the image of the
cross product `a × b` under `(w, x) ↦ w * x`. -/
theorem ι_homologyMulLetter_tmul (r p q n : ℕ) (hpq : p + q = n)
    (a : ((singularChains k).obj (TopCat.of (filtration X x₀ r))).homology p)
    (b : ((singularChains k).obj (TopCat.of X)).homology q) :
    (GradedObject.Monoidal.ιTensorObj
        ((gradedHomology k).obj (TopCat.of (filtration X x₀ r)))
        ((gradedHomology k).obj (TopCat.of X)) p q n hpq ≫ homologyMulLetter X x₀ k r n).hom
        (a ⊗ₜ b) =
      filtrationProdHomologyMap X x₀ (ModuleCat.of k k) r n
        (TopCat.singularHomologyCrossBilinear k _ _ p q n hpq a b) := by
  rw [homologyMulLetter, GradedObject.Monoidal.ι_tensorObjDesc]
  -- What remains is the value of `TensorProduct.lift` on a pure tensor.
  rfl

/-- On relative homology, multiplication by letters is the product `filtrationHomologyMul` of the
homology of the pairs `(J_(r+1) X, J_r X)` and `(X, x₀)`. -/
theorem homologyMulLetter_comp_singularHomologyToRelative (h : IsClosed ({x₀} : Set X))
    (hx₀ : Nonempty (NeighborhoodDeformation ({x₀} : Set X))) (r : ℕ) :
    (homologyMulLetter X x₀ k (r + 1) ≫ fun n ↦
        (filtrationPair X x₀ (r + 1)).singularHomologyToRelative (ModuleCat.of k k) n) =
      ((fun p ↦ (filtrationPair X x₀ r).singularHomologyToRelative (ModuleCat.of k k) p) ⊗ₘ
          fun q ↦ (TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomologyToRelative
            (ModuleCat.of k k) q) ≫
        fun n ↦ filtrationHomologyMul h hx₀ k r n := by
  funext n
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
  refine ModuleCat.hom_ext (TensorProduct.ext' fun a b ↦ ?_)
  have h₁ := congrArg
    ((filtrationPair X x₀ (r + 1)).singularHomologyToRelative (ModuleCat.of k k) n)
    (ι_homologyMulLetter_tmul k (r + 1) p q n hpq a b)
  have h₂ := ι_filtrationHomologyMul_singularHomologyπ_tmul h hx₀ k r p q n hpq a b
  have h₃ := ConcreteCategory.congr_hom
    (filtrationProdHomologyMap_comp_singularHomologyToRelative (ModuleCat.of k k) h hx₀ r n)
    (TopCat.singularHomologyCrossBilinear k _ _ p q n hpq a b)
  refine h₁.trans (h₃.trans (h₂.symm.trans ?_))
  have h₄ := GradedObject.Monoidal.ι_tensorHom_assoc
    (fun p ↦ (filtrationPair X x₀ r).singularHomologyToRelative (ModuleCat.of k k) p)
    (fun q ↦ (TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomologyToRelative
      (ModuleCat.of k k) q) p q n hpq (filtrationHomologyMul h hx₀ k r n)
  exact (ConcreteCategory.congr_hom h₄ (a ⊗ₜ b)).symm

variable (X x₀) in
/-- The retraction of `X` onto the basepoint. -/
private def basepointRetraction : (TopPair.ofSubset (X := TopCat.of X) {x₀}).fst ⟶
    (TopPair.ofSubset (X := TopCat.of X) {x₀}).snd :=
  TopCat.ofHom (ContinuousMap.const X (⟨x₀, rfl⟩ : ({x₀} : Set X)))

private theorem map_basepointRetraction : (TopPair.ofSubset (X := TopCat.of X) {x₀}).map ≫
    basepointRetraction X x₀ = 𝟙 _ :=
  TopCat.ext fun _ ↦ Subsingleton.elim (α := ({x₀} : Set X)) _ _

variable (X x₀) in
/-- The splitting of the homology sequence of `(X, x₀)` by the constant map. -/
private def basepointSplitting (n : ℕ) : ((TopPair.ofSubset (X := TopCat.of X)
    {x₀}).singularHomologyShortComplex (ModuleCat.of k k) n).Splitting :=
  TopPair.singularHomologySplittingOfRetraction _ (basepointRetraction X x₀)
    map_basepointRetraction n

variable (X x₀) in
/-- The inclusion `H_*(X, x₀; k) ⟶ H_*(X; k)` of the reduced homology as the kernel of the map
induced by `X → {x₀}`: the section of `H_*(X; k) ⟶ H_*(X, x₀; k)` given by the splitting
`TopPair.singularHomologySplittingOfRetraction`. -/
def reducedHomologyι : gradedReducedHomology X x₀ k ⟶ (gradedHomology k).obj (TopCat.of X) :=
  fun n ↦ (basepointSplitting X x₀ k n).s

/-- `reducedHomologyι` is a section of the map from absolute to relative homology. -/
@[reassoc (attr := simp)]
theorem reducedHomologyι_comp_singularHomologyToRelative : (reducedHomologyι X x₀ k ≫ fun n ↦
    (TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomologyToRelative (ModuleCat.of k k) n) =
      𝟙 _ :=
  funext fun n ↦ (basepointSplitting X x₀ k n).s_g

variable (X x₀) in
/-- The map `H_*(X, x₀; k)^{⊗ r} ⟶ H_*(J_r X; k)` that multiplies `r` letters. For `r = 0` it is
the class of the empty word, and `r + 1` letters are multiplied by multiplying the product of the
first `r` by the last one. -/
def tensorPowToHomology : ∀ r : ℕ, tensorPow (gradedReducedHomology X x₀ k) r ⟶
    (gradedHomology k).obj (TopCat.of (filtration X x₀ r))
  | 0 => GradedObject.Monoidal.oneOfDegreeZero _ (singularHomology₀Section (ModuleCat.of k k)
      (X := TopCat.of (filtration X x₀ 0)) ⟨1, one_mem_filtration 0⟩)
  | r + 1 => (tensorPowSuccIso (gradedReducedHomology X x₀ k) r).inv ≫
      (tensorPowToHomology r ⊗ₘ reducedHomologyι X x₀ k) ≫ homologyMulLetter X x₀ k r

variable (X x₀) in
/-- Multiplying no letters gives the class of the empty word. -/
theorem tensorPowToHomology_zero : tensorPowToHomology X x₀ k 0 =
    GradedObject.Monoidal.oneOfDegreeZero _ (singularHomology₀Section (ModuleCat.of k k)
      (X := TopCat.of (filtration X x₀ 0)) ⟨1, one_mem_filtration 0⟩) :=
  (rfl)

variable (X x₀) in
/-- Multiplying `r + 1` letters is multiplying the product of the first `r` by the last one. -/
theorem tensorPowToHomology_succ (r : ℕ) : tensorPowToHomology X x₀ k (r + 1) =
    (tensorPowSuccIso (gradedReducedHomology X x₀ k) r).inv ≫
      (tensorPowToHomology X x₀ k r ⊗ₘ reducedHomologyι X x₀ k) ≫ homologyMulLetter X x₀ k r :=
  (rfl)

section Naturality

variable {Y : Type u} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)

/-- Multiplication by letters on homology is natural in pointed maps. -/
theorem homologyMulLetter_naturality (r : ℕ) :
    ((gradedHomology k).map (TopCat.ofHom (filtrationMap f hf r)) ⊗ₘ
        (gradedHomology k).map (TopCat.ofHom f)) ≫ homologyMulLetter Y y₀ k r =
      homologyMulLetter X x₀ k r ≫
        (gradedHomology k).map (TopCat.ofHom (filtrationMap f hf (r + 1))) := by
  funext n
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
  refine ModuleCat.hom_ext (TensorProduct.ext' fun a b ↦ ?_)
  have h₁ := ConcreteCategory.congr_hom (GradedObject.Monoidal.ι_tensorHom_assoc
    ((gradedHomology k).map (TopCat.ofHom (filtrationMap f hf r)))
    ((gradedHomology k).map (TopCat.ofHom f)) p q n hpq (homologyMulLetter Y y₀ k r n)) (a ⊗ₜ b)
  refine h₁.trans ?_
  have h₂ := ι_homologyMulLetter_tmul (X := Y) (x₀ := y₀) k r p q n hpq
    (ContinuousMap.singularHomologyMap k p (filtrationMap f hf r) a)
    (ContinuousMap.singularHomologyMap k q f b)
  refine h₂.trans ?_
  have h₃ := TopCat.singularHomologyCrossBilinear_naturality k
    (TopCat.ofHom (filtrationMap f hf r)) (TopCat.ofHom f) p q n hpq a b
  refine (congrArg _ h₃.symm).trans ?_
  have h₄ := ConcreteCategory.congr_hom
    (filtrationProdHomologyMap_naturality (ModuleCat.of k k) f hf r n)
    (TopCat.singularHomologyCrossBilinear k _ _ p q n hpq a b)
  -- Elaborated against the goal instead, this equation would unfold the homology modules.
  have h₅ := congrArg (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
    (ModuleCat.of k k)).map (TopCat.ofHom (filtrationMap f hf (r + 1))))
      (ι_homologyMulLetter_tmul (X := X) (x₀ := x₀) k r p q n hpq a b).symm
  exact h₄.trans h₅

end Naturality

/-- Multiplying the empty word by letters is the map given by the letters. -/
private theorem map_one_filtrationProdHomologyMap (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
        (CartesianMonoidalCategory.lift
          (TopCat.ofHom (ContinuousMap.const X ⟨1, one_mem_filtration 0⟩)) (𝟙 (TopCat.of X)) :
          TopCat.of X ⟶ TopCat.of (filtration X x₀ 0) ⊗ TopCat.of X) ≫
          filtrationProdHomologyMap X x₀ (ModuleCat.of k k) 0 n =
      letterHomologyMap X x₀ (ModuleCat.of k k) n := by
  let c : TopCat.of (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) X) ⟶ TopCat.of X :=
    TopCat.ofHom (WithGeneratedByTopology.counit _ X)
  have hc : (singularHomologyGeneratedByIso (fun K : CompHaus.{u} ↦ K) (ModuleCat.of k k)
      (TopCat.of X) n).hom = ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
        (ModuleCat.of k k)).map c :=
    singularHomologyGeneratedByIso_hom _ _ _ n
  have hφ (z : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) X) :
      (filtrationLetter X x₀ z : JamesReducedProduct X x₀) = letter (c z) :=
    (coe_filtrationLetter z).trans
      (congrArg letter (WithGeneratedByTopology.counit_apply (X := X) _ z).symm)
  rw [← cancel_epi (singularHomologyGeneratedByIso (fun K : CompHaus.{u} ↦ K) (ModuleCat.of k k)
      (TopCat.of X) n).hom, hc, ← Functor.map_comp_assoc,
    singularHomologyFunctor_map_comp_filtrationProdHomologyMap _ _
      (TopCat.ofHom (filtrationLetter X x₀)) (fun z ↦ (hφ z).trans (one_mul _).symm) n,
    singularHomologyFunctor_map_comp_letterHomologyMap _ c
      (TopCat.ofHom (filtrationLetter X x₀)) hφ n]

/-- Multiplying the class of the empty word by a class `b` of `X` gives the class of `b` in
`J_1 X`. -/
theorem homologyMulLetter_one_tmul (n : ℕ)
    (b : ((singularChains k).obj (TopCat.of X)).homology n) :
    (GradedObject.Monoidal.ιTensorObj
        ((gradedHomology k).obj (TopCat.of (filtration X x₀ 0)))
        ((gradedHomology k).obj (TopCat.of X)) 0 n n (zero_add n) ≫
          homologyMulLetter X x₀ k 0 n).hom
        (singularHomology₀Section (ModuleCat.of k k) (X := TopCat.of (filtration X x₀ 0))
          ⟨1, one_mem_filtration 0⟩ 1 ⊗ₜ b) =
      letterHomologyMap X x₀ (ModuleCat.of k k) n b := by
  refine (ι_homologyMulLetter_tmul k 0 0 n n (zero_add n) _ b).trans ?_
  refine (congrArg _ ((TopCat.singularHomologyCrossBilinear_singularHomology₀Section_left
    k n _ 1 b).trans (one_smul k _))).trans ?_
  exact ConcreteCategory.congr_hom (map_one_filtrationProdHomologyMap k n) b

/-- On a single letter, `tensorPowToHomology` is the map induced by `X → J_1 X`. -/
theorem tensorPowToHomology_one : tensorPowToHomology X x₀ k 1 =
    (ρ_ (gradedReducedHomology X x₀ k)).hom ≫ reducedHomologyι X x₀ k ≫
      fun n ↦ letterHomologyMap X x₀ (ModuleCat.of k k) n := by
  rw [tensorPowToHomology_succ, tensorPowSuccIso_zero_inv, Category.assoc]
  refine congrArg (_ ≫ ·) (funext fun n ↦ ?_)
  let t₀ : GradedObject.Monoidal.tensorUnit ⟶
      (gradedHomology k).obj (TopCat.of (filtration X x₀ 0)) := tensorPowToHomology X x₀ k 0
  have ht₀ : GradedObject.Monoidal.tensorUnit₀.inv ≫ t₀ 0 = singularHomology₀Section
      (ModuleCat.of k k) (X := TopCat.of (filtration X x₀ 0)) ⟨1, one_mem_filtration 0⟩ :=
    (Iso.inv_comp_eq _).2 (GradedObject.Monoidal.oneOfDegreeZero_zero _ _)
  have h := GradedObject.Monoidal.ι_tensorHom_assoc t₀
    (reducedHomologyι X x₀ k) 0 n n (zero_add n) (homologyMulLetter X x₀ k 0 n)
  -- The left unitor and the tensor product of morphisms of graded modules are those of
  -- `GradedObject.Monoidal`. In degree `n` the inverse of the left unitor sends `x` to `1 ⊗ x` in
  -- bidegree `(0, n)`.
  change (GradedObject.Monoidal.leftUnitor (gradedReducedHomology X x₀ k)).inv n ≫
    GradedObject.Monoidal.tensorHom t₀ (reducedHomologyι X x₀ k) n ≫
      homologyMulLetter X x₀ k 0 n = _
  rw [GradedObject.Monoidal.leftUnitor_inv_apply, Category.assoc, Category.assoc, h,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, ht₀, Category.id_comp]
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  exact homologyMulLetter_one_tmul k n (reducedHomologyι X x₀ k n x)

/-- Followed by the map to the homology of the pair `(J_(r+1) X, J_r X)`, multiplying `r + 1`
letters is the isomorphism `reducedHomologyTensorPowIso`. -/
theorem tensorPowToHomology_succ_comp (h : IsClosed ({x₀} : Set X))
    (hx₀ : Nonempty (NeighborhoodDeformation ({x₀} : Set X)))
    [∀ q, Projective ((TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology
      (ModuleCat.of k k) q)] (r : ℕ) :
    (tensorPowToHomology X x₀ k (r + 1) ≫ fun n ↦
      (filtrationPair X x₀ r).singularHomologyToRelative (ModuleCat.of k k) n) =
        (reducedHomologyTensorPowIso h hx₀ k r).hom := by
  induction r with
  | zero =>
    rw [tensorPowToHomology_one, reducedHomologyTensorPowIso_hom_zero, Category.assoc,
      Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    refine Eq.trans (congrArg (_ ≫ ·) (funext fun n ↦
      letterHomologyMap_comp_singularHomologyToRelative (ModuleCat.of k k) h n)) ?_
    exact reducedHomologyι_comp_singularHomologyToRelative_assoc k _
  | succ r ih =>
    rw [tensorPowToHomology_succ, Category.assoc, Category.assoc,
      homologyMulLetter_comp_singularHomologyToRelative k h hx₀, tensorHom_comp_tensorHom_assoc, ih,
      reducedHomologyι_comp_singularHomologyToRelative, reducedHomologyTensorPowIso_hom_succ,
      tensorHom_id]

variable (X x₀) in
/-- The map `⨁ᵣ H_*(X, x₀; k)^{⊗ r} ⟶ H_*(J X; k)` from the tensor algebra that multiplies the
letters of a word: on the `r`-th tensor power it is `tensorPowToHomology` followed by the
inclusion of `J_r X`. -/
def tensorAlgebraToHomology : tensorAlgebraObj (gradedReducedHomology X x₀ k) ⟶
    (gradedHomology k).obj (TopCat.of (JamesReducedProduct X x₀)) :=
  GradedObject.descTotal fun r ↦ tensorPowToHomology X x₀ k r ≫
    (gradedHomology k).map (TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ r)))

variable (X x₀) in
/-- `tensorAlgebraToHomology` on a tensor power. -/
@[reassoc (attr := simp)]
theorem ιTotal_tensorAlgebraToHomology (r : ℕ) :
    GradedObject.ιTotal (tensorPow (gradedReducedHomology X x₀ k)) r ≫
        tensorAlgebraToHomology X x₀ k =
      tensorPowToHomology X x₀ k r ≫
        (gradedHomology k).map (TopCat.ofHom (ContinuousMap.subtypeVal (filtration X x₀ r))) :=
  GradedObject.ιTotal_descTotal _ r

section Naturality

variable {Y : Type u} [TopologicalSpace Y] {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)

/-- The inclusion of the reduced homology is natural in pointed maps. -/
@[reassoc]
theorem reducedHomologyι_naturality :
    gradedReducedHomologyMap k f hf ≫ reducedHomologyι Y y₀ k =
      reducedHomologyι X x₀ k ≫ (gradedHomology k).map (TopCat.ofHom f) :=
  funext fun n ↦ by
    have h := TopPair.singularHomologySplittingOfRetraction_s_naturality (ModuleCat.of k k)
      (basepointRetraction X x₀) map_basepointRetraction (basepointRetraction Y y₀)
      map_basepointRetraction (TopPair.ofSubsetMap (TopCat.ofHom f)
        (mapsTo_singleton.2 hf : MapsTo (TopCat.ofHom f) {x₀} {y₀}))
      (TopCat.ext fun _ ↦ Subsingleton.elim (α := ({y₀} : Set Y)) _ _) n
    rw [TopPair.ofSubsetMap_fst] at h
    exact h.symm

/-- Multiplying `r` letters is natural in pointed maps. -/
@[reassoc]
theorem tensorPowToHomology_naturality (r : ℕ) :
    tensorPowMap (gradedReducedHomologyMap k f hf) r ≫ tensorPowToHomology Y y₀ k r =
      tensorPowToHomology X x₀ k r ≫
        (gradedHomology k).map (TopCat.ofHom (filtrationMap f hf r)) := by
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
    have h₁ : tensorPowToHomology X x₀ k 0 0 = _ :=
      GradedObject.Monoidal.oneOfDegreeZero_zero _ _
    have h₂ : tensorPowToHomology Y y₀ k 0 0 = _ :=
      GradedObject.Monoidal.oneOfDegreeZero_zero _ _
    refine h₂.trans (Eq.trans ?_ (congrArg (· ≫ _) h₁).symm)
    exact (congrArg (_ ≫ ·) h.symm).trans (Category.assoc _ _ _).symm
  | succ r ih =>
    rw [tensorPowToHomology_succ, tensorPowToHomology_succ, Category.assoc, Category.assoc,
      ← homologyMulLetter_naturality, tensorHom_comp_tensorHom_assoc, ← ih,
      ← reducedHomologyι_naturality k f hf, ← tensorHom_comp_tensorHom_assoc, Iso.eq_inv_comp,
      ← tensorPowSuccIso_hom_naturality_assoc, Iso.hom_inv_id_assoc]

/-- The map from the tensor algebra to the homology of `J X` is natural in pointed maps. -/
@[reassoc]
theorem tensorAlgebraToHomology_naturality :
    (GradedObject.total ℕ _).map (tensorPowMap (gradedReducedHomologyMap k f hf)) ≫
        tensorAlgebraToHomology Y y₀ k =
      tensorAlgebraToHomology X x₀ k ≫
        (gradedHomology k).map (TopCat.ofHom (map f hf).toContinuousMap) := by
  refine GradedObject.total_hom_ext fun r ↦ ?_
  rw [GradedObject.ιTotal_total_map_assoc, ιTotal_tensorAlgebraToHomology,
    ιTotal_tensorAlgebraToHomology_assoc, tensorPowToHomology_naturality_assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun g ↦ _ ≫ (gradedHomology k).map g)
    (TopCat.ext fun w ↦ coe_filtrationMap f hf r w)

end Naturality

variable (X x₀) in
/-- The subspace of the pair `(J_(r+1) X, J_r X)` is the stage `J_r X`. -/
private def filtrationPairSndIso (r : ℕ) :
    TopCat.of (filtration X x₀ r) ≅ (filtrationPair X x₀ r).snd where
  hom := TopCat.ofHom ⟨fun w ↦ ⟨Set.inclusion (filtration_monotone r.le_succ) w, w.property⟩,
    by fun_prop⟩
  inv := TopCat.ofHom ⟨fun w ↦ ⟨w.val.val, w.property⟩, by fun_prop⟩

variable (X x₀) in
/-- The diagram `H_*(J_0 X; k) ⟶ H_*(J_1 X; k) ⟶ ⋯` of the homology of the stages. -/
private abbrev stageHomology : ℕ ⥤ GradedObject ℕ (ModuleCat.{u} k) :=
  TopCat.subspaceDiagram (filtration_monotone (X := X) (x₀ := x₀)) ⋙ gradedHomology k

variable (X x₀) in
/-- The homology of `J X` is the colimit of the homology of the stages, as a graded module. -/
private def isColimitStageHomology (hx₀ : Nonempty (NeighborhoodDeformation ({x₀} : Set X))) :
    IsColimit ((gradedHomology k).mapCocone
      (TopCat.subspaceCocone (filtration_monotone (X := X) (x₀ := x₀)))) :=
  Cocone.isColimitOfPiEval _ fun n ↦
    isColimitSingularHomologyFiltration X x₀ hx₀ (ModuleCat.of k k) n

/-- The homology of `J_0 X`, a point, is `k` in degree zero. -/
private theorem isIso_tensorPowToHomology_zero : IsIso (tensorPowToHomology X x₀ k 0) := by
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
      refine (congrArg IsIso (GradedObject.Monoidal.oneOfDegreeZero_zero _ _)).mpr ?_
      infer_instance
    · exact ((initialIsInitial.isZero.of_iso ((GradedObject.isInitialSingleObjApply 0 _ n
        hn).uniqueUpToIso initialIsInitial)).isIso
        (isZero_singularHomologyFunctor_of_contractibleSpace _ Y hn) _)
  exact (GradedObject.isoMk _ _ fun n ↦ asIso (tensorPowToHomology X x₀ k 0 n)).isIso_hom

section Iso

variable (h : IsClosed ({x₀} : Set X))
    (hx₀ : Nonempty (NeighborhoodDeformation ({x₀} : Set X)))
    [∀ q, Projective ((TopPair.ofSubset (X := TopCat.of X) {x₀}).singularHomology
      (ModuleCat.of k k) q)]

/-- `H_*(J_(r+1) X; k)` is the direct sum of `H_*(J_r X; k)` and the `(r + 1)`-st tensor power of
`H_*(X, x₀; k)`. -/
private def isColimitStage (r : ℕ) : IsColimit (BinaryCofan.mk
    ((stageHomology X x₀ k).map (homOfLE r.le_succ)) (tensorPowToHomology X x₀ k (r + 1))) := by
  let P := filtrationPair X x₀ r
  let e := reducedHomologyTensorPowIso h hx₀ k r
  let t := tensorPowToHomology X x₀ k (r + 1)
  let π : (gradedHomology k).obj P.fst ⟶ gradedFiltrationHomology X x₀ k r :=
    fun n ↦ P.singularHomologyToRelative (ModuleCat.of k k) n
  have hs : (e.inv ≫ t) ≫ π = 𝟙 _ := by
    rw [Category.assoc, show t ≫ π = e.hom from tensorPowToHomology_succ_comp k h hx₀ r,
      Iso.inv_hom_id]
  have (n : ℕ) : Epi (P.singularHomologyToRelative (ModuleCat.of k k) n) :=
    (IsSplitEpi.mk' ⟨_, congrFun hs n⟩).epi
  let σ (n : ℕ) := P.singularHomologySplittingOfSection n ((e.inv ≫ t) n) (congrFun hs n)
  -- The splittings in all degrees form a splitting of graded modules.
  let S : ShortComplex (GradedObject ℕ (ModuleCat.{u} k)) :=
    .mk ((gradedHomology k).map P.map) π (funext fun n ↦
      (P.singularHomologyShortComplex (ModuleCat.of k k) n).zero)
  let s : S.Splitting :=
    { r := fun n ↦ (σ n).r
      s := e.inv ≫ t
      f_r := funext fun n ↦ (σ n).f_r
      s_g := hs
      id := funext fun n ↦ (congrArg (fun q ↦ (σ n).r ≫ _ + _ ≫ q)
        (P.singularHomologySplittingOfSection_s n _ (congrFun hs n))).symm.trans (σ n).id }
  refine IsColimit.ofIsoColimit (BinaryCofan.isColimitCompLeftIso _
    ((gradedHomology k).map (filtrationPairSndIso X x₀ r).hom)
      (BinaryCofan.isColimitCompRightIso _ e.hom s.isBilimitBinaryBicone.isColimit))
    (BinaryCofan.ext (Iso.refl _) ?_ ?_)
  · exact (Category.comp_id _).trans ((gradedHomology k).map_comp _ _).symm
  · exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc e t)

include h hx₀ in
/-- **The homology of the James reduced product.** If the basepoint of `X` is closed and has a
neighbourhood that deforms into it, and `H_*(X, x₀; k)` is projective, then multiplying letters is
an isomorphism of graded modules from the tensor algebra of `H_*(X, x₀; k)` to `H_*(J X; k)`. -/
theorem isIso_tensorAlgebraToHomology : IsIso (tensorAlgebraToHomology X x₀ k) := by
  have : IsIso (Y := (stageHomology X x₀ k).obj 0) (tensorPowToHomology X x₀ k 0) :=
    isIso_tensorPowToHomology_zero k
  have hc := (isColimitStageHomology X x₀ k hx₀).cofanOfSequence
    (tensorPowToHomology X x₀ k) fun r ↦ isColimitStage k h hx₀ r
  let i := (coproductIsCoproduct
    (tensorPow (gradedReducedHomology X x₀ k))).coconePointUniqueUpToIso hc
  have hi : tensorAlgebraToHomology X x₀ k = i.hom := GradedObject.total_hom_ext fun r ↦
    (ιTotal_tensorAlgebraToHomology X x₀ k r).trans
      (IsColimit.comp_coconePointUniqueUpToIso_hom _ hc ⟨r⟩).symm
  exact hi ▸ i.isIso_hom

/-- The isomorphism `⨁ᵣ H_*(X, x₀; k)^{⊗ r} ≅ H_*(J X; k)` of graded modules that multiplies
letters. -/
def tensorAlgebraHomologyIso : tensorAlgebraObj (gradedReducedHomology X x₀ k) ≅
    (gradedHomology k).obj (TopCat.of (JamesReducedProduct X x₀)) :=
  have := isIso_tensorAlgebraToHomology k h hx₀
  asIso (tensorAlgebraToHomology X x₀ k)

@[simp]
theorem tensorAlgebraHomologyIso_hom :
    (tensorAlgebraHomologyIso k h hx₀).hom = tensorAlgebraToHomology X x₀ k :=
  (rfl)

end Iso

end TauCeti.JamesReducedProduct
