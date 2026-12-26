/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakEquivalence
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Comma
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.HomotopyGroup
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Op
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Comma
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MappingSpace
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Simplexwise
import TauCeti.CategoryTheory.Comma.Projection

/-!
# Quillen's Theorem A

Let `F : C ⥤ D` be a functor. **Quillen's Theorem A** says that `BF : BC ⟶ BD` is a homotopy
equivalence if, for every object `d` of `D`, the category `CostructuredArrow F d` of objects `c` of
`C` with an arrow `F c ⟶ d` has a contractible classifying space
(`CategoryTheory.Functor.classifyingSpaceHomotopyEquivOfCostructuredArrow`). Dually it is enough
that the categories `StructuredArrow d F` of arrows `d ⟶ F c` have contractible classifying spaces.

As in Quillen's proof, we use the category `Comma F (𝟭 D)` of all arrows `F c ⟶ d` and its
projections to `C` and `D`. The functor `F` is the composite of `c ↦ (c, F c, 𝟙)`, from `C` to
`Comma F (𝟭 D)`, and of the projection `(c, F c ⟶ d) ↦ d`. The first functor has a right adjoint,
so it induces a homotopy equivalence of classifying spaces. For the second, let `G` be a string
`d₀ ⟶ ⋯ ⟶ dₙ` of `D`, that is, a simplex `Δ[n] ⟶ nerve D`. The base change of the nerve of
`Comma F (𝟭 D)` along `G` is the nerve of the category `Comma F G` of arrows `F c ⟶ dᵢ`. This
category retracts onto its fibre `CostructuredArrow F dₙ` over the last object, by a left adjoint of
the inclusion, so its classifying space is contractible. A map of simplicial sets whose base changes
along all simplices of the target are weak equivalences is a weak equivalence
(`SSet.modelCategoryQuillen.weakEquivalence_of_forall_pullback_stdSimplex`).

If `F` is prefibred, the fibre of `F` over `d` is included in `StructuredArrow d F` by a functor
with a right adjoint, so it is enough that the strict fibres of `F` have contractible classifying
spaces.
The same holds when `F` is precofibred, that is, when `F.op` is prefibred.

The theorems are stated as weak equivalences of nerves, which by
`SSet.modelCategoryQuillen.toTopHomotopyEquivOfWeakEquivalence` realize to homotopy equivalences.
The objects of `CostructuredArrow F d` are pairs of an object of `C` and an arrow of `D`, so we take
the objects of `C` and `D` in `Type (max u v)`, for morphisms in `Type v`.

## Main results

* `CategoryTheory.Functor.weakEquivalence_nerveMap_of_contractibleSpace_costructuredArrow`,
  `CategoryTheory.Functor.classifyingSpaceHomotopyEquivOfCostructuredArrow`: Quillen's Theorem A.
* `CategoryTheory.Functor.weakEquivalence_nerveMap_of_contractibleSpace_structuredArrow`,
  `CategoryTheory.Functor.classifyingSpaceHomotopyEquivOfStructuredArrow`: the dual statement.
* `CategoryTheory.Functor.weakEquivalence_nerveMap_of_contractibleSpace_fiber`,
  `CategoryTheory.Functor.classifyingSpaceHomotopyEquivOfFiber`: the statement for the strict fibres
  of a prefibred functor.
* `CategoryTheory.Functor.weakEquivalence_nerveMap_of_contractibleSpace_fiber_of_op`,
  `CategoryTheory.Functor.classifyingSpaceHomotopyEquivOfFiberOfOp`: the statement for the strict
  fibres of a precofibred functor.

## References

* D. Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in Math.
  341, Springer, 1973, §1, Theorem A, its Corollary and the proof of Theorem A, pp. 93–96.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145, AMS, 2013, Chapter IV, Theorem 3.7, 3.7.3 and
  Corollary 3.7.4.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite Simplicial SSet.modelCategoryQuillen
  TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace

universe v u

namespace CategoryTheory.Functor

variable {C D : Type (max u v)} [Category.{v} C] [Category.{v} D] {F : C ⥤ D}

/-- If the classifying spaces of the categories `CostructuredArrow F d` are contractible, then so is
that of `Comma F G` for every string `G` of composable arrows of `D`: it retracts onto its fibre
`CostructuredArrow F d` over the last object `d` of the string. -/
private lemma contractibleSpace_classifyingSpace_comma
    (hF : ∀ d : D, ContractibleSpace (classifyingSpace (CostructuredArrow F d))) {n : ℕ}
    (G : ComposableArrows D n) : ContractibleSpace (classifyingSpace (Comma F G)) :=
  have := hF (G.obj ⊤)
  have adj := Comma.costructuredArrowSndAdjunction F G ⊤
  have := adj.classifyingSpaceHomotopyEquiv.contractibleSpace
  (CostructuredArrow.equivalenceOfIsTerminal (Comma.snd F G)
    (Preorder.isTerminalTop _)).symm.classifyingSpaceHomotopyEquiv.contractibleSpace

/-- If the classifying spaces of the categories `CostructuredArrow F d` are contractible, then the
projection `(c, F c ⟶ d) ↦ d` from `Comma F (𝟭 D)` to `D` induces a weak equivalence of nerves. -/
private lemma weakEquivalence_nerveMap_comma_snd
    (hF : ∀ d : D, ContractibleSpace (classifyingSpace (CostructuredArrow F d))) :
    WeakEquivalence (nerveMap (Comma.snd F (𝟭 D))) := by
  refine weakEquivalence_of_forall_pullback_stdSimplex.{max u v} _ fun {n} σ ↦ ?_
  obtain ⟨G, rfl⟩ := SSet.yonedaEquiv.symm.surjective σ
  -- The base change along the simplex `G` is the nerve of `Comma F G`.
  have sq := Comma.isPullback_nerveMap_preRight F (𝟭 D) G
  rw [← sq.isoPullback_inv_snd]
  have : WeakEquivalence (nerve.toStdSimplex (Comma.snd F (G ⋙ 𝟭 D))) := by
    have : ContractibleSpace |nerve (Comma F (G ⋙ 𝟭 D))| :=
      contractibleSpace_classifyingSpace_comma hF (G ⋙ 𝟭 D)
    exact (weakEquivalence_iff _).2 (ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _)
  infer_instance

/-- **Quillen's Theorem A**, for nerves: if the classifying spaces of the categories
`CostructuredArrow F d` of arrows `F c ⟶ d` are contractible for all objects `d` of `D`, then `F`
induces a weak equivalence of nerves. -/
theorem weakEquivalence_nerveMap_of_contractibleSpace_costructuredArrow
    (hF : ∀ d : D, ContractibleSpace (classifyingSpace (CostructuredArrow F d))) :
    WeakEquivalence (nerveMap F) := by
  -- Factor `F` as the left adjoint `c ↦ (c, F c, 𝟙)` of the first projection of `Comma F (𝟭 D)`,
  -- followed by the second projection.
  have : WeakEquivalence (nerveMap (Comma.idArrow F)) := by
    have := (Comma.fstAdjunction F).isLeftAdjoint
    exact (weakEquivalence_iff _).2 (Comma.idArrow F).isWeakHomotopyEquivalence_classifyingSpaceMap
  have := weakEquivalence_nerveMap_comma_snd hF
  rw [← Comma.idArrow_comp_snd F, nerveMap_comp]
  infer_instance

/-- The dual of **Quillen's Theorem A**, for nerves: if the classifying spaces of the categories
`StructuredArrow d F` of arrows `d ⟶ F c` are contractible for all objects `d` of `D`, then `F`
induces a weak equivalence of nerves. -/
theorem weakEquivalence_nerveMap_of_contractibleSpace_structuredArrow
    (hF : ∀ d : D, ContractibleSpace (classifyingSpace (StructuredArrow d F))) :
    WeakEquivalence (nerveMap F) := by
  -- Apply the theorem to `F.op`, using `CostructuredArrow F.op (op d) ≌ (StructuredArrow d F)ᵒᵖ`.
  have hop : WeakEquivalence (nerveMap F.op) :=
    weakEquivalence_nerveMap_of_contractibleSpace_costructuredArrow fun d ↦
      have := hF d.unop
      have := (opHomeomorph (StructuredArrow d.unop F)).contractibleSpace
      (structuredArrowOpEquivalence F d.unop).symm.classifyingSpaceHomotopyEquiv.contractibleSpace
  rw [weakEquivalence_iff] at hop ⊢
  have h : F.classifyingSpaceMap.hom = (opHomeomorph D).toContinuousMap.comp
      (F.op.classifyingSpaceMap.hom.comp (opHomeomorph C).symm.toContinuousMap) := by
    ext p
    simpa using (opHomeomorph_classifyingSpaceMap_op F ((opHomeomorph C).symm p)).symm
  exact h ▸ (Homeomorph.isWeakHomotopyEquivalence_comp_comp_iff _ _ _).2 hop

/-- **Quillen's Theorem A for prefibred functors**: if every arrow `d ⟶ F c` of `D` has a cartesian
lift, and the classifying spaces of the strict fibres of `F` are contractible, then `F` induces a
weak equivalence of nerves. -/
theorem weakEquivalence_nerveMap_of_contractibleSpace_fiber [F.IsPreFibered]
    (hF : ∀ d : D, ContractibleSpace (classifyingSpace (Fiber F d))) :
    WeakEquivalence (nerveMap F) :=
  -- The inclusion of the fibre over `d` in `StructuredArrow d F` has a right adjoint.
  weakEquivalence_nerveMap_of_contractibleSpace_structuredArrow fun d ↦
    have := hF d
    have := IsPreFibered.iff_isLeftAdjoint_toStructuredArrow.1 ‹_› d
    (Adjunction.ofIsLeftAdjoint
      (Fiber.toStructuredArrow F d)).classifyingSpaceHomotopyEquiv.symm.contractibleSpace

/-- **Quillen's Theorem A for precofibred functors**: if every arrow `F c ⟶ d` of `D` has a
cocartesian lift, and the classifying spaces of the strict fibres of `F` are contractible, then `F`
induces a weak equivalence of nerves. -/
theorem weakEquivalence_nerveMap_of_contractibleSpace_fiber_of_op [F.op.IsPreFibered]
    (hF : ∀ d : D, ContractibleSpace (classifyingSpace (Fiber F d))) :
    WeakEquivalence (nerveMap F) :=
  -- The inclusion of the fibre over `d` in `CostructuredArrow F d` has a left adjoint.
  weakEquivalence_nerveMap_of_contractibleSpace_costructuredArrow fun d ↦
    have := hF d
    have := IsPreFibered.op_iff_isRightAdjoint_toCostructuredArrow.1 ‹_› d
    (Adjunction.ofIsRightAdjoint
      (Fiber.toCostructuredArrow F d)).classifyingSpaceHomotopyEquiv.contractibleSpace

section HomotopyEquiv

variable (F)

/-- **Quillen's Theorem A**: if the classifying spaces of the categories `CostructuredArrow F d` of
arrows `F c ⟶ d` are contractible for all objects `d` of `D`, then `BF : BC ⟶ BD` is a homotopy
equivalence. -/
noncomputable def classifyingSpaceHomotopyEquivOfCostructuredArrow
    (hF : ∀ d : D, ContractibleSpace (classifyingSpace (CostructuredArrow F d))) :
    ContinuousMap.HomotopyEquiv (classifyingSpace C) (classifyingSpace D) :=
  have := weakEquivalence_nerveMap_of_contractibleSpace_costructuredArrow hF
  toTopHomotopyEquivOfWeakEquivalence (nerveMap F)

/-- The homotopy equivalence of Quillen's Theorem A has underlying map `BF`. -/
@[simp]
lemma classifyingSpaceHomotopyEquivOfCostructuredArrow_toFun
    (hF : ∀ d : D, ContractibleSpace (classifyingSpace (CostructuredArrow F d))) :
    (F.classifyingSpaceHomotopyEquivOfCostructuredArrow hF).toFun = F.classifyingSpaceMap.hom :=
  have := weakEquivalence_nerveMap_of_contractibleSpace_costructuredArrow hF
  toTopHomotopyEquivOfWeakEquivalence_toFun (nerveMap F)

/-- The dual of **Quillen's Theorem A**: if the classifying spaces of the categories
`StructuredArrow d F` of arrows `d ⟶ F c` are contractible for all objects `d` of `D`, then
`BF : BC ⟶ BD` is a homotopy equivalence. -/
noncomputable def classifyingSpaceHomotopyEquivOfStructuredArrow
    (hF : ∀ d : D, ContractibleSpace (classifyingSpace (StructuredArrow d F))) :
    ContinuousMap.HomotopyEquiv (classifyingSpace C) (classifyingSpace D) :=
  have := weakEquivalence_nerveMap_of_contractibleSpace_structuredArrow hF
  toTopHomotopyEquivOfWeakEquivalence (nerveMap F)

/-- The homotopy equivalence of the dual of Quillen's Theorem A has underlying map `BF`. -/
@[simp]
lemma classifyingSpaceHomotopyEquivOfStructuredArrow_toFun
    (hF : ∀ d : D, ContractibleSpace (classifyingSpace (StructuredArrow d F))) :
    (F.classifyingSpaceHomotopyEquivOfStructuredArrow hF).toFun = F.classifyingSpaceMap.hom :=
  have := weakEquivalence_nerveMap_of_contractibleSpace_structuredArrow hF
  toTopHomotopyEquivOfWeakEquivalence_toFun (nerveMap F)

/-- **Quillen's Theorem A for prefibred functors**: if every arrow `d ⟶ F c` of `D` has a cartesian
lift, and the classifying spaces of the strict fibres of `F` are contractible, then `BF : BC ⟶ BD`
is a homotopy equivalence. -/
noncomputable def classifyingSpaceHomotopyEquivOfFiber [F.IsPreFibered]
    (hF : ∀ d : D, ContractibleSpace (classifyingSpace (Fiber F d))) :
    ContinuousMap.HomotopyEquiv (classifyingSpace C) (classifyingSpace D) :=
  have := weakEquivalence_nerveMap_of_contractibleSpace_fiber hF
  toTopHomotopyEquivOfWeakEquivalence (nerveMap F)

/-- The homotopy equivalence of Quillen's Theorem A for prefibred functors has underlying map
`BF`. -/
@[simp]
lemma classifyingSpaceHomotopyEquivOfFiber_toFun [F.IsPreFibered]
    (hF : ∀ d : D, ContractibleSpace (classifyingSpace (Fiber F d))) :
    (F.classifyingSpaceHomotopyEquivOfFiber hF).toFun = F.classifyingSpaceMap.hom :=
  have := weakEquivalence_nerveMap_of_contractibleSpace_fiber hF
  toTopHomotopyEquivOfWeakEquivalence_toFun (nerveMap F)

/-- **Quillen's Theorem A for precofibred functors**: if every arrow `F c ⟶ d` of `D` has a
cocartesian lift, and the classifying spaces of the strict fibres of `F` are contractible, then
`BF : BC ⟶ BD` is a homotopy equivalence. -/
noncomputable def classifyingSpaceHomotopyEquivOfFiberOfOp [F.op.IsPreFibered]
    (hF : ∀ d : D, ContractibleSpace (classifyingSpace (Fiber F d))) :
    ContinuousMap.HomotopyEquiv (classifyingSpace C) (classifyingSpace D) :=
  have := weakEquivalence_nerveMap_of_contractibleSpace_fiber_of_op hF
  toTopHomotopyEquivOfWeakEquivalence (nerveMap F)

/-- The homotopy equivalence of Quillen's Theorem A for precofibred functors has underlying map
`BF`. -/
@[simp]
lemma classifyingSpaceHomotopyEquivOfFiberOfOp_toFun [F.op.IsPreFibered]
    (hF : ∀ d : D, ContractibleSpace (classifyingSpace (Fiber F d))) :
    (F.classifyingSpaceHomotopyEquivOfFiberOfOp hF).toFun = F.classifyingSpaceMap.hom :=
  have := weakEquivalence_nerveMap_of_contractibleSpace_fiber_of_op hF
  toTopHomotopyEquivOfWeakEquivalence_toFun (nerveMap F)

end HomotopyEquiv

end CategoryTheory.Functor
