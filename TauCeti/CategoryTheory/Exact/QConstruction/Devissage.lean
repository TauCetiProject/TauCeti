/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
public import TauCeti.CategoryTheory.Exact.QConstruction.Layer
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.TheoremA

/-!
# Quillen's dévissage theorem

Let `F : B ⥤ A` be a fully faithful exact functor between abelian categories, for example the
inclusion of a full abelian subcategory closed under subobjects and quotients, and suppose that
every object of `A` has a finite filtration whose factors lie in the essential image of `F`. The
dévissage theorem says that `F` induces a homotopy equivalence `BQ(B) → BQ(A)`.

The factors of the filtrations need not depend functorially on the object, so the theorem does not
follow from additivity. The essential image of `F` need not be closed under extensions.

## Outline of the proof

By Quillen's Theorem A it is enough to contract, for every object `M` of `A`, the category of
Q-morphisms `F Y ⟶ M`. This category is equivalent to the partially ordered set `L(M)` of layers of
`M` whose quotient lies in the essential image of `F`.

The set `L(M)` is contracted by induction on the length of a filtration of `M`. If `M` is zero, then
`L(M)` has one element. In general the filtration gives a short exact sequence `M' ↣ M ↠ N` with `N`
in the essential image of `F` and `L(M')` contractible, and for every layer `(M₀, M₁)` of `M`

`(M₀, M₁) ≤ (M₀ ⊓ M', M₁) ≥ (M₀ ⊓ M', M₁ ⊓ M')`.

Here the last term is a layer of `M'`. So the identity of `BL(M)` is homotopic to a map which
factors through the contractible space `BL(M')`.

## Main definitions

* `TauCeti.ExactStructure.QConstruction.devissageHomotopyEquiv`: the dévissage theorem.

## Main results

* `CategoryTheory.ObjectProperty.Layer.contractibleSpace_classifyingSpace_of_hasFiniteFlag`: if `P`
  contains zero and is closed under subobjects and binary products, then the partially ordered set
  of layers of an object with a finite filtration whose factors have `P` is contractible.
* `TauCeti.ExactStructure.QConstruction.contractibleSpace_classifyingSpace_costructuredArrow_map`:
  the hypothesis of Theorem A.
* `TauCeti.ExactStructure.QConstruction.weakEquivalence_nerveMap_map_of_hasFiniteFlag`: the functor
  `Q(B) ⥤ Q(A)` induces a weak equivalence of nerves.

The consequences for K-groups are in
`TauCeti.CategoryTheory.Exact.QConstruction.KGroup.Devissage`, and the statement for Grothendieck
groups, proved algebraically, is in `TauCeti.CategoryTheory.GrothendieckGroup.Devissage`.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §5, Theorem 4.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V,
  Devissage Theorem 4.1.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits SSet.modelCategoryQuillen TauCeti
  TauCeti.CategoryTheory

universe v u

namespace CategoryTheory.ObjectProperty.Layer

variable {A : Type u} [Category.{v} A] [Abelian A] {P : ObjectProperty A}
  [P.IsClosedUnderSubobjects] [P.IsClosedUnderBinaryProducts]

/-- Let `X₁ ↣ X₂ ↠ X₃` be a short exact sequence such that `X₃` has `P`. If the partially ordered
set of layers of `X₁` is contractible, then so is that of `X₂`. -/
theorem contractibleSpace_classifyingSpace_of_shortExact {S : ShortComplex A} (hS : S.ShortExact)
    (h₃ : P S.X₃) [ContractibleSpace (classifyingSpace (P.Layer S.X₁))] :
    ContractibleSpace (classifyingSpace (P.Layer S.X₂)) := by
  have := hS.mono_f
  have hfg : Subobject.mk S.f = kernelSubobject S.g := by
    rw [← imageSubobject_mono]
    exact S.exact_iff_image_eq_kernel.1 hS.exact
  let r := (comap (P := P) S.f).monotone.functor
  let i := (map (P := P) S.f).monotone.functor
  let s := (infKernel S.g h₃).monotone.functor
  let η : 𝟭 (P.Layer S.X₂) ⟶ s := { app I := homOfLE (le_infKernel S.g h₃ I) }
  let θ : r ⋙ i ⟶ s := { app I := homOfLE (map_comap_le_infKernel S.g h₃ S.f hfg I) }
  -- The identity is homotopic to `B i ∘ B r`, which factors through a contractible space.
  have hs := Functor.classifyingSpaceMap_homotopic_of_zigzag ((Zigzag.of_hom η).trans (.of_inv θ))
  rw [Functor.classifyingSpaceMap_id, Functor.classifyingSpaceMap_comp, TopCat.hom_id,
    TopCat.hom_comp] at hs
  obtain ⟨x, hx⟩ := ((id_nullhomotopic (classifyingSpace (P.Layer S.X₁))).comp_left
    r.classifyingSpaceMap.hom).comp_right i.classifyingSpaceMap.hom
  exact (contractible_iff_id_nullhomotopic _).2 ⟨x, hs.trans hx⟩

/-- Let `P` contain zero and be closed under subobjects and binary products. If `X` has a finite
filtration whose factors have `P`, then the partially ordered set of layers of `X` is
contractible. -/
theorem contractibleSpace_classifyingSpace_of_hasFiniteFlag [P.ContainsZero] {X : A}
    (hX : (ExactStructure.abelian A).hasFiniteFlag P X) :
    ContractibleSpace (classifyingSpace (P.Layer X)) := by
  refine hX.induction_on (motive := fun X ↦ ContractibleSpace (classifyingSpace (P.Layer X)))
    (fun hZ ↦ ?_) (fun hS h₁ h₃ ↦ ?_)
  · have := subsingleton_of_isZero (P := P) hZ
    infer_instance
  · exact contractibleSpace_classifyingSpace_of_shortExact
      ((ExactStructure.abelian_conflation _).1 hS) h₃

end CategoryTheory.ObjectProperty.Layer

namespace TauCeti.ExactStructure.QConstruction

-- Theorem A is stated for categories whose objects lie in `Type (max u v)`.
variable {A B : Type max u v} [Category.{v} A] [Abelian A] [Category.{v} B] [Abelian B]
  {F : B ⥤ A} [F.Additive] (hF : (abelian B).IsConflationExact (abelian A) F) [F.Full] [F.Faithful]
  (h : ∀ X, (abelian A).hasFiniteFlag F.essImage X)

include h in
/-- If every object of `A` has a finite filtration with factors in the essential image of `F`, then
for every object `M` of `Q(A)` the category of Q-morphisms `F Y ⟶ M` is contractible. -/
theorem contractibleSpace_classifyingSpace_costructuredArrow_map (M : (abelian A).QConstruction) :
    ContractibleSpace (classifyingSpace (CostructuredArrow (map hF) M)) := by
  obtain ⟨M, rfl⟩ := mk_surjective _ M
  have := ((isConflationExact_abelian_iff F).1 hF).1
  have : F.essImage.IsClosedUnderKernels :=
    ObjectProperty.isClosedUnderKernels_of_isClosedUnderLimitsOfShape _
  have := isClosedUnderSubobjects_of_hasFiniteFlag h
  have := ObjectProperty.Layer.contractibleSpace_classifyingSpace_of_hasFiniteFlag (h M)
  exact (costructuredArrowMapToLayer hF
    M).asEquivalence.classifyingSpaceHomotopyEquiv.contractibleSpace

include h in
/-- **Dévissage, for nerves.** Let `F : B ⥤ A` be a fully faithful exact functor between abelian
categories. If every object of `A` has a finite filtration with factors in the essential image of
`F`, then `Q(B) ⥤ Q(A)` induces a weak equivalence of nerves. -/
theorem weakEquivalence_nerveMap_map_of_hasFiniteFlag : WeakEquivalence (nerveMap (map hF)) :=
  Functor.weakEquivalence_nerveMap_of_contractibleSpace_costructuredArrow
    (contractibleSpace_classifyingSpace_costructuredArrow_map hF h)

/-- **Quillen's dévissage theorem.** Let `F : B ⥤ A` be a fully faithful exact functor between
abelian categories. If every object of `A` has a finite filtration with factors in the essential
image of `F`, then `F` induces a homotopy equivalence `BQ(B) → BQ(A)`. -/
noncomputable def devissageHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (classifyingSpace (abelian B).QConstruction)
      (classifyingSpace (abelian A).QConstruction) :=
  (map hF).classifyingSpaceHomotopyEquivOfCostructuredArrow
    (contractibleSpace_classifyingSpace_costructuredArrow_map hF h)

/-- The homotopy equivalence of the dévissage theorem is the map induced by `F`. -/
@[simp]
theorem devissageHomotopyEquiv_toFun :
    (devissageHomotopyEquiv hF h).toFun = (map hF).classifyingSpaceMap.hom := by
  rw [devissageHomotopyEquiv, Functor.classifyingSpaceHomotopyEquivOfCostructuredArrow_toFun]

end TauCeti.ExactStructure.QConstruction
