/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.QConstruction.Devissage
public import TauCeti.CategoryTheory.Exact.QConstruction.KGroup.SmallModel
public import TauCeti.CategoryTheory.ObjectProperty.Small
import Mathlib.CategoryTheory.Abelian.Transfer
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MappingSpace
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Functor

/-!
# Dévissage for K-groups

Let `F : B ⥤ A` be a fully faithful exact functor between abelian categories, such that every object
of `A` has a finite filtration with factors in the essential image of `F`. By Quillen's dévissage
theorem, `F` induces a homotopy equivalence `BQ(B) → BQ(A)`, and so isomorphisms `K_n(B) ≃* K_n(A)`
for all `n ≥ 0`.

Quillen's Theorem A, on which the proof rests, is stated for categories with objects in
`Type (max u v)` and morphisms in `Type v`, so the statements for `TauCeti.ExactStructure.KGroup`
make this assumption. For `TauCeti.ExactStructure.SmallKGroup` they are given for essentially small
abelian categories in arbitrary universes, and there also for the abelian category of objects of `A`
with a property `Q`, when only these objects have filtrations as above.

## Main definitions

* `TauCeti.ExactStructure.KGroup.devissageEquiv`: the isomorphism `K_n(B) ≃* K_n(A)`.
* `TauCeti.ExactStructure.smallDevissageHomotopyEquiv` and
  `TauCeti.ExactStructure.SmallKGroup.devissageEquiv`: the homotopy equivalence and the isomorphism
  for essentially small abelian categories.
* `TauCeti.ExactStructure.SmallKGroup.devissageEquivFullSubcategory`: the isomorphism from `K_n(B)`
  to the K-group of a full abelian subcategory of `A`.

## Main results

* `TauCeti.ExactStructure.KGroup.map_bijective_of_hasFiniteFlag` and
  `TauCeti.ExactStructure.SmallKGroup.map_bijective_of_hasFiniteFlag`: the map of K-groups of `F` is
  bijective.
* `TauCeti.ExactStructure.SmallKGroup.map_ι_bijective_of_hasFiniteFlag` and
  `TauCeti.ExactStructure.SmallKGroup.map_lift_bijective_of_hasFiniteFlag`: the cases of the
  inclusion of a full subcategory of `A`, and of `F` as a functor to such a subcategory.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §5, Theorem 4.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V,
  Devissage Theorem 4.1.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits SSet.modelCategoryQuillen

universe w v v' u u'

namespace TauCeti.ExactStructure

/-! ### Abelian categories with objects in `Type (max u v)` -/

section KGroup

variable {A B : Type (max u v)} [Category.{v} A] [Abelian A] [Category.{v} B] [Abelian B]
  {F : B ⥤ A} [F.Additive] (hF : (abelian B).IsConflationExact (abelian A) F) [F.Full] [F.Faithful]
  (h : ∀ X, (abelian A).hasFiniteFlag F.essImage X)

include h in
/-- **Dévissage for K-groups.** Let `F : B ⥤ A` be a fully faithful exact functor between abelian
categories. If every object of `A` has a finite filtration with factors in the essential image of
`F`, then `K_n(B) → K_n(A)` is bijective. -/
theorem KGroup.map_bijective_of_hasFiniteFlag (n : ℕ) : Function.Bijective (KGroup.map hF n) := by
  rw [KGroup.map_def]
  exact Functor.classifyingSpaceHomotopyGroupHom_bijective_of_isWeakHomotopyEquivalence
    ((weakEquivalence_iff _).1 (QConstruction.weakEquivalence_nerveMap_map_of_hasFiniteFlag hF h)) _

/-- **The dévissage isomorphism** `K_n(B) ≃* K_n(A)` induced by a fully faithful exact functor
`F : B ⥤ A`, when every object of `A` has a finite filtration with factors in the essential image of
`F`. -/
noncomputable def KGroup.devissageEquiv (n : ℕ) : (abelian B).KGroup n ≃* (abelian A).KGroup n :=
  .ofBijective (KGroup.map hF n) (KGroup.map_bijective_of_hasFiniteFlag hF h n)

/-- The dévissage isomorphism is the map of K-groups induced by `F`. -/
@[simp]
theorem KGroup.devissageEquiv_apply (n : ℕ) (x : (abelian B).KGroup n) :
    KGroup.devissageEquiv hF h n x = KGroup.map hF n x :=
  (rfl)

/-- The inverse of the dévissage isomorphism undoes the map of K-groups induced by `F`. -/
@[simp]
theorem KGroup.devissageEquiv_symm_map (n : ℕ) (x : (abelian B).KGroup n) :
    (KGroup.devissageEquiv hF h n).symm (KGroup.map hF n x) = x :=
  (MulEquiv.symm_apply_eq _).2 (KGroup.devissageEquiv_apply hF h n x).symm

end KGroup

/-! ### Essentially small abelian categories -/

section SmallKGroup

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  {F : B ⥤ A} [F.Additive]

section Model

variable (hF : (abelian B).IsConflationExact (abelian A) F) [F.Full] [F.Faithful]
  (h : ∀ X, (abelian A).hasFiniteFlag F.essImage X)

include h in
/-- The dévissage theorem for two abelian categories exactly equivalent to `B` and `A`. -/
private theorem weakEquivalence_nerveMap_qMap_of_abelian {A₁ B₁ : Type w} [SmallCategory A₁]
    [SmallCategory B₁] [Abelian A₁] [Abelian B₁] {E : ExactStructure A₁} {E' : ExactStructure B₁}
    (e' : ExactEquiv (abelian B) E') (e : ExactEquiv (abelian A) E) :
    WeakEquivalence (nerveMap (e'.qMap e hF)) := by
  obtain rfl := e.eq_abelian
  obtain rfl := e'.eq_abelian
  rw [ExactEquiv.qMap]
  refine QConstruction.weakEquivalence_nerveMap_map_of_hasFiniteFlag _ fun X ↦ ?_
  rw [Functor.essImage_comp_of_essSurj]
  refine ObjectProperty.prop_of_iso _ (e.equiv.counitIso.app X)
    ((h (e.equiv.inverse.obj X)).map e.isConflationExact ?_)
  rintro _ ⟨Y, ⟨i⟩⟩
  exact ⟨Y, ⟨e.equiv.functor.mapIso i⟩⟩

include h in
/-- **Dévissage for small exact models.** Let `F : B ⥤ A` be a fully faithful exact functor between
abelian categories such that every object of `A` has a finite filtration with factors in the
essential image of `F`. Then `F`, transported to small exact models of `B` and `A`, induces a weak
equivalence of nerves of Q-constructions. -/
theorem weakEquivalence_nerveMap_qMap_of_hasFiniteFlag (M' : SmallExactModel.{w} (abelian B))
    (M : SmallExactModel.{w} (abelian A)) :
    WeakEquivalence (nerveMap (M'.exactEquiv.qMap M.exactEquiv hF)) :=
  -- The models are abelian, since they are equivalent to abelian categories.
  have : HasFiniteBiproducts M.carrier := hasFiniteBiproducts_of_hasBinaryBiproducts
  have : HasFiniteBiproducts M'.carrier := hasFiniteBiproducts_of_hasBinaryBiproducts
  let : Abelian M.carrier := abelianOfEquivalence M.exactEquiv.equiv.inverse
  let : Abelian M'.carrier := abelianOfEquivalence M'.exactEquiv.equiv.inverse
  weakEquivalence_nerveMap_qMap_of_abelian hF h M'.exactEquiv M.exactEquiv

variable [EssentiallySmall.{w} A] [EssentiallySmall.{w} B]

/-- **Quillen's dévissage theorem** for essentially small abelian categories: a fully faithful exact
functor `F : B ⥤ A`, such that every object of `A` has a finite filtration with factors in the
essential image of `F`, induces a homotopy equivalence `BQ(B) → BQ(A)`. -/
noncomputable def smallDevissageHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (abelian B).smallClassifyingSpaceQ.{w}
      (abelian A).smallClassifyingSpaceQ.{w} :=
  have := weakEquivalence_nerveMap_qMap_of_hasFiniteFlag.{w} hF h (.ofEssentiallySmall _)
    (.ofEssentiallySmall _)
  toTopHomotopyEquivOfWeakEquivalence (nerveMap
    ((SmallExactModel.ofEssentiallySmall.{w} (abelian B)).exactEquiv.qMap
      (SmallExactModel.ofEssentiallySmall.{w} (abelian A)).exactEquiv hF))

/-- The homotopy equivalence of the dévissage theorem is the map induced by `F`. -/
@[simp]
theorem smallDevissageHomotopyEquiv_toFun :
    (smallDevissageHomotopyEquiv.{w} hF h).toFun =
      ((SmallExactModel.ofEssentiallySmall.{w} (abelian B)).exactEquiv.qMap
        (SmallExactModel.ofEssentiallySmall.{w} (abelian A)).exactEquiv
          hF).classifyingSpaceMap.hom := by
  rw [smallDevissageHomotopyEquiv, toTopHomotopyEquivOfWeakEquivalence_toFun]

namespace SmallKGroup

include h in
/-- **Dévissage for K-groups**, for essentially small abelian categories. Let `F : B ⥤ A` be a fully
faithful exact functor. If every object of `A` has a finite filtration with factors in the essential
image of `F`, then `K_n(B) → K_n(A)` is bijective. -/
theorem map_bijective_of_hasFiniteFlag (n : ℕ) : Function.Bijective (map.{w} hF n) := by
  have hw := weakEquivalence_nerveMap_qMap_of_hasFiniteFlag.{w} hF h (.ofEssentiallySmall _)
    (.ofEssentiallySmall _)
  rw [ExactEquiv.qMap] at hw
  rw [map_def, ExactEquiv.kGroupMap_def, KGroup.map_def]
  exact Functor.classifyingSpaceHomotopyGroupHom_bijective_of_isWeakHomotopyEquivalence
    ((weakEquivalence_iff _).1 hw) _

/-- **The dévissage isomorphism** `K_n(B) ≃* K_n(A)` for essentially small abelian categories,
induced by a fully faithful exact functor `F : B ⥤ A`, when every object of `A` has a finite
filtration with factors in the essential image of `F`. -/
noncomputable def devissageEquiv (n : ℕ) :
    (abelian B).SmallKGroup.{w} n ≃* (abelian A).SmallKGroup.{w} n :=
  .ofBijective (map hF n) (map_bijective_of_hasFiniteFlag hF h n)

/-- The dévissage isomorphism is the map of K-groups induced by `F`. -/
@[simp]
theorem devissageEquiv_apply (n : ℕ) (x : (abelian B).SmallKGroup.{w} n) :
    devissageEquiv hF h n x = map hF n x :=
  (rfl)

/-- The inverse of the dévissage isomorphism undoes the map of K-groups induced by `F`. -/
@[simp]
theorem devissageEquiv_symm_map (n : ℕ) (x : (abelian B).SmallKGroup.{w} n) :
    (devissageEquiv hF h n).symm (map hF n x) = x :=
  (MulEquiv.symm_apply_eq _).2 (devissageEquiv_apply hF h n x).symm

end SmallKGroup

end Model

namespace SmallKGroup

section FullSubcategory

variable (Q : ObjectProperty A) [Q.ContainsZero] [Q.IsClosedUnderKernels]
  [Q.IsClosedUnderCokernels] [Q.IsClosedUnderFiniteProducts]

/-- Dévissage for a full subcategory: if `Q` contains zero and is closed under kernels, cokernels
and finite products, and every object of `A` has a finite filtration with factors in `Q`, then the
inclusion of the abelian category of objects with `Q` induces bijections of K-groups. -/
theorem map_ι_bijective_of_hasFiniteFlag [EssentiallySmall.{w} A]
    (h : ∀ X, (abelian A).hasFiniteFlag Q X) (n : ℕ) :
    Function.Bijective (map.{w} (isConflationExact_abelian Q.ι) n) :=
  map_bijective_of_hasFiniteFlag _ (by rwa [Q.essImage_ι, Q.isoClosure_eq_self]) n

variable (F) [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Full] [F.Faithful]
  [EssentiallySmall.{w} B] [EssentiallySmall.{w} Q.FullSubcategory] (hF : ∀ Y, Q (F.obj Y))
  (hQ : ∀ X, Q X → (abelian A).hasFiniteFlag F.essImage X)

include hQ in
/-- **Dévissage for the K-groups of a full subcategory.** Let `F : B ⥤ A` be a fully faithful exact
functor. Let `Q` be closed under kernels, cokernels and finite products, contain the values of `F`,
and consist of objects with a finite filtration with factors in the essential image of `F`. Then `F`
induces bijections from the K-groups of `B` to those of the abelian category of objects with `Q`. -/
theorem map_lift_bijective_of_hasFiniteFlag (n : ℕ) :
    Function.Bijective (map.{w} (isConflationExact_abelian (Q.lift F hF)) n) :=
  map_bijective_of_hasFiniteFlag _ (fun X ↦ by
    rw [Q.essImage_lift]
    exact hasFiniteFlag_inverseImage_ι (fun _ ⟨Y, ⟨e⟩⟩ ↦ Q.prop_of_iso e (hF Y))
      (hQ _ X.property)) n

/-- **The dévissage isomorphism of a full subcategory.** Let `F : B ⥤ A` be a fully faithful exact
functor. Let `Q` be closed under kernels, cokernels and finite products, contain the values of `F`,
and consist of objects with a finite filtration with factors in the essential image of `F`. Then `F`
induces isomorphisms from the K-groups of `B` to those of the abelian category of objects with
`Q`. -/
noncomputable def devissageEquivFullSubcategory (n : ℕ) :
    (abelian B).SmallKGroup.{w} n ≃* (abelian Q.FullSubcategory).SmallKGroup.{w} n :=
  .ofBijective _ (map_lift_bijective_of_hasFiniteFlag F Q hF hQ n)

/-- The dévissage isomorphism of a full subcategory is the map of K-groups induced by `F`. -/
@[simp]
theorem devissageEquivFullSubcategory_apply (n : ℕ) (x : (abelian B).SmallKGroup.{w} n) :
    devissageEquivFullSubcategory F Q hF hQ n x =
      map (isConflationExact_abelian (Q.lift F hF)) n x :=
  (rfl)

/-- The inverse of the dévissage isomorphism of a full subcategory undoes the map of K-groups
induced by `F`. -/
@[simp]
theorem devissageEquivFullSubcategory_symm_map (n : ℕ) (x : (abelian B).SmallKGroup.{w} n) :
    (devissageEquivFullSubcategory F Q hF hQ n).symm
      (map (isConflationExact_abelian (Q.lift F hF)) n x) = x :=
  (MulEquiv.symm_apply_eq _).2 (devissageEquivFullSubcategory_apply F Q hF hQ n x).symm

end FullSubcategory

end SmallKGroup

end SmallKGroup

end TauCeti.ExactStructure
