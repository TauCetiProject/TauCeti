/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Grading.Character
public import TauCeti.CategoryTheory.Monoidal.Grading.Groupoid.Character
public import TauCeti.CategoryTheory.Monoidal.Grading.MonoidalAut

/-!
# Monoidal automorphisms and universal grading characters

Let `C` be a finite semisimple linear monoidal category over a field `k`, with bilinear tensor
product, in which every endomorphism of a simple object is a scalar. Then the monoidal natural
automorphisms of the identity are exactly the characters of the universal grading group. The
condition on simple objects holds if `k` is algebraically closed and their endomorphism spaces are
finite-dimensional (`TauCeti.bijective_algebraMap_end_of_simple`).

The maps `monoidalAutCharacter` (extracting the scalar on each simple object) and
`characterMonoidalAut` (extending those scalars to all objects) are inverse group
homomorphisms. We package them as `monoidalAutCharacterEquiv`. Neither rigidity, simplicity of
the tensor unit, finiteness of the set of simple classes, nor characteristic zero is needed for this
identification.

If the tensor unit is not simple, the natural source of characters is the universal grading groupoid
`TauCeti.UniversalGradingGroupoid C`. Its functors to a commutative group are the characters of the
universal grading group (`TauCeti.UniversalGradingGroupoid.functorEquiv`), so the monoidal
automorphisms of the identity are also the functors from the groupoid to `kˣ`, regarded as a
groupoid with one object (`TauCeti.monoidalAutFunctorEquiv`). The value of the functor on the degree
of a simple object is the scalar by which the automorphism acts on it.

## Main declarations

* `TauCeti.monoidalAutCharacterEquiv`: the group of monoidal automorphisms of the identity is the
  group of characters of the universal grading group;
* `TauCeti.monoidalAutFunctorEquiv`: it is the group of functors from the universal grading groupoid
  to `kˣ`, with values described by `TauCeti.monoidalAutFunctorEquiv_map` on all morphisms, and by
  `TauCeti.monoidalAutFunctorEquiv_map_toHom_smul_id` and
  `TauCeti.monoidalAutFunctorEquiv_symm_app_of_simple` on simple objects;
* `TauCeti.monoidalAutCharacter_vertexGroupEquiv`: for a simple unit, the functor and the character
  agree under the identification of the vertex group with the universal grading group.

## References

* V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories I*,
  Selecta Math. **16** (2010), §2.3
* D. Penneys, *Unitary dual functors for unitary multitensor categories*,
  [arXiv:1808.00323](https://arxiv.org/abs/1808.00323), Lemma 3.19 (p. 14), for the groupoid
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §4.14
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti

variable {k : Type*} [Field k]
  {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C]
  (hS : ∀ (X : C) [Simple X], Function.Surjective (algebraMap k (End X)))

/-- Extracting the character of the automorphism extended from a character recovers that
character. -/
@[simp]
theorem monoidalAutCharacter_characterMonoidalAut (χ : universalGradingGroup C →* kˣ) :
    monoidalAutCharacter hS (characterMonoidalAut k χ) = χ := by
  apply universalGradingGroup.hom_ext
  intro S
  rw [← SimpleClasses.classOf_repr S, monoidalAutCharacter_degree_eq_iff,
    characterMonoidalAut_app_of_simple]

/-- Extending the character extracted from an automorphism recovers that automorphism. -/
@[simp]
theorem characterMonoidalAut_monoidalAutCharacter (a : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    characterMonoidalAut k (monoidalAutCharacter hS a) = a := by
  apply monoidalAutCharacter_injective hS
  simp only [monoidalAutCharacter_characterMonoidalAut]

/-- Monoidal natural automorphisms of the identity are the characters of the universal grading
group, as groups. The forward map extracts the scalar on each simple object; the inverse
extends a character to every object using finite semisimplicity. -/
def monoidalAutCharacterEquiv :
    Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* (universalGradingGroup C →* kˣ) :=
  { monoidalAutCharacter hS with
    invFun := characterMonoidalAut k
    left_inv := characterMonoidalAut_monoidalAutCharacter hS
    right_inv := monoidalAutCharacter_characterMonoidalAut hS }

/-- The classification sends an automorphism to its character on simple degrees. -/
@[simp]
theorem monoidalAutCharacterEquiv_apply (a : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    monoidalAutCharacterEquiv hS a = monoidalAutCharacter hS a :=
  (rfl)

/-- The inverse classification extends a character to a monoidal automorphism. -/
@[simp]
theorem monoidalAutCharacterEquiv_symm_apply (χ : universalGradingGroup C →* kˣ) :
    (monoidalAutCharacterEquiv hS).symm χ = characterMonoidalAut k χ :=
  (rfl)

/-! ### Functors from the universal grading groupoid -/

/-- **Monoidal automorphisms of the identity are functors from the universal grading groupoid.** Let
`C` be a finite semisimple `k`-linear monoidal category over a field `k`, with `k`-bilinear tensor
product, in which every endomorphism of a simple object is a scalar. The group of monoidal natural
automorphisms of the identity functor of `C` is the group of functors from the universal grading
groupoid to `kˣ`, as a category with one object, under pointwise multiplication. -/
def monoidalAutFunctorEquiv :
    Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* (UniversalGradingGroupoid C ⥤ SingleObj kˣ) :=
  (monoidalAutCharacterEquiv hS).trans (UniversalGradingGroupoid.functorEquiv
    (IsFiniteSemisimpleCategory.isSemisimpleObject (𝟙_ C))).symm

/-- The character defined by the functor of an automorphism is the character of the automorphism. -/
@[simp]
theorem functorEquiv_monoidalAutFunctorEquiv (a : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    UniversalGradingGroupoid.functorEquiv (IsFiniteSemisimpleCategory.isSemisimpleObject (𝟙_ C))
      (monoidalAutFunctorEquiv hS a) = monoidalAutCharacter hS a := by
  simp [monoidalAutFunctorEquiv]

/-- The automorphism defined by a functor is the one given by the character of the functor. -/
@[simp]
theorem monoidalAutFunctorEquiv_symm_apply (F : UniversalGradingGroupoid C ⥤ SingleObj kˣ) :
    (monoidalAutFunctorEquiv hS).symm F = characterMonoidalAut k
      (UniversalGradingGroupoid.functorEquiv
        (IsFiniteSemisimpleCategory.isSemisimpleObject (𝟙_ C)) F) := by
  simp [monoidalAutFunctorEquiv]

/-- The value of the functor of an automorphism `a` at a morphism `g` is the value of the character
of `a` at the element of the universal grading group defined by `g`. -/
@[simp]
theorem monoidalAutFunctorEquiv_map (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    {x y : UniversalGradingGroupoid C} (g : x ⟶ y) :
    (monoidalAutFunctorEquiv hS a).map g =
      monoidalAutCharacter hS a (UniversalGradingGroupoid.toGroup g) := by
  rw [← functorEquiv_monoidalAutFunctorEquiv hS a, UniversalGradingGroupoid.functorEquiv_toGroup]

/-- The value of the functor of an automorphism on the generator of the class of a simple object
`X` is the scalar by which the automorphism acts on `X`. -/
theorem monoidalAutFunctorEquiv_map_toHom_smul_id (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (X : C) [Simple X] :
    (Units.val (α := k) ((monoidalAutFunctorEquiv hS a).map
      ((UniversalGradingGroupoid.of C).map ((SimpleClasses.classOf X).toHom
        (IsFiniteSemisimpleCategory.isSemisimpleObject (𝟙_ C)))))) • 𝟙 X =
      (LaxMonoidalFunctor.forgetAut (𝟭 C) a).asIso.hom.app X := by
  rw [monoidalAutFunctorEquiv_map, UniversalGradingGroupoid.toGroup_of_map,
    SimpleClasses.toHom_coe, monoidalAutCharacter_degree_smul_id]

/-- The automorphism defined by a functor `F` acts on a simple object `X` as multiplication by the
value of `F` on the generator of the class of `X`. -/
theorem monoidalAutFunctorEquiv_symm_app_of_simple
    (F : UniversalGradingGroupoid C ⥤ SingleObj kˣ) (X : C) [Simple X] :
    (LaxMonoidalFunctor.forgetAut (𝟭 C) ((monoidalAutFunctorEquiv hS).symm F)).asIso.hom.app X =
      (Units.val (α := k) (F.map ((UniversalGradingGroupoid.of C).map
        ((SimpleClasses.classOf X).toHom
          (IsFiniteSemisimpleCategory.isSemisimpleObject (𝟙_ C)))))) • 𝟙 X := by
  rw [← monoidalAutFunctorEquiv_map_toHom_smul_id hS, MulEquiv.apply_symm_apply]

/-- If the tensor unit is simple, the character of an automorphism is its functor on the vertex
group, under the identification of the vertex group with the universal grading group. -/
theorem monoidalAutCharacter_vertexGroupEquiv [Simple (𝟙_ C)]
    (a : Aut (LaxMonoidalFunctor.of (𝟭 C))) (E : UnitConstituent C)
    (g : (UniversalGradingGroupoid.of C).obj E ⟶ (UniversalGradingGroupoid.of C).obj E) :
    monoidalAutCharacter hS a (UniversalGradingGroupoid.vertexGroupEquiv E g) =
      (monoidalAutFunctorEquiv hS a).map g := by
  rw [UniversalGradingGroupoid.vertexGroupEquiv_apply, monoidalAutFunctorEquiv_map]

end TauCeti
