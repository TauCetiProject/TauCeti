/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Grading.Groupoid
public import TauCeti.CategoryTheory.SingleObj.FunctorGroup

/-!
# Characters of the universal grading groupoid

Let `C` be a preadditive monoidal category with kernels, whose tensor unit is semisimple and whose
tensor product is additive in each variable. Let `A` be a commutative group. A functor from the
universal grading groupoid of `C` to `A`, regarded as a groupoid with one object, assigns an element
of `A` to each simple class, multiplicatively along tensor constituents. So does a homomorphism from
the universal grading group of `C` to `A`. Hence the two groups are isomorphic
(`TauCeti.UniversalGradingGroupoid.functorEquiv`), also if the tensor unit is not simple.

A morphism `g` of the groupoid defines an element
`TauCeti.UniversalGradingGroupoid.toGroup g` of the universal grading group. The value of a functor
at `g` is the value of its homomorphism at this element
(`TauCeti.UniversalGradingGroupoid.functorEquiv_toGroup`).

If the tensor unit is simple, the vertex group of the groupoid is the universal grading group, and
the isomorphism is restriction to the vertex group
(`TauCeti.UniversalGradingGroupoid.functorEquiv_vertexGroupEquiv`).

## References

* D. Penneys, *Unitary dual functors for unitary multitensor categories*,
  [arXiv:1808.00323](https://arxiv.org/abs/1808.00323), §3.3, for the group of functors from a
  groupoid to a commutative group
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u w

namespace TauCeti.UniversalGradingGroupoid

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {A : Type w} [CommGroup A]

/-- The functor defined by a homomorphism from the universal grading group. The inverse cancels the
one in `TauCeti.UniversalGradingGroupoid.toSingleObj`. -/
private def ofCharacter (χ : universalGradingGroup C →* A) :
    UniversalGradingGroupoid C ⥤ SingleObj A :=
  toSingleObj C ⋙ SingleObj.mapHom _ _ χ⁻¹

private theorem ofCharacter_map (χ : universalGradingGroup C →* A)
    {x y : UniversalGradingGroupoid C} (g : x ⟶ y) : (ofCharacter χ).map g = χ (toGroup g) := by
  have h (a : universalGradingGroup C) : χ⁻¹ a = χ a⁻¹ := by simp
  rw [toGroup_eq_inv, ofCharacter, Functor.comp_map, SingleObj.mapHom_apply_map]
  exact h _

private theorem ofCharacter_map_of_map (χ : universalGradingGroup C →* A)
    {E F : UnitConstituent C} (S : E ⟶ F) :
    (ofCharacter χ).map ((of C).map S) = χ (universalGradingGroup.degree S.val) := by
  rw [ofCharacter_map, toGroup_of_map]

variable [HasKernels C] [MonoidalPreadditive C]

/-- The homomorphism from the universal grading group defined by a functor. -/
private def toCharacter (h1 : IsSemisimpleObject (𝟙_ C))
    (F : UniversalGradingGroupoid C ⥤ SingleObj A) : universalGradingGroup C →* A :=
  universalGradingGroup.liftEquiv ⟨fun S ↦ F.map ((of C).map (S.toHom h1)), fun S T U f hf ↦ by
    obtain ⟨_, _, _, h⟩ := (GroupoidGrading.universal h1).exists_degree_eq S T U f hf
    have h' := congrArg F.map h
    refine Eq.trans ?_ (mul_comm (G := A) _ _)
    simpa [eqToHom_map, SingleObj.comp_as_mul] using h'⟩

private theorem toCharacter_degree (h1 : IsSemisimpleObject (𝟙_ C))
    (F : UniversalGradingGroupoid C ⥤ SingleObj A) {E K : UnitConstituent C} (S : E ⟶ K) :
    toCharacter h1 F (universalGradingGroup.degree S.val) = F.map ((of C).map S) := by
  obtain ⟨S, hl, hr⟩ := S
  obtain rfl := hl.leftUnit_eq h1
  obtain rfl := hr.rightUnit_eq h1
  have h : S.toHom h1 = ⟨S, hl, hr⟩ := Subtype.ext (SimpleClasses.toHom_coe h1 S)
  rw [← h]
  simp [toCharacter]

/-- **Characters of the universal grading groupoid.** Let `C` be a preadditive monoidal category
with kernels, semisimple tensor unit and additive tensor product, and let `A` be a commutative
group. The functors from the universal grading groupoid to `A`, as a category with one object, are
the homomorphisms from the universal grading group to `A`. The tensor unit need not be simple. -/
def functorEquiv (h1 : IsSemisimpleObject (𝟙_ C)) :
    (UniversalGradingGroupoid C ⥤ SingleObj A) ≃* (universalGradingGroup C →* A) where
  toFun := toCharacter h1
  invFun := ofCharacter
  left_inv F := by
    refine functor_ext (fun _ ↦ Subsingleton.elim _ _) fun S ↦ ?_
    rw [ofCharacter_map_of_map, toCharacter_degree]
    exact (SingleObj.eqToHom_comp_comp_eqToHom _ (F.map _) _).symm
  right_inv χ := universalGradingGroup.hom_ext fun S ↦ by
    have h := (toCharacter_degree h1 _ (S.toHom h1)).trans (ofCharacter_map_of_map χ _)
    rwa [SimpleClasses.toHom_coe] at h
  map_mul' F G := universalGradingGroup.hom_ext fun S ↦ by
    have h (H : UniversalGradingGroupoid C ⥤ SingleObj A) := toCharacter_degree h1 H (S.toHom h1)
    simp only [SimpleClasses.toHom_coe] at h
    rw [mul_apply, h, h, h, SingleObj.mul_map]

/-- The homomorphism defined by a functor sends the degree of a simple class to the value of the
functor on the corresponding generator. -/
@[simp]
theorem functorEquiv_degree (h1 : IsSemisimpleObject (𝟙_ C))
    (F : UniversalGradingGroupoid C ⥤ SingleObj A) {E K : UnitConstituent C} (S : E ⟶ K) :
    functorEquiv h1 F (universalGradingGroup.degree S.val) = F.map ((of C).map S) :=
  toCharacter_degree h1 F S

/-- The functor defined by a homomorphism `χ` is the functor to the universal grading group followed
by the inverse of `χ`. The inverse of `χ` cancels the one in
`TauCeti.UniversalGradingGroupoid.toSingleObj`. -/
theorem functorEquiv_symm_apply (h1 : IsSemisimpleObject (𝟙_ C))
    (χ : universalGradingGroup C →* A) :
    (functorEquiv h1).symm χ = toSingleObj C ⋙ SingleObj.mapHom _ _ χ⁻¹ := (rfl)

/-- The value of the functor defined by a homomorphism `χ` at a morphism `g` is the value of `χ` at
the element of the universal grading group defined by `g`. -/
@[simp]
theorem functorEquiv_symm_map (h1 : IsSemisimpleObject (𝟙_ C))
    (χ : universalGradingGroup C →* A) {x y : UniversalGradingGroupoid C} (g : x ⟶ y) :
    ((functorEquiv h1).symm χ).map g = χ (toGroup g) :=
  ofCharacter_map χ g

/-- The value of a functor `F` at a morphism `g` is the value of the homomorphism defined by `F` at
the element of the universal grading group defined by `g`. -/
@[simp]
theorem functorEquiv_toGroup (h1 : IsSemisimpleObject (𝟙_ C))
    (F : UniversalGradingGroupoid C ⥤ SingleObj A) {x y : UniversalGradingGroupoid C}
    (g : x ⟶ y) : functorEquiv h1 F (toGroup g) = F.map g := by
  rw [← functorEquiv_symm_map h1, MulEquiv.symm_apply_apply]

/-- If the tensor unit is simple, the homomorphism defined by a functor `F` is the restriction of
`F` to the vertex group, under the identification of the vertex group with the universal grading
group. -/
theorem functorEquiv_vertexGroupEquiv [Simple (𝟙_ C)]
    (F : UniversalGradingGroupoid C ⥤ SingleObj A) (E : UnitConstituent C)
    (g : (of C).obj E ⟶ (of C).obj E) :
    functorEquiv (.of_simple _) F (vertexGroupEquiv E g) = F.map g := by
  rw [vertexGroupEquiv_apply, functorEquiv_toGroup]

end TauCeti.UniversalGradingGroupoid
