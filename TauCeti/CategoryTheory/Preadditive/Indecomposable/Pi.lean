/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Indecomposable.Skeleton
public import TauCeti.CategoryTheory.Preadditive.Pi
import TauCeti.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Indecomposables in an indexed product

Suppose the factors have zero morphisms, binary biproducts and zero objects. A family is
indecomposable exactly when it is indecomposable at one index and zero everywhere else.
Thus the isomorphism classes of indecomposables in the product form the disjoint union
of the corresponding classes of the factors, even for an infinite index type.
The inverse sends a representative to its extension by zero using `Pi.single`.

We use `CategoryTheory.Pi.nonempty_iso_biprod_iff` to test decompositions pointwise.
Only the forward implication needs zero objects to split off one component.
-/

public section

open CategoryTheory.Limits ZeroObject

universe w v u

namespace CategoryTheory.Pi

variable {ι : Type w} {C : ι → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, HasZeroMorphisms (C i)] [∀ i, HasBinaryBiproducts (C i)]

/-- An indecomposable object at one index, with all other entries zero, gives an
indecomposable family. -/
theorem indecomposable_of_isZero_of_ne {X : ∀ i, C i} {i : ι}
    (hi : Indecomposable (X i)) (h : ∀ j, j ≠ i → IsZero (X j)) :
    Indecomposable X := by
  classical
  refine ⟨fun hX ↦ hi.1 ((eval C i).map_isZero hX), fun Y Z e ↦ ?_⟩
  have he := (nonempty_iso_biprod_iff X Y Z).mp ⟨e⟩
  have hz (j : ι) (hj : j ≠ i) : IsZero (Y j) ∧ IsZero (Z j) :=
    (biprod_isZero_iff _ _).mp ((h j hj).of_iso (he j).some.symm)
  rcases hi.2 _ _ (he i).some with hY | hZ
  · exact Or.inl <| IsZero.pi fun j ↦ if hj : j = i then hj.symm ▸ hY else (hz j hj).1
  · exact Or.inr <| IsZero.pi fun j ↦ if hj : j = i then hj.symm ▸ hZ else (hz j hj).2

variable [∀ i, HasZeroObject (C i)]

/-- Extending an indecomposable object by zero gives an indecomposable family. -/
theorem indecomposable_single [DecidableEq ι] {i : ι} {X : C i} (hX : Indecomposable X) :
    Indecomposable (Pi.single (M := C) i X) := by
  refine indecomposable_of_isZero_of_ne (i := i) ?_ fun j hj ↦ ?_
  · simpa only [Pi.single_eq_same] using hX
  · rw [Pi.single_eq_of_ne hj]
    exact isZero_zero _

/-- Indecomposability in a product is concentrated at one index. -/
theorem indecomposable_iff (X : ∀ i, C i) :
    Indecomposable X ↔ ∃ i, Indecomposable (X i) ∧ ∀ j, j ≠ i → IsZero (X j) := by
  classical
  refine ⟨fun hX ↦ ?_, fun ⟨_, hi, h⟩ ↦ indecomposable_of_isZero_of_ne hi h⟩
  obtain ⟨i, hi⟩ := not_forall.mp (mt IsZero.pi hX.1)
  -- A summand at i extends by zero, leaving the other entries in its complement.
  have split (A B : C i) (e : X i ≅ A ⊞ B) :
      IsZero A ∨ ∀ j, IsZero (Function.update X i B j) := by
    let Y := Pi.single (M := C) i A
    have d : Nonempty (X ≅ Y ⊞ Function.update X i B) := by
      apply (nonempty_iso_biprod_iff ..).mpr
      intro j
      by_cases hj : j = i
      · subst j
        simpa only [Y, Pi.single_eq_same, Function.update_self] using Nonempty.intro e
      · simp only [Y, Pi.single_eq_of_ne hj, Function.update_of_ne hj]
        exact ⟨isoZeroBiprod (isZero_zero _)⟩
    exact (hX.2 _ _ d.some).imp (fun h ↦ by
      simpa only [eval_obj, Y, Pi.single_eq_same] using (eval C i).map_isZero h)
      (fun h j ↦ (eval C j).map_isZero h)
  refine ⟨i, ⟨hi, fun A B e ↦ (split A B e).imp_right fun h ↦ ?_⟩, fun j hj ↦ ?_⟩
  · simpa only [Function.update_self] using h i
  · have h := (split (X i) 0 (isoBiprodZero (isZero_zero _))).resolve_left hi
    simpa only [Function.update_of_ne hj] using h j

private noncomputable def componentClass
    (x : Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := ∀ i, C i)))) :
    Σ i, Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := C i))) :=
  let X := (fromSkeleton _).obj x
  let h := (indecomposable_iff X.obj).mp X.property
  ⟨h.choose, toSkeleton ⟨X.obj h.choose, h.choose_spec.1⟩⟩

private theorem componentClass_toSkeleton {X : ∀ i, C i} (hX : Indecomposable X)
    {i : ι} (hi : Indecomposable (X i)) :
    componentClass (C := C) (toSkeleton ⟨X, hX⟩) = ⟨i, toSkeleton ⟨X i, hi⟩⟩ := by
  let P : ObjectProperty (∀ i, C i) := Indecomposable
  let A : P.FullSubcategory := ⟨X, hX⟩
  let Y := (fromSkeleton _).obj (toSkeleton A)
  let e : Y.obj ≅ X := P.ι.mapIso (fromSkeletonToSkeletonIso A)
  let h := (indecomposable_iff Y.obj).mp Y.property
  have he : h.choose = i := by
    by_contra hn
    exact hi.1 ((h.choose_spec.2 i (Ne.symm hn)).of_iso (isoApp e i).symm)
  suffices ∀ (j : ι) (hj : Indecomposable (Y.obj j)), j = i →
      (⟨j, toSkeleton ⟨Y.obj j, hj⟩⟩ : Σ j, Skeleton
        (ObjectProperty.FullSubcategory (Indecomposable (C := C j)))) =
          ⟨i, toSkeleton ⟨X i, hi⟩⟩ from this _ h.choose_spec.1 he
  rintro _ _ rfl
  exact congrArg (Sigma.mk _) (congr_toSkeleton_of_iso (ObjectProperty.isoMk _ (isoApp e _)))

private theorem componentClass_injective :
    Function.Injective (componentClass (C := C)) := by
  intro x y
  obtain ⟨⟨X, hX⟩, rfl⟩ : ∃ X, toSkeleton X = x := ⟨_, toSkeleton_fromSkeleton_obj x⟩
  obtain ⟨⟨Y, hY⟩, rfl⟩ : ∃ Y, toSkeleton Y = y := ⟨_, toSkeleton_fromSkeleton_obj y⟩
  obtain ⟨i, hi, hXi⟩ := (indecomposable_iff X).mp hX
  obtain ⟨j, hj, hYj⟩ := (indecomposable_iff Y).mp hY
  rw [componentClass_toSkeleton hX hi, componentClass_toSkeleton hY hj]
  intro h
  obtain rfl := (Sigma.mk.inj h).1
  let e := Skeleton.isoOfEq (eq_of_heq (Sigma.mk.inj h).2)
  apply congr_toSkeleton_of_iso
  apply ObjectProperty.isoMk
  apply isoMk
  intro j
  by_cases hj : j = i
  · subst j
    exact (ObjectProperty.ι _).mapIso e
  · exact (hXi j hj).iso (hYj j hj)

private theorem componentClass_single [DecidableEq ι] {i : ι} {X : C i}
    (hX : Indecomposable X) :
    componentClass (C := C) (toSkeleton ⟨Pi.single i X, indecomposable_single hX⟩) =
      ⟨i, toSkeleton ⟨X, hX⟩⟩ := by
  have he : Pi.single (M := C) i X i = X := Pi.single_eq_same i X
  have hi : Indecomposable (Pi.single (M := C) i X i) := he.symm ▸ hX
  rw [componentClass_toSkeleton (indecomposable_single hX) hi]
  exact congrArg (Sigma.mk i) (congr_toSkeleton_of_iso (ObjectProperty.isoMk _ (eqToIso he)))

variable (C)

/-- Isomorphism classes of indecomposable families are indexed by a factor and
an indecomposable class in that factor. -/
noncomputable def indecomposableSkeletonEquivSigma :
    Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := ∀ i, C i))) ≃
      Σ i, Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := C i))) := by
  classical
  refine Equiv.ofBijective componentClass ⟨componentClass_injective, ?_⟩
  rintro ⟨i, c⟩
  obtain ⟨⟨X, hX⟩, rfl⟩ : ∃ X, toSkeleton X = c := ⟨_, toSkeleton_fromSkeleton_obj c⟩
  exact ⟨_, componentClass_single hX⟩

/-- The bijection reads the class in any specified indecomposable component. -/
theorem indecomposableSkeletonEquivSigma_toSkeleton {X : ∀ i, C i} (hX : Indecomposable X)
    {i : ι} (hi : Indecomposable (X i)) :
    indecomposableSkeletonEquivSigma C (toSkeleton ⟨X, hX⟩) = ⟨i, toSkeleton ⟨X i, hi⟩⟩ :=
  componentClass_toSkeleton hX hi

/-- The inverse sends a representative in one factor to its extension by zero. -/
@[simp]
theorem indecomposableSkeletonEquivSigma_symm_toSkeleton [DecidableEq ι]
    {i : ι} {X : C i} (hX : Indecomposable X) :
    (indecomposableSkeletonEquivSigma C).symm ⟨i, toSkeleton ⟨X, hX⟩⟩ =
      toSkeleton ⟨Pi.single i X, indecomposable_single hX⟩ := by
  rw [Equiv.symm_apply_eq]
  exact (componentClass_single hX).symm

end CategoryTheory.Pi
