/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Localization
public import TauCeti.CategoryTheory.GrothendieckGroup.BoundedHomotopy.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated.Heart
public import TauCeti.CategoryTheory.Triangulated.TStructure.Bounded
public import TauCeti.Algebra.BigOperators.AlternatingSum
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Abelian K₀ and the bounded derived category

For an essentially small abelian category `A` whose bounded derived category is essentially small,
this file proves that the canonical additive homomorphism

```text
K₀(A) ⟶ K₀(Dᵇ(A)),
```

sending `[X]` to the class of the complex with `X` in degree zero, is an isomorphism. A short exact
sequence in `A` gives a distinguished triangle between the corresponding degree-zero complexes, so
the map is well defined.

The inverse sends the class of a bounded complex `X` to the alternating sum `∑ n, (-1)ⁿ [Hⁿ X]` of
its cohomology classes. Consequently, the comparison identifies a bounded complex in triangulated
`K₀` with the alternating sum of its cohomology objects placed in degree zero.

## Main definitions

* `TauCeti.AbelianK0.toBoundedDerivedK0` is induced by the degree-zero embedding into the bounded
  derived category.
* `TauCeti.AbelianK0.boundedDerivedK0Equiv`: the isomorphism between abelian `K₀` and triangulated
  `K₀` of the bounded derived category.

## Main results

* `TauCeti.TriangulatedK0.of_singleFunctor_shortExact` is the triangulated `K₀` relation between
  the degree-zero objects of a short exact sequence.
* `TauCeti.AbelianK0.sum_negOnePow_of_homology_of_distTriang`: the alternating class of the
  cohomology is additive on distinguished triangles of the derived category.
* `TauCeti.AbelianK0.boundedDerivedK0Equiv_symm_of`: the inverse comparison is the alternating
  class of the cohomology.
* `TauCeti.AbelianK0.boundedDerivedK0Equiv_symm_of_Qh_quotient`: on a bounded complex, the inverse
  comparison is also the alternating class of the terms.
* `TauCeti.TriangulatedK0.of_eq_sum_homology`: in triangulated `K₀` of the bounded derived
  category, the class of a bounded complex is the alternating sum of the classes of its cohomology
  objects placed in degree zero.
* `TauCeti.AbelianK0.heartK0Equiv_symm_boundedDerivedK0Equiv_of`: the comparison agrees with
  `CategoryTheory.Triangulated.TStructure.heartK0Equiv` for the heart of the t-structure of the
  bounded derived category, under the inclusion of `A` into that heart in degree zero.

## Mathlib infrastructure

The degree-zero embedding `DerivedCategory.singleFunctor`, the distinguished triangle
`ShortComplex.ShortExact.singleTriangle`, the homological functor `homologyFunctor A 0` with its
shift sequence (`DerivedCategory.shift_homologyFunctor`) and the representation of bounded objects
by bounded complexes `DerivedCategory.exists_iso_Q_obj_of_isGE_of_isLE` are from Mathlib's
derived-category API. The
latter is used through the essential surjectivity of the localization functor
`TauCeti.DerivedCategory.Bounded.Qh` from the bounded homotopy category.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II,
  Exercise 9.15, for the comparison between the Grothendieck group of an abelian category and that
  of its bounded derived category.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open _root_.DerivedCategory (homologyFunctor)

universe w w' w'' v u

variable {A : Type u} [Category.{v} A] [Abelian A]

/-! ### Bounded derived category infrastructure -/

section Bounded

variable [HasDerivedCategory.{w'} A]

namespace AbelianK0

/-- An object of the bounded derived category has cohomology in only finitely many degrees. -/
private lemma exists_finset_isZero_homology (X : DerivedCategory.Bounded A) :
    ∃ s : Finset ℤ, ∀ n ∉ s, IsZero ((homologyFunctor A n).obj X.obj) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := X.property
  refine ⟨Finset.Icc a b, fun n hn ↦ ?_⟩
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
  rcases hn with hn | hn
  · exact (X.obj.isGE_iff a).1 ha n hn
  · exact (X.obj.isLE_iff b).1 hb n hn

end AbelianK0

section Triangulated

variable [EssentiallySmall.{w''} (DerivedCategory.Bounded A)]

namespace TriangulatedK0

/-- A short exact sequence gives a distinguished triangle in the bounded derived category, so
its degree-zero objects satisfy the triangulated `K₀` relation. -/
theorem of_singleFunctor_shortExact {S : ShortComplex A} (hS : S.ShortExact) :
    of ((DerivedCategory.Bounded.singleFunctor A 0).obj S.X₂) =
      of ((DerivedCategory.Bounded.singleFunctor A 0).obj S.X₁) +
        of ((DerivedCategory.Bounded.singleFunctor A 0).obj S.X₃) := by
  simpa using of_distTriang hS.boundedSingleTriangle_distinguished

end TriangulatedK0

end Triangulated

end Bounded

/-! ### The alternating class of the cohomology -/

section Cohomology

variable [EssentiallySmall.{w} A]

namespace AbelianK0

variable [HasDerivedCategory.{w'} A]

/-- **The alternating class of the cohomology is additive on distinguished triangles.** For a
distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` in the derived category and finite sets `s₁`, `s₂`,
`s₃` of degrees outside which the cohomology of `X`, `Y` and `Z` vanishes,
`∑ n ∈ s₂, (-1)ⁿ [Hⁿ Y] = ∑ n ∈ s₁, (-1)ⁿ [Hⁿ X] + ∑ n ∈ s₃, (-1)ⁿ [Hⁿ Z]` in abelian `K₀`. This
is `TauCeti.AbelianK0.sum_negOnePow_of_shift_obj_of_distTriang` for the homological functor
`homologyFunctor A 0`, whose shift by `n` is `homologyFunctor A n`. -/
theorem sum_negOnePow_of_homology_of_distTriang {T : Triangle (DerivedCategory A)}
    (hT : T ∈ distTriang _) {s₁ s₂ s₃ : Finset ℤ}
    (h₁ : ∀ n ∉ s₁, IsZero ((homologyFunctor A n).obj T.obj₁))
    (h₂ : ∀ n ∉ s₂, IsZero ((homologyFunctor A n).obj T.obj₂))
    (h₃ : ∀ n ∉ s₃, IsZero ((homologyFunctor A n).obj T.obj₃)) :
    ∑ n ∈ s₂, (n.negOnePow : ℤ) • of ((homologyFunctor A n).obj T.obj₂) =
      ∑ n ∈ s₁, (n.negOnePow : ℤ) • of ((homologyFunctor A n).obj T.obj₁) +
        ∑ n ∈ s₃, (n.negOnePow : ℤ) • of ((homologyFunctor A n).obj T.obj₃) := by
  have := sum_negOnePow_of_shift_obj_of_distTriang (homologyFunctor A 0) hT (s₁ := s₁) (s₂ := s₂)
    (s₃ := s₃)
  simp only [DerivedCategory.shift_homologyFunctor] at this
  exact this h₁ h₂ h₃

/-- The alternating class of the cohomology, as a triangle-additive invariant on the bounded
derived category. -/
private noncomputable def boundedDerivedHomologyEulerChar :
    TriangulatedK0.AdditiveInvariant (DerivedCategory.Bounded A) (AbelianK0 A) where
  obj X := ∑ n ∈ (exists_finset_isZero_homology X).choose,
    (n.negOnePow : ℤ) • of ((homologyFunctor A n).obj X.obj)
  map_distTriang T hT := sum_negOnePow_of_homology_of_distTriang
    (DerivedCategory.Bounded.ι.map_distinguished T hT) (exists_finset_isZero_homology _).choose_spec
    (exists_finset_isZero_homology _).choose_spec (exists_finset_isZero_homology _).choose_spec

/-- The invariant may be computed over any finite set of degrees containing the support of the
cohomology. -/
private lemma boundedDerivedHomologyEulerChar_obj (X : DerivedCategory.Bounded A) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero ((homologyFunctor A n).obj X.obj)) :
    boundedDerivedHomologyEulerChar.obj X =
      ∑ n ∈ s, (n.negOnePow : ℤ) • of ((homologyFunctor A n).obj X.obj) := by
  have := sum_negOnePow_of_shift_obj_eq_of_isZero (homologyFunctor A 0) X.obj
    (s := (exists_finset_isZero_homology X).choose) (t := s)
  simp only [DerivedCategory.shift_homologyFunctor] at this
  exact this (exists_finset_isZero_homology X).choose_spec hs

end AbelianK0

end Cohomology

/-! ### The comparison equivalence -/

section Equivalence

variable [EssentiallySmall.{w} A] [HasDerivedCategory.{w'} A]
  [EssentiallySmall.{w''} (DerivedCategory.Bounded A)]

namespace AbelianK0

/-- The canonical homomorphism from abelian `K₀` to the triangulated `K₀` of the bounded derived
category. It sends the class of an object to the class of the complex concentrated in degree
zero. -/
noncomputable def toBoundedDerivedK0 : AbelianK0 A →+ TriangulatedK0 (DerivedCategory.Bounded A) :=
  lift
    { obj := fun X ↦ TriangulatedK0.of ((DerivedCategory.Bounded.singleFunctor A 0).obj X)
      map_shortExact := fun _ hS ↦ TriangulatedK0.of_singleFunctor_shortExact hS }

/-- The canonical map to derived `K₀` sends an object class to the class of its degree-zero
complex. -/
@[simp] theorem toBoundedDerivedK0_of (X : A) :
    toBoundedDerivedK0 (of X) =
      TriangulatedK0.of ((DerivedCategory.Bounded.singleFunctor A 0).obj X) :=
  lift_of _ X

/-- The alternating class of the cohomology is a left inverse of `toBoundedDerivedK0`: an object
placed in degree zero has its only cohomology in degree zero. -/
private lemma lift_boundedDerivedHomologyEulerChar_comp_toBoundedDerivedK0 :
    (TriangulatedK0.lift boundedDerivedHomologyEulerChar).comp toBoundedDerivedK0 =
      AddMonoidHom.id (AbelianK0 A) :=
  hom_ext fun X ↦ by
    have hs : ∀ n ∉ ({0} : Finset ℤ), IsZero ((homologyFunctor A n).obj
        ((DerivedCategory.Bounded.singleFunctor A 0).obj X).obj) := fun n hn ↦
      DerivedCategory.isZero_homologyFunctor_obj_singleFunctor_obj X (Finset.notMem_singleton.1 hn)
    rw [AddMonoidHom.comp_apply, toBoundedDerivedK0_of, TriangulatedK0.lift_of,
      boundedDerivedHomologyEulerChar_obj _ hs, Finset.sum_singleton, Int.negOnePow_zero,
      Units.val_one, one_smul, AddMonoidHom.id_apply]
    exact of_congr ((DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).app X)

/-- Localizing the bounded homotopy category to the bounded derived category corresponds, under
`TauCeti.SplitK0.boundedHomotopyEquiv` and `TauCeti.AbelianK0.toBoundedDerivedK0`, to the comparison
from split to abelian `K₀`. -/
theorem map_Qh_boundedHomotopyEquiv (x : SplitK0 A) :
    TriangulatedK0.map (DerivedCategory.Bounded.Qh A) (SplitK0.boundedHomotopyEquiv A x) =
      toBoundedDerivedK0 (fromSplit A x) := by
  have hcomp : (TriangulatedK0.map (DerivedCategory.Bounded.Qh A)).comp
      (SplitK0.boundedHomotopyEquiv A).toAddMonoidHom = toBoundedDerivedK0.comp (fromSplit A) :=
    SplitK0.hom_ext fun X ↦ by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        SplitK0.boundedHomotopyEquiv_of, TriangulatedK0.map_of, fromSplit_of,
        toBoundedDerivedK0_of]
      exact TriangulatedK0.of_congr
        ((DerivedCategory.Bounded.singleFunctorCompQhIso A 0).app X)
  exact DFunLike.congr_fun hcomp x

/-- Every class in triangulated `K₀` of the bounded derived category comes from abelian `K₀`: it
is a class in the bounded homotopy category, where the class of a complex is the alternating sum of
the classes of its terms. -/
private lemma toBoundedDerivedK0_surjective :
    Function.Surjective (toBoundedDerivedK0 (A := A)) := by
  refine TriangulatedK0.surjective_of_forall_of_mem_range fun Y => ?_
  refine ⟨fromSplit A ((SplitK0.boundedHomotopyEquiv A).symm
    (TriangulatedK0.of ((DerivedCategory.Bounded.Qh A).objPreimage Y))), ?_⟩
  rw [← map_Qh_boundedHomotopyEquiv, AddEquiv.apply_symm_apply, TriangulatedK0.map_of]
  exact TriangulatedK0.of_congr ((DerivedCategory.Bounded.Qh A).objObjPreimageIso Y)

variable (A) in
/-- **Abelian `K₀` is triangulated `K₀` of the bounded derived category.** The class of an object
goes to the class of that object placed in degree zero, and in the inverse direction the class of a
bounded complex goes to the alternating sum of the classes of its cohomology objects. -/
noncomputable def boundedDerivedK0Equiv :
    AbelianK0 A ≃+ TriangulatedK0 (DerivedCategory.Bounded A) :=
  AddMonoidHom.toAddEquiv toBoundedDerivedK0 (TriangulatedK0.lift boundedDerivedHomologyEulerChar)
    lift_boundedDerivedHomologyEulerChar_comp_toBoundedDerivedK0
    (AddMonoidHom.ext fun y ↦ by
      obtain ⟨x, rfl⟩ := toBoundedDerivedK0_surjective y
      rw [AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply (TriangulatedK0.lift _),
        lift_boundedDerivedHomologyEulerChar_comp_toBoundedDerivedK0, AddMonoidHom.id_apply,
        AddMonoidHom.id_apply])

/-- The forward map of `TauCeti.AbelianK0.boundedDerivedK0Equiv` is
`TauCeti.AbelianK0.toBoundedDerivedK0`. -/
@[simp]
lemma boundedDerivedK0Equiv_toAddMonoidHom :
    ((boundedDerivedK0Equiv A : AbelianK0 A ≃+ TriangulatedK0 (DerivedCategory.Bounded A)) :
      AbelianK0 A →+ TriangulatedK0 (DerivedCategory.Bounded A)) = toBoundedDerivedK0 :=
  (rfl)

/-- `TauCeti.AbelianK0.boundedDerivedK0Equiv` sends the class of an object to the class of that
object placed in degree zero. -/
@[simp]
lemma boundedDerivedK0Equiv_of (X : A) :
    boundedDerivedK0Equiv A (of X) =
      TriangulatedK0.of ((DerivedCategory.Bounded.singleFunctor A 0).obj X) := by
  calc
    boundedDerivedK0Equiv A (of X) = toBoundedDerivedK0 (of X) :=
      DFunLike.congr_fun (boundedDerivedK0Equiv_toAddMonoidHom (A := A)) (of X)
    _ = _ := toBoundedDerivedK0_of X

/-- The inverse comparison sends a degree-zero complex to its class in abelian `K₀`. -/
@[simp]
theorem boundedDerivedK0Equiv_symm_of_singleFunctor (X : A) :
    (boundedDerivedK0Equiv A).symm
      (TriangulatedK0.of ((DerivedCategory.Bounded.singleFunctor A 0).obj X)) = of X := by
  simpa only [boundedDerivedK0Equiv_of] using
    (boundedDerivedK0Equiv A).symm_apply_apply (of X)

/-- The inverse of `TauCeti.AbelianK0.boundedDerivedK0Equiv` sends the class of a bounded complex
to the alternating sum of the classes of its cohomology objects, summed over any finite set of
degrees outside which the cohomology vanishes. -/
theorem boundedDerivedK0Equiv_symm_of (X : DerivedCategory.Bounded A) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero ((homologyFunctor A n).obj X.obj)) :
    (boundedDerivedK0Equiv A).symm (TriangulatedK0.of X) =
      ∑ n ∈ s, (n.negOnePow : ℤ) • of ((homologyFunctor A n).obj X.obj) := by
  rw [boundedDerivedK0Equiv, AddMonoidHom.toAddEquiv_symm_apply, TriangulatedK0.lift_of,
    boundedDerivedHomologyEulerChar_obj _ hs]

/-- The inverse of `TauCeti.AbelianK0.boundedDerivedK0Equiv` sends the class of a bounded complex
`K` to the alternating sum of the classes of its terms, over any finite set of degrees outside which
`K` vanishes. By `TauCeti.AbelianK0.boundedDerivedK0Equiv_symm_of` it is also the alternating sum of
the classes of the cohomology objects. -/
theorem boundedDerivedK0Equiv_symm_of_Qh_quotient (K : CochainComplex.Bounded A) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero (K.obj.X n)) :
    (boundedDerivedK0Equiv A).symm (TriangulatedK0.of ((DerivedCategory.Bounded.Qh A).obj
        ((HomotopyCategory.Bounded.quotient A).obj K))) =
      ∑ n ∈ s, (n.negOnePow : ℤ) • of (K.obj.X n) := by
  rw [AddEquiv.symm_apply_eq, ← TriangulatedK0.map_of,
    ← (SplitK0.boundedHomotopyEquiv A).apply_symm_apply (TriangulatedK0.of _),
    map_Qh_boundedHomotopyEquiv, SplitK0.boundedHomotopyEquiv_symm_of_quotient_obj K hs,
    ← boundedDerivedK0Equiv_toAddMonoidHom]
  simp [SplitK0.eulerChar_def]

/-- **`boundedDerivedK0Equiv` is `heartK0Equiv` for the standard heart.** Triangulated `K₀` of the
bounded derived category is identified with abelian `K₀` both through `A`
(`TauCeti.AbelianK0.boundedDerivedK0Equiv`) and through the heart of the t-structure
`t.onBounded` that the canonical t-structure induces on it
(`CategoryTheory.Triangulated.TStructure.heartK0Equiv`). The two identifications agree under the
inclusion of `A` into the heart in degree zero: the class of `X` corresponds to the class of `X`
placed in degree zero. -/
theorem heartK0Equiv_symm_boundedDerivedK0Equiv_of (X : A) :
    ((DerivedCategory.TStructure.t (C := A)).onBounded.heartK0Equiv
        (DerivedCategory.TStructure.t (C := A)).onBounded_bounded).symm
        (boundedDerivedK0Equiv A (of X)) =
      of.{w''} ((DerivedCategory.TStructure.t (C := A)).onBounded.heart.lift
        (DerivedCategory.Bounded.singleFunctor A 0)
        DerivedCategory.Bounded.singleFunctor_obj_mem_heart |>.obj X) := by
  rw [boundedDerivedK0Equiv_of X, ← ObjectProperty.ι_obj_lift_obj
    (hF := DerivedCategory.Bounded.singleFunctor_obj_mem_heart) (X := X), ObjectProperty.ι_obj,
    CategoryTheory.Triangulated.TStructure.heartK0Equiv_symm_of_obj]

end AbelianK0

namespace TriangulatedK0

/-- **The class of a bounded complex** in triangulated `K₀` of the bounded derived category is the
alternating sum of the classes of its cohomology objects, each placed in degree zero. The sum runs
over any finite set of degrees outside which the cohomology vanishes. -/
theorem of_eq_sum_homology (X : DerivedCategory.Bounded A) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero ((homologyFunctor A n).obj X.obj)) :
    of X = ∑ n ∈ s, (n.negOnePow : ℤ) •
      of ((DerivedCategory.Bounded.singleFunctor A 0).obj ((homologyFunctor A n).obj X.obj)) := by
  rw [← (AbelianK0.boundedDerivedK0Equiv A).apply_symm_apply (of X),
    AbelianK0.boundedDerivedK0Equiv_symm_of X hs, map_sum]
  simp

end TriangulatedK0

end Equivalence

end TauCeti
