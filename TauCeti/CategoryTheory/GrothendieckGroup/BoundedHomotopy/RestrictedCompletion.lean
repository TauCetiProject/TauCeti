/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.FiniteDomination
public import TauCeti.CategoryTheory.GrothendieckGroup.Split.ClassSubcategory
public import TauCeti.CategoryTheory.Idempotents.Karoubi
import TauCeti.CategoryTheory.GrothendieckGroup.BoundedHomotopy.EulerCriterion

/-!
# Finite models over the restricted completion

Let `F : A ⥤ U` be a fully faithful additive functor. By Ranicki's theorem
`TauCeti.FiniteDomination.rectification`, a complex `V` over `U` dominated by a finite complex over
`A` is homotopy equivalent, over the idempotent completion of `U`, to a finite complex over the
idempotent completion `Karoubi A`. When `V` itself is bounded, not all formal direct summands are
needed: the objects of `Karoubi A` whose class in `K₀(Karoubi U)` comes from `K₀(U)` suffice. They
form the *restricted completion* `F.restrictedCompletion` of `A` in `U`, a full subcategory of
`Karoubi A` containing `A`.

The complexes in this statement live in the full subcategory of `Karoubi U` obtained by adjoining
the objects of the restricted completion to `U`. Homotopy equivalences between them are the same in
that subcategory as in `Karoubi U`, where they are stated here.

Boundedness of `V` cannot be dropped. For `A = U` and an idempotent `e` of `X`, the unbounded
complex `⋯ ⟶ X ⟶ X ⟶ X`, with differentials alternately `1 - e` and `e` and last differential
`e`, is homotopy equivalent over `Karoubi A` to its direct summand `(X, 1 - e)` in the last degree.
It is dominated by `X`, but the class of `(X, 1 - e)` need not come from `K₀(A)`.

## Main definitions

* `CategoryTheory.Functor.restrictedCompletion`: the restricted completion of `A` in `U`.

## Main results

* `CategoryTheory.Functor.retractClosure_essImage_ι_restrictedCompletion_eq_top`: every object of
  `Karoubi A` is a retract of an object of the restricted completion.
* `CategoryTheory.Functor.range_map_ι_restrictedCompletion`: the image of `K₀` of the restricted
  completion in `K₀(Karoubi A)` consists of the classes mapping to the image of `K₀(U)`.
* `TauCeti.FiniteDomination.exists_homotopyEquiv_restrictedCompletion`: a bounded complex finitely
  dominated along `F` has a finite model over the restricted completion.

## References

* A. Ranicki, *The algebraic theory of finiteness obstruction*, Math. Scand. **57** (1985),
  105–126, Propositions 2.1 and 3.2.
* M. Cárdenas and E. K. Pedersen, *On the Karoubi filtration of a category*, K-Theory **12**
  (1997), 165–191, Section 5, for the restricted completion.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

universe w w' v v' u u'

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]
  [EssentiallySmall.{w} A] {U : Type u'} [Category.{v'} U] [Preadditive U] [HasBinaryBiproducts U]
  [EssentiallySmall.{w'} U] (F : A ⥤ U) [F.Additive]

namespace CategoryTheory.Functor

open TauCeti

/-- The **restricted completion** of `A` along an additive functor `F : A ⥤ U`: the objects of the
idempotent completion of `A` whose class in `K₀(Karoubi U)` lies in the image of `K₀(U)`. -/
noncomputable def restrictedCompletion : ObjectProperty (Karoubi A) :=
  SplitK0.classSubcategory
    ((SplitK0.map (toKaroubi U)).range.comap (SplitK0.map ((functorExtension₂ A U).obj F)))

@[simp]
theorem prop_restrictedCompletion_iff (P : Karoubi A) : F.restrictedCompletion P ↔
    SplitK0.of (((functorExtension₂ A U).obj F).obj P) ∈ (SplitK0.map (toKaroubi U)).range := by
  rw [restrictedCompletion, SplitK0.prop_classSubcategory_iff, AddSubgroup.mem_comap,
    SplitK0.map_of]

instance : F.restrictedCompletion.IsClosedUnderIsomorphisms :=
  inferInstanceAs (SplitK0.classSubcategory _).IsClosedUnderIsomorphisms

instance [HasZeroObject (Karoubi A)] : F.restrictedCompletion.ContainsZero :=
  inferInstanceAs (SplitK0.classSubcategory _).ContainsZero

instance : F.restrictedCompletion.IsClosedUnderBinaryProducts :=
  inferInstanceAs (SplitK0.classSubcategory _).IsClosedUnderBinaryProducts

/-- The restricted completion contains the objects of `A`. -/
theorem essImage_toKaroubi_le_restrictedCompletion :
    (toKaroubi A).essImage ≤ F.restrictedCompletion := by
  rintro P ⟨X, ⟨e⟩⟩
  refine F.restrictedCompletion.prop_of_iso e ((F.prop_restrictedCompletion_iff _).2 ?_)
  exact ⟨SplitK0.of (F.obj X), (SplitK0.map_of _ _).trans (SplitK0.of_congr
    ((functorExtension₂CompWhiskeringLeftToKaroubiIso A U).app F |>.app X).symm)⟩

/-- **The restricted completion is dense in the idempotent completion**: every object of `Karoubi A`
is a retract of an object of the restricted completion. -/
theorem retractClosure_essImage_ι_restrictedCompletion_eq_top :
    F.restrictedCompletion.ι.essImage.retractClosure = ⊤ := by
  rw [ObjectProperty.essImage_ι, ObjectProperty.isoClosure_eq_self, eq_top_iff,
    ← Karoubi.retractClosure_essImage_toKaroubi_eq_top]
  exact ObjectProperty.monotone_retractClosure F.essImage_toKaroubi_le_restrictedCompletion

/-- **`K₀` of the restricted completion**: its image in `K₀(Karoubi A)` consists of the classes
whose image in `K₀(Karoubi U)` comes from `K₀(U)`. -/
theorem range_map_ι_restrictedCompletion :
    (SplitK0.map.{w, w} F.restrictedCompletion.ι).range =
      (SplitK0.map (toKaroubi U)).range.comap (SplitK0.map ((functorExtension₂ A U).obj F)) :=
  SplitK0.range_map_ι_classSubcategory (toKaroubi A)
    ((SplitK0.essImage_le_classSubcategory_iff _).1 F.essImage_toKaroubi_le_restrictedCompletion)

end CategoryTheory.Functor

namespace TauCeti.FiniteDomination

variable {F}

/-- **Finite models over the restricted completion.** Let `F : A ⥤ U` be a fully faithful additive
functor, and let `V` be a complex over `U` with finitely many nonzero terms which is finitely
dominated along `F`. Over the idempotent completion of `U`, the complex `V` is homotopy equivalent
to the image of a complex over the restricted completion of `A` with finitely many nonzero terms. -/
theorem exists_homotopyEquiv_restrictedCompletion [F.Full] [F.Faithful]
    {V : CochainComplex U ℤ} (dom : FiniteChainDomination F V) {t : Finset ℤ}
    (ht : ∀ n, n ∉ t → IsZero (V.X n)) :
    ∃ (E : CochainComplex F.restrictedCompletion.FullSubcategory ℤ) (s : Finset ℤ),
      (∀ n, n ∉ s → IsZero (E.X n)) ∧
        Nonempty (HomotopyEquiv (((toKaroubi U).mapHomologicalComplex (.up ℤ)).obj V)
          (((F.restrictedCompletion.ι ⋙ (functorExtension₂ A U).obj F).mapHomologicalComplex
            (.up ℤ)).obj E)) := by
  -- The dominating complex vanishes in some degree, so `A` has a zero object.
  have : HasZeroObject A :=
    have ⟨n, hn⟩ := Infinite.exists_notMem_finset dom.support
    ⟨_, dom.isZeroOutside n hn⟩
  obtain ⟨E, s, hs, ⟨e⟩⟩ := rectification dom
  -- The Euler characteristic of `E` over `Karoubi U` is that of `V`, so it comes from `K₀(U)`.
  have hE : SplitK0.eulerChar E s ∈ (SplitK0.map.{w, w} F.restrictedCompletion.ι).range := by
    rw [F.range_map_ι_restrictedCompletion]
    refine ⟨SplitK0.eulerChar V t, ?_⟩
    rw [SplitK0.map_eulerChar, SplitK0.map_eulerChar]
    exact SplitK0.eulerChar_eq_of_homotopyEquiv_of_isZero e
      (fun n hn ↦ (toKaroubi U).map_isZero (ht n hn))
      fun n hn ↦ ((functorExtension₂ A U).obj F).map_isZero (hs n hn)
  obtain ⟨L, r, hr, ⟨e'⟩⟩ := (SplitK0.eulerChar_mem_range_map_iff _
    F.retractClosure_essImage_ι_restrictedCompletion_eq_top E hs).1 hE
  exact ⟨L, r, hr, ⟨e.trans ((((functorExtension₂ A U).obj F).mapHomotopyEquiv e').trans
    (HomotopyEquiv.ofIso ((Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).app L)))⟩⟩

end TauCeti.FiniteDomination
