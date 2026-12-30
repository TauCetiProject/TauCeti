/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Idempotents.AdditiveFunctor
public import TauCeti.CategoryTheory.Idempotents.FunctorExtension
public import TauCeti.CategoryTheory.Preadditive.Mat

/-!
# Restriction of additive functors along a cover

Let `F : D ⥤ C` be a fully faithful additive functor between preadditive categories. Following
Mitchell, call `F` a *cover* of `C` when every object of `C` is a retract of an object in the
essential image of `F`. Restriction along a cover is an equivalence of categories of additive
functors to an idempotent-complete preadditive category `E`
(`CategoryTheory.Functor.FullyFaithful.isEquivalence_additiveWhiskeringLeft`): the extension of
`F` to the Karoubi envelopes is an equivalence, and additive functors on a category and on its
Karoubi envelope correspond.

When `E` also has finite biproducts, finite sums may be used as well: it suffices that every
object `X` of `C` is a retract of a finite sum of objects `F.obj (Y i)`, that is, that there are
morphisms `p i : X ⟶ F.obj (Y i)` and `q i : F.obj (Y i) ⟶ X` with `∑ i, p i ≫ q i = 𝟙 X`
(`CategoryTheory.Functor.FullyFaithful.isEquivalence_additiveWhiskeringLeft_of_retract_sum`).
Indeed the extension of `F` to matrix categories is then a cover, and additive functors on a
category and on its matrix category correspond. The sums are written in `C` itself, which need
not have biproducts. Applied to the opposite functor
(`CategoryTheory.Functor.FullyFaithful.isEquivalence_additiveWhiskeringLeft_op_of_retract_sum`),
with `E` the category of abelian groups, this says that restriction of modules along `F` is an
equivalence `ModCat C ≌ ModCat D` in every value universe.

For instance, let `A` be a ring, viewed as a one-object category. Every object of the matrix
category of `A`, resp. of its Karoubi envelope, is a retract of a finite sum of objects in the
image of the one-object category of a matrix ring over `A`, resp. of the corner ring `eAe` of a
full idempotent `e`. So by
`CategoryTheory.Functor.FullyFaithful.isEquivalence_additiveWhiskeringLeft_op_of_retract_sum`
the modules over these rings are equivalent to `A`-modules, which recovers these two classical
Morita equivalences from modules over preadditive categories.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §1, pp. 10–12 (covers,
  matrix categories, and the corresponding equivalences of additive functor categories).
-/

public section

open CategoryTheory Idempotents Limits Opposite

namespace CategoryTheory.Functor.FullyFaithful

variable {C : Type*} [Category* C] [Preadditive C] {D : Type*} [Category* D] [Preadditive D]
  {F : D ⥤ C} [F.Additive]

/-- **Restriction along a cover.** If `F` is fully faithful and additive and every object of its
target is a retract of an object in its essential image, then restriction along `F` is an
equivalence of categories of additive functors to an idempotent-complete preadditive category. -/
theorem isEquivalence_additiveWhiskeringLeft (hF : F.FullyFaithful)
    (h : F.essImage.retractClosure = ⊤) (E : Type*) [Category* E] [Preadditive E]
    [IsIdempotentComplete E] : (F.additiveWhiskeringLeft E).IsEquivalence := by
  have : ((Idempotents.functorExtension₂ D C).obj F).IsEquivalence :=
    hF.isEquivalence_functorExtension₂ h
  exact Functor.isEquivalence_additiveWhiskeringLeft_of_iso E
    ((functorExtension₂CompWhiskeringLeftToKaroubiIso D C).app F)

/-- **Restriction along a cover by finite sums.** Let `F` be fully faithful and additive, and
suppose that every object `X` of `C` is a retract of a finite sum of objects `F.obj (Y i)`: there
are morphisms `p i : X ⟶ F.obj (Y i)` and `q i : F.obj (Y i) ⟶ X` with `∑ i, p i ≫ q i = 𝟙 X`.
Then restriction along `F` is an equivalence of categories of additive functors to an
idempotent-complete preadditive category with finite biproducts. -/
theorem isEquivalence_additiveWhiskeringLeft_of_retract_sum (hF : F.FullyFaithful)
    (h : ∀ X : C, ∃ (ι : Type) (_ : Fintype ι) (Y : ι → D) (p : ∀ i, X ⟶ F.obj (Y i))
      (q : ∀ i, F.obj (Y i) ⟶ X), ∑ i, p i ≫ q i = 𝟙 X)
    (E : Type*) [Category* E] [Preadditive E] [HasFiniteBiproducts E] [IsIdempotentComplete E] :
    (F.additiveWhiskeringLeft E).IsEquivalence := by
  let G := F ⋙ Mat_.embedding C
  have hG : G.FullyFaithful := hF.comp (ofFullyFaithful _)
  have := hG.liftToBiproducts.isEquivalence_additiveWhiskeringLeft
    (Functor.retractClosure_essImage_liftToBiproducts_eq_top h) E
  exact Functor.isEquivalence_additiveWhiskeringLeft_of_iso E G.embeddingLiftToBiproductsIso

/-- **Restriction of contravariant functors along a cover by finite sums.** Under the hypotheses
of `CategoryTheory.Functor.FullyFaithful.isEquivalence_additiveWhiskeringLeft_of_retract_sum`,
restriction along `F.op` is an equivalence of categories of contravariant additive functors. With
`E` the category of abelian groups, these are the modules over `C` and over `D`. -/
theorem isEquivalence_additiveWhiskeringLeft_op_of_retract_sum (hF : F.FullyFaithful)
    (h : ∀ X : C, ∃ (ι : Type) (_ : Fintype ι) (Y : ι → D) (p : ∀ i, X ⟶ F.obj (Y i))
      (q : ∀ i, F.obj (Y i) ⟶ X), ∑ i, p i ≫ q i = 𝟙 X)
    (E : Type*) [Category* E] [Preadditive E] [HasFiniteBiproducts E] [IsIdempotentComplete E] :
    (F.op.additiveWhiskeringLeft E).IsEquivalence :=
  hF.op.isEquivalence_additiveWhiskeringLeft_of_retract_sum (fun X ↦ by
    obtain ⟨ι, _, Y, p, q, hpq⟩ := h X.unop
    exact ⟨ι, inferInstance, fun i ↦ op (Y i), fun i ↦ (q i).op, fun i ↦ (p i).op, by
      simpa using congrArg Quiver.Hom.op hpq⟩) E

end CategoryTheory.Functor.FullyFaithful
