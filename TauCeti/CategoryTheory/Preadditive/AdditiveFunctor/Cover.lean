/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Idempotents.AdditiveFunctor
public import TauCeti.CategoryTheory.Idempotents.FunctorExtension
public import TauCeti.CategoryTheory.Preadditive.Mat
import TauCeti.CategoryTheory.Idempotents.Shift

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

For instance, the matrix rings over a ring `A`, and the corner ring `eAe` of a full idempotent
`e`, give one-object categories that are covers of the matrix category and of the Karoubi envelope
of `A`, as a one-object category, in this sense. So their modules are equivalent to `A`-modules,
which recovers these two classical Morita equivalences from modules over preadditive categories.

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
  let K := (Idempotents.functorExtension₂ D C).obj F
  have : K.IsEquivalence := hF.isEquivalence_functorExtension₂ h
  have h₁ : ((toKaroubi D ⋙ K).additiveWhiskeringLeft E).IsEquivalence := by
    rw [additiveWhiskeringLeft_comp]
    infer_instance
  let e : toKaroubi D ⋙ K ≅ F ⋙ toKaroubi C :=
    (functorExtension₂CompWhiskeringLeftToKaroubiIso D C).app F
  have h₂ := (isEquivalence_iff_of_iso (NatIso.additiveWhiskeringLeft (E := E) e)).1 h₁
  rw [additiveWhiskeringLeft_comp] at h₂
  exact isEquivalence_of_comp_left ((toKaroubi C).additiveWhiskeringLeft E) _

/-- If every object `X` of `C` is a retract of a finite sum of objects `F.obj (Y i)`, then the
extension of `F ⋙ Mat_.embedding C` to matrix categories is a cover: every object of `Mat_ C` is a
retract of an object in its essential image. -/
private theorem retractClosure_essImage_liftToBiproducts
    (h : ∀ X : C, ∃ (ι : Type) (_ : Fintype ι) (Y : ι → D) (p : ∀ i, X ⟶ F.obj (Y i))
      (q : ∀ i, F.obj (Y i) ⟶ X), ∑ i, p i ≫ q i = 𝟙 X) :
    (F ⋙ Mat_.embedding C).liftToBiproducts.essImage.retractClosure = ⊤ := by
  choose ι _ Y p q hpq using h
  refine top_le_iff.1 fun X _ ↦ ?_
  let G := F ⋙ Mat_.embedding C
  let A (a : X.ι) := (Mat_.embedding C).obj (X.X a)
  let e : X ≅ ⨁ A := Mat_.isoBiproductEmbedding X
  -- Write `X` as the biproduct of its summands `X.X a`, and each summand as a retract of the
  -- finite sum of the `F.obj (Y (X.X a) i)`; together `X` is a retract of the image of `Z`.
  let Z : Mat_ D := ⟨Σ a, ι (X.X a), fun s ↦ Y (X.X s.1) s.2⟩
  let P (s : Z.ι) : X ⟶ G.obj (Z.X s) :=
    e.hom ≫ biproduct.π A s.1 ≫ (Mat_.embedding C).map (p (X.X s.1) s.2)
  let Q (s : Z.ι) : G.obj (Z.X s) ⟶ X :=
    (Mat_.embedding C).map (q (X.X s.1) s.2) ≫ biproduct.ι A s.1 ≫ e.inv
  have hsum (a : X.ι) : ∑ i, (Mat_.embedding C).map (p (X.X a) i) ≫
      (Mat_.embedding C).map (q (X.X a) i) = 𝟙 (A a) := by
    simp_rw [← Functor.map_comp, ← Functor.map_sum, hpq, Functor.map_id]
    rfl
  refine ⟨_, ⟨Z, ⟨G.liftToBiproductsObjIso Z⟩⟩,
    ⟨Retract.mk (biproduct.lift P) (biproduct.desc Q) ?_⟩⟩
  rw [biproduct.lift_desc, Fintype.sum_sigma]
  calc ∑ a, ∑ i, P ⟨a, i⟩ ≫ Q ⟨a, i⟩
      = e.hom ≫ (∑ a, biproduct.π A a ≫ (∑ i, (Mat_.embedding C).map (p (X.X a) i) ≫
          (Mat_.embedding C).map (q (X.X a) i)) ≫ biproduct.ι A a) ≫ e.inv := by
        simp only [P, Q, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 𝟙 X := by simp only [hsum, Category.id_comp, biproduct.total, Iso.hom_inv_id]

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
    (retractClosure_essImage_liftToBiproducts h) E
  have h₁ : ((Mat_.embedding D ⋙ G.liftToBiproducts).additiveWhiskeringLeft E).IsEquivalence := by
    rw [additiveWhiskeringLeft_comp]
    infer_instance
  have h₂ := (isEquivalence_iff_of_iso
    (NatIso.additiveWhiskeringLeft (E := E) G.embeddingLiftToBiproductsIso)).1 h₁
  rw [additiveWhiskeringLeft_comp] at h₂
  exact isEquivalence_of_comp_left ((Mat_.embedding C).additiveWhiskeringLeft E) _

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
