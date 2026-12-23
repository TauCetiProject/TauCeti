/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Karoubi
public import TauCeti.CategoryTheory.Dagger.OrthogonalExtension

/-!
# The universal property of finite unitary completion

The finite unitary completion of a preadditive dagger category is obtained by forming matrices
and then splitting self-adjoint idempotents.

* For a preadditive dagger target with finite orthogonal sums and unitary splittings,
  `TauCeti.FiniteUnitaryCompletion.lift` extends additive dagger functors, preserving
  linearity over any common semiring of scalars.
* For any preadditive target,
  `TauCeti.FiniteUnitaryCompletion.restrictNatTransEquiv` identifies transformations
  between additive extensions with transformations between their restrictions.
* For additive dagger functors into any preadditive dagger target, restriction detects unitarity.
  `TauCeti.FiniteUnitaryCompletion.unitaryIsoOfRestrict` gives the unique unitary
  comparison of extensions compatible with the given identifications on the original
  category, independently of the choices of sums and splittings.

We use `CategoryTheory.Mat_.natTransOfEmbedding` on matrices and
`TauCeti.DaggerKaroubi.restrictNatTransEquiv` on projection ranges.

## References

* P. Selinger, *Idempotents in dagger categories*, Electron. Notes Theor. Comput.
  Sci. 210 (2008), 107–122.
-/

public section

noncomputable section

open CategoryTheory Limits Functor

namespace TauCeti

/-- A dagger category is finitely unitarily Cauchy complete if it admits finite
orthogonal sums and unitary splittings of all self-adjoint idempotents. -/
class IsFinitelyUnitarilyCauchyComplete (C : Type*) [Category* C] [HasZeroMorphisms C]
    [DaggerCategory C] : Prop extends HasFiniteOrthogonalBiproducts C, HasUnitarySplittings C

/-- Finite orthogonal sums and unitary splittings together give finite unitary
Cauchy completeness. -/
instance (priority := 100) {C : Type*} [Category* C] [HasZeroMorphisms C] [DaggerCategory C]
    [HasFiniteOrthogonalBiproducts C] [HasUnitarySplittings C] :
    IsFinitelyUnitarilyCauchyComplete C where

variable (C : Type*) [Category* C] [Preadditive C] [DaggerCategory C] [DaggerPreadditive C]

/-- The finite unitary Cauchy completion of `C` consists of formal projection ranges in
finite families of objects of `C`. -/
abbrev FiniteUnitaryCompletion := DaggerKaroubi (Mat_ C)

namespace FiniteUnitaryCompletion

/-- The fully faithful dagger embedding as singleton families with identity projection. -/
abbrev embedding : C ⥤ FiniteUnitaryCompletion C :=
  Mat_.embedding C ⋙ toDaggerKaroubi (Mat_ C)

variable {C} {D : Type*} [Category* D] [Preadditive D]

variable {F G : FiniteUnitaryCompletion C ⥤ D}

/-- Transformations out of an additive functor agree as soon as their components
on the original objects agree. -/
theorem natTrans_ext [F.Additive] {α β : F ⟶ G}
    (h : ∀ X, α.app ((embedding C).obj X) = β.app ((embedding C).obj X)) : α = β := by
  apply (DaggerKaroubi.restrictNatTransEquiv F G).injective
  rw [DaggerKaroubi.restrictNatTransEquiv_apply, DaggerKaroubi.restrictNatTransEquiv_apply]
  exact Mat_.natTrans_ext_on_embedding h

section Restrict

variable (F G : FiniteUnitaryCompletion C ⥤ D) [F.Additive] [G.Additive]

/-- Restriction is a bijection on natural transformations between additive functors.
The target need not have finite biproducts. -/
def restrictNatTransEquiv : (F ⟶ G) ≃ (embedding C ⋙ F ⟶ embedding C ⋙ G) :=
  Equiv.ofBijective (whiskerLeft (embedding C)) <| by
    refine ⟨fun _ _ h => natTrans_ext (NatTrans.congr_app h), fun α => ?_⟩
    -- Extend in the matrix category of D and pull back along its fully faithful embedding.
    let J := Mat_.embedding D
    let K := toDaggerKaroubi (Mat_ C)
    let β := Mat_.natTransOfEmbedding (F := K ⋙ F ⋙ J) (G := K ⋙ G ⋙ J)
      (whiskerRight α J)
    let γ := (DaggerKaroubi.restrictNatTransEquiv (F ⋙ J) (G ⋙ J)).symm β
    let W := (whiskeringRight (FiniteUnitaryCompletion C) D (Mat_ D)).obj J
    refine ⟨W.preimage (X := F) (Y := G) γ, ?_⟩
    ext X
    apply J.map_injective
    have h := NatTrans.congr_app (W.map_preimage (X := F) (Y := G) γ) ((embedding C).obj X)
    have hβ := NatTrans.congr_app
      ((DaggerKaroubi.restrictNatTransEquiv (F ⋙ J) (G ⋙ J)).apply_symm_apply β)
      ((Mat_.embedding C).obj X)
    rw [DaggerKaroubi.restrictNatTransEquiv_apply] at hβ
    exact h.trans (hβ.trans (Mat_.natTransOfEmbedding_app_embedding
      (F := K ⋙ F ⋙ J) (G := K ⋙ G ⋙ J) (whiskerRight α J) X))

@[simp]
theorem restrictNatTransEquiv_apply (α : F ⟶ G) :
    restrictNatTransEquiv F G α = whiskerLeft (embedding C) α := (rfl)

-- Evaluate on the embedding before Functor.comp_obj expands the singleton range.
/-- The extension recovers the given components on the original objects. -/
@[simp↓]
theorem restrictNatTransEquiv_symm_apply_app_embedding
    (α : embedding C ⋙ F ⟶ embedding C ⋙ G) (X : C) :
    ((restrictNatTransEquiv F G).symm α).app ((embedding C).obj X) = α.app X :=
  NatTrans.congr_app ((restrictNatTransEquiv F G).apply_symm_apply α) X

end Restrict

variable [DaggerCategory D] [F.Additive] [G.Additive] [F.PreservesDagger] [G.PreservesDagger]

/-- Unitarity of a natural transformation can be tested on the original objects. -/
theorem isUnitary_app_iff (α : F ⟶ G) :
    (∀ P, IsUnitary (α.app P)) ↔ ∀ X, IsUnitary (α.app ((embedding C).obj X)) := by
  refine ⟨fun h X => h _, fun h P => ?_⟩
  have h₁ : α ≫ α.dagger = 𝟙 F := natTrans_ext fun X => by
    simpa only [NatTrans.comp_app, NatTrans.dagger_app, NatTrans.id_app] using
      (h X).hom_dagger_id
  have h₂ : α.dagger ≫ α = 𝟙 G := natTrans_ext fun X => by
    simpa only [NatTrans.comp_app, NatTrans.dagger_app, NatTrans.id_app] using
      (h X).dagger_hom_id
  simpa only [isUnitary_iff, NatTrans.comp_app, NatTrans.dagger_app, NatTrans.id_app] using
    And.intro (NatTrans.congr_app h₁ P) (NatTrans.congr_app h₂ P)

section Comparison

variable {H : C ⥤ D} (α : embedding C ⋙ F ≅ H) (β : embedding C ⋙ G ≅ H)
  (hα : ∀ X, IsUnitary (α.hom.app X)) (hβ : ∀ X, IsUnitary (β.hom.app X))

/-- The unitary comparison between two additive dagger extensions with specified
unitary identifications of their restrictions with the same functor. -/
def unitaryIsoOfRestrict : F ≅ G :=
  ((restrictNatTransEquiv F G).symm (α.hom ≫ β.inv)).unitaryIso <| by
    refine (isUnitary_app_iff _).2 fun X => ?_
    rw [restrictNatTransEquiv_symm_apply_app_embedding, NatTrans.comp_app]
    have h : dagger (β.hom.app X) = β.inv.app X :=
      (β.app X).dagger_hom_eq_inv_of_isUnitary (hβ X)
    rw [← h]
    exact (hα X).comp (hβ X).dagger

@[simp↓]
theorem unitaryIsoOfRestrict_hom_app_embedding (X : C) :
    (unitaryIsoOfRestrict α β hα hβ).hom.app ((embedding C).obj X) =
      α.hom.app X ≫ β.inv.app X := by
  rw [unitaryIsoOfRestrict, NatTrans.unitaryIso_hom,
    restrictNatTransEquiv_symm_apply_app_embedding, NatTrans.comp_app]

@[simp↓]
theorem unitaryIsoOfRestrict_inv_app_embedding (X : C) :
    (unitaryIsoOfRestrict α β hα hβ).inv.app ((embedding C).obj X) =
      β.hom.app X ≫ α.inv.app X := by
  apply (cancel_epi ((unitaryIsoOfRestrict α β hα hβ).hom.app ((embedding C).obj X))).1
  rw [Iso.hom_inv_id_app, unitaryIsoOfRestrict_hom_app_embedding,
    Category.assoc, β.inv_hom_id_app_assoc, α.hom_inv_id_app]
  simp only [Functor.comp_obj]

/-- The comparison is unitary on all formal projection ranges. -/
theorem isUnitary_unitaryIsoOfRestrict_hom_app (P : FiniteUnitaryCompletion C) :
    IsUnitary ((unitaryIsoOfRestrict α β hα hβ).hom.app P) := by
  refine (Iso.inv_eq_dagger_iff _).mp ?_ P
  rw [unitaryIsoOfRestrict, NatTrans.unitaryIso_inv, NatTrans.unitaryIso_hom]

/-- The comparison intertwines the given identifications on the original category. -/
@[simp]
theorem unitaryIsoOfRestrict_restrict :
    isoWhiskerLeft (embedding C) (unitaryIsoOfRestrict α β hα hβ) ≪≫ β = α := by
  apply Iso.ext
  ext X
  rw [Iso.trans_hom, NatTrans.comp_app, isoWhiskerLeft_hom, whiskerLeft_app,
    unitaryIsoOfRestrict_hom_app_embedding, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- Compatibility on the original category determines the comparison uniquely. -/
theorem eq_unitaryIsoOfRestrict (e : F ≅ G) (he : isoWhiskerLeft (embedding C) e ≪≫ β = α) :
    e = unitaryIsoOfRestrict α β hα hβ := by
  apply Iso.ext
  apply (restrictNatTransEquiv F G).injective
  apply (cancel_mono β.hom).1
  simpa only [restrictNatTransEquiv_apply, Iso.trans_hom, isoWhiskerLeft_hom] using
    congrArg Iso.hom (he.trans (unitaryIsoOfRestrict_restrict α β hα hβ).symm)

include hα hβ in
/-- Given two additive dagger extensions of the same functor, with specified unitary
identifications on the original category, there is a unique unitary natural isomorphism
compatible with those identifications. In particular this compares extensions formed
using different orthogonal sums or different splittings. -/
theorem existsUnique_unitaryIso :
    ∃! e : F ≅ G, (∀ P, IsUnitary (e.hom.app P)) ∧
      isoWhiskerLeft (embedding C) e ≪≫ β = α :=
  ⟨unitaryIsoOfRestrict α β hα hβ, ⟨isUnitary_unitaryIsoOfRestrict_hom_app α β hα hβ,
    unitaryIsoOfRestrict_restrict α β hα hβ⟩, fun e he => eq_unitaryIsoOfRestrict α β hα hβ e he.2⟩

end Comparison

section Lift

variable [IsFinitelyUnitarilyCauchyComplete D] (H : C ⥤ D) [H.Additive] [H.PreservesDagger]

/-- Extend an additive dagger functor to formal projection ranges by splitting its
action on matrices of arrows between orthogonal sums. The extension inherits linearity
from `H` through both steps. -/
abbrev lift : FiniteUnitaryCompletion C ⥤ D :=
  DaggerKaroubi.lift H.liftToOrthogonalBiproducts

/-- The unitary comparison on the original category first identifies the range of the
identity projection with the singleton sum and then projects onto its only summand. -/
def embeddingCompLiftIso : embedding C ⋙ lift H ≅ H :=
  isoWhiskerLeft (Mat_.embedding C)
    (DaggerKaroubi.toDaggerKaroubiCompLiftIso H.liftToOrthogonalBiproducts) ≪≫
      H.embeddingLiftToOrthogonalBiproductsIso

@[simp]
theorem embeddingCompLiftIso_hom_app (X : C) :
    (embeddingCompLiftIso H).hom.app X =
      DaggerKaroubi.liftIsometry H.liftToOrthogonalBiproducts ((embedding C).obj X) ≫
        H.embeddingLiftToOrthogonalBiproductsIso.hom.app X := by
  simp only [embeddingCompLiftIso, Iso.trans_hom, NatTrans.comp_app, isoWhiskerLeft_hom,
    whiskerLeft_app, DaggerKaroubi.toDaggerKaroubiCompLiftIso_hom_app, embedding, Functor.comp_obj]

@[simp]
theorem embeddingCompLiftIso_inv_app (X : C) :
    (embeddingCompLiftIso H).inv.app X =
      H.embeddingLiftToOrthogonalBiproductsIso.inv.app X ≫
        dagger (DaggerKaroubi.liftIsometry H.liftToOrthogonalBiproducts
          ((embedding C).obj X)) := by
  simp only [embeddingCompLiftIso, Iso.trans_inv, NatTrans.comp_app, isoWhiskerLeft_inv,
    whiskerLeft_app, DaggerKaroubi.toDaggerKaroubiCompLiftIso_inv_app, embedding, Functor.comp_obj]

/-- The restriction of the extension is unitarily isomorphic to `H`. -/
theorem isUnitary_embeddingCompLiftIso_hom_app (X : C) :
    IsUnitary ((embeddingCompLiftIso H).hom.app X) := by
  rw [embeddingCompLiftIso_hom_app]
  exact (DaggerKaroubi.isUnitary_liftIsometry_toDaggerKaroubi_obj
    H.liftToOrthogonalBiproducts ((Mat_.embedding C).obj X)).comp
      (H.isUnitary_embeddingLiftToOrthogonalBiproductsIso_hom_app X)

end Lift

section Complete

variable (C) [IsFinitelyUnitarilyCauchyComplete C]

/-- The unitary identification of formal ranges with the images of their evaluations.
It is determined by the restriction to singleton families. -/
def counitIso : lift (𝟭 C) ⋙ embedding C ≅ 𝟭 (FiniteUnitaryCompletion C) :=
  unitaryIsoOfRestrict
    (F := lift (𝟭 C) ⋙ embedding C) (G := 𝟭 (FiniteUnitaryCompletion C))
    (H := embedding C) (isoWhiskerRight (embeddingCompLiftIso (𝟭 C)) (embedding C))
    (embedding C).rightUnitor
    (fun X => (embedding C).map_isUnitary (isUnitary_embeddingCompLiftIso_hom_app _ X))
    (fun _ => IsUnitary.id _)

@[simp↓]
theorem counitIso_hom_app_embedding (X : C) :
    (counitIso C).hom.app ((embedding C).obj X) =
      (embedding C).map ((embeddingCompLiftIso (𝟭 C)).hom.app X) := by
  rw [counitIso, unitaryIsoOfRestrict_hom_app_embedding, isoWhiskerRight_hom,
    whiskerRight_app, rightUnitor_inv_app, Category.comp_id]

@[simp↓]
theorem counitIso_inv_app_embedding (X : C) :
    (counitIso C).inv.app ((embedding C).obj X) =
      (embedding C).map ((embeddingCompLiftIso (𝟭 C)).inv.app X) := by
  rw [counitIso, unitaryIsoOfRestrict_inv_app_embedding, isoWhiskerRight_inv,
    whiskerRight_app, rightUnitor_hom_app]
  simp only [Functor.comp_obj, Functor.id_obj, Category.id_comp]

/-- The counit identifies each formal range unitarily with the image of its evaluation. -/
theorem isUnitary_counitIso_hom_app (P : FiniteUnitaryCompletion C) :
    IsUnitary ((counitIso C).hom.app P) := by
  unfold counitIso
  apply isUnitary_unitaryIsoOfRestrict_hom_app

/-- A finitely unitarily Cauchy complete category is equivalent to its finite unitary
completion. The inverse evaluates a formal range using orthogonal sums and splittings.
Both functors preserve daggers and the unit and counit have unitary components. -/
-- Expose the functor and inverse so the component equations typecheck without transports.
-- Simp needs to compute these implicit endpoints, but typeclass search uses the instances below.
@[expose, implicit_reducible]
def equivalence : C ≌ FiniteUnitaryCompletion C where
  functor := embedding C
  inverse := lift (𝟭 C)
  unitIso := (embeddingCompLiftIso (𝟭 C)).symm
  counitIso := counitIso C
  functor_unitIso_comp X := by
    rw [counitIso_hom_app_embedding C X, Iso.symm_hom, ← Functor.map_comp,
      Iso.inv_hom_id_app]
    exact (embedding C).map_id X

@[simp]
theorem equivalence_functor : (equivalence C).functor = embedding C := (rfl)

@[simp]
theorem equivalence_inverse : (equivalence C).inverse = lift (𝟭 C) := (rfl)

instance : (equivalence C).functor.PreservesDagger := by
  rw [equivalence_functor]
  infer_instance

instance : (equivalence C).inverse.PreservesDagger := by
  rw [equivalence_inverse]
  infer_instance

-- Mathlib infers the corresponding additive and linear instances on the inverse.
instance : (equivalence C).functor.Additive := by
  rw [equivalence_functor]
  infer_instance

instance {R : Type*} [Semiring R] [CategoryTheory.Linear R C] :
    (equivalence C).functor.Linear R := by
  rw [equivalence_functor]
  infer_instance

/-- The unit inserts an object into the evaluation of its singleton family. -/
@[simp]
theorem equivalence_unitIso_hom_app (X : C) :
    (equivalence C).unitIso.hom.app X = (embeddingCompLiftIso (𝟭 C)).inv.app X := (rfl)

/-- The inverse unit evaluates a singleton family. -/
@[simp]
theorem equivalence_unitIso_inv_app (X : C) :
    (equivalence C).unitIso.inv.app X = (embeddingCompLiftIso (𝟭 C)).hom.app X := (rfl)

/-- The unit of the completion equivalence is pointwise unitary. -/
theorem isUnitary_equivalence_unitIso_hom_app (X : C) :
    IsUnitary ((equivalence C).unitIso.hom.app X) := by
  have h := isUnitary_embeddingCompLiftIso_hom_app (𝟭 C)
  rw [equivalence_unitIso_hom_app, (embeddingCompLiftIso (𝟭 C)).inv_eq_dagger_iff.mpr h,
    NatTrans.dagger_app]
  exact (h X).dagger

-- Simplify before the embedding unfolds so the counit rules on singleton families still fire.
/-- The counit identifies the embedded evaluation with the original formal range. -/
@[simp↓]
theorem equivalence_counitIso_hom_app (P : FiniteUnitaryCompletion C) :
    (equivalence C).counitIso.hom.app P = (counitIso C).hom.app P := (rfl)

/-- The inverse counit sends a formal range to its embedded evaluation. -/
@[simp↓]
theorem equivalence_counitIso_inv_app (P : FiniteUnitaryCompletion C) :
    (equivalence C).counitIso.inv.app P = (counitIso C).inv.app P := (rfl)

/-- The counit of the completion equivalence is pointwise unitary. -/
theorem isUnitary_equivalence_counitIso_hom_app (P : FiniteUnitaryCompletion C) :
    IsUnitary ((equivalence C).counitIso.hom.app P) := by
  rw [equivalence_counitIso_hom_app]
  exact isUnitary_counitIso_hom_app C P

instance : (embedding C).IsEquivalence := (equivalence C).isEquivalence_functor

end Complete

end FiniteUnitaryCompletion

end TauCeti
