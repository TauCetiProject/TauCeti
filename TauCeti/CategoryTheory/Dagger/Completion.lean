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

The finite unitary completion of a C*-category is obtained by forming finite matrices
and then splitting self-adjoint idempotents. Its universal property only uses daggers
and additivity. For a target with finite orthogonal sums and unitary splittings:

* `TauCeti.FiniteUnitaryCompletion.lift` extends additive dagger functors, preserving
  linearity over any common semiring of scalars.
* `TauCeti.FiniteUnitaryCompletion.restrictNatTransEquiv` identifies transformations
  between additive extensions with transformations between their restrictions.
* For dagger functors, restriction detects unitarity. Any two extensions with specified
  unitary comparisons on the original category have a unique compatible unitary
  natural isomorphism, independently of the choices of sums and splittings.

We use `CategoryTheory.Mat_.natTransOfEmbedding` on matrices. On projection ranges we
adapt the retract formula of Mathlib’s
`CategoryTheory.Idempotents.whiskeringLeftObjToKaroubiFullyFaithful`
to the full subcategory of self-adjoint idempotents.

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

namespace DaggerKaroubi

variable {C D : Type*} [Category* C] [DaggerCategory C] [Category* D]
  {F G : DaggerKaroubi C ⥤ D}

/-- The adjoints of the canonical isometries intertwine the underlying arrows. -/
@[reassoc]
theorem dagger_ι_comp {P Q : DaggerKaroubi C} (f : P ⟶ Q) :
    dagger (ι P) ≫ f = (toDaggerKaroubi C).map f.hom.f ≫ dagger (ι Q) := by
  simpa using congrArg dagger (comp_ι (dagger f))

private def extendNatTrans (α : toDaggerKaroubi C ⋙ F ⟶ toDaggerKaroubi C ⋙ G) : F ⟶ G where
  app P := F.map (ι P) ≫ α.app P.obj.X ≫ G.map (dagger (ι P))
  naturality P Q f := by
    have h := α.naturality f.hom.f
    simp only [Functor.comp_map] at h
    rw [Category.assoc, Category.assoc, ← F.map_comp_assoc, comp_ι,
      F.map_comp_assoc, reassoc_of% h, ← G.map_comp, ← dagger_ι_comp, G.map_comp]

/-- Restriction to the original category is a bijection on natural transformations
out of the dagger Karoubi envelope, with no completeness assumption on the target. -/
def restrictNatTransEquiv (F G : DaggerKaroubi C ⥤ D) :
    (F ⟶ G) ≃ (toDaggerKaroubi C ⋙ F ⟶ toDaggerKaroubi C ⋙ G) where
  toFun := whiskerLeft (toDaggerKaroubi C)
  invFun := extendNatTrans
  left_inv α := by
    ext P
    simp only [extendNatTrans, whiskerLeft_app, α.naturality_assoc, ← G.map_comp,
      ι_comp_dagger_ι, G.map_id, Category.comp_id]
  right_inv α := by
    ext X
    have h : ι ((toDaggerKaroubi C).obj X) = 𝟙 ((toDaggerKaroubi C).obj X) := by
      ext
      simp
    simp only [whiskerLeft_app, extendNatTrans, h, dagger_id,
      toDaggerKaroubi_obj_obj, Idempotents.toKaroubi_obj_X]
    -- The middle component has endpoints expressed through the composite functors.
    erw [F.map_id, G.map_id, Category.id_comp, Category.comp_id]

@[simp]
theorem restrictNatTransEquiv_apply (α : F ⟶ G) :
    restrictNatTransEquiv F G α = whiskerLeft (toDaggerKaroubi C) α := (rfl)

/-- The component on a projection range is the compression to that range. -/
@[simp]
theorem restrictNatTransEquiv_symm_apply_app
    (α : toDaggerKaroubi C ⋙ F ⟶ toDaggerKaroubi C ⋙ G) (P : DaggerKaroubi C) :
    ((restrictNatTransEquiv F G).symm α).app P =
      F.map (ι P) ≫ α.app P.obj.X ≫ G.map (dagger (ι P)) := (rfl)

end DaggerKaroubi

variable (C : Type*) [Category* C] [Preadditive C] [DaggerCategory C] [DaggerPreadditive C]

/-- Formal projection ranges in finite families of objects of `C`. For a C*-category
this is its finite unitary Cauchy completion. -/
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
    (h : ∀ X, α.app ((embedding C).obj X) = β.app ((embedding C).obj X)) : α = β :=
  (DaggerKaroubi.restrictNatTransEquiv F G).injective
    (Mat_.natTrans_ext_on_embedding h)

section Restrict

variable (F G : FiniteUnitaryCompletion C ⥤ D) [F.Additive] [G.Additive]

/-- Restriction is a bijection on natural transformations between additive functors.
Even if the target lacks finite biproducts, we can extend a transformation inside
its matrix category and pull it back along the fully faithful embedding. -/
def restrictNatTransEquiv : (F ⟶ G) ≃ (embedding C ⋙ F ⟶ embedding C ⋙ G) :=
  Equiv.ofBijective (whiskerLeft (embedding C)) <| by
    refine ⟨fun _ _ h => natTrans_ext (NatTrans.congr_app h), fun α => ?_⟩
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

/-- Given two additive dagger extensions of the same functor, with specified unitary
identifications on the original category, there is a unique unitary natural isomorphism
compatible with those identifications. In particular this compares extensions formed
using different orthogonal sums or different splittings. -/
theorem existsUnique_unitaryIso {H : C ⥤ D}
    (α : embedding C ⋙ F ≅ H) (β : embedding C ⋙ G ≅ H)
    (hα : ∀ X, IsUnitary (α.hom.app X)) (hβ : ∀ X, IsUnitary (β.hom.app X)) :
    ∃! e : F ≅ G, (∀ P, IsUnitary (e.hom.app P)) ∧
      isoWhiskerLeft (embedding C) e ≪≫ β = α := by
  let γ := (restrictNatTransEquiv F G).symm (α.hom ≫ β.inv)
  have hγ : whiskerLeft (embedding C) γ = α.hom ≫ β.inv := by
    rw [← restrictNatTransEquiv_apply]
    exact Equiv.apply_symm_apply _ _
  have hu : ∀ P, IsUnitary (γ.app P) := by
    refine (isUnitary_app_iff γ).2 fun X => ?_
    have h := NatTrans.congr_app hγ X
    rw [whiskerLeft_app, NatTrans.comp_app] at h
    have hβX : dagger (β.hom.app X) = β.inv.app X :=
      (β.app X).dagger_hom_eq_inv_of_isUnitary (hβ X)
    rw [h, ← hβX]
    exact (hα X).comp (hβ X).dagger
  refine ⟨γ.unitaryIso hu, ⟨by rw [NatTrans.unitaryIso_hom]; exact hu, ?_⟩, ?_⟩
  · apply Iso.ext
    rw [Iso.trans_hom, isoWhiskerLeft_hom, NatTrans.unitaryIso_hom, hγ,
      Category.assoc, β.inv_hom_id, Category.comp_id]
  · intro e he
    apply Iso.ext
    apply (restrictNatTransEquiv F G).injective
    rw [NatTrans.unitaryIso_hom, restrictNatTransEquiv_apply, restrictNatTransEquiv_apply, hγ]
    have h := congrArg Iso.hom he.2
    rw [Iso.trans_hom, isoWhiskerLeft_hom] at h
    rw [← h, Category.assoc, β.hom_inv_id, Category.comp_id]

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
    whiskerLeft_app, DaggerKaroubi.toDaggerKaroubiCompLiftIso_hom_app]
  rfl

@[simp]
theorem embeddingCompLiftIso_inv_app (X : C) :
    (embeddingCompLiftIso H).inv.app X =
      H.embeddingLiftToOrthogonalBiproductsIso.inv.app X ≫
        dagger (DaggerKaroubi.liftIsometry H.liftToOrthogonalBiproducts
          ((embedding C).obj X)) := by
  simp only [embeddingCompLiftIso, Iso.trans_inv, NatTrans.comp_app, isoWhiskerLeft_inv,
    whiskerLeft_app, DaggerKaroubi.toDaggerKaroubiCompLiftIso_inv_app]
  rfl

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

private theorem exists_counitIso :
    ∃ e : lift (𝟭 C) ⋙ embedding C ≅ 𝟭 (FiniteUnitaryCompletion C),
      (∀ P, IsUnitary (e.hom.app P)) ∧
        ∀ X, e.hom.app ((embedding C).obj X) =
          (embedding C).map ((embeddingCompLiftIso (𝟭 C)).hom.app X) := by
  obtain ⟨e, ⟨hu, he⟩, _⟩ := existsUnique_unitaryIso
    (F := lift (𝟭 C) ⋙ embedding C) (G := 𝟭 (FiniteUnitaryCompletion C))
    (H := embedding C) (isoWhiskerRight (embeddingCompLiftIso (𝟭 C)) (embedding C))
    (embedding C).rightUnitor
    (fun X => (embedding C).map_isUnitary (isUnitary_embeddingCompLiftIso_hom_app _ X))
    (fun X => IsUnitary.id _)
  refine ⟨e, hu, fun X => ?_⟩
  have h := NatTrans.congr_app (congrArg Iso.hom he) X
  rw [Iso.trans_hom, NatTrans.comp_app, isoWhiskerLeft_hom, whiskerLeft_app,
    rightUnitor_hom_app, isoWhiskerRight_hom, whiskerRight_app] at h
  exact (Category.comp_id _).symm.trans h

/-- The unitary identification of formal ranges with the images of their evaluations.
It is determined by the restriction to singleton families. -/
def counitIso : lift (𝟭 C) ⋙ embedding C ≅ 𝟭 (FiniteUnitaryCompletion C) :=
  (exists_counitIso C).choose

@[simp↓]
theorem counitIso_hom_app_embedding (X : C) :
    (counitIso C).hom.app ((embedding C).obj X) =
      (embedding C).map ((embeddingCompLiftIso (𝟭 C)).hom.app X) :=
  (exists_counitIso C).choose_spec.2 X

@[simp↓]
theorem counitIso_inv_app_embedding (X : C) :
    (counitIso C).inv.app ((embedding C).obj X) =
      (embedding C).map ((embeddingCompLiftIso (𝟭 C)).inv.app X) := by
  apply (cancel_epi ((counitIso C).hom.app ((embedding C).obj X))).1
  rw [Iso.hom_inv_id_app, counitIso_hom_app_embedding, ← Functor.map_comp,
    Iso.hom_inv_id_app]
  exact ((embedding C).map_id _).symm

/-- The counit identifies each formal range unitarily with the image of its evaluation. -/
theorem isUnitary_counitIso_hom_app (P : FiniteUnitaryCompletion C) :
    IsUnitary ((counitIso C).hom.app P) :=
  (exists_counitIso C).choose_spec.1 P

/-- A finitely unitarily Cauchy complete category is equivalent to its finite unitary
completion. The inverse evaluates a formal range using orthogonal sums and splittings.
Both functors preserve daggers and the unit and counit have unitary components. -/
-- The two functors must reduce for their linear and dagger instances to synthesize.
@[expose, reducible]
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

@[simp]
theorem equivalence_unitIso : (equivalence C).unitIso = (embeddingCompLiftIso (𝟭 C)).symm :=
  (rfl)

/-- The unit of the completion equivalence is pointwise unitary. -/
theorem isUnitary_equivalence_unitIso_hom_app (X : C) :
    IsUnitary ((equivalence C).unitIso.hom.app X) := by
  have h := isUnitary_embeddingCompLiftIso_hom_app (𝟭 C)
  rw [equivalence_unitIso, Iso.symm_hom, (embeddingCompLiftIso (𝟭 C)).inv_eq_dagger_iff.mpr h,
    NatTrans.dagger_app]
  exact (h X).dagger

@[simp]
theorem equivalence_counitIso : (equivalence C).counitIso = counitIso C := (rfl)

instance : (embedding C).IsEquivalence := (equivalence C).isEquivalence_functor

end Complete

end FiniteUnitaryCompletion

end TauCeti
