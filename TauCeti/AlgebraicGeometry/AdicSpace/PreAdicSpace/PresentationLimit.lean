/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.LocalRing
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Units

/-!
# The presentation-limit pre-adic space

The adic spectrum with its presentation-limit presheaf is a pre-adic space when the plus
subring consists of power-bounded elements and contains a ring of definition.
This packages the structure presheaf, local stalks, and residue valuations into a
pre-adic-space object on the adic spectrum for later morphism and sheafiness constructions. Its
stalk valuation at `x` is `presentationLimitStalkValuation`
(`presentationLimitPreAdicSpace_stalkValuation`), so the characterisation of that valuation by
its rational germs applies to it.

Elements of `A` are functions on `Spa(A, A⁺)`: `presentationLimitPreAdicSpaceStructureHom` is the
canonical map from `A` to the sections over an open `U`, where `A` need not be complete. The
function given by `a` is invertible on `U` exactly when `a` vanishes at no point of `U`
(`isUnit_presentationLimitPreAdicSpaceStructureHom_iff`).
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber

universe u

/-- The pre-adic space of an adic spectrum with the completed rational-localisation presheaf.
The valuation at a point is induced on the residue field of its local stalk. -/
-- The body is exposed, as `PreAdicSpace.restrict` is: a point of the adic spectrum must be a point
-- of this pre-adic space, and its stalk the stalk of `presentationLimitPresheafInCommRingCat`, for
-- statements comparing it with restrictions and with `presentationLimitStalkValuation` to
-- typecheck. The propositional `presentationLimitPreAdicSpace_carrier` cannot be rewritten inside
-- the type of a point.
@[expose] noncomputable def presentationLimitPreAdicSpace {A : Type u} [CommRing A]
    [TopologicalSpace A]
    [IsTopologicalRing A] (P : PairOfDefinition A) (Aplus : Subring A)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (hP : P.ringOfDefinition ≤ Aplus) : PreAdicSpace.{u} where
  toPresheafedSpace :=
    { carrier := TopCat.of ↥(spa Aplus)
      presheaf := presentationLimitPresheaf P Aplus }
  isLocalRing x := by
    have e := presentationLimitPresheafInCommRingCat_def P Aplus
    rw [Functor.mapPresheaf_obj_presheaf, ← e]
    exact isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP x
  valuation x := by
    have e := presentationLimitPresheafInCommRingCat_def P Aplus
    -- This transports both the stalk and its local-ring instance in the residue-field type.
    cases e
    exact presentationLimitStalkResidueValuation hAplus hP x

/-- The space underlying the presentation-limit pre-adic space is its adic spectrum. -/
@[simp]
theorem presentationLimitPreAdicSpace_carrier {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (P : PairOfDefinition A) (Aplus : Subring A)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (hP : P.ringOfDefinition ≤ Aplus) :
    ((presentationLimitPreAdicSpace P Aplus hAplus hP).toPresheafedSpace : TopCat) =
      TopCat.of ↥(spa Aplus) :=
  (rfl)

/-- The sections of this pre-adic space form the presentation-limit presheaf. -/
@[simp]
theorem presentationLimitPreAdicSpace_presheaf {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (P : PairOfDefinition A) (Aplus : Subring A)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (hP : P.ringOfDefinition ≤ Aplus) :
    @HEq ((presentationLimitPreAdicSpace P Aplus hAplus hP).toPresheafedSpace.carrier.Presheaf
      CompleteSeparatedTopCommRingCat.{u})
      (presentationLimitPreAdicSpace P Aplus hAplus hP).toPresheafedSpace.presheaf
      ((TopCat.of ↥(spa Aplus)).Presheaf CompleteSeparatedTopCommRingCat.{u})
      (presentationLimitPresheaf P Aplus) :=
  HEq.rfl

/-- Forgetting the topology gives the presentation-limit presheaf of rings. -/
@[simp]
theorem presentationLimitPreAdicSpace_ringPresheaf {A : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] (P : PairOfDefinition A) (Aplus : Subring A)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (hP : P.ringOfDefinition ≤ Aplus) :
    @HEq ((presentationLimitPreAdicSpace P Aplus hAplus hP).toPresheafedSpace.carrier.Presheaf
      CommRingCat.{u})
      ((presentationLimitPreAdicSpace P Aplus hAplus hP).toPresheafedSpace.presheaf ⋙
        TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat)
      ((TopCat.of ↥(spa Aplus)).Presheaf CommRingCat.{u})
      (presentationLimitPresheaf P Aplus ⋙
        TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat) :=
  HEq.rfl

/-- The valuation of a presentation-limit pre-adic space is the stalk residue valuation. -/
@[simp]
theorem presentationLimitPreAdicSpace_valuation {A : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] (P : PairOfDefinition A) (Aplus : Subring A)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (hP : P.ringOfDefinition ≤ Aplus) (x : spa Aplus) :
    HEq ((presentationLimitPreAdicSpace P Aplus hAplus hP).valuation
      ((presentationLimitPreAdicSpace_carrier P Aplus hAplus hP).symm ▸ x))
      (presentationLimitStalkResidueValuation hAplus hP x) :=
  by
    let e := presentationLimitPresheafInCommRingCat_def P Aplus
    -- Transport the stalk and its local-ring instance together in the residue-field type.
    cases e
    exact HEq.rfl

/-- The stalk valuation of the presentation-limit pre-adic space at `x` is
`presentationLimitStalkValuation`, the valuation `v_x` on the stalk glued from the points of the
rational coordinate rings determined by `x`. -/
theorem presentationLimitPreAdicSpace_stalkValuation {A : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] (P : PairOfDefinition A) (Aplus : Subring A)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (hP : P.ringOfDefinition ≤ Aplus) (x : presentationLimitPreAdicSpace P Aplus hAplus hP) :
    (presentationLimitPreAdicSpace P Aplus hAplus hP).stalkValuation x =
      presentationLimitStalkValuation hAplus hP x := by
  rw [PreAdicSpace.stalkValuation_def]
  exact comap_residue_presentationLimitStalkResidueValuation hAplus hP x

/-! ### Elements of `A` as functions -/

section StructureHom

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A) (Aplus : Subring A) (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
  (hP : P.ringOfDefinition ≤ Aplus)

/-- **Elements of `A` as functions on `Spa(A, A⁺)`**: the canonical continuous ring homomorphism
from `A`, which need not be complete, to the sections of the structure presheaf over `U`. -/
noncomputable def presentationLimitPreAdicSpaceStructureHom
    (U : Opens (presentationLimitPreAdicSpace P Aplus hAplus hP)) :
    TopCommRingCat.of A ⟶
      ((presentationLimitPreAdicSpace P Aplus hAplus hP).toPresheafedSpace.presheaf.obj
        (op U)).obj :=
  toPresentationLimitTopHom Aplus U ≫
    (eqToHom (presentationLimitPresheaf_obj P Aplus (op U)).symm).hom

/-- `presentationLimitPreAdicSpaceStructureHom` is the canonical map `toPresentationLimitTopHom` to
the limit that defines the structure presheaf. -/
theorem presentationLimitPreAdicSpaceStructureHom_def
    (U : Opens (presentationLimitPreAdicSpace P Aplus hAplus hP)) :
    presentationLimitPreAdicSpaceStructureHom P Aplus hAplus hP U =
      toPresentationLimitTopHom Aplus U ≫
        (eqToHom (presentationLimitPresheaf_obj P Aplus (op U)).symm).hom :=
  (rfl)

variable {P Aplus}

private theorem toPresentationLimitTopHom_comp_presentationLimitPresheaf_map
    {U V : (Opens ↥(spa Aplus))ᵒᵖ} (i : U ⟶ V) :
    (toPresentationLimitTopHom Aplus U.unop ≫
        (eqToHom (presentationLimitPresheaf_obj P Aplus U).symm).hom) ≫
        ((presentationLimitPresheaf P Aplus).map i).hom =
      toPresentationLimitTopHom Aplus V.unop ≫
        (eqToHom (presentationLimitPresheaf_obj P Aplus V).symm).hom := by
  rw [presentationLimitPresheaf_map, Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ObjectProperty.FullSubcategory.comp_hom,
    toPresentationLimitTopHom_comp_presentationLimitMap_assoc]

variable {hAplus hP}

/-- The functions given by elements of `A` are compatible with restriction. -/
@[reassoc (attr := simp)]
theorem presentationLimitPreAdicSpaceStructureHom_comp_map
    {U V : (Opens (presentationLimitPreAdicSpace P Aplus hAplus hP))ᵒᵖ} (i : U ⟶ V) :
    presentationLimitPreAdicSpaceStructureHom P Aplus hAplus hP U.unop ≫
        ((presentationLimitPreAdicSpace P Aplus hAplus hP).toPresheafedSpace.presheaf.map i).hom =
      presentationLimitPreAdicSpaceStructureHom P Aplus hAplus hP V.unop :=
  -- the presheaf of `presentationLimitPreAdicSpace` is `presentationLimitPresheaf` by definition
  toPresentationLimitTopHom_comp_presentationLimitPresheaf_map i

/-- **An element `a` of `A` is an invertible function on `U` exactly when it vanishes at no point of
`U`.** -/
theorem isUnit_presentationLimitPreAdicSpaceStructureHom_iff
    {U : Opens (presentationLimitPreAdicSpace P Aplus hAplus hP)} {a : A} :
    IsUnit ((presentationLimitPreAdicSpaceStructureHom P Aplus hAplus hP U).val a) ↔
      ∀ x ∈ U, a ∉ (x : spa Aplus).val.supp := by
  refine Iff.trans ?_ (isUnit_toPresentationLimitTopHom_iff (P := P) (V := U) hAplus a)
  -- the identification of the sections over `U` with the limit is an isomorphism of rings
  exact MulEquiv.isUnit_map ((TopCommRingCat.isCompleteSeparated.ι ⋙
    forget₂ TopCommRingCat CommRingCat).mapIso
      (eqToIso (presentationLimitPresheaf_obj P Aplus (op U)).symm)).commRingCatIsoToRingEquiv

end StructureHom

end TauCeti.ValuationSpectrum

end
