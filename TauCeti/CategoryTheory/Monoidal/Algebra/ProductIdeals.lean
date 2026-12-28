/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark and Codex -/

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Subobject.FactorThru
public import Mathlib.CategoryTheory.Subobject.Limits
public import TauCeti.CategoryTheory.Idempotents.OrthogonalFamily
public import TauCeti.CategoryTheory.Monoidal.Bimod.Enrichment
public import TauCeti.CategoryTheory.Subobject.Image

/-!
# Two-sided ideals of finite products of monoid objects

The component units split each two-sided ideal into a family of subobjects of the factors.
The component subobject is the image under projection, or equivalently the pullback along
the summand inclusion. The inverse construction assembles the component inclusions by biproduct.

When tensoring on either side preserves epimorphisms, ideal multiplication is computed by the
image of the actual multiplication map. The same order isomorphism computes this product and
each positive power componentwise. A product of monoids with simple regular bimodules has
only the zero nilpotent ideal, as in Theorem 7.1(iv) ⇒ (iii) of
[Coulembier–Stroiński–Zorman](https://arxiv.org/abs/2501.06629).
-/

@[expose] public section
noncomputable section

universe v u w

open CategoryTheory Limits MonoidalCategory
open scoped MonObj

namespace CategoryTheory.Mon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
variable {J : Type w} (A : J → Mon C)
variable [HasBiproduct (fun j => (A j).X)]

/-- The underlying object of the product monoid is the biproduct of the factors. -/
abbrev biproductObj : C := ⨁ fun j => (A j).X

/-- The product monoid structure on the biproduct, with componentwise multiplication. -/
@[instance_reducible]
def biproductMonObj : MonObj (biproductObj A) where
  one := biproduct.lift fun j => η[(A j).X]
  mul := biproduct.lift fun j =>
    (biproduct.π (fun i => (A i).X) j ⊗ₘ biproduct.π (fun i => (A i).X) j) ≫ μ[(A j).X]
  one_mul := by
    apply biproduct.hom_ext
    intro j
    simp only [Category.assoc, biproduct.lift_π, whiskerRight_comp_tensorHom_assoc,
      MonObj.one_mul_hom]
  mul_one := by
    apply biproduct.hom_ext
    intro j
    simp only [Category.assoc, biproduct.lift_π, whiskerLeft_comp_tensorHom_assoc,
      MonObj.mul_one_hom]
  mul_assoc := by
    apply biproduct.hom_ext
    intro j
    simp only [Category.assoc, biproduct.lift_π, whiskerRight_comp_tensorHom_assoc,
      whiskerLeft_comp_tensorHom_assoc]
    rw [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
      ← associator_naturality_assoc, ← MonObj.mul_assoc]

/-- The product of the given monoid objects, realized on their biproduct. -/
abbrev biproductMon : Mon C :=
  letI := biproductMonObj A
  Mon.mk (biproductObj A)

/-- Projection from the biproduct monoid to one of its factors. -/
def biproductMonπ (j : J) : biproductMon A ⟶ A j :=
  Mon.Hom.mk' (biproduct.π (fun i => (A i).X) j)
    (biproduct.lift_π _ _) (biproduct.lift_π _ _)

@[simp]
theorem biproductMonπ_hom (j : J) :
    (biproductMonπ A j).hom = biproduct.π (fun i => (A i).X) j := rfl

@[reassoc, simp]
theorem biproductMon_one_π (j : J) :
    (biproductMonObj A).one ≫ biproduct.π (fun i => (A i).X) j = η[(A j).X] :=
  biproduct.lift_π _ _

@[reassoc]
theorem biproductMon_mul_π (j : J) :
    (biproductMonObj A).mul ≫ biproduct.π (fun i => (A i).X) j =
      (biproduct.π (fun i => (A i).X) j ⊗ₘ biproduct.π (fun i => (A i).X) j) ≫
        μ[(A j).X] :=
  biproduct.lift_π _ _

/-- The biproduct realizes the categorical product of the monoid objects. -/
def biproductMonIsLimit : IsLimit (Fan.mk (biproductMon A) (biproductMonπ A)) := by
  refine Fan.IsLimit.mk _ (fun s => ?_) (fun s j => ?_) (fun s f hf => ?_)
  · let t := biproduct.lift fun j => (s.proj j).hom
    refine Mon.Hom.mk' t ?_ ?_
    · apply biproduct.hom_ext
      intro j
      simp only [Category.assoc, t, biproduct.lift_π, biproductMon_one_π, IsMonHom.one_hom]
    · apply biproduct.hom_ext
      intro j
      simp only [Category.assoc, t, biproduct.lift_π, biproductMon_mul_π,
        tensorHom_comp_tensorHom_assoc, IsMonHom.mul_hom]
  · apply Mon.Hom.ext
    exact biproduct.lift_π _ _
  · apply Mon.Hom.ext
    apply biproduct.hom_ext
    intro j
    have h := congrArg Mon.Hom.hom (hf j)
    change f.hom ≫ biproduct.π (fun i => (A i).X) j = (s.proj j).hom at h
    rw [biproduct.lift_π]
    exact h

end CategoryTheory.Mon

namespace CategoryTheory.Mon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
variable [MonoidalPreadditive C]
variable {J : Type w} (A : J → Mon C)
variable [HasBiproduct (fun j => (A j).X)]

/-- Multiplication on the left of a summand uses only that summand's projection. -/
@[reassoc]
theorem biproductMon_whiskerLeft_ι_mul (j : J) :
    ((biproductMon A).X ◁ biproduct.ι (fun i => (A i).X) j) ≫ (biproductMonObj A).mul =
      (biproduct.π (fun i => (A i).X) j ▷ (A j).X) ≫
        μ[(A j).X] ≫ biproduct.ι (fun i => (A i).X) j := by
  apply biproduct.hom_ext
  intro k
  simp only [Category.assoc, biproductMon_mul_π, whiskerLeft_comp_tensorHom_assoc]
  by_cases h : j = k
  · subst k
    simp [tensorHom_id]
  · simp [biproduct.ι_π_ne _ h]

/-- Multiplication on the right of a summand uses only that summand's projection. -/
@[reassoc]
theorem biproductMon_ι_whiskerRight_mul (j : J) :
    (biproduct.ι (fun i => (A i).X) j ▷ (biproductMon A).X) ≫ (biproductMonObj A).mul =
      ((A j).X ◁ biproduct.π (fun i => (A i).X) j) ≫
        μ[(A j).X] ≫ biproduct.ι (fun i => (A i).X) j := by
  apply biproduct.hom_ext
  intro k
  simp only [Category.assoc, biproductMon_mul_π, whiskerRight_comp_tensorHom_assoc]
  by_cases h : j = k
  · subst k
    simp [id_tensorHom]
  · simp [biproduct.ι_π_ne _ h]

/-- Left multiplication by the unit of the chosen factor is the summand projector. -/
theorem biproductMon_componentUnit_mul (j : J) :
    ((η[(A j).X] ≫ biproduct.ι (fun i => (A i).X) j) ▷ (biproductMon A).X) ≫
        (biproductMonObj A).mul =
      (λ_ (biproductMon A).X).hom ≫
        biproduct.π (fun i => (A i).X) j ≫ biproduct.ι (fun i => (A i).X) j := by
  rw [comp_whiskerRight_assoc, biproductMon_ι_whiskerRight_mul,
    ← tensorHom_def_assoc, MonObj.one_mul_hom_assoc]

end CategoryTheory.Mon

namespace CategoryTheory.Mon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A subobject of a monoid is a two-sided ideal if multiplication from both sides
factors through its monomorphism. -/
def IsTwoSidedIdeal (R : Mon C) (I : Subobject R.X) : Prop :=
  I.Factors ((R.X ◁ I.arrow) ≫ μ[R.X]) ∧ I.Factors ((I.arrow ▷ R.X) ≫ μ[R.X])

/-- The ordered type of two-sided ideal subobjects of a monoid. -/
@[ext]
structure TwoSidedIdeal (R : Mon C) where
  /-- The underlying subobject. -/
  val : Subobject R.X
  /-- Stability of the subobject under both regular actions. -/
  property : IsTwoSidedIdeal R val

instance (R : Mon C) : PartialOrder (TwoSidedIdeal R) :=
  PartialOrder.lift TwoSidedIdeal.val (fun _ _ => TwoSidedIdeal.ext)

/-- Stability of a subobject represented by a monomorphism can be checked on its source. -/
theorem isTwoSidedIdeal_mk_iff (R : Mon C) {D : C} (m : D ⟶ R.X) [Mono m] :
    IsTwoSidedIdeal R (Subobject.mk m) ↔
      (Subobject.mk m).Factors ((R.X ◁ m) ≫ μ[R.X]) ∧
      (Subobject.mk m).Factors ((m ▷ R.X) ≫ μ[R.X]) := by
  let e := Subobject.underlyingIso m
  have hL : (R.X ◁ (Subobject.mk m).arrow) ≫ μ[R.X] =
      (R.X ◁ e.hom) ≫ ((R.X ◁ m) ≫ μ[R.X]) := by
    rw [← whiskerLeft_comp_assoc, Subobject.underlyingIso_hom_comp_eq_mk]
  have hR : ((Subobject.mk m).arrow ▷ R.X) ≫ μ[R.X] =
      (e.hom ▷ R.X) ≫ ((m ▷ R.X) ≫ μ[R.X]) := by
    rw [← comp_whiskerRight_assoc, Subobject.underlyingIso_hom_comp_eq_mk]
  unfold IsTwoSidedIdeal
  constructor
  · rintro ⟨hl, hr⟩
    rw [hL] at hl
    rw [hR] at hr
    refine ⟨?_, ?_⟩
    · simpa only [← whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc] using
        Subobject.factors_of_factors_right (R.X ◁ e.inv) hl
    · simpa only [← comp_whiskerRight_assoc, Iso.inv_hom_id_assoc] using
        Subobject.factors_of_factors_right (e.inv ▷ R.X) hr
  · rintro ⟨hl, hr⟩
    rw [hL, hR]
    exact ⟨Subobject.factors_of_factors_right _ hl, Subobject.factors_of_factors_right _ hr⟩

section

variable [Preadditive C] [MonoidalPreadditive C]
variable {J : Type w} (A : J → Mon C)
variable [HasBiproduct (fun j => (A j).X)]

/-! The projectors preserve an ideal because the component units act by multiplication. -/

/-- The ambient summand projector factors through every two-sided ideal. -/
theorem factors_biproductProjector (I : TwoSidedIdeal (biproductMon A)) (j : J) :
    I.val.Factors (I.val.arrow ≫ biproduct.π (fun i => (A i).X) j ≫
      biproduct.ι (fun i => (A i).X) j) := by
  let e := η[(A j).X] ≫ biproduct.ι (fun i => (A i).X) j
  have h := Subobject.factors_of_factors_right
    ((λ_ (I.val : C)).inv ≫ (e ▷ (I.val : C))) I.property.1
  rwa [Category.assoc, ← tensorHom_def_assoc, leftUnitor_inv_comp_tensorHom_assoc,
    biproductMon_componentUnit_mul, Iso.inv_hom_id_assoc] at h

/-- The summand projector on an ideal, obtained by left multiplication by the component unit. -/
def idealProjector (I : TwoSidedIdeal (biproductMon A)) (j : J) : (I.val : C) ⟶ I.val :=
  I.val.factorThru _ (factors_biproductProjector A I j)

@[reassoc, simp]
theorem idealProjector_arrow (I : TwoSidedIdeal (biproductMon A)) (j : J) :
    idealProjector A I j ≫ I.val.arrow =
      I.val.arrow ≫ biproduct.π (fun i => (A i).X) j ≫ biproduct.ι (fun i => (A i).X) j :=
  Subobject.factorThru_arrow _ _ _

theorem idealProjector_idempotent (I : TwoSidedIdeal (biproductMon A)) (j : J) :
    idealProjector A I j ≫ idealProjector A I j = idealProjector A I j := by
  apply (cancel_mono I.val.arrow).mp
  simp [idealProjector_arrow_assoc]

theorem idealProjector_orthogonal (I : TwoSidedIdeal (biproductMon A)) {j k : J} (h : j ≠ k) :
    idealProjector A I j ≫ idealProjector A I k = 0 := by
  apply (cancel_mono I.val.arrow).mp
  simp [idealProjector_arrow_assoc, biproduct.ι_π_ne_assoc _ h]

open scoped BigOperators in
theorem sum_idealProjector [Fintype J] (I : TwoSidedIdeal (biproductMon A)) :
    (∑ j, idealProjector A I j) = 𝟙 _ := by
  apply (cancel_mono I.val.arrow).mp
  simp only [Preadditive.sum_comp, idealProjector_arrow, Category.id_comp,
    ← Preadditive.comp_sum, biproduct.total, Category.comp_id]

/-- The component projectors form a complete orthogonal family on an ideal. -/
theorem completeIdealProjectors [Fintype J] (I : TwoSidedIdeal (biproductMon A)) :
    CompleteOrthogonalIdempotents (fun j => (End.of (idealProjector A I j))) where
  idem j := congrArg End.of (idealProjector_idempotent A I j)
  ortho _ _ h := congrArg End.of (idealProjector_orthogonal A I h.symm)
  complete := by
    have h := sum_idealProjector A I
    change (∑ j, (End.of (idealProjector A I j)).asHom) = (1 : End (I.val : C)).asHom at h
    rw [← End.sum_asHom] at h
    exact End.ext h

variable [IsIdempotentComplete C]

/-- The proof that the projector onto the chosen component of the ideal is idempotent. -/
abbrev idealProjectorIdempotent (I : TwoSidedIdeal (biproductMon A)) (j : J) :
    IsIdempotentElem (End.of (idealProjector A I j)) :=
  congrArg End.of (idealProjector_idempotent A I j)

/-- The split projectors exhibit the ideal as a biproduct of its components. -/
def idealSummandBiconeIsBilimit [Fintype J] (I : TwoSidedIdeal (biproductMon A)) :
    (completeIdealProjectors A I).imageBicone.IsBilimit :=
  (completeIdealProjectors A I).imageBiconeIsBilimit

/-- The split summand of the ideal maps into the corresponding factor. -/
def idealSummandArrow (I : TwoSidedIdeal (biproductMon A)) (j : J) :
    (idealProjectorIdempotent A I j).image ⟶ (A j).X :=
  (idealProjectorIdempotent A I j).imageι ≫ I.val.arrow ≫ biproduct.π (fun i => (A i).X) j

@[reassoc, simp]
theorem idealSummandArrow_comp_ι (I : TwoSidedIdeal (biproductMon A)) (j : J) :
    idealSummandArrow A I j ≫ biproduct.ι (fun i => (A i).X) j =
      (idealProjectorIdempotent A I j).imageι ≫ I.val.arrow := by
  rw [idealSummandArrow, Category.assoc, Category.assoc, ← idealProjector_arrow]
  exact (idealProjectorIdempotent A I j).imageι_comp_asHom_assoc I.val.arrow

@[reassoc, simp]
theorem imageπ_comp_idealSummandArrow (I : TwoSidedIdeal (biproductMon A)) (j : J) :
    (idealProjectorIdempotent A I j).imageπ ≫ idealSummandArrow A I j =
      I.val.arrow ≫ biproduct.π (fun i => (A i).X) j := by
  rw [idealSummandArrow, ← Category.assoc, (idealProjectorIdempotent A I j).imageπ_comp_imageι,
    idealProjector_arrow_assoc]
  simp

instance (I : TwoSidedIdeal (biproductMon A)) (j : J) : Mono (idealSummandArrow A I j) := by
  constructor
  intro Z f g h
  have hw := congrArg (· ≫ biproduct.ι (fun i => (A i).X) j) h
  simpa only [Category.assoc, idealSummandArrow_comp_ι, cancel_mono] using hw

/-- The monomorphism from the split summand represents the image of the ideal under projection. -/
theorem mk_idealSummandArrow_eq_image [Balanced C] [HasImages C] [HasEqualizers C]
    (I : TwoSidedIdeal (biproductMon A)) (j : J) :
    Subobject.mk (idealSummandArrow A I j) =
      imageSubobject (I.val.arrow ≫ biproduct.π (fun i => (A i).X) j) := by
  rw [← imageπ_comp_idealSummandArrow A I j, imageSubobject_comp_eq_of_epi,
    imageSubobject_mono]

/-- The same monomorphism represents the inverse image along the summand inclusion. -/
theorem mk_idealSummandArrow_eq_pullback [HasPullbacks C]
    (I : TwoSidedIdeal (biproductMon A)) (j : J) :
    Subobject.mk (idealSummandArrow A I j) =
      (Subobject.pullback (biproduct.ι (fun i => (A i).X) j)).obj I.val := by
  let ι := biproduct.ι (fun i => (A i).X) j
  rw [Subobject.pullback_obj]
  apply le_antisymm
  · refine Subobject.mk_le_mk_of_comm
      (pullback.lift (idealProjectorIdempotent A I j).imageι (idealSummandArrow A I j) ?_) ?_
    · exact (idealSummandArrow_comp_ι A I j).symm
    · exact pullback.lift_snd _ _ _
  · refine Subobject.mk_le_mk_of_comm
      (pullback.fst I.val.arrow ι ≫ (idealProjectorIdempotent A I j).imageπ) ?_
    rw [Category.assoc, imageπ_comp_idealSummandArrow, pullback.condition_assoc]
    simp [ι]

end

section

variable [Abelian C] [MonoidalPreadditive C]
variable {J : Type w} (A : J → Mon C)
variable [HasBiproduct (fun j => (A j).X)]

/-- The component of a two-sided ideal in the corresponding factor. -/
def idealComponent (I : TwoSidedIdeal (biproductMon A)) (j : J) : TwoSidedIdeal (A j) := by
  let P := (biproductMon A).X
  let S := idealProjectorIdempotent A I j
  let ι := biproduct.ι (fun i => (A i).X) j
  refine ⟨Subobject.mk (idealSummandArrow A I j), (isTwoSidedIdeal_mk_iff _ _).mpr ⟨?_, ?_⟩⟩
  · let act := I.val.factorThru _ I.property.1
    apply (Subobject.mk_factors_iff _ _).mpr
    refine ⟨(ι ▷ S.image) ≫ (P ◁ S.imageι) ≫ act ≫ S.imageπ, ?_⟩
    change ((ι ▷ S.image) ≫ (P ◁ S.imageι) ≫ act ≫ S.imageπ) ≫ idealSummandArrow A I j =
      ((A j).X ◁ idealSummandArrow A I j) ≫ μ[(A j).X]
    simp only [Category.assoc]
    simp only [imageπ_comp_idealSummandArrow, act, Subobject.factorThru_arrow_assoc, Category.assoc]
    change (ι ▷ S.image) ≫ (P ◁ S.imageι) ≫ (P ◁ I.val.arrow) ≫
      (biproductMonObj A).mul ≫ _ = _
    rw [biproductMon_mul_π A j, ← whiskerLeft_comp_assoc, whiskerLeft_comp_tensorHom_assoc,
      whiskerRight_comp_tensorHom_assoc]
    simp [ι, idealSummandArrow]
  · let act := I.val.factorThru _ I.property.2
    apply (Subobject.mk_factors_iff _ _).mpr
    refine ⟨(S.image ◁ ι) ≫ (S.imageι ▷ P) ≫ act ≫ S.imageπ, ?_⟩
    change ((S.image ◁ ι) ≫ (S.imageι ▷ P) ≫ act ≫ S.imageπ) ≫ idealSummandArrow A I j =
      (idealSummandArrow A I j ▷ (A j).X) ≫ μ[(A j).X]
    simp only [Category.assoc]
    simp only [imageπ_comp_idealSummandArrow, act, Subobject.factorThru_arrow_assoc, Category.assoc]
    change (S.image ◁ ι) ≫ (S.imageι ▷ P) ≫ (I.val.arrow ▷ P) ≫
      (biproductMonObj A).mul ≫ _ = _
    rw [biproductMon_mul_π A j, ← comp_whiskerRight_assoc, whiskerRight_comp_tensorHom_assoc,
      whiskerLeft_comp_tensorHom_assoc]
    simp [ι, idealSummandArrow]

/-- The component ideal is the image under the projection to the factor. -/
theorem idealComponent_eq_image (I : TwoSidedIdeal (biproductMon A)) (j : J) :
    (idealComponent A I j).val =
      imageSubobject (I.val.arrow ≫ biproduct.π (fun i => (A i).X) j) :=
  mk_idealSummandArrow_eq_image A I j

/-- The component ideal is the inverse image along the inclusion of the factor. -/
theorem idealComponent_eq_pullback (I : TwoSidedIdeal (biproductMon A)) (j : J) :
    (idealComponent A I j).val =
      (Subobject.pullback (biproduct.ι (fun i => (A i).X) j)).obj I.val :=
  mk_idealSummandArrow_eq_pullback A I j

variable [Finite J]

local instance : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts

/-- The biproduct of the component ideal inclusions. -/
def idealBiproductArrow (I : ∀ j, TwoSidedIdeal (A j)) :
    (⨁ fun j => ((I j).val : C)) ⟶ (biproductMon A).X :=
  biproduct.map fun j => (I j).val.arrow

instance (I : ∀ j, TwoSidedIdeal (A j)) : Mono (idealBiproductArrow A I) :=
  biproduct.map_mono (fun j => (I j).val.arrow)

/-- The tuple of two-sided ideals determines an ideal of the product via the biproduct mono. -/
def idealBiproduct (I : ∀ j, TwoSidedIdeal (A j)) : TwoSidedIdeal (biproductMon A) := by
  let X := fun j => (A j).X
  let Y := fun j => ((I j).val : C)
  let m := idealBiproductArrow A I
  let φ := fun j => biproduct.π X j
  let ψ := fun j => biproduct.π Y j
  let l := fun j => (I j).val.factorThru _ (I j).property.1
  let r := fun j => (I j).val.factorThru _ (I j).property.2
  refine ⟨Subobject.mk m, (isTwoSidedIdeal_mk_iff _ _).mpr ⟨?_, ?_⟩⟩
  · let action := biproduct.lift fun j => (φ j ⊗ₘ ψ j) ≫ l j
    apply (Subobject.mk_factors_iff _ _).mpr
    refine ⟨action, ?_⟩
    change action ≫ m = (biproductObj A ◁ m) ≫ (biproductMonObj A).mul
    apply biproduct.hom_ext
    intro j
    simp only [Category.assoc, m, idealBiproductArrow, biproduct.map_π,
      biproductMon_mul_π, whiskerLeft_comp_tensorHom_assoc]
    rw [← Category.assoc action, biproduct.lift_π]
    simp only [l, φ, ψ, Category.assoc, Subobject.factorThru_arrow]
    exact tensorHom_comp_whiskerLeft_assoc _ _ _ _
  · let action := biproduct.lift fun j => (ψ j ⊗ₘ φ j) ≫ r j
    apply (Subobject.mk_factors_iff _ _).mpr
    refine ⟨action, ?_⟩
    change action ≫ m = (m ▷ biproductObj A) ≫ (biproductMonObj A).mul
    apply biproduct.hom_ext
    intro j
    simp only [Category.assoc, m, idealBiproductArrow, biproduct.map_π,
      biproductMon_mul_π, whiskerRight_comp_tensorHom_assoc]
    rw [← Category.assoc action, biproduct.lift_π]
    simp only [r, φ, ψ, Category.assoc, Subobject.factorThru_arrow]
    exact tensorHom_comp_whiskerRight_assoc _ _ _ _

@[simp]
theorem idealComponent_idealBiproduct (I : ∀ j, TwoSidedIdeal (A j)) (j : J) :
    idealComponent A (idealBiproduct A I) j = I j := by
  apply TwoSidedIdeal.ext
  rw [idealComponent_eq_image]
  let m := idealBiproductArrow A I
  let π := biproduct.π (fun i => (A i).X) j
  change imageSubobject ((Subobject.mk m).arrow ≫ π) = _
  calc
    _ = imageSubobject ((Subobject.underlyingIso m).hom ≫ m ≫ π) :=
      congrArg (fun f => imageSubobject f) (Subobject.underlyingIso_hom_comp_eq_mk_assoc m π).symm
    _ = imageSubobject (m ≫ π) := imageSubobject_comp_eq_of_epi _ _
    _ = imageSubobject (biproduct.π (fun j => ((I j).val : C)) j ≫ (I j).val.arrow) :=
      congrArg (fun f => imageSubobject f) (biproduct.map_π (fun j => (I j).val.arrow) j)
    _ = (I j).val := by
      rw [imageSubobject_comp_eq_of_epi, imageSubobject_mono, Subobject.mk_arrow]

@[simp]
theorem idealBiproduct_idealComponent (I : TwoSidedIdeal (biproductMon A)) :
    idealBiproduct A (idealComponent A I) = I := by
  let := Fintype.ofFinite J
  let S := fun j => (idealProjectorIdempotent A I j).image
  let Y := fun j => ((idealComponent A I j).val : C)
  let e₁ : (I.val : C) ≅ ⨁ S :=
    (idealSummandBiconeIsBilimit A I).isLimit.conePointUniqueUpToIso (biproduct.isLimit S)
  let e₀ : ∀ j, S j ≅ Y j := fun j =>
    (Subobject.underlyingIso (idealSummandArrow A I j)).symm
  let e₂ : (⨁ S) ≅ ⨁ Y := biproduct.mapIso e₀
  let m := idealBiproductArrow A (idealComponent A I)
  apply TwoSidedIdeal.ext
  change Subobject.mk m = I.val
  rw [← Subobject.mk_arrow I.val]
  symm
  refine Subobject.mk_eq_mk_of_comm _ _ (e₁ ≪≫ e₂) ?_
  apply biproduct.hom_ext
  intro j
  have he₁ : e₁.hom ≫ biproduct.π S j = (idealProjectorIdempotent A I j).imageπ := by
    change (biproduct.lift _) ≫ biproduct.π S j = _
    exact biproduct.lift_π _ _
  have hm := biproduct.map_π (fun j => (idealComponent A I j).val.arrow) j
  simp only [Iso.trans_hom, Category.assoc]
  rw [show m ≫ _ = _ from hm]
  change e₁.hom ≫
    biproduct.map (fun k => (e₀ k).hom) ≫
      biproduct.π Y j ≫ (idealComponent A I j).val.arrow = _
  rw [biproduct.map_π_assoc (fun k => (e₀ k).hom), reassoc_of% he₁]
  have h := Subobject.underlyingIso_arrow (idealSummandArrow A I j)
  change (idealProjectorIdempotent A I j).imageπ ≫
    (Subobject.underlyingIso (idealSummandArrow A I j)).inv ≫
      (Subobject.mk (idealSummandArrow A I j)).arrow = _
  rw [h, imageπ_comp_idealSummandArrow]

omit [Finite J] in
/-- Taking components is monotone in the subobject order. -/
theorem idealComponent_mono (j : J) : Monotone (fun I => idealComponent A I j) := by
  intro I K h
  change (idealComponent A I j).val ≤ (idealComponent A K j).val
  rw [idealComponent_eq_image, idealComponent_eq_image]
  have hw : I.val.arrow ≫ biproduct.π (fun i => (A i).X) j =
      Subobject.ofLE I.val K.val h ≫ K.val.arrow ≫ biproduct.π (fun i => (A i).X) j := by
    simp
  rw [hw]
  exact imageSubobject_comp_le _ _

omit [MonoidalPreadditive C] in
/-- Assembling the component ideals is monotone for the pointwise order. -/
theorem idealBiproduct_mono : Monotone (idealBiproduct A) := by
  intro I K h
  change Subobject.mk (idealBiproductArrow A I) ≤ Subobject.mk (idealBiproductArrow A K)
  apply Subobject.mk_le_mk_of_comm
    (biproduct.map (fun j => Subobject.ofLE (I j).val (K j).val (h j)))
  apply biproduct.hom_ext
  intro j
  simp [idealBiproductArrow]

/-- Two-sided ideals of the product correspond, in their subobject order, to tuples of ideals. -/
def idealBiproductOrderIso :
    TwoSidedIdeal (biproductMon A) ≃o (∀ j, TwoSidedIdeal (A j)) where
  toFun I := idealComponent A I
  invFun := idealBiproduct A
  left_inv := idealBiproduct_idealComponent A
  right_inv I := funext (idealComponent_idealBiproduct A I)
  map_rel_iff' := by
    intro I K
    constructor
    · intro h
      simpa using idealBiproduct_mono A h
    · intro h j
      exact idealComponent_mono A j h

end

section IdealProduct

variable (R : Mon C)

/-- The map whose image is the product of the two ideal subobjects. -/
abbrev idealMulMap (I K : TwoSidedIdeal R) :
    (I.val : C) ⊗ (K.val : C) ⟶ R.X :=
  (I.val.arrow ⊗ₘ K.val.arrow) ≫ μ[R.X]

/-- Associativity for multiplication on the left of the ideal product map. -/
theorem whiskerLeft_idealMulMap (I K : TwoSidedIdeal R) :
    (R.X ◁ idealMulMap R I K) ≫ μ[R.X] =
      (α_ R.X (I.val : C) (K.val : C)).inv ≫
        (((R.X ◁ I.val.arrow) ≫ μ[R.X]) ⊗ₘ K.val.arrow) ≫ μ[R.X] := by
  rw [idealMulMap, whiskerLeft_comp_assoc, MonObj.mul_assoc_flip]
  rw [← id_tensorHom, associator_inv_naturality_assoc, id_tensorHom,
    tensorHom_comp_whiskerRight_assoc]

/-- Associativity for multiplication on the right of the ideal product map. -/
theorem idealMulMap_whiskerRight (I K : TwoSidedIdeal R) :
    (idealMulMap R I K ▷ R.X) ≫ μ[R.X] =
      (α_ (I.val : C) (K.val : C) R.X).hom ≫
        (I.val.arrow ⊗ₘ ((K.val.arrow ▷ R.X) ≫ μ[R.X])) ≫ μ[R.X] := by
  rw [idealMulMap, comp_whiskerRight_assoc, MonObj.mul_assoc]
  rw [← tensorHom_id, associator_naturality_assoc, tensorHom_id,
    tensorHom_comp_whiskerLeft_assoc]

variable [Abelian C]
variable [∀ X : C, (tensorLeft X).PreservesEpimorphisms]
variable [∀ X : C, (tensorRight X).PreservesEpimorphisms]

/-- The product of ideal subobjects is the image of their tensor followed by multiplication. -/
def idealMul (I K : TwoSidedIdeal R) : TwoSidedIdeal R := by
  let M := idealMulMap R I K
  let S := imageSubobject M
  let e := factorThruImageSubobject M
  refine ⟨S, ?_, ?_⟩
  · let l := I.val.factorThru _ I.property.1
    have hE : Epi (R.X ◁ e) := inferInstanceAs (Epi ((tensorLeft R.X).map e))
    rw [← S.factors_comp_iff_of_epi (R.X ◁ e), ← whiskerLeft_comp_assoc]
    have he : e ≫ S.arrow = M := imageSubobject_arrow_comp M
    rw [he, whiskerLeft_idealMulMap]
    have hl : l ≫ I.val.arrow = (R.X ◁ I.val.arrow) ≫ μ[R.X] :=
      Subobject.factorThru_arrow _ _ _
    rw [← hl, ← whiskerRight_comp_tensorHom_assoc]
    apply Subobject.factors_of_factors_right
    exact Subobject.factors_of_factors_right _ (by
      change S.Factors M
      rw [← he]
      exact Subobject.factors_comp_arrow e)
  · let r := K.val.factorThru _ K.property.2
    have hE : Epi (e ▷ R.X) := inferInstanceAs (Epi ((tensorRight R.X).map e))
    rw [← S.factors_comp_iff_of_epi (e ▷ R.X), ← comp_whiskerRight_assoc]
    have he : e ≫ S.arrow = M := imageSubobject_arrow_comp M
    rw [he, idealMulMap_whiskerRight]
    have hr : r ≫ K.val.arrow = (K.val.arrow ▷ R.X) ≫ μ[R.X] :=
      Subobject.factorThru_arrow _ _ _
    rw [← hr, ← whiskerLeft_comp_tensorHom_assoc]
    apply Subobject.factors_of_factors_right
    exact Subobject.factors_of_factors_right _ (by
      change S.Factors M
      rw [← he]
      exact Subobject.factors_comp_arrow e)

end IdealProduct

section Diagonal

variable [Preadditive C] [HasFiniteBiproducts C]
variable {J : Type w} [Finite J] (X Y : J → C)

/-- Project the tensor of two finite biproducts onto the matching pairs of summands. -/
def tensorBiproductDiagonal : ((⨁ X) ⊗ (⨁ Y)) ⟶ (⨁ fun j => X j ⊗ Y j) :=
  biproduct.lift fun j => biproduct.π X j ⊗ₘ biproduct.π Y j

@[reassoc, simp]
theorem tensorBiproductDiagonal_π (j : J) :
    tensorBiproductDiagonal X Y ≫ biproduct.π (fun j => X j ⊗ Y j) j =
      biproduct.π X j ⊗ₘ biproduct.π Y j :=
  biproduct.lift_π _ _

variable [MonoidalPreadditive C]

/-- The diagonal projection kills every mixed tensor summand. -/
@[reassoc]
theorem tensor_ι_comp_tensorBiproductDiagonal_of_ne {i j : J} (h : i ≠ j) :
    (biproduct.ι X i ⊗ₘ biproduct.ι Y j) ≫ tensorBiproductDiagonal X Y = 0 := by
  apply biproduct.hom_ext
  intro k
  rw [Category.assoc, tensorBiproductDiagonal_π, zero_comp, tensorHom_comp_tensorHom]
  by_cases hi : i = k
  · subst k
    rw [biproduct.ι_π_ne _ h.symm, MonoidalPreadditive.tensor_zero]
  · rw [biproduct.ι_π_ne _ hi, MonoidalPreadditive.zero_tensor]

instance : IsSplitEpi (tensorBiproductDiagonal X Y) := by
  refine IsSplitEpi.mk' ⟨biproduct.desc (fun j => biproduct.ι X j ⊗ₘ biproduct.ι Y j), ?_⟩
  apply biproduct.hom_ext
  intro j
  apply biproduct.hom_ext'
  intro i
  simp only [Category.assoc, biproduct.ι_desc_assoc, tensorBiproductDiagonal_π,
    tensorHom_comp_tensorHom, Category.id_comp]
  by_cases h : i = j
  · subst j
    simp
  · rw [biproduct.ι_π_ne _ h, biproduct.ι_π_ne _ h, MonoidalPreadditive.zero_tensor]
    exact (biproduct.ι_π_ne (fun k => X k ⊗ Y k) h).symm

end Diagonal

section ComponentMul

variable [Abelian C] [MonoidalPreadditive C]
variable [∀ X : C, (tensorLeft X).PreservesEpimorphisms]
variable [∀ X : C, (tensorRight X).PreservesEpimorphisms]
variable {J : Type w} [Finite J] (A : J → Mon C)

local instance : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts

/-- Multiplying ideals assembled from tuples gives the assembled tuple of the image products. -/
theorem idealMul_idealBiproduct (I K : ∀ j, TwoSidedIdeal (A j)) :
    idealMul (biproductMon A) (idealBiproduct A I) (idealBiproduct A K) =
      idealBiproduct A (fun j => idealMul (A j) (I j) (K j)) := by
  let X := fun j => ((I j).val : C)
  let Y := fun j => ((K j).val : C)
  let M := fun j => idealMul (A j) (I j) (K j)
  let m := idealBiproductArrow A I
  let n := idealBiproductArrow A K
  let q := idealBiproductArrow A M
  let U := biproductMon A
  let a := (Subobject.underlyingIso m).inv
  let b := (Subobject.underlyingIso n).inv
  let f := idealMulMap U (idealBiproduct A I) (idealBiproduct A K)
  let d := tensorBiproductDiagonal X Y
  let e : ∀ j, X j ⊗ Y j ⟶ ((M j).val : C) := fun j =>
    factorThruImageSubobject (idealMulMap (A j) (I j) (K j))
  let p := biproduct.map e
  have h₁ : (a ⊗ₘ b) ≫ f = (m ⊗ₘ n) ≫ (biproductMonObj A).mul := by
    change (a ⊗ₘ b) ≫
      ((Subobject.mk m).arrow ⊗ₘ (Subobject.mk n).arrow) ≫ _ = _
    rw [tensorHom_comp_tensorHom_assoc]
    simp [a, b]
  have h₂ : (m ⊗ₘ n) ≫ (biproductMonObj A).mul = d ≫ p ≫ q := by
    apply biproduct.hom_ext
    intro j
    simp only [Category.assoc, biproductMon_mul_π, tensorHom_comp_tensorHom_assoc,
      m, n, idealBiproductArrow, biproduct.map_π]
    have hq : q ≫ biproduct.π (fun i => (A i).X) j =
        biproduct.π (fun i => ((M i).val : C)) j ≫ (M j).val.arrow :=
      biproduct.map_π (fun i => (M i).val.arrow) j
    rw [hq, biproduct.map_π_assoc e]
    have he : e j ≫ (M j).val.arrow = idealMulMap (A j) (I j) (K j) :=
      imageSubobject_arrow_comp _
    rw [tensorBiproductDiagonal_π_assoc, he]
    exact (tensorHom_comp_tensorHom_assoc _ _ _ _ _).symm
  have hE (j : J) : Epi (e j) :=
    inferInstanceAs (Epi (factorThruImageSubobject (idealMulMap (A j) (I j) (K j))))
  have hp : Epi p := biproduct.map_epi e
  have he : Epi (a ⊗ₘ b) := inferInstance
  apply TwoSidedIdeal.ext
  change imageSubobject f = Subobject.mk q
  calc
    _ = imageSubobject ((a ⊗ₘ b) ≫ f) := (imageSubobject_comp_eq_of_epi _ _).symm
    _ = imageSubobject (d ≫ p ≫ q) := congrArg (fun g => imageSubobject g) (h₁.trans h₂)
    _ = imageSubobject (p ≫ q) := imageSubobject_comp_eq_of_epi _ _
    _ = imageSubobject q := imageSubobject_comp_eq_of_epi _ _
    _ = Subobject.mk q := imageSubobject_mono _

@[simp]
theorem idealComponent_idealMul (I K : TwoSidedIdeal (biproductMon A)) (j : J) :
    idealComponent A (idealMul (biproductMon A) I K) j =
      idealMul (A j) (idealComponent A I j) (idealComponent A K j) := by
  conv_lhs =>
    rw [← idealBiproduct_idealComponent A I, ← idealBiproduct_idealComponent A K,
      idealMul_idealBiproduct, idealComponent_idealBiproduct]

end ComponentMul

section IdealPowers

variable [Abelian C] [MonoidalPreadditive C] (R : Mon C)

instance : OrderBot (TwoSidedIdeal R) where
  bot := ⟨⊥, by
    unfold IsTwoSidedIdeal
    simpa only [Subobject.bot_arrow, MonoidalPreadditive.whiskerLeft_zero,
      MonoidalPreadditive.zero_whiskerRight, zero_comp] using
      And.intro (Subobject.factors_zero (P := (⊥ : Subobject R.X)))
        (Subobject.factors_zero (P := (⊥ : Subobject R.X)))⟩
  bot_le _ := show (⊥ : Subobject R.X) ≤ _ from bot_le

@[simp]
theorem idealBot_val : (⊥ : TwoSidedIdeal R).val = ⊥ := rfl

instance : OrderTop (TwoSidedIdeal R) where
  top := by
    let T : Subobject R.X := ⊤
    refine ⟨T, ?_⟩
    obtain ⟨s, _, hs⟩ := ((Subobject.isIso_arrow_iff_eq_top T).mpr rfl).out
    have hf {X : C} (f : X ⟶ R.X) : T.Factors f :=
      (Subobject.factors_iff T f).mpr ⟨f ≫ s, by
        change (f ≫ s) ≫ T.arrow = f
        simp [hs]⟩
    exact ⟨hf _, hf _⟩
  le_top _ := show _ ≤ (⊤ : Subobject R.X) from le_top

omit [Abelian C] [MonoidalPreadditive C] in
@[simp]
theorem idealTop_val : (⊤ : TwoSidedIdeal R).val = ⊤ := rfl

variable [∀ X : C, (tensorLeft X).PreservesEpimorphisms]
variable [∀ X : C, (tensorRight X).PreservesEpimorphisms]

@[simp]
theorem idealMul_bot_left (I : TwoSidedIdeal R) : idealMul R ⊥ I = ⊥ := by
  apply TwoSidedIdeal.ext
  change imageSubobject (idealMulMap R ⊥ I) = ⊥
  simp [idealMulMap]

omit [MonoidalPreadditive C] in
@[simp]
theorem idealMul_top_top : idealMul R ⊤ ⊤ = ⊤ := by
  let sectionMap := (λ_ R.X).inv ≫ (η[R.X] ▷ R.X)
  have hm : IsSplitEpi μ[R.X] := IsSplitEpi.mk' ⟨sectionMap, by simp [sectionMap]⟩
  have ha : IsIso (⊤ : TwoSidedIdeal R).val.arrow :=
    (Subobject.isIso_arrow_iff_eq_top (⊤ : Subobject R.X)).mpr rfl
  have ht : IsIso ((⊤ : TwoSidedIdeal R).val.arrow ⊗ₘ (⊤ : TwoSidedIdeal R).val.arrow) :=
    inferInstance
  apply TwoSidedIdeal.ext
  change imageSubobject ((_ ⊗ₘ _) ≫ μ[R.X]) = ⊤
  exact (imageSubobject_eq_top_iff_epi _).mpr (epi_comp _ _)

/-- Positive powers of an ideal, indexed by the predecessor of the exponent. -/
def idealPosPow (I : TwoSidedIdeal R) : ℕ → TwoSidedIdeal R
  | 0 => I
  | n + 1 => idealMul R (idealPosPow I n) I

/-- An ideal is nilpotent when one of its positive powers is the bottom subobject. -/
def IsNilpotentIdeal (I : TwoSidedIdeal R) : Prop :=
  ∃ n, idealPosPow R I n = ⊥

theorem idealPosPow_eq_bot_of_le (I : TwoSidedIdeal R) {n m : ℕ} (h : n ≤ m)
    (hn : idealPosPow R I n = ⊥) : idealPosPow R I m = ⊥ := by
  induction h with
  | refl => exact hn
  | step _ ih => simp [idealPosPow, ih]

omit [MonoidalPreadditive C] in
@[simp]
theorem idealPosPow_top (n : ℕ) : idealPosPow R ⊤ n = ⊤ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [idealPosPow, ih]

end IdealPowers

section ComponentPowers

variable [Abelian C] [MonoidalPreadditive C]
variable {J : Type w} [Finite J] (A : J → Mon C)

local instance : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts

@[simp]
theorem idealComponent_bot (j : J) :
    idealComponent A (⊥ : TwoSidedIdeal (biproductMon A)) j = ⊥ :=
  congrFun (idealBiproductOrderIso A).map_bot j

variable [∀ X : C, (tensorLeft X).PreservesEpimorphisms]
variable [∀ X : C, (tensorRight X).PreservesEpimorphisms]

@[simp]
theorem idealComponent_idealPosPow (I : TwoSidedIdeal (biproductMon A)) (n : ℕ) (j : J) :
    idealComponent A (idealPosPow (biproductMon A) I n) j =
      idealPosPow (A j) (idealComponent A I j) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [idealPosPow, ih]

/-- An ideal in a finite product is nilpotent exactly when all its components are nilpotent. -/
theorem isNilpotentIdeal_iff_components (I : TwoSidedIdeal (biproductMon A)) :
    IsNilpotentIdeal (biproductMon A) I ↔ ∀ j, IsNilpotentIdeal (A j) (idealComponent A I j) := by
  constructor
  · rintro ⟨n, hn⟩ j
    exact ⟨n, by simpa using congrArg (fun K => idealComponent A K j) hn⟩
  · classical
    let := Fintype.ofFinite J
    intro h
    choose n hn using h
    let N := Finset.univ.sup n
    refine ⟨N, (idealBiproductOrderIso A).injective ?_⟩
    funext j
    change idealComponent A (idealPosPow (biproductMon A) I N) j =
      idealComponent A (⊥ : TwoSidedIdeal (biproductMon A)) j
    rw [idealComponent_idealPosPow, idealComponent_bot]
    exact idealPosPow_eq_bot_of_le (A j) (idealComponent A I j)
      (Finset.le_sup (f := n) (Finset.mem_univ j)) (hn j)

end ComponentPowers

/-- The product of an empty family of monoids has zero underlying object. -/
theorem isZero_biproductMon_of_isEmpty
    [HasZeroMorphisms C] {J : Type w} [IsEmpty J] (A : J → Mon C)
    [HasBiproduct (fun j => (A j).X)] : IsZero (biproductMon A).X := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply biproduct.hom_ext
  exact isEmptyElim

section SimpleFactors

variable [Abelian C] [MonoidalPreadditive C]
variable [∀ X : C, (tensorLeft X).PreservesEpimorphisms]
variable [∀ X : C, (tensorRight X).PreservesEpimorphisms]
variable {J : Type w} [Finite J] (A : J → Mon C)

local instance : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts

/-- The unit makes every positive power of the full ideal nonzero on a nonzero monoid. -/
theorem not_isNilpotentIdeal_top {R : Mon C} (h : ¬ IsZero R.X) :
    ¬ IsNilpotentIdeal R (⊤ : TwoSidedIdeal R) := by
  rintro ⟨n, hn⟩
  rw [idealPosPow_top] at hn
  have ht : (⊤ : Subobject R.X) = ⊥ := congrArg TwoSidedIdeal.val hn
  have he : IsIso (⊥ : Subobject R.X).arrow :=
    (Subobject.isIso_arrow_iff_eq_top _).mpr ht.symm
  apply h
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_epi (⊥ : Subobject R.X).arrow).mp
  rw [Subobject.bot_arrow]
  simp

/-- A finite product of nonzero monoids with only the two trivial ideal subobjects
has only the zero nilpotent ideal. -/
theorem ideal_eq_bot_of_isNilpotent_of_trivial_factors
    (h₀ : ∀ j, ¬ IsZero (A j).X)
    (hS : ∀ j (I : TwoSidedIdeal (A j)), I = ⊥ ∨ I = ⊤)
    (I : TwoSidedIdeal (biproductMon A)) (hI : IsNilpotentIdeal (biproductMon A) I) :
    I = ⊥ := by
  apply (idealBiproductOrderIso A).injective
  funext j
  have hj := (isNilpotentIdeal_iff_components A I).mp hI j
  change idealComponent A I j = idealComponent A ⊥ j
  rw [idealComponent_bot]
  rcases hS j (idealComponent A I j) with h | h
  · exact h
  · rw [h] at hj
    exact (not_isNilpotentIdeal_top (h₀ j) hj).elim

end SimpleFactors

section RegularBimodule

variable {R : Mon C} (I : TwoSidedIdeal R)

/-- The regular left action restricted to the ideal subobject. -/
def idealActLeft : R.X ⊗ (I.val : C) ⟶ (I.val : C) :=
  I.val.factorThru _ I.property.1

/-- The regular right action restricted to the ideal subobject. -/
def idealActRight : (I.val : C) ⊗ R.X ⟶ (I.val : C) :=
  I.val.factorThru _ I.property.2

@[reassoc, simp]
theorem idealActLeft_arrow :
    idealActLeft I ≫ I.val.arrow = (R.X ◁ I.val.arrow) ≫ μ[R.X] :=
  Subobject.factorThru_arrow _ _ _

@[reassoc, simp]
theorem idealActRight_arrow :
    idealActRight I ≫ I.val.arrow = (I.val.arrow ▷ R.X) ≫ μ[R.X] :=
  Subobject.factorThru_arrow _ _ _

/-- An ideal subobject is an actual bimodule over the ambient monoid. -/
def idealAsBimod : Bimod R R where
  X := I.val
  actLeft := idealActLeft I
  actRight := idealActRight I
  one_actLeft := by
    apply (cancel_mono I.val.arrow).mp
    simp only [Category.assoc, idealActLeft_arrow]
    rw [← whisker_exchange_assoc, MonObj.one_mul, leftUnitor_naturality]
  actRight_one := by
    apply (cancel_mono I.val.arrow).mp
    simp only [Category.assoc, idealActRight_arrow]
    rw [whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality]
  left_assoc := by
    apply (cancel_mono I.val.arrow).mp
    simp only [Category.assoc, idealActLeft_arrow]
    rw [← whiskerLeft_comp_assoc, idealActLeft_arrow, whiskerLeft_comp_assoc,
      ← whisker_exchange_assoc, MonObj.mul_assoc, ← associator_naturality_right_assoc]
  right_assoc := by
    apply (cancel_mono I.val.arrow).mp
    simp only [Category.assoc, idealActRight_arrow]
    rw [← comp_whiskerRight_assoc, idealActRight_arrow, comp_whiskerRight_assoc,
      whisker_exchange_assoc, MonObj.mul_assoc_flip, ← associator_inv_naturality_left_assoc]
  middle_assoc := by
    apply (cancel_mono I.val.arrow).mp
    simp only [Category.assoc, idealActLeft_arrow, idealActRight_arrow]
    rw [← comp_whiskerRight_assoc, idealActLeft_arrow, comp_whiskerRight_assoc,
      ← whiskerLeft_comp_assoc, idealActRight_arrow, whiskerLeft_comp_assoc,
      MonObj.mul_assoc, ← associator_naturality_middle_assoc]

/-- The ideal monomorphism is equivariant for the two regular actions. -/
def idealAsBimodι : idealAsBimod I ⟶ Bimod.regular R where
  hom := I.val.arrow
  left_act_hom := idealActLeft_arrow I
  right_act_hom := idealActRight_arrow I

instance : Mono (idealAsBimodι I) where
  right_cancellation g h e :=
    Bimod.hom_ext g h ((cancel_mono I.val.arrow).mp (congrArg Bimod.Hom.hom e))

end RegularBimodule

section NativeSimple

variable [Abelian C] [MonoidalPreadditive C]

/-- Simplicity of the native regular bimodule leaves only the bottom and top ideals. -/
theorem ideal_eq_bot_or_eq_top_of_simple_regular {R : Mon C} [Simple (Bimod.regular R)]
    (I : TwoSidedIdeal R) : I = ⊥ ∨ I = ⊤ := by
  classical
  by_cases h : idealAsBimodι I = 0
  · left
    apply TwoSidedIdeal.ext
    have h₀ : I.val.arrow = 0 := by
      have he := congrArg Bimod.Hom.hom h
      rw [Bimod.zero_hom] at he
      exact he
    simpa only [idealBot_val, Subobject.mk_arrow] using Subobject.mk_eq_bot_iff_zero.mpr h₀
  · right
    apply TwoSidedIdeal.ext
    have hi : IsIso (idealAsBimodι I) := isIso_of_mono_of_ne_zero h
    have hi' : IsIso ((Bimod.forget (A := R) (B := R)).map (idealAsBimodι I)) :=
      inferInstance
    change IsIso I.val.arrow at hi'
    exact (Subobject.isIso_arrow_iff_eq_top I.val).mp hi'

variable [∀ X : C, (tensorLeft X).PreservesEpimorphisms]
variable [∀ X : C, (tensorRight X).PreservesEpimorphisms]
variable {J : Type w} [Finite J] (A : J → Mon C)

local instance : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts

/-- CSZ Theorem 7.1(iv) ⇒ (iii): a finite product of monoids that are simple as regular
bimodules has no nonzero nilpotent two-sided ideal. -/
theorem ideal_eq_bot_of_isNilpotent_of_simple_regular [∀ j, Simple (Bimod.regular (A j))]
    (I : TwoSidedIdeal (biproductMon A)) (hI : IsNilpotentIdeal (biproductMon A) I) :
    I = ⊥ := by
  apply ideal_eq_bot_of_isNilpotent_of_trivial_factors A _ _ I hI
  · intro j h
    apply CategoryTheory.id_ne_zero (Bimod.regular (A j))
    apply Bimod.hom_ext
    exact h.eq_of_src _ _
  · intro j K
    exact ideal_eq_bot_or_eq_top_of_simple_regular K

end NativeSimple

section RestrictedRegular

variable {P Q : Mon C} (f : P ⟶ Q)

/-- The regular bimodule of the target, viewed over the source by a monoid morphism. -/
def restrictRegularBimod : Bimod P P where
  X := Q.X
  actLeft := (f.hom ▷ Q.X) ≫ μ[Q.X]
  actRight := (Q.X ◁ f.hom) ≫ μ[Q.X]
  one_actLeft := by
    rw [← comp_whiskerRight_assoc, IsMonHom.one_hom, MonObj.one_mul]
  actRight_one := by
    rw [← whiskerLeft_comp_assoc, IsMonHom.one_hom, MonObj.mul_one]
  left_assoc := by
    rw [← comp_whiskerRight_assoc, IsMonHom.mul_hom, comp_whiskerRight_assoc, MonObj.mul_assoc]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc f.hom μ[Q.X], ← tensorHom_id,
      associator_naturality_assoc, tensorHom_id, tensorHom_def'_assoc]
  right_assoc := by
    rw [← whiskerLeft_comp_assoc, IsMonHom.mul_hom, whiskerLeft_comp_assoc, MonObj.mul_assoc_flip]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← whisker_exchange_assoc μ[Q.X] f.hom, ← id_tensorHom,
      associator_inv_naturality_assoc, id_tensorHom, tensorHom_def_assoc]
  middle_assoc := by
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc μ[Q.X] f.hom, MonObj.mul_assoc,
      whisker_exchange_assoc f.hom μ[Q.X]]
    rw [← tensorHom_def_assoc, ← tensorHom_id, associator_naturality_assoc, ← tensorHom_def'_assoc,
      id_tensorHom]

end RestrictedRegular

section BimoduleSummands

variable [Preadditive C] [MonoidalPreadditive C]
variable {J : Type w} (A : J → Mon C)
variable [HasBiproduct (fun j => (A j).X)]

/-- The summand inclusion is a homomorphism for the restricted regular actions. -/
def biproductRegularι (j : J) :
    restrictRegularBimod (biproductMonπ A j) ⟶ Bimod.regular (biproductMon A) where
  hom := biproduct.ι (fun i => (A i).X) j
  left_act_hom := by
    let ι := biproduct.ι (fun i => (A i).X) j
    let π := biproduct.π (fun i => (A i).X) j
    change ((π ▷ (A j).X) ≫ μ[(A j).X]) ≫ ι =
      (biproductObj A ◁ ι) ≫ (biproductMonObj A).mul
    rw [Category.assoc]
    exact (biproductMon_whiskerLeft_ι_mul A j).symm
  right_act_hom := by
    let ι := biproduct.ι (fun i => (A i).X) j
    let π := biproduct.π (fun i => (A i).X) j
    change (((A j).X ◁ π) ≫ μ[(A j).X]) ≫ ι =
      (ι ▷ biproductObj A) ≫ (biproductMonObj A).mul
    rw [Category.assoc]
    exact (biproductMon_ι_whiskerRight_mul A j).symm

/-- The monoid projection is also a map of regular bimodules after restricting the target. -/
def biproductRegularπ (j : J) :
    Bimod.regular (biproductMon A) ⟶ restrictRegularBimod (biproductMonπ A j) where
  hom := biproduct.π (fun i => (A i).X) j
  left_act_hom := by
    let p := biproduct.π (fun i => (A i).X) j
    change (biproductMonObj A).mul ≫ p = (biproductObj A ◁ p) ≫ (p ▷ (A j).X) ≫ μ[(A j).X]
    rw [biproductMon_mul_π, tensorHom_def'_assoc]
  right_act_hom := by
    let p := biproduct.π (fun i => (A i).X) j
    change (biproductMonObj A).mul ≫ p = (p ▷ biproductObj A) ≫ ((A j).X ◁ p) ≫ μ[(A j).X]
    rw [biproductMon_mul_π, tensorHom_def_assoc]

@[simp]
theorem biproductRegularι_π_self (j : J) :
    biproductRegularι A j ≫ biproductRegularπ A j = 𝟙 _ := by
  apply Bimod.hom_ext
  exact biproduct.ι_π_self _ _

theorem biproductRegularι_π_ne {i j : J} (h : i ≠ j) :
    biproductRegularι A i ≫ biproductRegularπ A j = 0 := by
  apply Bimod.hom_ext
  rw [Bimod.zero_hom]
  exact biproduct.ι_π_ne _ h

open scoped BigOperators in
theorem sum_biproductRegularπ_ι [Fintype J] :
    (∑ j, biproductRegularπ A j ≫ biproductRegularι A j) = 𝟙 _ := by
  apply Bimod.hom_ext
  rw [Bimod.sum_hom]
  exact biproduct.total

/-- The regular bimodule bicone for the summands restricted along their projections. -/
def biproductRegularBicone :
    Bicone (fun j => restrictRegularBimod (biproductMonπ A j)) := by
  classical
  refine ⟨Bimod.regular (biproductMon A), biproductRegularπ A, biproductRegularι A, ?_⟩
  intro i j
  split_ifs with h
  · subst j
    exact biproductRegularι_π_self A i
  · exact biproductRegularι_π_ne A h

/-- The restricted regular summands form the native biproduct of bimodules. -/
def biproductRegularIsBilimit [Fintype J] : (biproductRegularBicone A).IsBilimit :=
  isBilimitOfTotal (biproductRegularBicone A) (sum_biproductRegularπ_ι A)

end BimoduleSummands
end CategoryTheory.Mon
