/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Fppf homogeneous quotients

For an affine group `G` and a closed subgroup `N`, the fppf homogeneous quotient `G/N`
is the sheafification of the presheaf of left cosets `A ↦ G(A)/N(A)`. No normality is
required. Maps from this sheaf to an fppf sheaf are exactly natural maps from `G`
that are invariant under right multiplication by `N`. Such a map descends to an isomorphism
`G/N ≅ F` when it is locally surjective and its fibres are exactly the left cosets of `N`.

The construction admits nonreduced groups and value algebras, over any commutative base
ring. It supplies the quotient sheaf whose representability as a homogeneous space can
subsequently be proved. Sheafification is essential: a section of `G/N` need only lift
to `G` locally in the fppf topology, so identities between sections of an fppf sheaf can be
checked after the changes of value algebra along which a section becomes a coset. It does not
identify distinct cosets, however: membership in `N` is fppf local, so the coset presheaf is
separated, and two `A`-points of `G` have the same image in `(G/N)(A)` exactly when they differ
by an `A`-point of `N`.

Ground-ring-valued group points give natural left-translation automorphisms of both the
coset presheaf and its sheafification. The quotient projection intertwines left multiplication
with these automorphisms. Translation by a product first translates by the right factor.
This constructs translations by global points, not an internal action morphism of sheaves.

We use Mathlib's left-coset action and sheafification adjunction, and extend global points
along value-algebra structure maps with `HopfAlgebra.extendPoint`. Values are lifted by
one universe so that type-valued sheafification is available on the affine site.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5, homogeneous spaces and quotient sheaves.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §14.
-/

public section

open CategoryTheory Opposite

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

universe u

noncomputable section

variable {R : Type u} [CommRing R] (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H)

/-- The presheaf of left cosets by a closed subgroup, without a normality assumption. -/
def homogeneousQuotientPresheaf : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1) where
  obj A := ULift.{u + 1, u} (HopfAlgebra.points (R := R) (H := H) A.unop.unop ⧸
    quotientPointsSubgroup H I A.unop.unop)
  map {A B} χ := ↾fun q ↦ ULift.up <| Quotient.map'
    (HopfAlgebra.mapPoints (H := H) χ.unop.unop) (fun x y hxy ↦ by
      apply QuotientGroup.leftRel_apply.mpr
      simpa only [map_mul, map_inv] using mapPoints_mem_quotientPointsSubgroup H I
        χ.unop.unop (QuotientGroup.leftRel_apply.mp hxy)) q.down
  map_id A := by
    ext q
    obtain ⟨q⟩ := q
    induction q using Quotient.inductionOn' with | _ g =>
      simp [HopfAlgebra.mapPoints_id]
  map_comp χ ψ := by
    ext q
    obtain ⟨q⟩ := q
    induction q using Quotient.inductionOn' with | _ g =>
      simp [HopfAlgebra.mapPoints_comp]

/-- The left coset represented by a group point. -/
def homogeneousQuotientPresheafMk
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    (homogeneousQuotientPresheaf H I).obj A :=
  ULift.up (QuotientGroup.mk g)

/-- Sections of the homogeneous quotient presheaf are native left cosets. This equivalence
forgets the universe lift. -/
def homogeneousQuotientPresheafObjEquiv (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) :
    (homogeneousQuotientPresheaf H I).obj A ≃
      (HopfAlgebra.points (R := R) (H := H) A.unop.unop ⧸
        quotientPointsSubgroup H I A.unop.unop) :=
  Equiv.ulift

/-- The native-coset equivalence preserves representatives. -/
@[simp]
theorem homogeneousQuotientPresheafObjEquiv_mk (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    homogeneousQuotientPresheafObjEquiv H I A (homogeneousQuotientPresheafMk H I A g) =
      QuotientGroup.mk g := (rfl)

/-- The inverse native-coset equivalence preserves representatives. -/
@[simp]
theorem homogeneousQuotientPresheafObjEquiv_symm_mk (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    (homogeneousQuotientPresheafObjEquiv H I A).symm (QuotientGroup.mk g) =
      homogeneousQuotientPresheafMk H I A g := (rfl)

/-- To prove a property of a coset section, it suffices to prove it for representatives. -/
@[elab_as_elim]
theorem homogeneousQuotientPresheaf_induction_on
    {A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ}
    (q : (homogeneousQuotientPresheaf H I).obj A)
    {P : (homogeneousQuotientPresheaf H I).obj A → Prop}
    (h : ∀ g, P (homogeneousQuotientPresheafMk H I A g)) : P q := by
  obtain ⟨q⟩ := q
  induction q using Quotient.inductionOn' with | _ g => exact h g

/-- Mapping a left coset maps its representative by the functor of points. -/
@[simp]
theorem homogeneousQuotientPresheaf_map_mk
    {A B : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ} (χ : A ⟶ B)
    (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    (homogeneousQuotientPresheaf H I).map χ (homogeneousQuotientPresheafMk H I A g) =
      homogeneousQuotientPresheafMk H I B
        (HopfAlgebra.mapPoints (H := H) χ.unop.unop g) :=
  (rfl)

/-- The natural projection from affine-group points to left cosets. -/
def homogeneousQuotientPresheafProjection :
    HopfAlgebra.pointsPresheaf H ⋙ uliftFunctor.{u + 1, u} ⟶
      homogeneousQuotientPresheaf H I where
  app _ := ↾fun g ↦ ULift.up (QuotientGroup.mk g.down)
  naturality {A B} χ := by ext g; rfl

/-- The projection sends a point to its left coset. -/
@[simp]
theorem homogeneousQuotientPresheafProjection_app_apply
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    dsimp% (homogeneousQuotientPresheafProjection H I).app A (ULift.up g) =
      homogeneousQuotientPresheafMk H I A g :=
  (rfl)

/-- Every section of the coset presheaf is represented by an ambient group point. -/
theorem homogeneousQuotientPresheafProjection_surjective
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) :
    Function.Surjective ((homogeneousQuotientPresheafProjection H I).app A) := by
  intro q
  induction q using homogeneousQuotientPresheaf_induction_on H I with
  | h g => exact ⟨ULift.up g, homogeneousQuotientPresheafProjection_app_apply H I A g⟩

/-- Two points have the same coset exactly when their difference lies in the closed subgroup. -/
theorem homogeneousQuotientPresheafProjection_eq_iff
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g g' : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    dsimp% (homogeneousQuotientPresheafProjection H I).app A (ULift.up g) =
        (homogeneousQuotientPresheafProjection H I).app A (ULift.up g') ↔
      g⁻¹ * g' ∈ quotientPointsSubgroup H I A.unop.unop := by
  rw [homogeneousQuotientPresheafProjection_app_apply,
    homogeneousQuotientPresheafProjection_app_apply]
  exact ULift.up_inj.trans QuotientGroup.eq

/-- A natural map from group points which is invariant under the subgroup descends to cosets. -/
def homogeneousQuotientPresheafLift
    {F : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1)}
    (f : HopfAlgebra.pointsPresheaf H ⋙ uliftFunctor.{u + 1, u} ⟶ F)
    (hf : ∀ (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
      (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop)
      (n : quotientPointsSubgroup H I A.unop.unop),
      f.app A (ULift.up (g * n.val)) = f.app A (ULift.up g)) :
    homogeneousQuotientPresheaf H I ⟶ F where
  app A := ↾fun q ↦ Quotient.liftOn' q.down (fun g ↦ f.app A (ULift.up g))
    (fun g g' hgg' ↦ by
      have h := hf A g ⟨g⁻¹ * g', QuotientGroup.leftRel_apply.mp hgg'⟩
      simpa only [mul_inv_cancel_left] using h.symm)
  naturality {A B} χ := by
    ext q
    obtain ⟨q⟩ := q
    induction q using Quotient.inductionOn' with | _ g =>
      exact congrArg (fun t ↦ t (ULift.up g)) (f.naturality χ)

/-- The descended map has its prescribed value on every representative. -/
@[simp]
theorem homogeneousQuotientPresheafLift_app_mk
    {F : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1)}
    (f : HopfAlgebra.pointsPresheaf H ⋙ uliftFunctor.{u + 1, u} ⟶ F)
    (hf : ∀ (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
      (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop)
      (n : quotientPointsSubgroup H I A.unop.unop),
      f.app A (ULift.up (g * n.val)) = f.app A (ULift.up g))
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    (homogeneousQuotientPresheafLift H I f hf).app A
        (homogeneousQuotientPresheafMk H I A g) =
      f.app A (ULift.up g) :=
  (rfl)

/-- Restricting a descended map along the coset projection recovers the original map. -/
@[reassoc (attr := simp)]
theorem homogeneousQuotientPresheafProjection_comp_lift
    {F : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1)}
    (f : HopfAlgebra.pointsPresheaf H ⋙ uliftFunctor.{u + 1, u} ⟶ F)
    (hf : ∀ (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
      (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop)
      (n : quotientPointsSubgroup H I A.unop.unop),
      f.app A (ULift.up (g * n.val)) = f.app A (ULift.up g)) :
    homogeneousQuotientPresheafProjection H I ≫
      homogeneousQuotientPresheafLift H I f hf = f := by
  ext A g
  obtain ⟨g⟩ := g
  rfl

/-- A map from the coset presheaf is determined by its values on group points. -/
theorem homogeneousQuotientPresheaf_hom_ext
    {F : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1)}
    {f g : homogeneousQuotientPresheaf H I ⟶ F}
    (h : homogeneousQuotientPresheafProjection H I ≫ f =
      homogeneousQuotientPresheafProjection H I ≫ g) : f = g := by
  ext A q
  obtain ⟨q⟩ := q
  induction q using Quotient.inductionOn' with | _ x =>
    exact congrArg (fun t ↦ t.app A (ULift.up x)) h

/-- Maps out of the coset presheaf are precisely natural subgroup-invariant maps out of `G`. -/
def homogeneousQuotientPresheafHomEquiv
    (F : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1)) :
    (homogeneousQuotientPresheaf H I ⟶ F) ≃
      {f : HopfAlgebra.pointsPresheaf H ⋙ uliftFunctor.{u + 1, u} ⟶ F //
        ∀ (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
          (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop)
          (n : quotientPointsSubgroup H I A.unop.unop),
          f.app A (ULift.up (g * n.val)) = f.app A (ULift.up g)} where
  toFun f := ⟨homogeneousQuotientPresheafProjection H I ≫ f, fun A g n ↦ by
    have heq : (QuotientGroup.mk (g * n.val) :
        HopfAlgebra.points (R := R) (H := H) A.unop.unop ⧸
          quotientPointsSubgroup H I A.unop.unop) = QuotientGroup.mk g := by
      apply QuotientGroup.eq.mpr
      simp
    exact congrArg (fun q ↦ f.app A (ULift.up q)) heq⟩
  invFun f := homogeneousQuotientPresheafLift H I f.val f.property
  left_inv f := by
    apply homogeneousQuotientPresheaf_hom_ext
    ext A g
    obtain ⟨g⟩ := g
    rfl
  right_inv f := by
    apply Subtype.ext
    ext A g
    obtain ⟨g⟩ := g
    rfl

/-- The presheaf universal property restricts a map along the coset projection. -/
@[simp]
theorem homogeneousQuotientPresheafHomEquiv_apply
    (F : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1))
    (f : homogeneousQuotientPresheaf H I ⟶ F) :
    (homogeneousQuotientPresheafHomEquiv H I F f).val =
      homogeneousQuotientPresheafProjection H I ≫ f :=
  (rfl)

/-- The fppf homogeneous quotient by the closed subgroup cut out by `I`.
Normality and representability are not required for this construction. -/
def fppfHomogeneousQuotient : Sheaf (CommAlgCat.fppfTopology R) (Type (u + 1)) :=
  (presheafToSheaf (CommAlgCat.fppfTopology R) (Type (u + 1))).obj
    (homogeneousQuotientPresheaf H I)

/-- The homogeneous quotient is obtained by applying the fppf sheafification functor
to the coset presheaf. -/
theorem fppfHomogeneousQuotient_eq :
    fppfHomogeneousQuotient H I =
      (presheafToSheaf (CommAlgCat.fppfTopology R) (Type (u + 1))).obj
        (homogeneousQuotientPresheaf H I) :=
  (rfl)

/-- The quotient's underlying presheaf is the sheafification of the coset presheaf. -/
@[simp]
theorem fppfHomogeneousQuotient_obj :
    (fppfHomogeneousQuotient H I).obj =
      sheafify (CommAlgCat.fppfTopology R) (homogeneousQuotientPresheaf H I) :=
  (rfl)

/-- The canonical map from affine-group points to the fppf homogeneous quotient. -/
def fppfHomogeneousQuotientProjection :
    HopfAlgebra.pointsPresheaf H ⋙ uliftFunctor.{u + 1, u} ⟶
      (fppfHomogeneousQuotient H I).obj :=
  homogeneousQuotientPresheafProjection H I ≫
    toSheafify (CommAlgCat.fppfTopology R) (homogeneousQuotientPresheaf H I)

/-- The projection to the homogeneous quotient is the coset projection followed
by the unit of fppf sheafification. -/
theorem fppfHomogeneousQuotientProjection_def :
    fppfHomogeneousQuotientProjection H I =
      homogeneousQuotientPresheafProjection H I ≫
        toSheafify (CommAlgCat.fppfTopology R) (homogeneousQuotientPresheaf H I) ≫
          eqToHom (fppfHomogeneousQuotient_obj H I).symm :=
  (rfl)

/-- The quotient projection sends a point to the sheafification of its left coset. -/
@[simp]
theorem fppfHomogeneousQuotientProjection_app_apply
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    dsimp% ((fppfHomogeneousQuotientProjection H I).app A ≫
      eqToHom (congrArg (fun P ↦ P.obj A) (fppfHomogeneousQuotient_obj H I)))
        (ULift.up g) =
      (toSheafify (CommAlgCat.fppfTopology R) (homogeneousQuotientPresheaf H I)).app A
        (homogeneousQuotientPresheafMk H I A g) :=
  (rfl)

/-- Moving the image of a ground-ring point `g` of `G` along a change of value algebra out of the
base object gives the image of the extension of `g`. -/
theorem fppfHomogeneousQuotient_map_projection_app_of_base {A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ}
    (f : op (op (CommAlgCat.of R R)) ⟶ A)
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    (fppfHomogeneousQuotient H I).obj.map f
        ((fppfHomogeneousQuotientProjection H I).app (op (op (CommAlgCat.of R R)))
          (ULift.up g)) =
      (fppfHomogeneousQuotientProjection H I).app A
        (ULift.up (HopfAlgebra.extendPoint H A.unop.unop g)) := by
  rw [← HopfAlgebra.mapPoints_extendPoint f.unop.unop, HopfAlgebra.extendPoint_self]
  exact (congrArg (fun t ↦ t (ULift.up g))
    ((fppfHomogeneousQuotientProjection H I).naturality f)).symm

/-- Every section of the homogeneous quotient lifts fppf locally to a group point. -/
instance fppfHomogeneousQuotientProjection_isLocallySurjective :
    Presheaf.IsLocallySurjective (CommAlgCat.fppfTopology R)
      (fppfHomogeneousQuotientProjection H I) := by
  have : Presheaf.IsLocallySurjective (CommAlgCat.fppfTopology R)
      (homogeneousQuotientPresheafProjection H I) := by
    apply Presheaf.isLocallySurjective_of_surjective
    exact homogeneousQuotientPresheafProjection_surjective H I
  unfold fppfHomogeneousQuotientProjection
  have := Presheaf.isLocallySurjective_toSheafify'
    (CommAlgCat.fppfTopology R) (homogeneousQuotientPresheaf H I)
  exact Presheaf.isLocallySurjective_comp (CommAlgCat.fppfTopology R)
    (homogeneousQuotientPresheafProjection H I)
    (toSheafify (CommAlgCat.fppfTopology R) (homogeneousQuotientPresheaf H I))

/-- **Sections are determined on cosets.** Let `z` be an `A`-point of `G/N`. Two `A`-points of
an fppf sheaf `F` are equal as soon as they agree after every change of value algebra `A ⟶ B`
along which `z` becomes the image of a `B`-point of `G`. Such changes of algebra cover `A`,
because `G ⟶ G/N` is locally surjective. -/
theorem eq_of_forall_fppfHomogeneousQuotient_map_eq_projection
    (F : Sheaf (CommAlgCat.fppfTopology R) (Type (u + 1))) {A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ}
    (z : (fppfHomogeneousQuotient H I).obj.obj A) {t₁ t₂ : F.obj.obj A}
    (h : ∀ (B : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) (f : A ⟶ B)
      (g : HopfAlgebra.points (R := R) (H := H) B.unop.unop),
      (fppfHomogeneousQuotient H I).obj.map f z =
          (fppfHomogeneousQuotientProjection H I).app B (ULift.up g) →
        F.obj.map f t₁ = F.obj.map f t₂) :
    t₁ = t₂ := by
  have hS := Presheaf.imageSieve_mem (CommAlgCat.fppfTopology R)
    (fppfHomogeneousQuotientProjection H I) z
  refine (((isSheaf_iff_isSheaf_of_type _ _).mp F.property).isSeparated _ hS).ext ?_
  rintro B f ⟨⟨g⟩, hg⟩
  exact h _ f.op g hg.symm

/-- The coset presheaf is separated for the fppf topology: two cosets agreeing on an fppf
covering are equal. -/
theorem homogeneousQuotientPresheaf_isSeparated :
    Presieve.IsSeparated (CommAlgCat.fppfTopology R) (homogeneousQuotientPresheaf H I) := by
  intro X S hS x q₁ q₂ h₁ h₂
  induction q₁ using homogeneousQuotientPresheaf_induction_on H I with | h g₁ =>
  induction q₂ using homogeneousQuotientPresheaf_induction_on H I with | h g₂ =>
  rw [← homogeneousQuotientPresheafProjection_app_apply,
    ← homogeneousQuotientPresheafProjection_app_apply,
    homogeneousQuotientPresheafProjection_eq_iff]
  refine mem_quotientPointsSubgroup_of_mem_fppfTopology H I S hS _ fun Y f hf ↦ ?_
  have h := (h₁ f hf).trans (h₂ f hf).symm
  rw [homogeneousQuotientPresheaf_map_mk, homogeneousQuotientPresheaf_map_mk,
    ← homogeneousQuotientPresheafProjection_app_apply,
    ← homogeneousQuotientPresheafProjection_app_apply,
    homogeneousQuotientPresheafProjection_eq_iff] at h
  simpa only [Quiver.Hom.unop_op, map_mul, map_inv] using h

/-- **Fibres of the quotient projection.** Over every value algebra `A`, two `A`-points of `G`
have the same image in `G/N` exactly when they differ on the right by an `A`-point of `N`. -/
theorem fppfHomogeneousQuotientProjection_app_eq_iff
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g g' : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    (fppfHomogeneousQuotientProjection H I).app A (ULift.up g) =
        (fppfHomogeneousQuotientProjection H I).app A (ULift.up g') ↔
      g⁻¹ * g' ∈ quotientPointsSubgroup H I A.unop.unop := by
  rw [fppfHomogeneousQuotientProjection_def]
  simp only [NatTrans.comp_app, eqToHom_app, ConcreteCategory.comp_apply]
  -- Sheafification is injective on sections of the separated coset presheaf.
  rw [(ConcreteCategory.bijective_of_isIso _).injective.eq_iff,
    ((Presheaf.isLocallyInjective_iff_injective_of_separated _ _
      (homogeneousQuotientPresheaf_isSeparated H I)).mp inferInstance A).eq_iff]
  exact homogeneousQuotientPresheafProjection_eq_iff H I A g g'

/-- Maps from `G/N` to any fppf sheaf are exactly natural maps from `G` invariant under
right multiplication by the closed subgroup `N`, over all value algebras. -/
def fppfHomogeneousQuotientHomEquiv
    (F : Sheaf (CommAlgCat.fppfTopology R) (Type (u + 1))) :
    (fppfHomogeneousQuotient H I ⟶ F) ≃
      {f : HopfAlgebra.pointsPresheaf H ⋙ uliftFunctor.{u + 1, u} ⟶ F.obj //
        ∀ (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
          (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop)
          (n : quotientPointsSubgroup H I A.unop.unop),
          f.app A (ULift.up (g * n.val)) = f.app A (ULift.up g)} :=
  ((sheafificationAdjunction (CommAlgCat.fppfTopology R) (Type (u + 1))).homEquiv
    (homogeneousQuotientPresheaf H I) F).trans
      (homogeneousQuotientPresheafHomEquiv H I F.obj)

/-- The universal property sends a sheaf morphism to its composite with the quotient projection. -/
@[simp]
theorem fppfHomogeneousQuotientHomEquiv_apply
    (F : Sheaf (CommAlgCat.fppfTopology R) (Type (u + 1)))
    (f : fppfHomogeneousQuotient H I ⟶ F) :
    (fppfHomogeneousQuotientHomEquiv H I F f).val =
      fppfHomogeneousQuotientProjection H I ≫ f.hom := by
  unfold fppfHomogeneousQuotient at f
  -- Reduce the composite equivalence to its two factors; there is no computation lemma
  -- for this composite, and unfolding the presheaf equivalence would hide its API lemma.
  change (homogeneousQuotientPresheafHomEquiv H I F.obj
    ((sheafificationAdjunction (CommAlgCat.fppfTopology R) (Type (u + 1))).homEquiv
      (homogeneousQuotientPresheaf H I) F f)).val = _
  rw [homogeneousQuotientPresheafHomEquiv_apply, Adjunction.homEquiv_unit,
    sheafificationAdjunction_unit_app]
  dsimp only [fppfHomogeneousQuotientProjection, sheafToPresheaf]
  exact (Category.assoc _ _ _).symm

/-- A map out of the fppf homogeneous quotient is determined by its composite with
the projection from the ambient group. -/
theorem fppfHomogeneousQuotient_hom_ext
    {F : Sheaf (CommAlgCat.fppfTopology R) (Type (u + 1))}
    {f g : fppfHomogeneousQuotient H I ⟶ F}
    (h : fppfHomogeneousQuotientProjection H I ≫ f.hom =
      fppfHomogeneousQuotientProjection H I ≫ g.hom) : f = g := by
  apply (fppfHomogeneousQuotientHomEquiv H I F).injective
  apply Subtype.ext
  simpa only [fppfHomogeneousQuotientHomEquiv_apply] using h

/-- Descending a subgroup-invariant natural map and then restricting along the quotient
projection recovers that map. -/
@[simp]
theorem fppfHomogeneousQuotientHomEquiv_symm_apply
    (F : Sheaf (CommAlgCat.fppfTopology R) (Type (u + 1)))
    (f : HopfAlgebra.pointsPresheaf H ⋙ uliftFunctor.{u + 1, u} ⟶ F.obj)
    (hf : ∀ (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
      (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop)
      (n : quotientPointsSubgroup H I A.unop.unop),
      f.app A (ULift.up (g * n.val)) = f.app A (ULift.up g)) :
    fppfHomogeneousQuotientProjection H I ≫
        ((fppfHomogeneousQuotientHomEquiv H I F).symm ⟨f, hf⟩).hom = f := by
  exact (fppfHomogeneousQuotientHomEquiv_apply H I F _).symm.trans
    (congrArg Subtype.val ((fppfHomogeneousQuotientHomEquiv H I F).apply_symm_apply ⟨f, hf⟩))

/-- **Recognising a homogeneous quotient.** A natural map from `G` to an fppf sheaf `F` which is
invariant under right multiplication by `N`, locally surjective, and whose fibres are exactly the
left cosets of `N`, descends to an isomorphism `G/N ≅ F`. -/
theorem isIso_fppfHomogeneousQuotientHomEquiv_symm
    (F : Sheaf (CommAlgCat.fppfTopology R) (Type (u + 1)))
    (f : HopfAlgebra.pointsPresheaf H ⋙ uliftFunctor.{u + 1, u} ⟶ F.obj)
    (hf : ∀ (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
      (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop)
      (n : quotientPointsSubgroup H I A.unop.unop),
      f.app A (ULift.up (g * n.val)) = f.app A (ULift.up g))
    [Presheaf.IsLocallySurjective (CommAlgCat.fppfTopology R) f]
    (hcoset : ∀ (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
      (g g' : HopfAlgebra.points (R := R) (H := H) A.unop.unop),
      f.app A (ULift.up g) = f.app A (ULift.up g') →
        g⁻¹ * g' ∈ quotientPointsSubgroup H I A.unop.unop) :
    IsIso ((fppfHomogeneousQuotientHomEquiv H I F).symm ⟨f, hf⟩) := by
  let J := CommAlgCat.fppfTopology R
  let e := homogeneousQuotientPresheafHomEquiv H I F.obj
  let ψ := e.symm ⟨f, hf⟩
  have hψ : homogeneousQuotientPresheafProjection H I ≫ ψ = f := by
    simpa only [e, homogeneousQuotientPresheafHomEquiv_apply] using
      congrArg Subtype.val (e.apply_symm_apply ⟨f, hf⟩)
  -- On the coset presheaf the descended map is injective: its fibres are exactly the cosets.
  have hinj : Presheaf.IsLocallyInjective J ψ := by
    refine Presheaf.isLocallyInjective_of_injective J ψ fun A q₁ q₂ hq ↦ ?_
    obtain ⟨x₁, rfl⟩ := homogeneousQuotientPresheafProjection_surjective H I A q₁
    obtain ⟨x₂, rfl⟩ := homogeneousQuotientPresheafProjection_surjective H I A q₂
    have h := (congrArg (fun α ↦ α.app A x₁) hψ).symm.trans
      (hq.trans (congrArg (fun α ↦ α.app A x₂) hψ))
    exact (homogeneousQuotientPresheafProjection_eq_iff H I A _ _).mpr
      (hcoset A x₁.down x₂.down h)
  -- The descended sheaf map restricts to `ψ` along the unit of sheafification.
  have hfac : (toSheafify J (homogeneousQuotientPresheaf H I) ≫
      eqToHom (fppfHomogeneousQuotient_obj H I).symm) ≫
        ((fppfHomogeneousQuotientHomEquiv H I F).symm ⟨f, hf⟩).hom = ψ := by
    apply homogeneousQuotientPresheaf_hom_ext
    rw [hψ, ← Category.assoc, ← fppfHomogeneousQuotientProjection_def,
      fppfHomogeneousQuotientHomEquiv_symm_apply]
  refine (GrothendieckTopology.W_sheafToPresheaf_map_iff_isIso J _).mp
    ((J.W_iff_isLocallyBijective _).mpr ⟨?_, ?_⟩)
  · exact Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac J ψ hfac
  · exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac J
      (fppfHomogeneousQuotientHomEquiv_symm_apply H I F f hf)

private def homogeneousQuotientPresheafTranslationHom
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    homogeneousQuotientPresheaf H I ⟶ homogeneousQuotientPresheaf H I where
  app A := ↾fun q ↦ ULift.up (HopfAlgebra.extendPoint H A.unop.unop g • q.down)
  naturality {A B} χ := by
    ext q
    induction q using homogeneousQuotientPresheaf_induction_on H I with
    | h x =>
      -- Present the naturality square through its coset and universe-lift wrappers.
      change ULift.up (QuotientGroup.mk (HopfAlgebra.extendPoint H B.unop.unop g *
        HopfAlgebra.mapPoints (H := H) χ.unop.unop x)) =
          ULift.up (QuotientGroup.mk (HopfAlgebra.mapPoints (H := H) χ.unop.unop
            (HopfAlgebra.extendPoint H A.unop.unop g * x)))
      rw [map_mul, HopfAlgebra.mapPoints_extendPoint]

@[simp]
private theorem homogeneousQuotientPresheafTranslationHom_app_mk
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R))
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (x : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    (homogeneousQuotientPresheafTranslationHom H I g).app A
        (homogeneousQuotientPresheafMk H I A x) =
      homogeneousQuotientPresheafMk H I A (HopfAlgebra.extendPoint H A.unop.unop g * x) :=
  (rfl)

private theorem homogeneousQuotientPresheafTranslationHom_comp_inv
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    homogeneousQuotientPresheafTranslationHom H I g ≫
      homogeneousQuotientPresheafTranslationHom H I g⁻¹ = 𝟙 _ := by
  ext A q
  induction q using homogeneousQuotientPresheaf_induction_on H I with
  | h x => simp

/-- Left translation on the coset presheaf by a ground-ring-valued group point.
The point is extended along the structure map of each value algebra. -/
def homogeneousQuotientPresheafTranslation
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    homogeneousQuotientPresheaf H I ≅ homogeneousQuotientPresheaf H I where
  hom := homogeneousQuotientPresheafTranslationHom H I g
  inv := homogeneousQuotientPresheafTranslationHom H I g⁻¹
  hom_inv_id := homogeneousQuotientPresheafTranslationHom_comp_inv H I g
  inv_hom_id := by
    simpa only [inv_inv] using homogeneousQuotientPresheafTranslationHom_comp_inv H I g⁻¹

/-- Translation carries the coset of `x` to the coset of `g * x`, with `g` extended to the
value algebra. -/
@[simp]
theorem homogeneousQuotientPresheafTranslation_hom_app_mk
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R))
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (x : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    (homogeneousQuotientPresheafTranslation H I g).hom.app A
        (homogeneousQuotientPresheafMk H I A x) =
      homogeneousQuotientPresheafMk H I A (HopfAlgebra.extendPoint H A.unop.unop g * x) :=
  (rfl)

/-- Inverse translation carries the coset of `x` to the coset of `g⁻¹ * x`, with the
inverse point extended to the value algebra. -/
@[simp]
theorem homogeneousQuotientPresheafTranslation_inv_app_mk
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R))
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (x : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    (homogeneousQuotientPresheafTranslation H I g).inv.app A
        (homogeneousQuotientPresheafMk H I A x) =
      homogeneousQuotientPresheafMk H I A (HopfAlgebra.extendPoint H A.unop.unop g⁻¹ * x) :=
  (rfl)

/-- Translation by the identity point fixes the coset presheaf. -/
@[simp]
theorem homogeneousQuotientPresheafTranslation_one :
    homogeneousQuotientPresheafTranslation H I 1 = Iso.refl _ := by
  apply Iso.ext
  ext A q
  induction q using homogeneousQuotientPresheaf_induction_on H I with
  | h x => simp

/-- Translations compose in left-action order. -/
@[simp]
theorem homogeneousQuotientPresheafTranslation_mul
    (g h : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    homogeneousQuotientPresheafTranslation H I (g * h) =
      homogeneousQuotientPresheafTranslation H I h ≪≫
        homogeneousQuotientPresheafTranslation H I g := by
  apply Iso.ext
  ext A q
  induction q using homogeneousQuotientPresheaf_induction_on H I with
  | h x => simp [mul_assoc]

/-- Inverting the point inverts its translation. -/
@[simp]
theorem homogeneousQuotientPresheafTranslation_inv
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    homogeneousQuotientPresheafTranslation H I g⁻¹ =
      (homogeneousQuotientPresheafTranslation H I g).symm := by
  apply Iso.ext
  rfl

/-- Left translation on the fppf homogeneous quotient, obtained by sheafifying translation
on the coset presheaf. -/
def fppfHomogeneousQuotientTranslation
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    fppfHomogeneousQuotient H I ≅ fppfHomogeneousQuotient H I :=
  (presheafToSheaf (CommAlgCat.fppfTopology R) (Type (u + 1))).mapIso
    (homogeneousQuotientPresheafTranslation H I g)

/-- Sheafification intertwines translation on cosets and on the fppf quotient. -/
@[reassoc]
theorem toSheafify_comp_fppfHomogeneousQuotientTranslation
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    (toSheafify (CommAlgCat.fppfTopology R) (homogeneousQuotientPresheaf H I) ≫
      eqToHom (fppfHomogeneousQuotient_obj H I).symm) ≫
        (fppfHomogeneousQuotientTranslation H I g).hom.hom =
      (homogeneousQuotientPresheafTranslation H I g).hom ≫
        toSheafify (CommAlgCat.fppfTopology R) (homogeneousQuotientPresheaf H I) ≫
          eqToHom (fppfHomogeneousQuotient_obj H I).symm := by
  exact (toSheafify_naturality (CommAlgCat.fppfTopology R)
    (homogeneousQuotientPresheafTranslation H I g).hom).symm

/-- On projected group points, translation is left multiplication by the extended point. -/
@[simp]
theorem fppfHomogeneousQuotientTranslation_hom_app_projection
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R))
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (x : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    dsimp% (fppfHomogeneousQuotientTranslation H I g).hom.hom.app A
        ((fppfHomogeneousQuotientProjection H I).app A (ULift.up x)) =
      (fppfHomogeneousQuotientProjection H I).app A
        (ULift.up (HopfAlgebra.extendPoint H A.unop.unop g * x)) := by
  have h := congrArg (fun f ↦ f.app A (homogeneousQuotientPresheafMk H I A x))
    (toSheafify_comp_fppfHomogeneousQuotientTranslation H I g)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply,
    homogeneousQuotientPresheafTranslation_hom_app_mk] at h
  -- Explicitly identify the quotient projection with the sheafified coset projection.
  rw [fppfHomogeneousQuotientProjection_def]
  dsimp only [NatTrans.comp_app, homogeneousQuotientPresheafProjection,
    homogeneousQuotientPresheafMk] at h ⊢
  exact h

/-- Translation by the identity point fixes the fppf homogeneous quotient. -/
@[simp]
theorem fppfHomogeneousQuotientTranslation_one :
    fppfHomogeneousQuotientTranslation H I 1 = Iso.refl _ := by
  simp only [fppfHomogeneousQuotientTranslation, homogeneousQuotientPresheafTranslation_one,
    Functor.mapIso_refl]
  rfl

/-- Translations on the sheaf quotient compose in left-action order. -/
@[simp]
theorem fppfHomogeneousQuotientTranslation_mul
    (g h : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    fppfHomogeneousQuotientTranslation H I (g * h) =
      fppfHomogeneousQuotientTranslation H I h ≪≫
        fppfHomogeneousQuotientTranslation H I g := by
  rw [fppfHomogeneousQuotientTranslation, homogeneousQuotientPresheafTranslation_mul,
    Functor.mapIso_trans]
  rfl

/-- Inverting the group point inverts translation on the fppf quotient. -/
@[simp]
theorem fppfHomogeneousQuotientTranslation_inv
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    fppfHomogeneousQuotientTranslation H I g⁻¹ =
      (fppfHomogeneousQuotientTranslation H I g).symm := by
  rw [fppfHomogeneousQuotientTranslation, homogeneousQuotientPresheafTranslation_inv,
    Functor.mapIso_symm]
  rfl

/-- Sheafification also intertwines inverse translations on cosets and on the fppf quotient. -/
@[reassoc]
theorem toSheafify_comp_fppfHomogeneousQuotientTranslation_inv
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    (toSheafify (CommAlgCat.fppfTopology R) (homogeneousQuotientPresheaf H I) ≫
      eqToHom (fppfHomogeneousQuotient_obj H I).symm) ≫
        (fppfHomogeneousQuotientTranslation H I g).inv.hom =
      (homogeneousQuotientPresheafTranslation H I g).inv ≫
        toSheafify (CommAlgCat.fppfTopology R) (homogeneousQuotientPresheaf H I) ≫
          eqToHom (fppfHomogeneousQuotient_obj H I).symm := by
  rw [← Iso.symm_hom, ← fppfHomogeneousQuotientTranslation_inv,
    ← Iso.symm_hom, ← homogeneousQuotientPresheafTranslation_inv]
  exact toSheafify_comp_fppfHomogeneousQuotientTranslation H I g⁻¹

/-- On projected group points, inverse translation is left multiplication by the extended
inverse point. -/
@[simp]
theorem fppfHomogeneousQuotientTranslation_inv_app_projection
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R))
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (x : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    dsimp% (fppfHomogeneousQuotientTranslation H I g).inv.hom.app A
        ((fppfHomogeneousQuotientProjection H I).app A (ULift.up x)) =
      (fppfHomogeneousQuotientProjection H I).app A
        (ULift.up (HopfAlgebra.extendPoint H A.unop.unop g⁻¹ * x)) := by
  rw [← Iso.symm_hom, ← fppfHomogeneousQuotientTranslation_inv]
  exact fppfHomogeneousQuotientTranslation_hom_app_projection H I g⁻¹ A x

end

end CommHopfAlgCat
