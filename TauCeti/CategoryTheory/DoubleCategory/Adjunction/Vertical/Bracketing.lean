/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Boundary
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Right
public import TauCeti.CategoryTheory.Bicategory.Path.Bracketing

/-!
# Rebracketing vertical boundaries of adjunction squares

A formal composite in the free bicategory on `Bicategory.Adj B` evaluates to a
specified adjunction, retaining its unit and counit. Two formal composites with
the same normalized path give a canonical vertical globular isomorphism between
their singleton boundaries in both `leftAdjointDoubleCategory B` and
`rightAdjointDoubleCategory B`. This includes arbitrary reassociations and
insertion or deletion of formal identities of the free bicategory; an identity
adjunction used as a generator is not deleted.

Vertical globular cells run in the reverse direction to conjugate pairs of
adjunctions. Consequently the comparison evaluates to the opposite of the
inverse adjunction comparison. Taking mates transports left-adjoint vertical
rebracketings to right-adjoint vertical rebracketings, and the inverse mate
recovers the left-adjoint comparison. The mate of a square whose left boundary
has been rebracketed is computed using the forward right component, and for a
rebracketed right boundary using the inverse right component; in the opposite
direction, taking the inverse mate of a rebracketed right-adjoint square acts by
the conjugate left components. No strictness of the ambient bicategory is assumed.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Example 3.10.

The construction reuses Mathlib's bicategory of specified adjunctions (Joël Riou),
its free-bicategory coherence, and Tau Ceti's `Prefunctor.rebracketIso`,
`matesDoubleIso`, and fully faithful vertical evaluation. The construction and
mate formulas follow the horizontal model `rebracketHorizontalIso` in
`TauCeti.CategoryTheory.DoubleCategory.Adjunction.Coherence`.
-/

public section

universe w v u

namespace TauCeti.Bicategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

namespace leftAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]
  {a b : FreeBicategory (Adj B)} {f g k : a ⟶ b}

/-- The vertical comparison between two bracketings of specified adjunctions.
Its evaluation is the opposite inverse of the canonical comparison in `Adj B`. -/
def rebracketVerticalIso
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (leftAdjointDoubleCategory B).VerticalIso
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g)) :=
  (fullyFaithfulVerticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).preimageIso
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).symm.op

/-- Vertical evaluation recovers the full conjugate comparison of specified adjunctions. -/
@[simp]
theorem verticalEvaluation_rebracketVerticalIso
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (verticalEvaluation B
      ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso
        (rebracketVerticalIso h) =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).symm.op :=
  (fullyFaithfulVerticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj
    ((Prefunctor.id (Adj B)).obj b).obj).isoEquiv.apply_symm_apply _

/-- Evaluating the forward morphism of a vertical rebracketing gives the opposite of the inverse
adjunction comparison. -/
@[simp]
theorem verticalEvaluation_map_rebracketVerticalIso_hom
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (verticalEvaluation B
        ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).map
        (rebracketVerticalIso h).hom =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).inv.op :=
  congrArg Iso.hom (verticalEvaluation_rebracketVerticalIso h)

/-- Evaluating the inverse morphism of a vertical rebracketing gives the opposite of the forward
adjunction comparison. -/
@[simp]
theorem verticalEvaluation_map_rebracketVerticalIso_inv
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (verticalEvaluation B
        ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).map
        (rebracketVerticalIso h).inv =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).hom.op :=
  congrArg Iso.inv (verticalEvaluation_rebracketVerticalIso h)

/-- Evaluating the cell of the forward vertical rebracketing gives the inverse left component. -/
@[simp]
theorem verticalCellEquiv_rebracketVerticalIso_hom
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    verticalCellEquiv
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g))
        (rebracketVerticalIso h).hom.cell =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).inv.τl := by
  rw [← VerticalGlobular.homEquiv_apply]
  exact (verticalEvaluation_map_τl B (rebracketVerticalIso h).hom).symm.trans
    (congrArg (fun τ ↦ τ.unop.τl) (verticalEvaluation_map_rebracketVerticalIso_hom h))

/-- Evaluating the cell of the inverse vertical rebracketing gives the forward left component. -/
@[simp]
theorem verticalCellEquiv_rebracketVerticalIso_inv
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    verticalCellEquiv
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g))
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))
        (rebracketVerticalIso h).inv.cell =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).hom.τl := by
  rw [← VerticalGlobular.homEquiv_apply]
  exact (verticalEvaluation_map_τl B (rebracketVerticalIso h).inv).symm.trans
    (congrArg (fun τ ↦ τ.unop.τl) (verticalEvaluation_map_rebracketVerticalIso_inv h))

/-- Using the same formal bracketing at both ends gives the identity globular isomorphism. -/
@[simp]
theorem rebracketVerticalIso_refl (f : a ⟶ b) :
    rebracketVerticalIso (f := f) rfl = Iso.refl _ := by
  apply (verticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso_injective
  rw [verticalEvaluation_rebracketVerticalIso, Prefunctor.rebracketIso_refl,
    Functor.mapIso_refl, Iso.refl_symm]
  exact Iso.op_refl _

/-- Reversing a change of bracketing reverses the vertical comparison. -/
theorem rebracketVerticalIso_symm
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    rebracketVerticalIso h.symm = (rebracketVerticalIso h).symm := by
  apply (verticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso_injective
  simp only [verticalEvaluation_rebracketVerticalIso, Functor.mapIso_symm]
  -- Fix the evaluated hom-category before applying the opposite isomorphism laws.
  change (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h.symm).symm.op =
    ((Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).symm.op).symm
  simp only [Prefunctor.rebracketIso_symm (Prefunctor.id (Adj B)) h, Iso.op_symm]

/-- Consecutive changes of vertical bracketing compose to the canonical comparison. -/
@[simp]
theorem rebracketVerticalIso_trans
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g)
    (h' : FreeBicategory.normalizeAux Path.nil g = FreeBicategory.normalizeAux Path.nil k) :
    rebracketVerticalIso h ≪≫ rebracketVerticalIso h' = rebracketVerticalIso (h.trans h') := by
  apply (verticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso_injective
  simp only [Functor.mapIso_trans, verticalEvaluation_rebracketVerticalIso]
  -- State the equality in the evaluated hom-category before simplifying isomorphism laws.
  change (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).symm.op ≪≫
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h').symm.op =
    (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) (h.trans h')).symm.op
  simpa only [Iso.trans_symm, Iso.op_trans] using
    congrArg (fun e ↦ e.symm.op) (Prefunctor.rebracketIso_trans (Prefunctor.id (Adj B)) h h')

/-- Rebracketing adjacent formal composites is the paste of their comparisons,
conjugated by the binary vertical representation isomorphisms. -/
theorem rebracketVerticalIso_comp {c : FreeBicategory (Adj B)}
    {f f' : a ⟶ b} {g g' : b ⟶ c}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f')
    (hg : FreeBicategory.normalizeAux Path.nil g = FreeBicategory.normalizeAux Path.nil g') :
    rebracketVerticalIso (B := B) ((FreeBicategory.normalizeAux_nil_comp f g).trans
      ((congrArg₂ Path.comp hf hg).trans (FreeBicategory.normalizeAux_nil_comp f' g').symm)) =
      ((verticalRepresentation B).mulIso
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g)).symm ≪≫
      (leftAdjointDoubleCategory B).transpose.hCompIso
        (rebracketVerticalIso hf) (rebracketVerticalIso hg) ≪≫
      (verticalRepresentation B).mulIso
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f')
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g') := by
  apply Iso.ext
  apply (verticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj c).obj).map_injective
  rw [← Functor.mapIso_hom, verticalEvaluation_rebracketVerticalIso,
    Prefunctor.rebracketIso_comp (Prefunctor.id (Adj B)) hf hg]
  apply Quiver.Hom.unop_inj
  -- Evaluation of singleton boundaries fixes the opposite hom-category instance.
  change (whiskerRightIso (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) hf)
      (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g) ≪≫
    whiskerLeftIso (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f')
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) hg)).inv = _
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  -- The functor maps paths wrapped as vertical globular objects. Plain rw/simp
  -- cannot match map_comp through these endpoints; erw reduces the wrappers so
  -- the two binary representation maps evaluate to identity conjugate pairs.
  erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Functor.map_comp,
    verticalRepresentation_mulIso_inv, verticalRepresentation_mulIso_hom,
    Category.id_comp, Category.comp_id]
  -- hCompIso_hom exposes the transpose's composition bifunctor. Its endpoints
  -- still contain FreeBicategory objects; erw identifies their underlying Adj B
  -- objects so verticalEvaluation_vComp matches where plain rw cannot.
  erw [hCompIso_hom, hCompHom_def, verticalEvaluation_vComp]
  have he := congrArg Iso.hom (verticalEvaluation_rebracketVerticalIso hf)
  have he' := congrArg Iso.hom (verticalEvaluation_rebracketVerticalIso hg)
  simp only [Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom] at he he'
  rw [he, he']
  -- These paths are singleton boundaries inside VerticalGlobular.edge. Plain rw
  -- cannot match the path comparisons through the evaluated object wrappers;
  -- erw exposes the singleton endpoints before using their named comparison law.
  erw [Path.evalAdjunctionComp_toPath_toPath, Path.evalAdjunctionComp_toPath_toPath]
  simp only [Iso.refl_hom, Iso.refl_inv]
  -- Reduce singleton evaluation and the opposite hom-category endpoints together.
  change _ = 𝟙 _ ≫ (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) hf).inv ▷
      FreeBicategory.liftHom (Prefunctor.id (Adj B)) g' ≫
    FreeBicategory.liftHom (Prefunctor.id (Adj B)) f ◁
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) hg).inv ≫ 𝟙 _
  simpa only [Category.id_comp, Category.comp_id] using (whisker_exchange
    (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) hf).inv
    (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) hg).inv)

/-- Every formal coherence isomorphism gives the singleton image of its evaluated,
reversed conjugate comparison. This includes whiskered and composite coherence. -/
theorem rebracketVerticalIso_eq_map₂Iso (e : f ≅ g) :
    rebracketVerticalIso (FreeBicategory.normalizeAux_congr Path.nil e.hom) =
      ((leftAdjointDoubleCategory B).transpose.singletonFunctor
        ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).mapIso
        ((verticalGeneratorInclusion B).map₂Iso
          ((FreeBicategory.lift (Prefunctor.id (Adj B))).map₂Iso e).symm.op) := by
  apply Iso.ext
  apply (verticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).map_injective
  have hi := verticalGeneratorEvaluation_verticalGeneratorInclusion_map₂ B
    (((FreeBicategory.lift (Prefunctor.id (Adj B))).map₂Iso e).symm.op.hom)
  -- Singleton insertion and the map₂Iso projections compute to the generator cell map.
  change _ = (verticalGeneratorEvaluation B).map₂
    ((verticalGeneratorInclusion B).map₂
      (((FreeBicategory.lift (Prefunctor.id (Adj B))).map₂Iso e).symm.op.hom))
  rw [← Functor.mapIso_hom, verticalEvaluation_rebracketVerticalIso,
    Prefunctor.rebracketIso_eq_map₂Iso (Prefunctor.id (Adj B)) e]
  exact hi.symm

/-- Reassociating three formal composites gives the singleton image of the vertical
generator associator on their evaluated specified adjunctions. -/
@[simp]
theorem rebracketVerticalIso_assoc {c d : FreeBicategory (Adj B)}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    rebracketVerticalIso (B := B) (f := (f ≫ g) ≫ h) (g := f ≫ (g ≫ h)) rfl =
      ((leftAdjointDoubleCategory B).transpose.singletonFunctor
        ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj d).obj).mapIso
        (@CategoryTheory.Bicategory.associator (verticalRepresentation B).GeneratorBicategory
          _ ⟨((Prefunctor.id (Adj B)).obj a).obj⟩ ⟨((Prefunctor.id (Adj B)).obj b).obj⟩
          ⟨((Prefunctor.id (Adj B)).obj c).obj⟩ ⟨((Prefunctor.id (Adj B)).obj d).obj⟩
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g)
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) h)) := by
  rw [rebracketVerticalIso_eq_map₂Iso (α_ f g h)]
  congr 1
  apply Iso.ext
  -- The lift evaluates formal coherence by its defining pseudofunctor laws;
  -- Co reverses its inverse, so strict singleton inclusion preserves its hom.
  have hi := (verticalGeneratorInclusion B).map₂_associator_hom_heq
    (Opposite.op (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))
    (Opposite.op (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g))
    (Opposite.op (FreeBicategory.liftHom (Prefunctor.id (Adj B)) h))
  exact eq_of_heq hi

/-- Deleting a formal left identity gives the singleton image of the generator left
unitor on the evaluated specified adjunction. -/
@[simp]
theorem rebracketVerticalIso_id_comp (f : a ⟶ b) :
    rebracketVerticalIso (B := B) (f := 𝟙 a ≫ f) (g := f) rfl =
      ((leftAdjointDoubleCategory B).transpose.singletonFunctor
        ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).mapIso
        (@CategoryTheory.Bicategory.leftUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨((Prefunctor.id (Adj B)).obj a).obj⟩ ⟨((Prefunctor.id (Adj B)).obj b).obj⟩
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)) := by
  rw [rebracketVerticalIso_eq_map₂Iso (λ_ f)]
  congr 1
  apply Iso.ext
  -- The lift evaluates formal coherence by its defining pseudofunctor laws;
  -- Co reverses its inverse, so strict singleton inclusion preserves its hom.
  have hi := (verticalGeneratorInclusion B).map₂_leftUnitor_hom_heq
    (Opposite.op (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))
  exact eq_of_heq hi

/-- Deleting a formal right identity gives the singleton image of the generator right
unitor on the evaluated specified adjunction. -/
@[simp]
theorem rebracketVerticalIso_comp_id (f : a ⟶ b) :
    rebracketVerticalIso (B := B) (f := f ≫ 𝟙 b) (g := f) rfl =
      ((leftAdjointDoubleCategory B).transpose.singletonFunctor
        ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).mapIso
        (@CategoryTheory.Bicategory.rightUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨((Prefunctor.id (Adj B)).obj a).obj⟩ ⟨((Prefunctor.id (Adj B)).obj b).obj⟩
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)) := by
  rw [rebracketVerticalIso_eq_map₂Iso (ρ_ f)]
  congr 1
  apply Iso.ext
  -- The lift evaluates formal coherence by its defining pseudofunctor laws;
  -- Co reverses its inverse, so strict singleton inclusion preserves its hom.
  have hi := (verticalGeneratorInclusion B).map₂_rightUnitor_hom_heq
    (Opposite.op (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))
  exact eq_of_heq hi

/-- Evaluating a change of left boundary along `rebracketVerticalIso` postcomposes by the
forward `Prefunctor.rebracketIso` left component whiskered by the bottom path. -/
theorem cellEquiv_changeLeft_rebracketVerticalIso {c d : B}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g)
    {p : Path ((Prefunctor.id (Adj B)).obj a).obj c}
    {q : Path ((Prefunctor.id (Adj B)).obj b).obj d}
    {r : @Path B (adjunctionQuiver B) c d}
    (α : (leftAdjointDoubleCategory B).Cell p q
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)) r) :
    cellEquiv p q
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g)) r
        ((leftAdjointDoubleCategory B).changeLeft (rebracketVerticalIso h) α) =
      cellEquiv p q
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
            (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)) r α ≫
        (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).hom.τl ▷ q.eval :=
  (cellEquiv_changeLeft (rebracketVerticalIso h) α).trans
    (congrArg (fun σ ↦ cellEquiv p q _ r α ≫ σ ▷ q.eval)
      (verticalCellEquiv_rebracketVerticalIso_inv h))

/-- Evaluating a change of right boundary along `rebracketVerticalIso` precomposes by the
inverse `Prefunctor.rebracketIso` left component whiskered on the top path. -/
theorem cellEquiv_changeRight_rebracketVerticalIso {c d : B}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g)
    {p : Path c ((Prefunctor.id (Adj B)).obj a).obj}
    {q : Path d ((Prefunctor.id (Adj B)).obj b).obj}
    {l : @Path B (adjunctionQuiver B) c d}
    (α : (leftAdjointDoubleCategory B).Cell p q l
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))) :
    cellEquiv p q l
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g))
        ((leftAdjointDoubleCategory B).changeRight (rebracketVerticalIso h) α) =
      p.eval ◁ (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).inv.τl ≫
        cellEquiv p q l
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
            (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)) α :=
  (cellEquiv_changeRight (rebracketVerticalIso h) α).trans
    (congrArg (fun σ ↦ p.eval ◁ σ ≫ cellEquiv p q l _ α)
      (verticalCellEquiv_rebracketVerticalIso_hom h))

end leftAdjointDoubleCategory

namespace rightAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Taking mates commutes with arbitrary rebracketing of the left specified adjunction.
The right-adjoint component has the forward direction of the adjunction comparison. -/
theorem mates_map_changeLeft_rebracketVerticalIso
    {a b : FreeBicategory (Adj B)} {c d : B} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g)
    {p : Path ((Prefunctor.id (Adj B)).obj a).obj c}
    {q : Path ((Prefunctor.id (Adj B)).obj b).obj d}
    {r : @Path B (adjunctionQuiver B) c d}
    (α : (leftAdjointDoubleCategory B).Cell p q
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)) r) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).changeLeft
          (leftAdjointDoubleCategory.rebracketVerticalIso h) α) =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).hom.τr ▷ p.eval ≫
        (matesDoubleIso B).hom.map α := by
  have he := congrArg (fun e ↦ e.inv.unop.τr)
    (leftAdjointDoubleCategory.verticalEvaluation_rebracketVerticalIso h)
  simp only [Functor.mapIso_inv, Iso.op_inv, Iso.symm_inv] at he
  -- Expose the specified-adjunction hom-category before opposite cancellation.
  change _ = (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).hom.τr at he
  rw [mates_map_changeLeft]
  exact congrArg (fun σ ↦ σ ▷ p.eval ≫ (matesDoubleIso B).hom.map α) he

/-- Taking mates commutes with arbitrary rebracketing of the right specified adjunction.
The right-adjoint component has the inverse direction of the adjunction comparison. -/
theorem mates_map_changeRight_rebracketVerticalIso
    {a b : FreeBicategory (Adj B)} {c d : B} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g)
    {p : Path c ((Prefunctor.id (Adj B)).obj a).obj}
    {q : Path d ((Prefunctor.id (Adj B)).obj b).obj}
    {l : @Path B (adjunctionQuiver B) c d}
    (α : (leftAdjointDoubleCategory B).Cell p q l
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).changeRight
          (leftAdjointDoubleCategory.rebracketVerticalIso h) α) =
      (matesDoubleIso B).hom.map α ≫
        q.eval ◁ (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).inv.τr := by
  have he := congrArg (fun e ↦ e.hom.unop.τr)
    (leftAdjointDoubleCategory.verticalEvaluation_rebracketVerticalIso h)
  simp only [Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom] at he
  -- Expose the specified-adjunction hom-category before opposite cancellation.
  change _ = (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).inv.τr at he
  rw [mates_map_changeRight]
  exact congrArg (fun σ ↦ (matesDoubleIso B).hom.map α ≫ q.eval ◁ σ) he

/-- Taking mates commutes simultaneously with rebracketing both the left and right specified
adjunction paths. -/
theorem mates_map_changeRight_changeLeft_rebracketVerticalIso
    {a b c d : FreeBicategory (Adj B)} {f f' : a ⟶ b} {g g' : c ⟶ d}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f')
    (hg : FreeBicategory.normalizeAux Path.nil g = FreeBicategory.normalizeAux Path.nil g')
    {p : Path ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj c).obj}
    {q : Path ((Prefunctor.id (Adj B)).obj b).obj ((Prefunctor.id (Adj B)).obj d).obj}
    (α : (leftAdjointDoubleCategory B).Cell p q
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g))) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).changeRight
          (leftAdjointDoubleCategory.rebracketVerticalIso hg)
          ((leftAdjointDoubleCategory B).changeLeft
            (leftAdjointDoubleCategory.rebracketVerticalIso hf) α)) =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) hf).hom.τr ▷ p.eval ≫
        (matesDoubleIso B).hom.map α ≫
        q.eval ◁ (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) hg).inv.τr :=
  ((mates_map_changeRight_rebracketVerticalIso hg _).trans
    (congrArg (fun τ ↦ τ ≫ q.eval ◁ (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) hg).inv.τr)
      (mates_map_changeLeft_rebracketVerticalIso hf α))).trans (Category.assoc _ _ _)

/-- Canonical vertical globular isomorphism in `rightAdjointDoubleCategory B` between two formal
composites of specified adjunctions with the same normalized path, obtained by taking the mate of
`leftAdjointDoubleCategory.rebracketVerticalIso`. -/
def rebracketVerticalIso {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (rightAdjointDoubleCategory B).VerticalIso
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g)) :=
  ((matesDoubleIso B).hom.verticalGlobularFunctor
      ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso
    (leftAdjointDoubleCategory.rebracketVerticalIso h)

/-- Taking mates sends `leftAdjointDoubleCategory.rebracketVerticalIso` to
`rightAdjointDoubleCategory.rebracketVerticalIso`. -/
@[simp]
theorem mates_verticalGlobularFunctor_mapIso_rebracketVerticalIso
    {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    ((matesDoubleIso B).hom.verticalGlobularFunctor
        ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso
      (leftAdjointDoubleCategory.rebracketVerticalIso h) =
      rebracketVerticalIso h := (rfl)

/-- Taking the inverse mate sends `rightAdjointDoubleCategory.rebracketVerticalIso` back to
`leftAdjointDoubleCategory.rebracketVerticalIso`. -/
@[simp]
theorem mates_inv_verticalGlobularFunctor_mapIso_rebracketVerticalIso
    {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    ((matesDoubleIso B).inv.verticalGlobularFunctor
        ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso
      (rebracketVerticalIso h) =
      leftAdjointDoubleCategory.rebracketVerticalIso h :=
  mates_inv_verticalGlobularFunctor_mapIso_hom
    (leftAdjointDoubleCategory.rebracketVerticalIso h)

/-- Evaluating a right-adjoint vertical rebracketing gives the opposite of the inverse adjunction
comparison. -/
@[simp]
theorem verticalEvaluation_rebracketVerticalIso
    {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (verticalEvaluation B ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).mapIso (rebracketVerticalIso h) =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).symm.op :=
  Iso.ext ((verticalEvaluation_mates_map _).trans
    (leftAdjointDoubleCategory.verticalEvaluation_map_rebracketVerticalIso_hom h))

/-- Evaluating the forward morphism of a right-adjoint vertical rebracketing recovers the opposite
of the inverse adjunction comparison. -/
@[simp]
theorem verticalEvaluation_map_rebracketVerticalIso_hom
    {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (verticalEvaluation B ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).map (rebracketVerticalIso h).hom =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).inv.op :=
  congrArg Iso.hom (verticalEvaluation_rebracketVerticalIso h)

/-- Evaluating the inverse morphism of a right-adjoint vertical rebracketing recovers the opposite
of the forward adjunction comparison. -/
@[simp]
theorem verticalEvaluation_map_rebracketVerticalIso_inv
    {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (verticalEvaluation B ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).map (rebracketVerticalIso h).inv =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).hom.op :=
  congrArg Iso.inv (verticalEvaluation_rebracketVerticalIso h)

/-- Evaluating the cell of the forward right-adjoint vertical rebracketing recovers the inverse
right component. -/
@[simp]
theorem verticalCellEquiv_rebracketVerticalIso_hom
    {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    verticalCellEquiv
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g))
        (rebracketVerticalIso h).hom.cell =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).inv.τr :=
  (verticalEvaluation_map_τr (rebracketVerticalIso h).hom).symm.trans
    (congrArg (fun τ ↦ τ.unop.τr) (verticalEvaluation_map_rebracketVerticalIso_hom h))

/-- Evaluating the cell of the inverse right-adjoint vertical rebracketing recovers the forward
right component. -/
@[simp]
theorem verticalCellEquiv_rebracketVerticalIso_inv
    {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    verticalCellEquiv
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g))
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))
        (rebracketVerticalIso h).inv.cell =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).hom.τr :=
  (verticalEvaluation_map_τr (rebracketVerticalIso h).inv).symm.trans
    (congrArg (fun τ ↦ τ.unop.τr) (verticalEvaluation_map_rebracketVerticalIso_inv h))

/-- Rebracketing a formal vertical composite to itself is the identity isomorphism in
`rightAdjointDoubleCategory B`. -/
@[simp]
theorem rebracketVerticalIso_refl {a b : FreeBicategory (Adj B)} (f : a ⟶ b) :
    rebracketVerticalIso (B := B) (f := f) rfl = Iso.refl _ :=
  (congrArg _ (leftAdjointDoubleCategory.rebracketVerticalIso_refl f)).trans
    (Functor.mapIso_refl
      ((matesDoubleIso B).hom.verticalGlobularFunctor
        ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj)
      ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)⟩)

/-- Reversing a formal path equality reverses the right-adjoint vertical rebracketing. -/
theorem rebracketVerticalIso_symm {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    rebracketVerticalIso h.symm = (rebracketVerticalIso h).symm :=
  (congrArg _ (leftAdjointDoubleCategory.rebracketVerticalIso_symm h)).trans
    (Functor.mapIso_symm _ _)

/-- Consecutive right-adjoint vertical rebracketings compose to the comparison of the composite
equality. -/
@[simp]
theorem rebracketVerticalIso_trans {a b : FreeBicategory (Adj B)} {f g k : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g)
    (h' : FreeBicategory.normalizeAux Path.nil g = FreeBicategory.normalizeAux Path.nil k) :
    rebracketVerticalIso h ≪≫ rebracketVerticalIso h' = rebracketVerticalIso (h.trans h') :=
  (Functor.mapIso_trans _ _ _).symm.trans
    (congrArg _ (leftAdjointDoubleCategory.rebracketVerticalIso_trans h h'))

/-- Right-adjoint vertical rebracketing of adjacent formal composites is the vertical paste of
their comparisons, conjugated by the binary vertical representation isomorphisms. -/
theorem rebracketVerticalIso_comp {a b c : FreeBicategory (Adj B)}
    {f f' : a ⟶ b} {g g' : b ⟶ c}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f')
    (hg : FreeBicategory.normalizeAux Path.nil g = FreeBicategory.normalizeAux Path.nil g') :
    rebracketVerticalIso (B := B) ((FreeBicategory.normalizeAux_nil_comp f g).trans
      ((congrArg₂ Path.comp hf hg).trans (FreeBicategory.normalizeAux_nil_comp f' g').symm)) =
      ((verticalRepresentation B).mulIso
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g)).symm ≪≫
      (rightAdjointDoubleCategory B).transpose.hCompIso
        (rebracketVerticalIso hf) (rebracketVerticalIso hg) ≪≫
      (verticalRepresentation B).mulIso
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f')
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g') := by
  refine (congrArg _ (leftAdjointDoubleCategory.rebracketVerticalIso_comp hf hg)).trans ?_
  -- Align `mapIso`'s implicit endpoints with `mulIso` (`FreeBicategory.liftHom_comp` is `rfl`).
  change ((matesDoubleIso B).hom.verticalGlobularFunctor _ _).mapIso
    (((leftAdjointDoubleCategory.verticalRepresentation B).mulIso _ _).symm ≪≫
      (leftAdjointDoubleCategory B).transpose.hCompIso _ _ ≪≫
      (leftAdjointDoubleCategory.verticalRepresentation B).mulIso _ _) = _
  rw [Functor.mapIso_trans, Functor.mapIso_trans, Functor.mapIso_symm,
    mates_verticalGlobularFunctor_mapIso_mulIso,
    mates_verticalGlobularFunctor_mapIso_hCompIso,
    mates_verticalGlobularFunctor_mapIso_mulIso,
    mates_verticalGlobularFunctor_mapIso_rebracketVerticalIso,
    mates_verticalGlobularFunctor_mapIso_rebracketVerticalIso]
  -- `(matesDoubleIso B).hom.verticalGlobularFunctor` fixes objects and vertical edges
  -- definitionally, so the implicit intermediate objects of `≪≫` agree.
  rfl

private theorem mates_verticalGlobularFunctor_mapIso_singleton_eq {a b : B}
    {f g : Adj.Hom a b}
    (α : @Iso ((⟨a⟩ : (leftAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory) ⟶
      ⟨b⟩) _ f g)
    (β : @Iso ((⟨a⟩ : (verticalRepresentation B).GeneratorBicategory) ⟶ ⟨b⟩) _ f g)
    (h : (leftAdjointDoubleCategory.verticalEvaluation B a b).map α.hom.hom =
      (verticalEvaluation B a b).map β.hom.hom) :
    ((matesDoubleIso B).hom.verticalGlobularFunctor a b).mapIso
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a b).mapIso α) =
      ((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).mapIso β := by
  apply Iso.ext
  apply (verticalEvaluation B a b).map_injective
  -- `(matesDoubleIso B).hom` fixes objects definitionally (`transportIso` is not reducible).
  erw [Functor.mapIso_hom, Functor.mapIso_hom, verticalEvaluation_mates_map]
  exact h

/-- Every formal coherence isomorphism gives in `rightAdjointDoubleCategory B` the singleton
image of its evaluated, reversed conjugate comparison. -/
theorem rebracketVerticalIso_eq_map₂Iso {a b : FreeBicategory (Adj B)} {f g : a ⟶ b} (e : f ≅ g) :
    rebracketVerticalIso (FreeBicategory.normalizeAux_congr Path.nil e.hom) =
      ((rightAdjointDoubleCategory B).transpose.singletonFunctor
        ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).mapIso
        ((verticalGeneratorInclusion B).map₂Iso
          ((FreeBicategory.lift (Prefunctor.id (Adj B))).map₂Iso e).symm.op) := by
  let τ := ((FreeBicategory.lift (Prefunctor.id (Adj B))).map₂Iso e).symm.op
  exact (congrArg ((matesDoubleIso B).hom.verticalGlobularFunctor
      ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso
      (leftAdjointDoubleCategory.rebracketVerticalIso_eq_map₂Iso e)).trans
    (mates_verticalGlobularFunctor_mapIso_singleton_eq
      ((leftAdjointDoubleCategory.verticalGeneratorInclusion B).map₂Iso τ)
      ((verticalGeneratorInclusion B).map₂Iso τ)
      ((leftAdjointDoubleCategory.verticalGeneratorEvaluation_verticalGeneratorInclusion_map₂ B
          τ.hom).trans
        (verticalGeneratorEvaluation_verticalGeneratorInclusion_map₂ B τ.hom).symm))

/-- Reassociating three formal composites lifts in `rightAdjointDoubleCategory B` to the
singleton image of the vertical generator associator. -/
@[simp]
theorem rebracketVerticalIso_assoc {a b c d : FreeBicategory (Adj B)}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    rebracketVerticalIso (B := B) (f := (f ≫ g) ≫ h) (g := f ≫ (g ≫ h)) rfl =
      ((rightAdjointDoubleCategory B).transpose.singletonFunctor
        ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj d).obj).mapIso
        (@CategoryTheory.Bicategory.associator (verticalRepresentation B).GeneratorBicategory
          _ ⟨((Prefunctor.id (Adj B)).obj a).obj⟩ ⟨((Prefunctor.id (Adj B)).obj b).obj⟩
          ⟨((Prefunctor.id (Adj B)).obj c).obj⟩ ⟨((Prefunctor.id (Adj B)).obj d).obj⟩
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g)
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) h)) := by
  refine (congrArg ((matesDoubleIso B).hom.verticalGlobularFunctor
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj d).obj).mapIso
    (leftAdjointDoubleCategory.rebracketVerticalIso_assoc f g h)).trans
    (mates_verticalGlobularFunctor_mapIso_singleton_eq _ _
      ((leftAdjointDoubleCategory.verticalEvaluation_map_associator_hom _ _ _).trans
        (verticalEvaluation_map_associator_hom _ _ _).symm))

/-- Deleting a formal left identity lifts in `rightAdjointDoubleCategory B` to the singleton
image of the vertical generator left unitor. -/
@[simp]
theorem rebracketVerticalIso_id_comp {a b : FreeBicategory (Adj B)} (f : a ⟶ b) :
    rebracketVerticalIso (B := B) (f := 𝟙 a ≫ f) (g := f) rfl =
      ((rightAdjointDoubleCategory B).transpose.singletonFunctor
        ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).mapIso
        (@CategoryTheory.Bicategory.leftUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨((Prefunctor.id (Adj B)).obj a).obj⟩ ⟨((Prefunctor.id (Adj B)).obj b).obj⟩
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)) := by
  refine (congrArg ((matesDoubleIso B).hom.verticalGlobularFunctor
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso
    (leftAdjointDoubleCategory.rebracketVerticalIso_id_comp f)).trans
    (mates_verticalGlobularFunctor_mapIso_singleton_eq _ _
      ((leftAdjointDoubleCategory.verticalEvaluation_map_leftUnitor_hom _).trans
        (verticalEvaluation_map_leftUnitor_hom _).symm))

/-- Deleting a formal right identity lifts in `rightAdjointDoubleCategory B` to the singleton
image of the vertical generator right unitor. -/
@[simp]
theorem rebracketVerticalIso_comp_id {a b : FreeBicategory (Adj B)} (f : a ⟶ b) :
    rebracketVerticalIso (B := B) (f := f ≫ 𝟙 b) (g := f) rfl =
      ((rightAdjointDoubleCategory B).transpose.singletonFunctor
        ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).mapIso
        (@CategoryTheory.Bicategory.rightUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨((Prefunctor.id (Adj B)).obj a).obj⟩ ⟨((Prefunctor.id (Adj B)).obj b).obj⟩
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)) := by
  refine (congrArg ((matesDoubleIso B).hom.verticalGlobularFunctor
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso
    (leftAdjointDoubleCategory.rebracketVerticalIso_comp_id f)).trans
    (mates_verticalGlobularFunctor_mapIso_singleton_eq _ _
      ((leftAdjointDoubleCategory.verticalEvaluation_map_rightUnitor_hom _).trans
        (verticalEvaluation_map_rightUnitor_hom _).symm))

/-- Changing the left adjunction path of a right-adjoint square along `rebracketVerticalIso`
precomposes by the forward `Prefunctor.rebracketIso` right component whiskered by the top
path. -/
theorem changeLeft_rebracketVerticalIso {a b : FreeBicategory (Adj B)} {c d : B}
    {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g)
    {p : Path ((Prefunctor.id (Adj B)).obj a).obj c}
    {q : Path ((Prefunctor.id (Adj B)).obj b).obj d}
    {r : @Path B (adjunctionQuiver B) c d}
    (β : (rightAdjointDoubleCategory B).Cell p q
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)) r) :
    (rightAdjointDoubleCategory B).changeLeft (rebracketVerticalIso h) β =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).hom.τr ▷ p.eval ≫ β :=
  (changeLeft_eq (rebracketVerticalIso h) β).trans
    (congrArg (fun σ ↦ σ ▷ p.eval ≫ β) (verticalCellEquiv_rebracketVerticalIso_inv h))

/-- Changing the right adjunction path of a right-adjoint square along `rebracketVerticalIso`
postcomposes by the inverse `Prefunctor.rebracketIso` right component whiskered on the bottom
path. -/
theorem changeRight_rebracketVerticalIso {a b : FreeBicategory (Adj B)} {c d : B}
    {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g)
    {p : Path c ((Prefunctor.id (Adj B)).obj a).obj}
    {q : Path d ((Prefunctor.id (Adj B)).obj b).obj}
    {l : @Path B (adjunctionQuiver B) c d}
    (β : (rightAdjointDoubleCategory B).Cell p q l
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))) :
    (rightAdjointDoubleCategory B).changeRight (rebracketVerticalIso h) β =
      β ≫ q.eval ◁ (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).inv.τr :=
  (changeRight_eq (rebracketVerticalIso h) β).trans
    (congrArg (fun σ ↦ β ≫ q.eval ◁ σ) (verticalCellEquiv_rebracketVerticalIso_hom h))

/-- Taking the inverse mate after changing the left adjunction path along `rebracketVerticalIso`
postcomposes by the forward `Prefunctor.rebracketIso` left component whiskered by the bottom
path. -/
theorem cellEquiv_mates_inv_map_changeLeft_rebracketVerticalIso
    {a b : FreeBicategory (Adj B)} {c d : B} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g)
    {p : Path ((Prefunctor.id (Adj B)).obj a).obj c}
    {q : Path ((Prefunctor.id (Adj B)).obj b).obj d}
    {r : @Path B (adjunctionQuiver B) c d}
    (β : (rightAdjointDoubleCategory B).Cell p q
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)) r) :
    leftAdjointDoubleCategory.cellEquiv p q
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g)) r
        ((matesDoubleIso B).inv.map
          ((rightAdjointDoubleCategory B).changeLeft (rebracketVerticalIso h) β)) =
      leftAdjointDoubleCategory.cellEquiv p q
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
            (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)) r
          ((matesDoubleIso B).inv.map β) ≫
        (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).hom.τl ▷ q.eval :=
  (cellEquiv_mates_inv_map_changeLeft (rebracketVerticalIso h) β).trans
    (congrArg (fun τ ↦ leftAdjointDoubleCategory.cellEquiv p q _ r ((matesDoubleIso B).inv.map β) ≫
        τ.unop.τl ▷ q.eval)
      (verticalEvaluation_map_rebracketVerticalIso_inv h))

/-- Taking the inverse mate after changing the right adjunction path along
`rebracketVerticalIso` precomposes by the inverse `Prefunctor.rebracketIso` left component
whiskered on the top path. -/
theorem cellEquiv_mates_inv_map_changeRight_rebracketVerticalIso
    {a b : FreeBicategory (Adj B)} {c d : B} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g)
    {p : Path c ((Prefunctor.id (Adj B)).obj a).obj}
    {q : Path d ((Prefunctor.id (Adj B)).obj b).obj}
    {l : @Path B (adjunctionQuiver B) c d}
    (β : (rightAdjointDoubleCategory B).Cell p q l
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))) :
    leftAdjointDoubleCategory.cellEquiv p q l
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g))
        ((matesDoubleIso B).inv.map
          ((rightAdjointDoubleCategory B).changeRight (rebracketVerticalIso h) β)) =
      p.eval ◁ (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).inv.τl ≫
        leftAdjointDoubleCategory.cellEquiv p q l
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
            (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))
          ((matesDoubleIso B).inv.map β) :=
  (cellEquiv_mates_inv_map_changeRight (rebracketVerticalIso h) β).trans
    (congrArg (fun τ ↦ p.eval ◁ τ.unop.τl ≫
        leftAdjointDoubleCategory.cellEquiv p q l _ ((matesDoubleIso B).inv.map β))
      (verticalEvaluation_map_rebracketVerticalIso_hom h))

/-- Taking the inverse mate commutes simultaneously with rebracketing both the left and right
specified adjunction paths of a right-adjoint square. -/
theorem cellEquiv_mates_inv_map_changeRight_changeLeft_rebracketVerticalIso
    {a b c d : FreeBicategory (Adj B)} {f f' : a ⟶ b} {g g' : c ⟶ d}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil f')
    (hg : FreeBicategory.normalizeAux Path.nil g = FreeBicategory.normalizeAux Path.nil g')
    {p : Path ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj c).obj}
    {q : Path ((Prefunctor.id (Adj B)).obj b).obj ((Prefunctor.id (Adj B)).obj d).obj}
    (β : (rightAdjointDoubleCategory B).Cell p q
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g))) :
    leftAdjointDoubleCategory.cellEquiv p q
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f'))
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g'))
        ((matesDoubleIso B).inv.map
          ((rightAdjointDoubleCategory B).changeRight (rebracketVerticalIso hg)
            ((rightAdjointDoubleCategory B).changeLeft (rebracketVerticalIso hf) β))) =
      p.eval ◁ (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) hg).inv.τl ≫
        leftAdjointDoubleCategory.cellEquiv p q
            (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
              (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))
            (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
              (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g))
            ((matesDoubleIso B).inv.map β) ≫
        (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) hf).hom.τl ▷ q.eval :=
  (cellEquiv_mates_inv_map_changeRight_rebracketVerticalIso hg _).trans
    (congrArg (fun τ ↦ p.eval ◁ (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) hg).inv.τl ≫ τ)
      (cellEquiv_mates_inv_map_changeLeft_rebracketVerticalIso hf β))

end rightAdjointDoubleCategory

end TauCeti.Bicategory
