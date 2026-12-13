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
their singleton boundaries in both the left-adjoint and right-adjoint double categories.
The double isomorphism `matesDoubleIso` carries these comparisons to each other
in both directions. This includes
arbitrary reassociations and insertion or deletion of formal identities of the
free bicategory; an identity adjunction used as a generator is not deleted.

Vertical globular cells run in the reverse direction to conjugate pairs of
adjunctions. Consequently the comparison evaluates to the opposite of the
inverse adjunction comparison. The mate of a square whose left boundary has
been rebracketed is computed using the forward right component; for a rebracketed
right boundary it is computed using the inverse right component.
For the inverse mate, rebracketing a left boundary uses the forward left component,
and rebracketing a right boundary uses the inverse left component.
No strictness of the ambient bicategory is assumed.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Example 3.10.

The construction reuses Mathlib's bicategory of specified adjunctions (Joël Riou),
its free-bicategory coherence, and Tau Ceti's `Prefunctor.rebracketIso` and fully
faithful vertical evaluation. The construction and mate formulas follow the
horizontal model `rebracketHorizontalIso` in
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

/-- Evaluation of the hom component of the vertical rebracketing comparison. -/
@[simp]
theorem verticalEvaluation_map_rebracketVerticalIso_hom {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (verticalEvaluation B ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).map (rebracketVerticalIso h).hom =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).inv.op := by
  exact congrArg Iso.hom (verticalEvaluation_rebracketVerticalIso h)

/-- Evaluation of the inv component of the vertical rebracketing comparison. -/
@[simp]
theorem verticalEvaluation_map_rebracketVerticalIso_inv {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (verticalEvaluation B ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).map (rebracketVerticalIso h).inv =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).hom.op := by
  exact congrArg Iso.inv (verticalEvaluation_rebracketVerticalIso h)

/-- The τl component of the vertical rebracketing hom is the canonical comparison's
inv component. -/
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
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).inv.τl := by
  have he := congrArg (fun φ ↦ φ.unop.τl)
    (verticalEvaluation_map_rebracketVerticalIso_hom h)
  simp only [verticalEvaluation_map_τl] at he
  -- The transpose globular wrapper reduces to its underlying cell.
  erw [VerticalGlobular.homEquiv_apply] at he
  exact he

/-- The τl component of the vertical rebracketing inv is the canonical comparison's
hom component. -/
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
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).hom.τl := by
  have he := congrArg (fun φ ↦ φ.unop.τl)
    (verticalEvaluation_map_rebracketVerticalIso_inv h)
  simp only [verticalEvaluation_map_τl] at he
  -- The transpose globular wrapper reduces to its underlying cell.
  erw [VerticalGlobular.homEquiv_apply] at he
  exact he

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

/-- Changing a left adjunction boundary along `rebracketVerticalIso` postcomposes the evaluated
left-adjoint square by the forward `Prefunctor.rebracketIso` left component whiskered on the
right by `q.eval`. -/
theorem cellEquiv_changeLeft_rebracketVerticalIso
    {a b : FreeBicategory (Adj B)} {c d : B} {f g : a ⟶ b}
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
  (cellEquiv_changeLeft _ α).trans
    (congrArg (_ ≫ · ▷ q.eval)
      (verticalCellEquiv_rebracketVerticalIso_inv h))

/-- Changing a right adjunction boundary along `rebracketVerticalIso` precomposes the evaluated
left-adjoint square by the inverse `Prefunctor.rebracketIso` left component whiskered on the
left by `p.eval`. -/
theorem cellEquiv_changeRight_rebracketVerticalIso
    {a b : FreeBicategory (Adj B)} {c d : B} {f g : a ⟶ b}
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
  (cellEquiv_changeRight _ α).trans
    (congrArg (p.eval ◁ · ≫ _)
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
        (matesDoubleIso B).hom.map α :=
  (mates_map_changeLeft _ α).trans
    (congrArg (fun φ ↦ φ.unop.τr ▷ p.eval ≫ _)
      (leftAdjointDoubleCategory.verticalEvaluation_map_rebracketVerticalIso_inv h))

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
        q.eval ◁ (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).inv.τr :=
  (mates_map_changeRight _ α).trans
    (congrArg (fun φ ↦ _ ≫ q.eval ◁ φ.unop.τr)
      (leftAdjointDoubleCategory.verticalEvaluation_map_rebracketVerticalIso_hom h))

/-- Simultaneously rebracketing both vertical adjunction boundaries of a left-adjoint square
commutes with taking mates, in an arbitrary bicategory without strictness. -/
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
          q.eval ◁ (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) hg).inv.τr := by
  rw [mates_map_changeRight_rebracketVerticalIso, mates_map_changeLeft_rebracketVerticalIso]
  exact Category.assoc _ _ _

/-! ### Right-adjoint vertical rebracketing and inverse mates -/

/-- The canonical invertible vertical cell in `R(B)` between two rebracketings of the same
composite of specified adjunctions, lifted from `Prefunctor.rebracketIso` through
`rightAdjointDoubleCategory.fullyFaithfulVerticalEvaluation`. -/
noncomputable def rebracketVerticalIso {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (rightAdjointDoubleCategory B).VerticalIso
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g)) :=
  (fullyFaithfulVerticalEvaluation B ((Prefunctor.id (Adj B)).obj a).obj
      ((Prefunctor.id (Adj B)).obj b).obj).preimageIso
    (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).symm.op

/-- Evaluating a right-adjoint vertical rebracketing isomorphism recovers the opposite inverse
`Prefunctor.rebracketIso`. -/
@[simp]
theorem verticalEvaluation_rebracketVerticalIso {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (verticalEvaluation B ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).mapIso (rebracketVerticalIso h) =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).symm.op :=
  (fullyFaithfulVerticalEvaluation B ((Prefunctor.id (Adj B)).obj a).obj
    ((Prefunctor.id (Adj B)).obj b).obj).isoEquiv.apply_symm_apply _

/-- Evaluation of the hom component of the vertical rebracketing comparison. -/
@[simp]
theorem verticalEvaluation_map_rebracketVerticalIso_hom {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (verticalEvaluation B ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).map (rebracketVerticalIso h).hom =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).inv.op := by
  exact congrArg Iso.hom (verticalEvaluation_rebracketVerticalIso h)

/-- Evaluation of the inv component of the vertical rebracketing comparison. -/
@[simp]
theorem verticalEvaluation_map_rebracketVerticalIso_inv {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (verticalEvaluation B ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).map (rebracketVerticalIso h).inv =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).hom.op := by
  exact congrArg Iso.inv (verticalEvaluation_rebracketVerticalIso h)

/-- The τr component of the vertical rebracketing hom is the canonical comparison's
inv component. -/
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
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).inv.τr := by
  have he := congrArg (fun φ ↦ φ.unop.τr)
    (verticalEvaluation_map_rebracketVerticalIso_hom h)
  simp only [verticalEvaluation_map_τr] at he
  exact he

/-- The τr component of the vertical rebracketing inv is the canonical comparison's
hom component. -/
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
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).hom.τr := by
  have he := congrArg (fun φ ↦ φ.unop.τr)
    (verticalEvaluation_map_rebracketVerticalIso_inv h)
  simp only [verticalEvaluation_map_τr] at he
  exact he

/-- Taking mates carries the left-adjoint vertical rebracketing isomorphism to the right-adjoint
one. -/
@[simp]
theorem mates_verticalGlobularFunctor_mapIso_rebracketVerticalIso
    {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    ((matesDoubleIso B).hom.verticalGlobularFunctor ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).mapIso
        (leftAdjointDoubleCategory.rebracketVerticalIso h) =
      rebracketVerticalIso h := by
  apply Iso.ext
  apply (verticalEvaluation B ((Prefunctor.id (Adj B)).obj a).obj
    ((Prefunctor.id (Adj B)).obj b).obj).map_injective
  exact (verticalEvaluation_mates_map
      (leftAdjointDoubleCategory.rebracketVerticalIso h).hom).trans <|
    (leftAdjointDoubleCategory.verticalEvaluation_map_rebracketVerticalIso_hom h).trans
      (verticalEvaluation_map_rebracketVerticalIso_hom h).symm

/-- Taking the inverse mate carries the right-adjoint vertical rebracketing isomorphism to the
left-adjoint one. -/
@[simp]
theorem mates_inv_verticalGlobularFunctor_mapIso_rebracketVerticalIso
    {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    ((matesDoubleIso B).inv.verticalGlobularFunctor ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).mapIso (rebracketVerticalIso h) =
      leftAdjointDoubleCategory.rebracketVerticalIso h := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  rw [← mates_verticalGlobularFunctor_mapIso_rebracketVerticalIso h]
  exact ((matesDoubleIso B).inv.verticalGlobularFunctor_map_cell _).trans <|
    (DoubleCategoryStruct.Cell.cast_rfl _).trans <|
    (congrArg (matesDoubleIso B).inv.map
      (((matesDoubleIso B).hom.verticalGlobularFunctor_map_cell _).trans
        (DoubleCategoryStruct.Cell.cast_rfl _))).trans
    (mates_inv_map_map _)

/-- Rebracketing a formal composite to itself gives the identity vertical comparison in
`R(B)`. -/
@[simp]
theorem rebracketVerticalIso_refl {a b : FreeBicategory (Adj B)} (f : a ⟶ b) :
    rebracketVerticalIso (B := B) (f := f) rfl = Iso.refl _ :=
  (mates_verticalGlobularFunctor_mapIso_rebracketVerticalIso
      (B := B) (f := f) rfl).symm.trans <|
    (congrArg (((matesDoubleIso B).hom.verticalGlobularFunctor
        ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso)
      (leftAdjointDoubleCategory.rebracketVerticalIso_refl f)).trans
      (Functor.mapIso_refl _ _)

/-- Reversing the path equality reverses the vertical rebracketing comparison in `R(B)`. -/
theorem rebracketVerticalIso_symm {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    rebracketVerticalIso h.symm = (rebracketVerticalIso h).symm :=
  (mates_verticalGlobularFunctor_mapIso_rebracketVerticalIso h.symm).symm.trans <|
    (congrArg (((matesDoubleIso B).hom.verticalGlobularFunctor
        ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso)
      (leftAdjointDoubleCategory.rebracketVerticalIso_symm h)).trans <|
    (Functor.mapIso_symm _ _).trans <|
      congrArg Iso.symm
        (mates_verticalGlobularFunctor_mapIso_rebracketVerticalIso h)

/-- Consecutive vertical rebracketings in `R(B)` compose to the canonical comparison. -/
@[simp]
theorem rebracketVerticalIso_trans {a b : FreeBicategory (Adj B)} {f g h : a ⟶ b}
    (hf : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g)
    (hg : FreeBicategory.normalizeAux Path.nil g = FreeBicategory.normalizeAux Path.nil h) :
    rebracketVerticalIso hf ≪≫ rebracketVerticalIso hg =
      rebracketVerticalIso (hf.trans hg) :=
  (congrArg₂ Iso.trans
      (mates_verticalGlobularFunctor_mapIso_rebracketVerticalIso hf).symm
      (mates_verticalGlobularFunctor_mapIso_rebracketVerticalIso hg).symm).trans <|
    (Functor.mapIso_trans _ _ _).symm.trans <|
    (congrArg (((matesDoubleIso B).hom.verticalGlobularFunctor
        ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso)
      (leftAdjointDoubleCategory.rebracketVerticalIso_trans hf hg)).trans
      (mates_verticalGlobularFunctor_mapIso_rebracketVerticalIso (hf.trans hg))

/-- Rebracketing adjacent formal composites in `R(B)` is the vertical paste of their
comparisons, conjugated by the binary vertical representation isomorphisms. -/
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
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g') :=
  (mates_verticalGlobularFunctor_mapIso_rebracketVerticalIso _).symm.trans <|
    (congrArg (((matesDoubleIso B).hom.verticalGlobularFunctor
        ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj c).obj).mapIso)
      (leftAdjointDoubleCategory.rebracketVerticalIso_comp hf hg)).trans <|
    (Functor.mapIso_trans _ _ _).trans <|
      congrArg₂ Iso.trans (Functor.mapIso_symm _ _) <|
        (Functor.mapIso_trans _ _ _).trans <|
          congrArg (· ≪≫ _) <|
            (mates_verticalGlobularFunctor_mapIso_hCompIso _ _).trans <|
              congrArg₂ ((rightAdjointDoubleCategory B).transpose.hCompIso)
                (mates_verticalGlobularFunctor_mapIso_rebracketVerticalIso hf)
                (mates_verticalGlobularFunctor_mapIso_rebracketVerticalIso hg)

/-- Every formal coherence isomorphism gives the singleton image of its evaluated
comparison in `R(B)`. -/
theorem rebracketVerticalIso_eq_map₂Iso {a b : FreeBicategory (Adj B)} {f g : a ⟶ b}
    (e : f ≅ g) :
    rebracketVerticalIso (FreeBicategory.normalizeAux_congr Path.nil e.hom) =
      ((rightAdjointDoubleCategory B).transpose.singletonFunctor
        ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).mapIso
        ((verticalGeneratorInclusion B).map₂Iso
          ((FreeBicategory.lift (Prefunctor.id (Adj B))).map₂Iso e).symm.op) :=
  (mates_verticalGlobularFunctor_mapIso_rebracketVerticalIso _).symm.trans
    (congrArg (((matesDoubleIso B).hom.verticalGlobularFunctor
        ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso)
      (leftAdjointDoubleCategory.rebracketVerticalIso_eq_map₂Iso e))

/-- Reassociating three formal composites in `R(B)` gives the singleton image of the vertical
generator associator on their evaluated specified adjunctions. -/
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

/-- Deleting a formal left identity in `R(B)` gives the singleton image of the generator left
unitor on the evaluated specified adjunction. -/
@[simp]
theorem rebracketVerticalIso_id_comp {a b : FreeBicategory (Adj B)} (f : a ⟶ b) :
    rebracketVerticalIso (B := B) (f := 𝟙 a ≫ f) (g := f) rfl =
      ((rightAdjointDoubleCategory B).transpose.singletonFunctor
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

/-- Deleting a formal right identity in `R(B)` gives the singleton image of the generator right
unitor on the evaluated specified adjunction. -/
@[simp]
theorem rebracketVerticalIso_comp_id {a b : FreeBicategory (Adj B)} (f : a ⟶ b) :
    rebracketVerticalIso (B := B) (f := f ≫ 𝟙 b) (g := f) rfl =
      ((rightAdjointDoubleCategory B).transpose.singletonFunctor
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

/-- Changing the left specified adjunction of a right-adjoint square along `rebracketVerticalIso`
precomposes by the forward `Prefunctor.rebracketIso` right component whiskered on `p.eval`. -/
theorem changeLeft_rebracketVerticalIso {a b : FreeBicategory (Adj B)} {c d : B} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g)
    {p : Path ((Prefunctor.id (Adj B)).obj a).obj c}
    {q : Path ((Prefunctor.id (Adj B)).obj b).obj d}
    {r : @Path B (adjunctionQuiver B) c d}
    (β : (rightAdjointDoubleCategory B).Cell p q
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)) r) :
    (rightAdjointDoubleCategory B).changeLeft (rebracketVerticalIso h) β =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).hom.τr ▷ p.eval ≫ β :=
  (changeLeft_eq _ β).trans
    (congrArg (· ▷ p.eval ≫ β)
      (verticalCellEquiv_rebracketVerticalIso_inv h))

/-- Changing the right specified adjunction of a right-adjoint square along
`rebracketVerticalIso` postcomposes by the inverse `Prefunctor.rebracketIso` right component
whiskered on `q.eval`. -/
theorem changeRight_rebracketVerticalIso {a b : FreeBicategory (Adj B)} {c d : B} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g)
    {p : Path c ((Prefunctor.id (Adj B)).obj a).obj}
    {q : Path d ((Prefunctor.id (Adj B)).obj b).obj}
    {l : @Path B (adjunctionQuiver B) c d}
    (β : (rightAdjointDoubleCategory B).Cell p q l
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))) :
    (rightAdjointDoubleCategory B).changeRight (rebracketVerticalIso h) β =
      β ≫ q.eval ◁ (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).inv.τr :=
  (changeRight_eq _ β).trans
    (congrArg (β ≫ q.eval ◁ ·)
      (verticalCellEquiv_rebracketVerticalIso_hom h))

/-- Rebracketing the left specified adjunction of a right-adjoint square and taking the inverse
mate postcomposes the evaluated left-adjoint square by the forward `Prefunctor.rebracketIso` left
component whiskered on `q.eval`. -/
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
  (cellEquiv_mates_inv_map_changeLeft _ β).trans
    (congrArg (fun φ ↦ _ ≫ φ.unop.τl ▷ q.eval)
      (verticalEvaluation_map_rebracketVerticalIso_inv h))

/-- Rebracketing the right specified adjunction of a right-adjoint square and taking the inverse
mate precomposes the evaluated left-adjoint square by the inverse `Prefunctor.rebracketIso` left
component whiskered on `p.eval`. -/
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
  (cellEquiv_mates_inv_map_changeRight _ β).trans
    (congrArg (fun φ ↦ p.eval ◁ φ.unop.τl ≫ _)
      (verticalEvaluation_map_rebracketVerticalIso_hom h))

/-- Simultaneously rebracketing both vertical adjunction boundaries of a right-adjoint square
commutes with taking the inverse mate, in an arbitrary bicategory without strictness. -/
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
    (congrArg (_ ≫ ·)
      (cellEquiv_mates_inv_map_changeLeft_rebracketVerticalIso hf β))

end rightAdjointDoubleCategory

end TauCeti.Bicategory
