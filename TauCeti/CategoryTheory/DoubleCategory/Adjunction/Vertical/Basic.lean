/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Quintet.Vertical
public import TauCeti.CategoryTheory.Bicategory.Path.Functor
public import TauCeti.CategoryTheory.Bicategory.Functor.Co

/-!
# Vertical representations of left-adjoint squares

A vertical globular square from a path of specified adjunctions `l` to a path `r`
is a conjugate pair from the evaluation of `r` to that of `l`. In particular its
left component points from `r.l` to `l.l`, while its right component points from
`l.r` to `r.r`. Vertical globular evaluation therefore takes values in the opposite
of a hom-category of Mathlib's bicategory of specified adjunctions, giving an equivalence
of hom-categories.

This evaluation is fully faithful. It lifts the identity comparisons of binary
and nullary evaluated adjunctions to invertible vertical globular cells, giving
the chosen vertical representation. The representing generator of an arbitrary
path is its full evaluated adjunction, including the unit and counit, and its nullary and
binary comparison cells evaluate under `cellEquiv` to the horizontal unitors on the
identity and composite left adjoints. The reversed left-component evaluation uses the local
functor of the 2-cell dual of path evaluation; that pseudofunctor also retains the
compatibility with whiskering and coherence.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.
* Joël Riou's bicategory of specified adjunctions in Mathlib.
-/

public section

universe w v u

namespace TauCeti.Bicategory.leftAdjointDoubleCategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable (B : Type u) [CategoryTheory.Bicategory.{w, v} B]

/-- Project vertical globular left-adjoint squares to reversed path 2-cells. This strict
2-functor retains the ambient bicategory's arbitrary 2-cells and requires no strictness of it.
The object and arrow maps are exposed because they index its mapped cells. -/
@[expose]
def verticalLeftPathEvaluation : StrictPseudofunctor
    (leftAdjointDoubleCategory B).VerticalBicategory (Co (Paths B)) :=
  (leftAdjointDoubleProjection B).transpose.mapHorizontalBicategory.comp
    (quintet.verticalBicategoryEvaluation (Paths B))

@[simp]
theorem verticalLeftPathEvaluation_obj (a : (leftAdjointDoubleCategory B).VerticalBicategory) :
    (((verticalLeftPathEvaluation B).obj a).unco).as = a.obj := (rfl)

@[simp]
theorem verticalLeftPathEvaluation_map {a b : (leftAdjointDoubleCategory B).VerticalBicategory}
    (f : a ⟶ b) :
    Opposite.unop ((verticalLeftPathEvaluation B).map f) = f.edge.leftAdjoints := (rfl)

/-- The projected cell is the original quintet square with its horizontal empty
boundaries removed. -/
@[simp]
theorem verticalLeftPathEvaluation_map₂_unop
    {a b : (leftAdjointDoubleCategory B).VerticalBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    ((verticalLeftPathEvaluation B).map₂ α).unop =
      quintet.verticalCellEquiv (B := Paths B) (a := ⟨a.obj⟩) (b := ⟨b.obj⟩)
        f.edge.leftAdjoints g.edge.leftAdjoints α.cell := (rfl)

private def verticalLeftEvaluation (a b : B) :
    (leftAdjointDoubleCategory B).VerticalGlobular a b ⥤ (a ⟶ b)ᵒᵖ :=
  (verticalLeftPathEvaluation B).mapFunctor ⟨a⟩ ⟨b⟩ ⋙
    (Paths.evaluation B).co.mapFunctor (Co.co ⟨a⟩) (Co.co ⟨b⟩)

variable {B} {a b : B}

/-- Strip the empty horizontal boundaries from a vertical globular cell. The result
points from the right boundary's evaluated left adjoint to the left boundary's. -/
def verticalCellEquiv (l r : @Path B (adjunctionQuiver B) a b) :
    (leftAdjointDoubleCategory B).Cell Path.nil Path.nil l r ≃
      (r.evalAdjunction.l ⟶ l.evalAdjunction.l) :=
  (quintet.verticalCellEquiv (B := Paths B) l.leftAdjoints r.leftAdjoints).trans
    (Iso.homCongr (eqToIso r.leftAdjoints_eval) (eqToIso l.leftAdjoints_eval))

/-- Vertical evaluation is quintet evaluation with the evaluated left-adjoint paths
identified with the left adjoints of the fully evaluated adjunctions. -/
theorem verticalCellEquiv_projection (l r : @Path B (adjunctionQuiver B) a b)
    (α : (leftAdjointDoubleCategory B).Cell Path.nil Path.nil l r) :
    verticalCellEquiv l r α = eqToHom r.leftAdjoints_eval.symm ≫
      quintet.verticalCellEquiv (B := Paths B) l.leftAdjoints r.leftAdjoints
        ((leftAdjointDoubleProjection B).map α) ≫ eqToHom l.leftAdjoints_eval := (rfl)

/-- Removing the horizontal unitors gives the reversed left component in the original
bicategory, with the same convention as conjugate adjunction maps. -/
theorem verticalCellEquiv_apply (l r : @Path B (adjunctionQuiver B) a b)
    (α : (leftAdjointDoubleCategory B).Cell Path.nil Path.nil l r) :
    verticalCellEquiv l r α = (λ_ r.evalAdjunction.l).inv ≫
      cellEquiv Path.nil Path.nil l r α ≫ (ρ_ l.evalAdjunction.l).hom := by
  rw [cellEquiv_apply]
  -- Expose only the composite equivalence application; its cell carrier is the
  -- comapped quintet carrier and is opaque to ordinary rewriting across modules.
  change eqToHom r.leftAdjoints_eval.symm ≫
    quintet.verticalCellEquiv (B := Paths B) l.leftAdjoints r.leftAdjoints α ≫
      eqToHom l.leftAdjoints_eval = _
  erw [quintet.verticalCellEquiv_apply]
  simp only [Path.evalComp_nil, Iso.symm_hom]
  erw [Path.nil_evalComp_inv]
  simp only [CategoryTheory.Bicategory.Strict.leftUnitor_eqToIso,
    CategoryTheory.Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    Paths.comp₂_def, Paths.eqToHom_def]
  rw [pathCellEquiv_apply, projection_map]
  generalize quintet.cellEquiv (B := Paths B) Path.nil Path.nil
    l.leftAdjoints r.leftAdjoints α = σ
  -- Normalize the ambient 2-cell type before simplifying its unitors and transports.
  change (Path.nil.comp r.leftAdjoints).eval ⟶ l.leftAdjoints.eval at σ
  simp only [Category.assoc, eqToHom_trans_assoc, Path.eval_nil, Path.comp_nil]
  have transport (x x' y y' z : a ⟶ b) (hx : x = x') (hy : y = y') (hz : y = z)
      (σ : z ⟶ x) (hL : y' = z) (hR : x = x)
      (hA : 𝟙 a ≫ y' = 𝟙 a ≫ y) (hB : x ≫ 𝟙 b = x' ≫ 𝟙 b) :
      eqToHom hL ≫ (σ ≫ eqToHom hR) ≫ eqToHom hx =
        (λ_ y').inv ≫ eqToHom hA ≫ (λ_ y).hom ≫ eqToHom hz ≫ σ ≫
          (ρ_ x).inv ≫ eqToHom hB ≫ (ρ_ x').hom := by
    subst hx hy hz
    simp
  exact transport _ _ _ _ _ l.leftAdjoints_eval r.leftAdjoints_eval
    (congrArg Path.eval (Path.nil_comp r.leftAdjoints)).symm σ _ _ _ _

/-- Construct a vertical globular cell with prescribed reversed left component by
inserting the horizontal unitors. -/
theorem cellEquiv_verticalCellEquiv_symm (l r : @Path B (adjunctionQuiver B) a b)
    (α : r.evalAdjunction.l ⟶ l.evalAdjunction.l) :
    cellEquiv Path.nil Path.nil l r ((verticalCellEquiv l r).symm α) =
      (λ_ r.evalAdjunction.l).hom ≫ α ≫ (ρ_ l.evalAdjunction.l).inv := by
  have h := verticalCellEquiv_apply l r ((verticalCellEquiv l r).symm α)
  rw [Equiv.apply_symm_apply] at h
  have h' := congrArg (fun σ ↦ (λ_ r.evalAdjunction.l).hom ≫ σ ≫
    (ρ_ l.evalAdjunction.l).inv) h
  simpa [Category.assoc] using h'.symm

private theorem verticalCellEquiv_eq {l r : (leftAdjointDoubleCategory B).VerticalGlobular a b}
    (α : l ⟶ r) :
    verticalCellEquiv l.edge r.edge (VerticalGlobular.homEquiv l r α) =
      eqToHom r.edge.leftAdjoints_eval.symm ≫
        ((verticalLeftEvaluation B a b).map α).unop ≫ eqToHom l.edge.leftAdjoints_eval := by
  rw [VerticalGlobular.homEquiv_apply]
  rfl

variable (B)

/-- Evaluation of vertical globular squares as reversed conjugate pairs between fully
specified adjunctions. Its body is exposed because the evaluated adjunctions index its cells. -/
@[expose]
def verticalEvaluation (a b : B) :
    (leftAdjointDoubleCategory B).VerticalGlobular a b ⥤
      ((⟨a⟩ : Adj B) ⟶ ⟨b⟩)ᵒᵖ where
  obj l := Opposite.op l.edge.evalAdjunction
  map {l r} α := Quiver.Hom.op
    { τl := verticalCellEquiv l.edge r.edge (VerticalGlobular.homEquiv l r α)
      τr := conjugateEquiv l.edge.evalAdjunction.adj r.edge.evalAdjunction.adj
        (verticalCellEquiv l.edge r.edge (VerticalGlobular.homEquiv l r α))
      conjugateEquiv_τl := rfl }
  map_id l := by
    apply Quiver.Hom.unop_inj
    apply Adj.hom₂_ext
    dsimp only [Quiver.Hom.unop_op, unop_id, Adj.id_τl]
    rw [verticalCellEquiv_eq]
    erw [(verticalLeftEvaluation B a b).map_id, unop_id]
    -- Compute the auxiliary evaluation object before cancelling its equality transports.
    change eqToHom l.edge.leftAdjoints_eval.symm ≫ 𝟙 l.edge.leftAdjoints.eval ≫
      eqToHom l.edge.leftAdjoints_eval = _
    simp
  map_comp {l m r} α β := by
    apply Quiver.Hom.unop_inj
    apply Adj.hom₂_ext
    dsimp only [Quiver.Hom.unop_op, unop_comp, Adj.comp_τl]
    rw [verticalCellEquiv_eq, verticalCellEquiv_eq, verticalCellEquiv_eq]
    erw [Functor.map_comp, unop_comp]
    -- Abstract the auxiliary morphisms with their explicit evaluated endpoints; this
    -- removes opaque functor-object wrappers from the equality transports.
    generalize ((verticalLeftEvaluation B a b).map α).unop = σ
    generalize ((verticalLeftEvaluation B a b).map β).unop = τ
    change m.edge.leftAdjoints.eval ⟶ l.edge.leftAdjoints.eval at σ
    change r.edge.leftAdjoints.eval ⟶ m.edge.leftAdjoints.eval at τ
    exact (by simp [Category.assoc] :
      eqToHom r.edge.leftAdjoints_eval.symm ≫ (τ ≫ σ) ≫ eqToHom l.edge.leftAdjoints_eval =
        (eqToHom r.edge.leftAdjoints_eval.symm ≫ τ ≫ eqToHom m.edge.leftAdjoints_eval) ≫
          eqToHom m.edge.leftAdjoints_eval.symm ≫ σ ≫ eqToHom l.edge.leftAdjoints_eval)

@[simp]
theorem verticalEvaluation_obj (l : (leftAdjointDoubleCategory B).VerticalGlobular a b) :
    (verticalEvaluation B a b).obj l = Opposite.op l.edge.evalAdjunction := (rfl)

@[simp]
theorem verticalEvaluation_map_τl {l r : (leftAdjointDoubleCategory B).VerticalGlobular a b}
    (α : l ⟶ r) :
    ((verticalEvaluation B a b).map α).unop.τl =
      verticalCellEquiv l.edge r.edge (VerticalGlobular.homEquiv l r α) := (rfl)

/-- If vertical evaluation is an equality transport, its left component is the
corresponding equality transport between evaluated left adjoints. -/
theorem verticalCellEquiv_eq_eqToHom_of_verticalEvaluation_map_eq
    {l r : @Path B (adjunctionQuiver B) a b}
    (α : (⟨l⟩ : (leftAdjointDoubleCategory B).VerticalGlobular a b) ⟶ ⟨r⟩)
    (h : r.evalAdjunction = l.evalAdjunction)
    (hα : (verticalEvaluation B a b).map α = eqToHom (congrArg Opposite.op h.symm)) :
    verticalCellEquiv l r α.cell = eqToHom (congrArg Adj.Hom.l h) := by
  have hτ := congrArg (fun σ ↦ σ.unop.τl) hα
  -- Evaluation of a transposed globular morphism projects to its left component.
  erw [verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply, eqToHom_unop] at hτ
  exact hτ.trans (Adj.eqToHom_τl _)

/-- The right component is the conjugate of the reversed left component. -/
@[simp]
theorem verticalEvaluation_map_τr {l r : (leftAdjointDoubleCategory B).VerticalGlobular a b}
    (α : l ⟶ r) :
    ((verticalEvaluation B a b).map α).unop.τr =
      conjugateEquiv l.edge.evalAdjunction.adj r.edge.evalAdjunction.adj
        (verticalCellEquiv l.edge r.edge (VerticalGlobular.homEquiv l r α)) := (rfl)

/-- Every conjugate pair between the fixed evaluated adjunctions arises uniquely from a
vertical globular square. -/
def fullyFaithfulVerticalEvaluation (a b : B) :
    (verticalEvaluation B a b).FullyFaithful where
  preimage {l r} α := ⟨(verticalCellEquiv l.edge r.edge).symm α.unop.τl⟩
  map_preimage α := by
    apply Quiver.Hom.unop_inj
    apply Adj.hom₂_ext
    rw [verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply]
    exact (verticalCellEquiv _ _).apply_symm_apply α.unop.τl
  preimage_map α := by
    apply HorizontalGlobular.hom_ext
    rw [verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply]
    exact (verticalCellEquiv _ _).symm_apply_apply α.cell

instance (a b : B) : (verticalEvaluation B a b).Full :=
  (fullyFaithfulVerticalEvaluation B a b).full

instance (a b : B) : (verticalEvaluation B a b).Faithful :=
  (fullyFaithfulVerticalEvaluation B a b).faithful

/-- The inverse on conjugate pairs inserts the horizontal unitors around their left component. -/
@[simp]
theorem fullyFaithfulVerticalEvaluation_preimage_cell {a b : B}
    {l r : (leftAdjointDoubleCategory B).VerticalGlobular a b}
    (φ : (verticalEvaluation B a b).obj l ⟶ (verticalEvaluation B a b).obj r) :
    ((fullyFaithfulVerticalEvaluation B a b).preimage φ).cell =
      (verticalCellEquiv l.edge r.edge).symm φ.unop.τl := (rfl)

/-- Every specified adjunction in the target hom-category arises from a singleton path. -/
instance (a b : B) : (verticalEvaluation B a b).EssSurj where
  mem_essImage F := ⟨⟨@Quiver.Hom.toPath B (adjunctionQuiver B) a b F.unop⟩, ⟨Iso.refl F⟩⟩

/-- Vertical globular left-adjoint squares present the opposite hom-categories of the
bicategory of specified adjunctions, with their full units and counits retained. -/
instance (a b : B) : (verticalEvaluation B a b).IsEquivalence where

/-- Under `cellEquiv`, every vertical globular left-adjoint morphism is its evaluated
reversed left component flanked by the horizontal unitors. -/
theorem cellEquiv_verticalGlobular {B : Type u} [CategoryTheory.Bicategory.{w, v} B]
    {a b : B} {l r : (leftAdjointDoubleCategory B).VerticalGlobular a b} (α : l ⟶ r) :
    cellEquiv Path.nil Path.nil l.edge r.edge α.cell =
      (λ_ r.edge.evalAdjunction.l).hom ≫
        ((verticalEvaluation B a b).map α).unop.τl ≫
          (ρ_ l.edge.evalAdjunction.l).inv := by
  have h : (verticalCellEquiv l.edge r.edge).symm
      (verticalCellEquiv l.edge r.edge (VerticalGlobular.homEquiv l r α)) =
      VerticalGlobular.homEquiv l r α :=
    (verticalCellEquiv l.edge r.edge).symm_apply_apply _
  rw [← verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply] at h
  exact (congrArg (cellEquiv Path.nil Path.nil l.edge r.edge) h.symm).trans
    (cellEquiv_verticalCellEquiv_symm l.edge r.edge _)

/-- If vertical evaluation of a left-adjoint globular morphism is an equality transport,
then under `cellEquiv` its cell is the corresponding transport between evaluated left
adjoints flanked by the horizontal unitors. -/
theorem cellEquiv_eq_of_verticalEvaluation_map_eqToHom
    {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B}
    {l r : (leftAdjointDoubleCategory B).VerticalGlobular a b} (α : l ⟶ r)
    (h : r.edge.evalAdjunction = l.edge.evalAdjunction)
    (hα : (verticalEvaluation B a b).map α = eqToHom (congrArg Opposite.op h.symm)) :
    cellEquiv Path.nil Path.nil l.edge r.edge α.cell =
      (λ_ r.edge.evalAdjunction.l).hom ≫
        eqToHom (congrArg Adj.Hom.l h) ≫ (ρ_ l.edge.evalAdjunction.l).inv := by
  have hcell : α.cell =
      (verticalCellEquiv l.edge r.edge).symm (eqToHom (congrArg Adj.Hom.l h)) := by
    have hτ := verticalCellEquiv_eq_eqToHom_of_verticalEvaluation_map_eq B
      (l := l.edge) (r := r.edge) α h hα
    exact ((verticalCellEquiv l.edge r.edge).symm_apply_apply
      (α.cell : (leftAdjointDoubleCategory B).Cell Path.nil Path.nil l.edge r.edge)).symm.trans
      (congrArg _ hτ)
  exact (congrArg (cellEquiv Path.nil Path.nil l.edge r.edge) hcell).trans
    (cellEquiv_verticalCellEquiv_symm l.edge r.edge _)

/-- Represent vertical paths by identity and composite specified adjunctions. The two
comparison isomorphisms evaluate to identities on the full adjunction data. The body is
exposed so that the chosen generators compute in boundary-indexed cell types. -/
@[expose]
def verticalRepresentation : (leftAdjointDoubleCategory B).transpose.HorizontalRepresentation where
  unit a := Adj.Hom.mk (Adjunction.id a)
  mul f g := Adj.Hom.mk (f.adj.comp g.adj)
  unitIso a := (fullyFaithfulVerticalEvaluation B a a).preimageIso
    (Iso.refl (C := ((⟨a⟩ : Adj B) ⟶ ⟨a⟩)ᵒᵖ)
      (Opposite.op (Adj.Hom.mk (Adjunction.id a))))
  mulIso {a _ c} f g := (fullyFaithfulVerticalEvaluation B a c).preimageIso
    (Iso.refl (C := ((⟨a⟩ : Adj B) ⟶ ⟨c⟩)ᵒᵖ)
      (Opposite.op (Adj.Hom.mk (f.adj.comp g.adj))))

@[simp]
theorem verticalRepresentation_unit (a : B) :
    (verticalRepresentation B).unit a = Adj.Hom.mk (Adjunction.id a) := (rfl)

@[simp]
theorem verticalRepresentation_mul {a b c : B} (f : Adj.Hom a b) (g : Adj.Hom b c) :
    (verticalRepresentation B).mul f g = Adj.Hom.mk (f.adj.comp g.adj) := (rfl)

/-- The nullary comparison's hom evaluates to the identity conjugate pair. -/
@[simp]
theorem verticalRepresentation_unitIso_hom (a : B) :
    (verticalEvaluation B a a).map ((verticalRepresentation B).unitIso a).hom =
      𝟙 (Opposite.op (Adj.Hom.mk (Adjunction.id a)) : ((⟨a⟩ : Adj B) ⟶ ⟨a⟩)ᵒᵖ) := by
  dsimp only [verticalRepresentation, Functor.FullyFaithful.preimageIso]
  exact (fullyFaithfulVerticalEvaluation B a a).map_preimage _

/-- The nullary comparison's inverse also evaluates to the identity conjugate pair. -/
@[simp]
theorem verticalRepresentation_unitIso_inv (a : B) :
    (verticalEvaluation B a a).map ((verticalRepresentation B).unitIso a).inv =
      𝟙 (Opposite.op (Adj.Hom.mk (Adjunction.id a)) : ((⟨a⟩ : Adj B) ⟶ ⟨a⟩)ᵒᵖ) := by
  dsimp only [verticalRepresentation, Functor.FullyFaithful.preimageIso]
  exact (fullyFaithfulVerticalEvaluation B a a).map_preimage _

/-- The binary comparison's hom evaluates to the identity of the specified composite
adjunction, whose right adjoint has the reverse factor order. -/
@[simp]
theorem verticalRepresentation_mulIso_hom {a b c : B} (f : Adj.Hom a b) (g : Adj.Hom b c) :
    (verticalEvaluation B a c).map ((verticalRepresentation B).mulIso f g).hom =
      𝟙 (Opposite.op (Adj.Hom.mk (f.adj.comp g.adj)) : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩)ᵒᵖ) := by
  dsimp only [verticalRepresentation, Functor.FullyFaithful.preimageIso]
  exact (fullyFaithfulVerticalEvaluation B a c).map_preimage _

/-- The inverse binary comparison evaluates to the identity of the same full composite. -/
@[simp]
theorem verticalRepresentation_mulIso_inv {a b c : B} (f : Adj.Hom a b) (g : Adj.Hom b c) :
    (verticalEvaluation B a c).map ((verticalRepresentation B).mulIso f g).inv =
      𝟙 (Opposite.op (Adj.Hom.mk (f.adj.comp g.adj)) : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩)ᵒᵖ) := by
  dsimp only [verticalRepresentation, Functor.FullyFaithful.preimageIso]
  exact (fullyFaithfulVerticalEvaluation B a c).map_preimage _

/-- Under `cellEquiv`, the forward vertical nullary comparison cell is the left unitor
followed by the inverse right unitor on the identity `1`-cell. -/
theorem cellEquiv_verticalRepresentation_unitIso_hom {B : Type u}
    [CategoryTheory.Bicategory.{w, v} B] (a : B) :
    cellEquiv Path.nil Path.nil (@Path.nil B (adjunctionQuiver B) a)
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).unit a))
        ((verticalRepresentation B).unitIso a).hom.cell =
      (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv :=
  (cellEquiv_eq_of_verticalEvaluation_map_eqToHom ((verticalRepresentation B).unitIso a).hom rfl
    (verticalRepresentation_unitIso_hom B a)).trans (by
      -- Both evaluated endpoints reduce definitionally to `𝟙 a`.
      change (λ_ (𝟙 a)).hom ≫ eqToHom rfl ≫ (ρ_ (𝟙 a)).inv = _
      simp only [eqToHom_refl, Category.id_comp])

/-- Under `cellEquiv`, the inverse vertical nullary comparison cell is the left unitor
followed by the inverse right unitor on the identity `1`-cell. -/
theorem cellEquiv_verticalRepresentation_unitIso_inv {B : Type u}
    [CategoryTheory.Bicategory.{w, v} B] (a : B) :
    cellEquiv Path.nil Path.nil
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).unit a))
        (@Path.nil B (adjunctionQuiver B) a)
        ((verticalRepresentation B).unitIso a).inv.cell =
      (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv :=
  (cellEquiv_eq_of_verticalEvaluation_map_eqToHom ((verticalRepresentation B).unitIso a).inv rfl
    (verticalRepresentation_unitIso_inv B a)).trans (by
      -- Both evaluated endpoints reduce definitionally to `𝟙 a`.
      change (λ_ (𝟙 a)).hom ≫ eqToHom rfl ≫ (ρ_ (𝟙 a)).inv = _
      simp only [eqToHom_refl, Category.id_comp])

/-- Under `cellEquiv`, the forward vertical binary comparison cell is the left unitor
followed by the inverse right unitor on the composite left adjoint. -/
theorem cellEquiv_verticalRepresentation_mulIso_hom {B : Type u}
    [CategoryTheory.Bicategory.{w, v} B] {a b c : B}
    (f : Adj.Hom a b) (g : Adj.Hom b c) :
    cellEquiv Path.nil Path.nil
        (edgeComp (pathCategory B (adjunctionQuiver B))
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ f)
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ g))
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).mul f g))
        ((verticalRepresentation B).mulIso f g).hom.cell =
      (λ_ (f.l ≫ g.l)).hom ≫ (ρ_ (f.l ≫ g.l)).inv :=
  (cellEquiv_eq_of_verticalEvaluation_map_eqToHom ((verticalRepresentation B).mulIso f g).hom rfl
    (verticalRepresentation_mulIso_hom B f g)).trans (by
      -- Both evaluated endpoints reduce definitionally to `f.l ≫ g.l`.
      change (λ_ (f.l ≫ g.l)).hom ≫ eqToHom rfl ≫ (ρ_ (f.l ≫ g.l)).inv = _
      simp only [eqToHom_refl, Category.id_comp])

/-- Under `cellEquiv`, the inverse vertical binary comparison cell is the left unitor
followed by the inverse right unitor on the composite left adjoint. -/
theorem cellEquiv_verticalRepresentation_mulIso_inv {B : Type u}
    [CategoryTheory.Bicategory.{w, v} B] {a b c : B}
    (f : Adj.Hom a b) (g : Adj.Hom b c) :
    cellEquiv Path.nil Path.nil
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).mul f g))
        (edgeComp (pathCategory B (adjunctionQuiver B))
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ f)
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ g))
        ((verticalRepresentation B).mulIso f g).inv.cell =
      (λ_ (f.l ≫ g.l)).hom ≫ (ρ_ (f.l ≫ g.l)).inv :=
  (cellEquiv_eq_of_verticalEvaluation_map_eqToHom ((verticalRepresentation B).mulIso f g).inv rfl
    (verticalRepresentation_mulIso_inv B f g)).trans (by
      -- Both evaluated endpoints reduce definitionally to `f.l ≫ g.l`.
      change (λ_ (f.l ≫ g.l)).hom ≫ eqToHom rfl ≫ (ρ_ (f.l ≫ g.l)).inv = _
      simp only [eqToHom_refl, Category.id_comp])

/-- The recursive representing generator retains exactly the specified adjunction obtained
by left-associated path evaluation, including its unit and counit. -/
@[simp]
theorem verticalRepresentation_rep {a b : B} (p : @Path B (adjunctionQuiver B) a b) :
    (verticalRepresentation B).rep p = p.evalAdjunction := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    cases p with
    | nil => rfl
    | cons p g =>
      rw [HorizontalRepresentation.rep_cons_cons,
        verticalRepresentation_mul, ih, Path.evalAdjunction_cons_cons]

end TauCeti.Bicategory.leftAdjointDoubleCategory
