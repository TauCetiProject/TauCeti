/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Skeletal
public import TauCeti.Geometry.Convex.Cone.Face.Simplicial
public import TauCeti.Geometry.Toric.Algebraic.Cone.Category

/-!
# Cone complexes

A cone complex is glued from cones with integral structure along faces. It has a partially ordered
set of cells, each cell carries a toric cone spanning the real vector space of its own lattice, and
for `a ≤ b` the cell `a` is identified with a face of the cell `b`, with the full lattice of that
face. Every face of every cell arises in this way from exactly one cell. There is no ambient
lattice, and two cells may share several faces. Cone complexes are the combinatorial side of
toroidal embeddings, as fans are that of toric varieties.

The cells below a cell `b` correspond, order and all, to the faces of the cone of `b`. So a cell
occurs at most once as a face of another, the rank of the lattice strictly increases along the
order, and every cell contains exactly one zero cell, which all cells comparable to it share. This
correspondence is local: the cones determine the cells below each cell up to order isomorphism, but
not how the sets of cells below different cells overlap.

Equivalently, a cone complex is a category of cones and face morphisms with at most one arrow
between any two cones, in which every face of a cone is the image of exactly one arrow. Distinct
cones of such a category are never isomorphic, so its arrows define a partial order.

## Main declarations

* `TauCeti.Toric.ConeComplex`: cone complexes, with cells `K.cell a` and face morphisms
  `K.face h : K.cell a ⟶ K.cell b` for `h : a ≤ b`.
* `TauCeti.Toric.ConeComplex.faceOrderIso`: the cells below a cell are its faces.
* `TauCeti.Toric.ConeComplex.strictMono_finrank`: larger cells have lattices of larger rank.
* `TauCeti.Toric.ConeComplex.four_le_natCard`: a cone complex containing a quadrant has at least
  four cells.
* `TauCeti.Toric.ConeComplex.zeroCell` and `TauCeti.Toric.ConeComplex.existsUnique_le_cone_eq_bot`:
  the unique zero cell below a cell. The zero cells are the minimal cells
  (`TauCeti.Toric.ConeComplex.isMin_iff_cone_eq_bot`).
* `TauCeti.Toric.ConeComplex.comap`, `TauCeti.Toric.ConeComplex.subcomplex` and
  `TauCeti.Toric.ConeComplex.closedStar`: pullbacks along maps of posets of cells that are
  bijective below each cell, and the subcomplexes on down-closed sets of cells.
* `TauCeti.Toric.ConeComplex.Iso`: isomorphisms of cone complexes, with their inverses and
  composites.
* `TauCeti.Toric.ConeComplex.ofThin`: the cone complex of a thin category of cones and face
  morphisms in which every face of a cone is the image of exactly one arrow. Under this condition
  isomorphic objects of the category are equal
  (`TauCeti.Toric.ConeComplex.skeletal_of_existsUnique_map_eq`).
* `TauCeti.Toric.ConeComplex.existsUnique_sigma_map_eq`: the reverse direction of this description.
  The diagram of a cone complex is a thin category of cones and face morphisms in which every face
  of a cone is the image of exactly one arrow.

## Implementation notes

The cells and face morphisms are recorded as a functor from the poset of cells, so the identity and
composition laws of the face morphisms are those of a functor. The poset is not required to be
finite; each cell has only finitely many cells below it in any case
(`TauCeti.Toric.ConeComplex.finite_Iic`).

The bodies of `comap`, `subcomplex` and the isomorphisms are exposed, so that the lattices and real
vector spaces of their cells reduce to those of the original complex.

## References

* R. Cavalieri, M. Chan, M. Ulirsch and J. Wise, *A moduli stack of tropical curves*,
  Definition 2.1.
* D. Abramovich, L. Caporaso and S. Payne, *The tropicalization of the moduli space of curves*,
  §2.2.
* G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal Embeddings I*, Chapter II, §1.
-/

public section

open CategoryTheory

universe u v w

namespace TauCeti.Toric

/-- A cone complex with cells indexed by the partially ordered type `ι`: a functor assigning to each
cell a cone with integral structure and to each pair `a ≤ b` a face morphism, such that every face
of every cell is the image of exactly one cell below it. -/
@[ext]
structure ConeComplex (ι : Type*) [PartialOrder ι] where
  /-- The diagram of cells and face morphisms. -/
  diagram : ι ⥤ IntegralCone.{u, v}
  /-- The maps between cells are face morphisms. -/
  isFace_map : ∀ {a b : ι} (f : a ⟶ b), (diagram.map f).IsFace
  /-- Every face of a cell is the image of exactly one cell below it. -/
  existsUnique_map_eq : ∀ (b : ι) (τ : PointedCone ℝ (diagram.obj b).V),
    τ.IsFaceOf (diagram.obj b).cone →
      ∃! a, ∃ h : a ≤ b, (diagram.obj a).cone.map (diagram.map (homOfLE h)).realMap = τ

namespace ConeComplex

variable {ι κ μ : Type*} [PartialOrder ι] [PartialOrder κ] [PartialOrder μ]

section Basic

variable (K : ConeComplex.{u, v} ι) {a b c : ι}

/-- The cone with integral structure carried by a cell. -/
abbrev cell (a : ι) : IntegralCone.{u, v} := K.diagram.obj a

/-- The face morphism of a pair of comparable cells. -/
abbrev face (h : a ≤ b) : K.cell a ⟶ K.cell b := K.diagram.map (homOfLE h)

theorem isFace_face (h : a ≤ b) : (K.face h).IsFace := K.isFace_map _

@[simp]
theorem face_refl (a : ι) : K.face (le_refl a) = 𝟙 _ := K.diagram.map_id a

@[reassoc (attr := simp)]
theorem face_comp_face (hab : a ≤ b) (hbc : b ≤ c) :
    K.face hab ≫ K.face hbc = K.face (hab.trans hbc) := (K.diagram.map_comp _ _).symm

/-- The image of a cell in a cell above it, as a face of the latter. -/
private noncomputable def faceOf (b : ι) (a : Set.Iic b) : (K.cell b).cone.Face :=
  ⟨_, (K.isFace_face a.property).isFaceOf_map⟩

private theorem faceOf_injective (b : ι) : Function.Injective (K.faceOf b) := fun a a' h ↦
  Subtype.ext <| (K.existsUnique_map_eq b _ (K.faceOf b a').isFaceOf).unique
    ⟨a.property, congrArg PointedCone.Face.toPointedCone h⟩ ⟨a'.property, rfl⟩

private theorem map_face_trans (hab : a ≤ b) (hbc : b ≤ c) :
    (K.cell a).cone.map (K.face (hab.trans hbc)).realMap =
      ((K.cell a).cone.map (K.face hab).realMap).map (K.face hbc).realMap := by
  rw [← face_comp_face, IntegralCone.realMap_comp, PointedCone.map_map]

/-- **The faces of a cell are the cells below it.** -/
noncomputable def faceOrderIso (b : ι) : Set.Iic b ≃o (K.cell b).cone.Face where
  toEquiv := .ofBijective (K.faceOf b) ⟨K.faceOf_injective b, fun F ↦
    let ⟨a, ⟨h, ha⟩, _⟩ := K.existsUnique_map_eq b F.toPointedCone F.isFaceOf
    ⟨⟨a, h⟩, PointedCone.Face.ext fun x ↦ SetLike.ext_iff.1 ha x⟩⟩
  map_rel_iff' {a a'} := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · -- The image of `a` is a face of the image of `a'`, so it comes from a cell `c ≤ a'`, and
      -- `c` and `a` have the same image in `b`.
      obtain ⟨F, hF, hFa⟩ := ((K.faceOf b a).isFaceOf.isFaceOf_iff_le
        (K.faceOf b a').isFaceOf).2 h |>.exists_isFaceOf_map_eq
      obtain ⟨c, ⟨hc, rfl⟩, -⟩ := K.existsUnique_map_eq a' F hF
      have hca : (⟨c, hc.trans a'.property⟩ : Set.Iic b) = a := K.faceOf_injective b <|
        PointedCone.Face.ext fun x ↦
          SetLike.ext_iff.1 ((K.map_face_trans hc a'.property).trans hFa) x
      exact (congrArg Subtype.val hca).symm.trans_le hc
    · have hab := Subtype.coe_le_coe.2 h
      exact (K.map_face_trans hab a'.property).trans_le
        (Submodule.map_mono (K.face hab).map_cone_le)

/-- The face of a cell `b` corresponding to a cell `a ≤ b` is the image of `a` in `b`. -/
@[simp]
theorem toPointedCone_faceOrderIso (b : ι) (a : Set.Iic b) :
    (K.faceOrderIso b a).toPointedCone = (K.cell a).cone.map (K.face a.property).realMap := (rfl)

/-- The cell corresponding to a face of `b` has that face as its image in `b`. -/
@[simp]
theorem map_cone_faceOrderIso_symm (b : ι) (F : (K.cell b).cone.Face) :
    (K.cell ((K.faceOrderIso b).symm F)).cone.map
      (K.face ((K.faceOrderIso b).symm F).property).realMap = F.toPointedCone := by
  rw [← toPointedCone_faceOrderIso, OrderIso.apply_symm_apply]

include K in
/-- A cell of a cone complex has finitely many cells below it, one for each face. -/
theorem finite_Iic (b : ι) : Finite (Set.Iic b) :=
  have := PointedCone.FG.finite_face (K.cell b).isToricCone.fg
  .of_equiv _ (K.faceOrderIso b).symm.toEquiv

/-- A simplicial cell, spanned by linearly independent vectors `v k`, has exactly one cell below it
for each set of the vectors `v k`. -/
theorem natCard_Iic_eq_two_pow (b : ι) {ν : Type*} {v : ν → (K.cell b).V}
    (hv : LinearIndependent ℝ v) (hb : (K.cell b).cone = PointedCone.hull ℝ (Set.range v)) :
    Nat.card (Set.Iic b) = 2 ^ Nat.card ν := by
  have := (K.cell b).isIntegralLattice.finiteDimensional
  have := hv.finite
  have := Fintype.ofFinite ν
  classical
  rw [Nat.card_congr ((K.faceOrderIso b).trans (PointedCone.faceOrderIsoSet hv hb)).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]

include K in
/-- A finite cone complex with a cell spanned by two linearly independent vectors has at least four
cells. So a quadrant together with a zero cell and a single ray is not a cone complex, whether the
ray is attached to one of the boundary rays of the quadrant or to both. -/
theorem four_le_natCard [Finite ι] (b : ι) {v : Fin 2 → (K.cell b).V}
    (hv : LinearIndependent ℝ v) (hb : (K.cell b).cone = PointedCone.hull ℝ (Set.range v)) :
    4 ≤ Nat.card ι := by
  have h := K.natCard_Iic_eq_two_pow b hv hb
  rw [Nat.card_fin] at h
  exact h.symm.trans_le (Nat.card_le_card_of_injective _ Subtype.val_injective)

/-- Distinct cells below `c` have distinct images in `c`: a cell occurs at most once as a face of
another. -/
theorem map_cone_face_inj (ha : a ≤ c) (hb : b ≤ c) :
    (K.cell a).cone.map (K.face ha).realMap = (K.cell b).cone.map (K.face hb).realMap ↔ a = b := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
  exact (K.existsUnique_map_eq c _ (K.isFace_face hb).isFaceOf_map).unique ⟨ha, h⟩ ⟨hb, rfl⟩

/-- The image of a cell in a strictly larger one is a proper face. -/
theorem map_cone_face_lt (h : a < b) :
    (K.cell a).cone.map (K.face h.le).realMap < (K.cell b).cone := by
  refine lt_of_le_of_ne (K.face h.le).map_cone_le fun he ↦ h.ne ?_
  rw [← K.map_cone_face_inj h.le le_rfl, he, face_refl, IntegralCone.map_realMap_of_isIso]

/-- The rank of the lattice of a cell strictly increases along the order of the cells. -/
theorem strictMono_finrank : StrictMono fun a ↦ Module.finrank ℤ (K.cell a).N := fun _ _ h ↦
  (K.isFace_face h.le).finrank_lt (K.map_cone_face_lt h)

/-! ### The zero cell -/

/-- The zero cell below a cell: the cell corresponding to its zero face. -/
noncomputable def zeroCell (b : ι) : ι :=
  (K.faceOrderIso b).symm ⟨⊥, (K.cell b).isToricCone.salient.bot_isFaceOf⟩

theorem zeroCell_le (b : ι) : K.zeroCell b ≤ b := ((K.faceOrderIso b).symm _).property

/-- The cone of the zero cell is the zero cone. -/
@[simp]
theorem cone_zeroCell (b : ι) : (K.cell (K.zeroCell b)).cone = ⊥ := by
  have h : (K.cell (K.zeroCell b)).cone.map (K.face (K.zeroCell_le b)).realMap = ⊥ :=
    K.map_cone_faceOrderIso_symm b _
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦
    (K.isFace_face (K.zeroCell_le b)).realMap_injective ?_
  rw [map_zero, ← Submodule.mem_bot (Nonneg ℝ), ← h]
  exact PointedCone.mem_map.2 ⟨x, hx, rfl⟩

/-- A cell with zero cone below `b` is the zero cell of `b`. -/
theorem eq_zeroCell (h : a ≤ b) (ha : (K.cell a).cone = ⊥) : a = K.zeroCell b := by
  rw [← K.map_cone_face_inj h (K.zeroCell_le b), ha, K.cone_zeroCell]
  simp [PointedCone.map]

/-- **Every cell has exactly one zero cell below it.** -/
theorem existsUnique_le_cone_eq_bot (b : ι) : ∃! a, a ≤ b ∧ (K.cell a).cone = ⊥ :=
  ⟨K.zeroCell b, ⟨K.zeroCell_le b, K.cone_zeroCell b⟩, fun _ h ↦ K.eq_zeroCell h.1 h.2⟩

/-- Comparable cells have the same zero cell. -/
theorem zeroCell_eq_of_le (h : a ≤ b) : K.zeroCell a = K.zeroCell b :=
  K.eq_zeroCell ((K.zeroCell_le a).trans h) (K.cone_zeroCell a)

/-- A cell has zero cone exactly when it is its own zero cell. -/
theorem zeroCell_eq_self_iff : K.zeroCell a = a ↔ (K.cell a).cone = ⊥ :=
  ⟨fun h ↦ h ▸ K.cone_zeroCell a, fun h ↦ (K.eq_zeroCell le_rfl h).symm⟩

/-- The cells with zero cone are the minimal cells. -/
theorem isMin_iff_cone_eq_bot : IsMin a ↔ (K.cell a).cone = ⊥ := by
  rw [← zeroCell_eq_self_iff]
  refine ⟨fun h ↦ h.eq_of_le (K.zeroCell_le a), fun h b hb ↦ ?_⟩
  rw [← h, ← K.zeroCell_eq_of_le hb]
  exact K.zeroCell_le b

end Basic

/-! ### Pulling back along maps of posets, and subcomplexes -/

section Comap

variable (K : ConeComplex.{u, v} ι)

/-- The pullback of a cone complex along a monotone map `π : κ → ι` which, for every `b`, maps the
elements below `b` bijectively onto those below `π b`. The cell at `b` is the cell at `π b`. -/
@[expose] def comap (π : κ →o ι) (hπ : ∀ b, ∀ a ≤ π b, ∃! c, c ≤ b ∧ π c = a) :
    ConeComplex.{u, v} κ where
  diagram := π.monotone.functor ⋙ K.diagram
  isFace_map _ := K.isFace_map _
  existsUnique_map_eq b τ hτ := by
    obtain ⟨a, ⟨ha, rfl⟩, -⟩ := K.existsUnique_map_eq (π b) τ hτ
    obtain ⟨c, ⟨hc, rfl⟩, huniq⟩ := hπ b a ha
    exact ⟨c, ⟨hc, rfl⟩, fun c' ⟨hc', he⟩ ↦
      huniq c' ⟨hc', (K.map_cone_face_inj (π.monotone hc') ha).1 he⟩⟩

@[simp]
theorem comap_diagram (π : κ →o ι) (hπ : ∀ b, ∀ a ≤ π b, ∃! c, c ≤ b ∧ π c = a) :
    (K.comap π hπ).diagram = π.monotone.functor ⋙ K.diagram := (rfl)

/-- The subcomplex of a cone complex on a down-closed set of cells. -/
@[expose] def subcomplex (s : LowerSet ι) : ConeComplex.{u, v} s :=
  K.comap (OrderHom.Subtype.val _) fun b a ha ↦
    ⟨⟨a, s.lower ha b.property⟩, ⟨ha, rfl⟩, fun _ h ↦ Subtype.ext h.2⟩

@[simp]
theorem subcomplex_diagram (s : LowerSet ι) :
    (K.subcomplex s).diagram = (Subtype.val_monotone _).functor ⋙ K.diagram := (rfl)

/-- The closed star of a cell `c`: the subcomplex of the cells lying below a cell that contains
`c`. The cells containing `c`, its star, are those of `Set.Ici c`. -/
abbrev closedStar (c : ι) : ConeComplex.{u, v} (lowerClosure (Set.Ici c)) :=
  K.subcomplex (lowerClosure (Set.Ici c))

end Comap

/-! ### Isomorphisms -/

/-- An isomorphism of cone complexes: an isomorphism of the posets of cells together with
isomorphisms of corresponding cells, compatible with the face morphisms. -/
@[ext]
structure Iso (K : ConeComplex.{u, v} ι) (L : ConeComplex.{u, v} κ) where
  /-- The bijection between the cells. -/
  orderIso : ι ≃o κ
  /-- The isomorphisms between corresponding cells. -/
  cellIso : K.diagram ≅ orderIso.monotone.functor ⋙ L.diagram

namespace Iso

variable {K : ConeComplex.{u, v} ι} {L : ConeComplex.{u, v} κ} {M : ConeComplex.{u, v} μ}

/-- The identity isomorphism of a cone complex. -/
@[expose, simps] def refl (K : ConeComplex.{u, v} ι) : Iso K K where
  orderIso := .refl ι
  cellIso := .refl _

/-- The inverse of an isomorphism of cone complexes. -/
@[expose, simps orderIso] def symm (e : Iso K L) : Iso L K where
  orderIso := e.orderIso.symm
  cellIso := CategoryTheory.Iso.isoInverseComp (G := e.orderIso.equivalence) e.cellIso.symm

/-- The composite of two isomorphisms of cone complexes. -/
@[expose, simps orderIso] def trans (e : Iso K L) (f : Iso L M) : Iso K M where
  orderIso := e.orderIso.trans f.orderIso
  cellIso := e.cellIso ≪≫ Functor.isoWhiskerLeft e.orderIso.monotone.functor f.cellIso

/-- The isomorphism from the cell `a` of `K` to the corresponding cell of `L`. -/
def app (e : Iso K L) (a : ι) : K.cell a ≅ L.cell (e.orderIso a) := e.cellIso.app a

theorem app_def (e : Iso K L) (a : ι) : e.app a = e.cellIso.app a := (rfl)

/-- The isomorphisms of cells are compatible with the face morphisms. -/
@[reassoc]
theorem face_comp_app_hom (e : Iso K L) {a b : ι} (h : a ≤ b) :
    K.face h ≫ (e.app b).hom = (e.app a).hom ≫ L.face (e.orderIso.monotone h) :=
  e.cellIso.hom.naturality (homOfLE h)

/-- The inverses of the isomorphisms of cells are compatible with the face morphisms. -/
@[reassoc]
theorem face_comp_app_inv (e : Iso K L) {a b : ι} (h : a ≤ b) :
    L.face (e.orderIso.monotone h) ≫ (e.app b).inv = (e.app a).inv ≫ K.face h :=
  e.cellIso.inv.naturality (homOfLE h)

/-- Two isomorphisms of cone complexes are equal if they agree on cells and their isomorphisms of
cells agree, up to the identification of equal cells of the target. -/
theorem ext_app {e f : Iso K L} (h : ∀ a, e.orderIso a = f.orderIso a)
    (h' : ∀ a, (e.app a).hom ≫ L.face (h a).le = (f.app a).hom) : e = f := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨f₁, f₂⟩ := f
  obtain rfl : e₁ = f₁ := OrderIso.ext (funext h)
  congr 1
  ext a : 3
  have ha := h' a
  rw [face_refl, Category.comp_id, app_def, app_def] at ha
  exact ha

@[simp]
theorem refl_app (K : ConeComplex.{u, v} ι) (a : ι) : (refl K).app a = .refl _ := (rfl)

/-- A composite of isomorphisms composes the isomorphisms of cells. -/
@[simp]
theorem trans_app (e : Iso K L) (f : Iso L M) (a : ι) :
    (e.trans f).app a = e.app a ≪≫ f.app (e.orderIso a) := (rfl)

/-- The inverse of an isomorphism `e` identifies the cell `b` of `L` with the cell `e (e⁻¹ b)`,
equal to it, and then applies the inverse of the isomorphism of cells at `e⁻¹ b`. -/
@[simp]
theorem symm_app_hom (e : Iso K L) (b : κ) :
    (e.symm.app b).hom =
      L.face (by simp : b ≤ e.orderIso (e.symm.orderIso b)) ≫ (e.app (e.symm.orderIso b)).inv :=
  (rfl)

/-- The inverse of the isomorphism of cells at `b` of `e.symm` is that of `e` at `e⁻¹ b`, followed
by the identification of the cell `e (e⁻¹ b)` of `L` with `b`. -/
@[simp]
theorem symm_app_inv (e : Iso K L) (b : κ) :
    (e.symm.app b).inv =
      (e.app (e.symm.orderIso b)).hom ≫ L.face (by simp : e.orderIso (e.symm.orderIso b) ≤ b) :=
  (rfl)

/-- An isomorphism of cone complexes followed by its inverse is the identity. -/
@[simp]
theorem self_trans_symm (e : Iso K L) : e.trans e.symm = refl K := by
  refine ext_app (fun a ↦ e.orderIso.symm_apply_apply a) fun a ↦ ?_
  have h : ((e.app a).hom ≫ (e.symm.app (e.orderIso a)).hom) ≫
      K.face (by simp : e.symm.orderIso (e.orderIso a) ≤ a) = 𝟙 _ := by
    rw [symm_app_hom, Category.assoc, Category.assoc, ← face_comp_app_inv, face_comp_face_assoc,
      face_refl, Category.id_comp, CategoryTheory.Iso.hom_inv_id]
  rw [trans_app, refl_app]
  exact h

/-- The inverse of an isomorphism of cone complexes followed by the isomorphism is the identity. -/
@[simp]
theorem symm_trans_self (e : Iso K L) : e.symm.trans e = refl L := by
  refine ext_app (fun b ↦ e.orderIso.apply_symm_apply b) fun b ↦ ?_
  have h : ((e.symm.app b).hom ≫ (e.app (e.symm.orderIso b)).hom) ≫
      L.face (by simp : e.orderIso (e.symm.orderIso b) ≤ b) = 𝟙 _ := by
    rw [symm_app_hom, Category.assoc, Category.assoc, CategoryTheory.Iso.inv_hom_id_assoc,
      face_comp_face, face_refl]
  rw [trans_app, refl_app]
  exact h

end Iso

/-! ### Thin categories of cones and face morphisms -/

section Thin

/-- The diagram of a cone complex is a category of cones and face morphisms in which every face of
a cone is the image of exactly one arrow. -/
theorem existsUnique_sigma_map_eq (K : ConeComplex.{u, v} ι) (b : ι)
    (τ : PointedCone ℝ (K.cell b).V) (hτ : τ.IsFaceOf (K.cell b).cone) :
    ∃! p : Σ a, a ⟶ b, (K.cell p.1).cone.map (K.diagram.map p.2).realMap = τ := by
  obtain ⟨a, ⟨ha, h⟩, huniq⟩ := K.existsUnique_map_eq b τ hτ
  refine ⟨⟨a, homOfLE ha⟩, h, fun ⟨a', f⟩ h' ↦ ?_⟩
  obtain rfl := huniq a' ⟨f.le, h'⟩
  rfl

variable {J : Type w} [Category J] [Quiver.IsThin J] (F : J ⥤ IntegralCone.{u, v})
  (hF : ∀ {a b : J} (f : a ⟶ b), (F.map f).IsFace)
  (hFu : ∀ (b : J) (τ : PointedCone ℝ (F.obj b).V), τ.IsFaceOf (F.obj b).cone →
    ∃! p : Σ a, a ⟶ b, (F.obj p.1).cone.map (F.map p.2).realMap = τ)

omit [Quiver.IsThin J] in
include hFu in
/-- In a category of cones and face morphisms in which every face of a cone is the image of exactly
one arrow, isomorphic objects are equal. -/
theorem skeletal_of_existsUnique_map_eq : Skeletal J := fun a b ⟨e⟩ ↦
  congrArg Sigma.fst <| (hFu b _ (.refl _)).unique (y₁ := ⟨a, e.hom⟩) (y₂ := ⟨b, 𝟙 b⟩)
    (IntegralCone.map_realMap_of_isIso _) (IntegralCone.map_realMap_of_isIso _)

/-- The cone complex of a thin category of cones and face morphisms in which every face of a cone
is the image of exactly one arrow. Its cells are the isomorphism classes of objects, which are
the objects themselves by `TauCeti.Toric.ConeComplex.skeletal_of_existsUnique_map_eq`. -/
noncomputable def ofThin : ConeComplex.{u, v} (ThinSkeleton J) where
  diagram := ThinSkeleton.fromThinSkeleton J ⋙ F
  isFace_map _ := hF _
  existsUnique_map_eq b τ hτ := by
    obtain ⟨⟨a, f⟩, hf, huniq⟩ := hFu _ τ hτ
    have hmk (x : ThinSkeleton J) : ThinSkeleton.mk ((ThinSkeleton.fromThinSkeleton J).obj x) = x :=
      Quotient.out_eq x
    have hab : ThinSkeleton.mk a ≤ b := ((toThinSkeleton J).map f).le.trans_eq (hmk b)
    refine ⟨ThinSkeleton.mk a, ⟨hab, ?_⟩, fun a' ⟨h', he⟩ ↦ ?_⟩
    · have e : (ThinSkeleton.fromThinSkeleton J).obj (ThinSkeleton.mk a) ≅ a :=
        (ThinSkeleton.equivalence J).counitIso.app a
      rw [Functor.comp_map, Subsingleton.elim ((ThinSkeleton.fromThinSkeleton J).map _) (e.hom ≫ f),
        F.map_comp, IntegralCone.realMap_comp, ← PointedCone.map_map]
      exact (congrArg _ (IntegralCone.map_realMap_of_isIso (F.map e.hom))).trans hf
    · rw [← hmk a']
      exact congrArg (fun p ↦ ThinSkeleton.mk p.1) (huniq ⟨_, _⟩ he)

/-- The diagram of the cone complex of a thin category. -/
@[simp]
theorem ofThin_diagram :
    (ofThin F hF hFu).diagram = ThinSkeleton.fromThinSkeleton J ⋙ F := (rfl)

end Thin

end ConeComplex

end TauCeti.Toric
