/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Functor
import Mathlib.CategoryTheory.EqToHom

/-!
# Pulling back double categories along boundary functors

Two functorial maps of edges with a common object map pull back a strict double category.
A cell is an original cell on the mapped boundary; pasting inserts the equalities expressing
preservation of edge composition. The resulting projection is a strict double functor and
is bijective on cells with each fixed boundary. When the horizontal functor and vertical edge map
have strict two-sided inverses, `TauCeti.StrictDoubleCategory.comapIso` promotes this projection
to a strict double isomorphism. The horizontal functor supplies the common object map; the vertical
map and its functor laws are supplied over that same map.
-/

public section

universe s u₁ u₂ h₁ h₂ v₁ v₂

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O₁ : Type u₁} {H₁ : Category.{h₁} O₁} {V₁ : Category.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Category.{h₂} O₂} {V₂ : Category.{v₂} O₂}

namespace DoubleCategoryStruct

variable (D : DoubleCategoryStruct.{s} O₂ H₂ V₂)
  (F : @Functor O₁ H₁ O₂ H₂)
  (vMap : {a b : O₁} → Edge V₁ a b → Edge V₂ (F.obj a) (F.obj b))
  (vMap_id : ∀ a, vMap (edgeId V₁ a) = edgeId V₂ (F.obj a))
  (vMap_comp : ∀ {a b c} (f : Edge V₁ a b) (g : Edge V₁ b c),
    vMap (edgeComp V₁ f g) = edgeComp V₂ (vMap f) (vMap g))

/-- Pull back cells and both pastings along two edge maps over the same object map.
The body is exposed to make the boundary-indexed cell types compute. -/
@[expose]
def comap : DoubleCategoryStruct.{s} O₁ H₁ V₁ where
  Cell p q l r := D.Cell (F.map p) (F.map q) (vMap l) (vMap r)
  hId f := (D.hId (vMap f)).cast (F.map_id _).symm (F.map_id _).symm rfl rfl
  vId f := (D.vId (F.map f)).cast rfl rfl (vMap_id _).symm (vMap_id _).symm
  hComp α β := (D.hComp α β).cast (F.map_comp _ _).symm (F.map_comp _ _).symm rfl rfl
  vComp α β := (D.vComp α β).cast rfl rfl (vMap_comp _ _).symm (vMap_comp _ _).symm

/-- Horizontal identity cells in the pulled-back double category are horizontal identity cells on
the mapped vertical edges, transported along preservation of horizontal identities. -/
@[simp]
theorem comap_hId {a b : O₁} (f : Edge V₁ a b) :
    (comap D F vMap vMap_id vMap_comp).hId f =
      (D.hId (vMap f)).cast (F.map_id a).symm (F.map_id b).symm rfl rfl :=
  rfl

/-- Vertical identity cells in the pulled-back double category are vertical identity cells on
the mapped horizontal edges, transported along preservation of vertical identities. -/
@[simp]
theorem comap_vId {a b : O₁} (f : Edge H₁ a b) :
    (comap D F vMap vMap_id vMap_comp).vId f =
      (D.vId (F.map f)).cast rfl rfl (vMap_id a).symm (vMap_id b).symm :=
  rfl

/-- Horizontal pasting in the pulled-back double category is horizontal pasting of the underlying
cells, transported along preservation of horizontal composition. -/
@[simp]
theorem comap_hComp {a b c d e f : O₁} {p : Edge H₁ a b} {q : Edge H₁ b c}
    {r : Edge H₁ d e} {t : Edge H₁ e f} {l : Edge V₁ a d} {m : Edge V₁ b e} {n : Edge V₁ c f}
    (α : (comap D F vMap vMap_id vMap_comp).Cell p r l m)
    (β : (comap D F vMap vMap_id vMap_comp).Cell q t m n) :
    (comap D F vMap vMap_id vMap_comp).hComp α β =
      (D.hComp α β).cast (F.map_comp p q).symm (F.map_comp r t).symm rfl rfl :=
  rfl

/-- Vertical pasting in the pulled-back double category is vertical pasting of the underlying
cells, transported along preservation of vertical composition. -/
@[simp]
theorem comap_vComp {a b c d e f : O₁} {p : Edge H₁ a b} {q : Edge H₁ c d}
    {r : Edge H₁ e f} {l : Edge V₁ a c} {m : Edge V₁ b d} {n : Edge V₁ c e} {t : Edge V₁ d f}
    (α : (comap D F vMap vMap_id vMap_comp).Cell p q l m)
    (β : (comap D F vMap vMap_id vMap_comp).Cell q r n t) :
    (comap D F vMap vMap_id vMap_comp).vComp α β =
      (D.vComp α β).cast rfl rfl (vMap_comp l n).symm (vMap_comp m t).symm :=
  rfl

/-- Transport of pulled-back cells is transport along the mapped boundary equalities. -/
@[simp]
theorem comap_cast {a b c d : O₁} {p p' : Edge H₁ a b} {q q' : Edge H₁ c d}
    {l l' : Edge V₁ a c} {r r' : Edge V₁ b d}
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r')
    (α : (comap D F vMap vMap_id vMap_comp).Cell p q l r) :
    Cell.cast (D := comap D F vMap vMap_id vMap_comp) hp hq hl hr α =
      α.cast (congrArg F.map hp) (congrArg F.map hq) (congrArg vMap hl) (congrArg vMap hr) := by
  subst hp hq hl hr
  rfl

/-- Corner-and-boundary transport of pulled-back cells is corner-and-boundary transport along the
mapped corner and boundary equalities. -/
@[simp]
theorem comap_castObj {a b c d a' b' c' d' : O₁}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {p : Edge H₁ a b} {p' : Edge H₁ a' b'} {q : Edge H₁ c d} {q' : Edge H₁ c' d'}
    {l : Edge V₁ a c} {l' : Edge V₁ a' c'} {r : Edge V₁ b d} {r' : Edge V₁ b' d'}
    (hp : edgeCast H₁ ha hb p = p') (hq : edgeCast H₁ hc hd q = q')
    (hl : edgeCast V₁ ha hc l = l') (hr : edgeCast V₁ hb hd r = r')
    (α : (comap D F vMap vMap_id vMap_comp).Cell p q l r) :
    Cell.castObj (D := comap D F vMap vMap_id vMap_comp) ha hb hc hd hp hq hl hr α =
      α.castObj (congrArg F.obj ha) (congrArg F.obj hb) (congrArg F.obj hc) (congrArg F.obj hd)
        (by subst ha hb; exact congrArg F.map hp)
        (by subst hc hd; exact congrArg F.map hq)
        (by subst ha hc; exact congrArg vMap hl)
        (by subst hb hd; exact congrArg vMap hr) := by
  subst ha hb hc hd hp hq hl hr
  rfl

end DoubleCategoryStruct

namespace StrictDoubleCategory

variable (D : StrictDoubleCategory.{s} O₂ H₂ V₂)
  (F : @Functor O₁ H₁ O₂ H₂)
  (vMap : {a b : O₁} → Edge V₁ a b → Edge V₂ (F.obj a) (F.obj b))
  (vMap_id : ∀ a, vMap (edgeId V₁ a) = edgeId V₂ (F.obj a))
  (vMap_comp : ∀ {a b c} (f : Edge V₁ a b) (g : Edge V₁ b c),
    vMap (edgeComp V₁ f g) = edgeComp V₂ (vMap f) (vMap g))

/-- The strict double category pulled back along functorial boundary maps. All laws are
inherited from the original cells, with equality transports on the mapped edges. -/
@[expose]
def comap : StrictDoubleCategory.{s} O₁ H₁ V₁ where
  toDoubleCategoryStruct :=
    DoubleCategoryStruct.comap D.toDoubleCategoryStruct F vMap vMap_id vMap_comp
  hId_hComp α := by
    rw [DoubleCategoryStruct.comap_cast]
    dsimp only [DoubleCategoryStruct.comap]
    erw [hComp_cast_left, D.hId_hComp, Cell.cast_cast, Cell.cast_cast]
  hComp_hId α := by
    rw [DoubleCategoryStruct.comap_cast]
    dsimp only [DoubleCategoryStruct.comap]
    erw [hComp_cast_right, D.hComp_hId, Cell.cast_cast, Cell.cast_cast]
  vId_vComp α := by
    rw [DoubleCategoryStruct.comap_cast]
    dsimp only [DoubleCategoryStruct.comap]
    erw [vComp_cast_top, D.vId_vComp, Cell.cast_cast, Cell.cast_cast]
  vComp_vId α := by
    rw [DoubleCategoryStruct.comap_cast]
    dsimp only [DoubleCategoryStruct.comap]
    erw [vComp_cast_bottom, D.vComp_vId, Cell.cast_cast, Cell.cast_cast]
  hComp_assoc α β γ := by
    rw [DoubleCategoryStruct.comap_cast]
    dsimp only [DoubleCategoryStruct.comap]
    erw [hComp_cast_left, hComp_cast_right, D.hComp_assoc]
    simp only [Cell.cast_cast]
  vComp_assoc α β γ := by
    rw [DoubleCategoryStruct.comap_cast]
    dsimp only [DoubleCategoryStruct.comap]
    erw [vComp_cast_top, vComp_cast_bottom, D.vComp_assoc]
    simp only [Cell.cast_cast]
  interchange α β γ δ := by
    dsimp only [DoubleCategoryStruct.comap]
    erw [vComp_cast_cast, hComp_cast_cast, D.interchange]
    simp only [Cell.cast_cast]
  hId_comp f g := by
    dsimp only [DoubleCategoryStruct.comap]
    erw [vComp_cast_cast, ← D.hId_comp]
    rw [← cast_hId (D := D.toDoubleCategoryStruct) (vMap_comp f g).symm]
    simp only [Cell.cast_cast]
  vId_comp f g := by
    dsimp only [DoubleCategoryStruct.comap]
    erw [hComp_cast_cast, ← D.vId_comp]
    rw [← cast_vId (D := D.toDoubleCategoryStruct) (F.map_comp f g).symm]
    simp only [Cell.cast_cast]
  hId_id a := by
    dsimp only [DoubleCategoryStruct.comap]
    rw [← cast_hId (D := D.toDoubleCategoryStruct) (vMap_id a).symm,
      ← cast_vId (D := D.toDoubleCategoryStruct) (F.map_id a).symm, D.hId_id]
    simp only [Cell.cast_cast]

/-- Horizontal identity cells in `StrictDoubleCategory.comap`. -/
@[simp]
theorem comap_hId {a b : O₁} (f : Edge V₁ a b) :
    (D.comap F vMap vMap_id vMap_comp).hId f =
      (D.hId (vMap f)).cast (F.map_id a).symm (F.map_id b).symm rfl rfl :=
  rfl

/-- Vertical identity cells in `StrictDoubleCategory.comap`. -/
@[simp]
theorem comap_vId {a b : O₁} (f : Edge H₁ a b) :
    (D.comap F vMap vMap_id vMap_comp).vId f =
      (D.vId (F.map f)).cast rfl rfl (vMap_id a).symm (vMap_id b).symm :=
  rfl

/-- Horizontal pasting in `StrictDoubleCategory.comap`. -/
@[simp]
theorem comap_hComp {a b c d e f : O₁} {p : Edge H₁ a b} {q : Edge H₁ b c}
    {r : Edge H₁ d e} {t : Edge H₁ e f} {l : Edge V₁ a d} {m : Edge V₁ b e} {n : Edge V₁ c f}
    (α : (D.comap F vMap vMap_id vMap_comp).Cell p r l m)
    (β : (D.comap F vMap vMap_id vMap_comp).Cell q t m n) :
    (D.comap F vMap vMap_id vMap_comp).hComp α β =
      (D.hComp α β).cast (F.map_comp p q).symm (F.map_comp r t).symm rfl rfl :=
  rfl

/-- Vertical pasting in `StrictDoubleCategory.comap`. -/
@[simp]
theorem comap_vComp {a b c d e f : O₁} {p : Edge H₁ a b} {q : Edge H₁ c d}
    {r : Edge H₁ e f} {l : Edge V₁ a c} {m : Edge V₁ b d} {n : Edge V₁ c e} {t : Edge V₁ d f}
    (α : (D.comap F vMap vMap_id vMap_comp).Cell p q l m)
    (β : (D.comap F vMap vMap_id vMap_comp).Cell q r n t) :
    (D.comap F vMap vMap_id vMap_comp).vComp α β =
      (D.vComp α β).cast rfl rfl (vMap_comp l n).symm (vMap_comp m t).symm :=
  rfl

/-- The projection of a pulled-back double category to its original double category.
Its cell map is the identity on each mapped boundary. -/
@[expose, simps obj hMap vMap map]
def comapProjection : StrictDoubleFunctor (D.comap F vMap vMap_id vMap_comp) D where
  obj := F.obj
  hMap := F.map
  hMap_id := F.map_id
  hMap_comp := F.map_comp
  vMap := vMap
  vMap_id := vMap_id
  vMap_comp := vMap_comp
  map α := α
  map_hId _ := rfl
  map_vId _ := rfl
  map_hComp _ _ := rfl
  map_vComp _ _ := rfl

/-- Cells on a fixed pulled-back boundary are in bijection with the original cells on its
image. This supplies both construction and elimination without unfolding the double category. -/
def comapCellEquiv {a b c d : O₁} (p : Edge H₁ a b) (q : Edge H₁ c d)
    (l : Edge V₁ a c) (r : Edge V₁ b d) :
    (D.comap F vMap vMap_id vMap_comp).Cell p q l r ≃
      D.Cell (F.map p) (F.map q) (vMap l) (vMap r) := Equiv.refl _

/-- The cell bijection is the cell action of the projection. -/
@[simp]
theorem comapCellEquiv_apply {a b c d : O₁} {p : Edge H₁ a b} {q : Edge H₁ c d}
    {l : Edge V₁ a c} {r : Edge V₁ b d}
    (α : (D.comap F vMap vMap_id vMap_comp).Cell p q l r) :
    D.comapCellEquiv F vMap vMap_id vMap_comp p q l r α =
      (D.comapProjection F vMap vMap_id vMap_comp).map α := (rfl)

section ComapIso

private theorem comapIso_vMap_inj {F : @Functor O₁ H₁ O₂ H₂} {G : @Functor O₂ H₂ O₁ H₁}
    (hFG : @Functor.comp O₁ H₁ O₂ H₂ O₁ H₁ F G = @Functor.id O₁ H₁)
    {vMap : {a b : O₁} → Edge V₁ a b → Edge V₂ (F.obj a) (F.obj b)}
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (hvFG : ∀ {a b : O₁} (f : Edge V₁ a b),
      edgeCast V₁ (congrArg (fun K ↦ K.obj a) hFG) (congrArg (fun K ↦ K.obj b) hFG)
        (vInv (vMap f)) = f)
    {a b : O₁} {f g : Edge V₁ a b} (h : vMap f = vMap g) : f = g := by
  have h' := congrArg
    (fun k ↦ edgeCast V₁ (congrArg (fun K ↦ K.obj a) hFG)
      (congrArg (fun K ↦ K.obj b) hFG) (vInv k)) h
  simpa only [hvFG] using h'

private theorem comapIso_vInv_id {F : @Functor O₁ H₁ O₂ H₂} {G : @Functor O₂ H₂ O₁ H₁}
    (hFG : @Functor.comp O₁ H₁ O₂ H₂ O₁ H₁ F G = @Functor.id O₁ H₁)
    (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    {vMap : {a b : O₁} → Edge V₁ a b → Edge V₂ (F.obj a) (F.obj b)}
    (vMap_id : ∀ a, vMap (edgeId V₁ a) = edgeId V₂ (F.obj a))
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (hvFG : ∀ {a b : O₁} (f : Edge V₁ a b),
      edgeCast V₁ (congrArg (fun K ↦ K.obj a) hFG) (congrArg (fun K ↦ K.obj b) hFG)
        (vInv (vMap f)) = f)
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f)
    (a : O₂) : vInv (edgeId V₂ a) = edgeId V₁ (G.obj a) := by
  apply comapIso_vMap_inj hFG vInv hvFG
  have h₁ := (edgeCast_eq_iff V₂ _ _ (vMap (vInv (edgeId V₂ a))) (edgeId V₂ a)).1
    (hvGF (edgeId V₂ a))
  have h₂ : edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF).symm
      (congrArg (fun K ↦ K.obj a) hGF).symm (edgeId V₂ a) = edgeId V₂ (F.obj (G.obj a)) :=
    edgeCast_edgeId V₂ (congrArg (fun K ↦ K.obj a) hGF).symm
  exact h₁.trans (h₂.trans (vMap_id (G.obj a)).symm)

private theorem comapIso_vInv_comp {F : @Functor O₁ H₁ O₂ H₂} {G : @Functor O₂ H₂ O₁ H₁}
    (hFG : @Functor.comp O₁ H₁ O₂ H₂ O₁ H₁ F G = @Functor.id O₁ H₁)
    (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    {vMap : {a b : O₁} → Edge V₁ a b → Edge V₂ (F.obj a) (F.obj b)}
    (vMap_comp : ∀ {a b c} (f : Edge V₁ a b) (g : Edge V₁ b c),
      vMap (edgeComp V₁ f g) = edgeComp V₂ (vMap f) (vMap g))
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (hvFG : ∀ {a b : O₁} (f : Edge V₁ a b),
      edgeCast V₁ (congrArg (fun K ↦ K.obj a) hFG) (congrArg (fun K ↦ K.obj b) hFG)
        (vInv (vMap f)) = f)
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f)
    {a b c : O₂} (f : Edge V₂ a b) (g : Edge V₂ b c) :
    vInv (edgeComp V₂ f g) = edgeComp V₁ (vInv f) (vInv g) := by
  apply comapIso_vMap_inj hFG vInv hvFG
  have h₁ := (edgeCast_eq_iff V₂ _ _ (vMap (vInv (edgeComp V₂ f g))) (edgeComp V₂ f g)).1
    (hvGF (edgeComp V₂ f g))
  have hf := (edgeCast_eq_iff V₂ _ _ (vMap (vInv f)) f).1 (hvGF f)
  have hg := (edgeCast_eq_iff V₂ _ _ (vMap (vInv g)) g).1 (hvGF g)
  have h₂ : edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF).symm
      (congrArg (fun K ↦ K.obj c) hGF).symm (edgeComp V₂ f g) =
      edgeComp V₂
        (edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF).symm
          (congrArg (fun K ↦ K.obj b) hGF).symm f)
        (edgeCast V₂ (congrArg (fun K ↦ K.obj b) hGF).symm
          (congrArg (fun K ↦ K.obj c) hGF).symm g) :=
    edgeCast_edgeComp V₂ (congrArg (fun K ↦ K.obj a) hGF).symm
      (congrArg (fun K ↦ K.obj b) hGF).symm (congrArg (fun K ↦ K.obj c) hGF).symm f g
  exact h₁.trans (h₂.trans (by rw [← hf, ← hg, ← vMap_comp]))

private def comapIsoInvMap
    (G : @Functor O₂ H₂ O₁ H₁)
    (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f)
    {a b c d : O₂} {p : Edge H₂ a b} {q : Edge H₂ c d} {l : Edge V₂ a c} {r : Edge V₂ b d}
    (α : D.Cell p q l r) :
    (D.comap F vMap vMap_id vMap_comp).Cell (G.map p) (G.map q) (vInv l) (vInv r) :=
  α.castObj
    (congrArg (fun K ↦ K.obj a) hGF).symm (congrArg (fun K ↦ K.obj b) hGF).symm
    (congrArg (fun K ↦ K.obj c) hGF).symm (congrArg (fun K ↦ K.obj d) hGF).symm
    ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj a) hGF)
      (congrArg (fun K ↦ K.obj b) hGF) (F.map (G.map p)) p).1
      (edgeCast_functor_map hGF p)).symm
    ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj c) hGF)
      (congrArg (fun K ↦ K.obj d) hGF) (F.map (G.map q)) q).1
      (edgeCast_functor_map hGF q)).symm
    ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj a) hGF)
      (congrArg (fun K ↦ K.obj c) hGF) (vMap (vInv l)) l).1 (hvGF l)).symm
    ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj b) hGF)
      (congrArg (fun K ↦ K.obj d) hGF) (vMap (vInv r)) r).1 (hvGF r)).symm

private theorem comapIsoInvMap_heq
    (G : @Functor O₂ H₂ O₁ H₁)
    (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f)
    {a b c d : O₂} {p : Edge H₂ a b} {q : Edge H₂ c d} {l : Edge V₂ a c} {r : Edge V₂ b d}
    (α : D.Cell p q l r) :
    comapIsoInvMap D F vMap vMap_id vMap_comp G hGF vInv hvGF α ≍ α :=
  Cell.castObj_heq ..

private theorem comapIsoInvMap_eq_of_heq
    (G : @Functor O₂ H₂ O₁ H₁)
    (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f)
    {a b c d : O₂} {p : Edge H₂ a b} {q : Edge H₂ c d} {l : Edge V₂ a c} {r : Edge V₂ b d}
    {α : D.Cell p q l r}
    {β : (D.comap F vMap vMap_id vMap_comp).Cell (G.map p) (G.map q) (vInv l) (vInv r)}
    (h : α ≍ β) :
    comapIsoInvMap D F vMap vMap_id vMap_comp G hGF vInv hvGF α = β :=
  (Cell.castObj_eq_iff_heq ..).2 h

private theorem comapIso_inv_boundaries
    {F : @Functor O₁ H₁ O₂ H₂} {G : @Functor O₂ H₂ O₁ H₁}
    (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    {vMap : {a b : O₁} → Edge V₁ a b → Edge V₂ (F.obj a) (F.obj b)}
    {vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b)}
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f) :
    (∀ x : O₂, x = F.obj (G.obj x)) ∧
      (∀ {x y : O₂} (u : Edge H₂ x y), u ≍ F.map (G.map u)) ∧
      (∀ {x y : O₂} (u : Edge V₂ x y), u ≍ vMap (vInv u)) :=
  ⟨fun x ↦ (congrArg (fun K ↦ K.obj x) hGF).symm,
   fun u ↦ (@Functor.hcongr_hom O₂ H₂ O₂ H₂ _ _ hGF _ _ u).symm,
   fun u ↦ ((edgeCast_eq_iff_heq V₂ _ _ _ _).1 (hvGF u)).symm⟩

private theorem comapIso_inv_map_hId
    (G : @Functor O₂ H₂ O₁ H₁) (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f)
    {a b : O₂} (f : Edge V₂ a b) :
    comapIsoInvMap D F vMap vMap_id vMap_comp G hGF vInv hvGF (D.hId f) =
      ((D.comap F vMap vMap_id vMap_comp).hId (vInv f)).cast
        (G.map_id a).symm (G.map_id b).symm rfl rfl := by
  apply comapIsoInvMap_eq_of_heq
  refine HEq.trans ?_ (Cell.cast_heq ..).symm
  rw [StrictDoubleCategory.comap_hId]
  obtain ⟨ho, _, hv⟩ := comapIso_inv_boundaries hGF hvGF
  exact (D.hId_congr_heq f (ho a).symm (ho b).symm (hv f).symm).symm.trans
    (Cell.cast_heq ..).symm

private theorem comapIso_inv_map_vId
    (G : @Functor O₂ H₂ O₁ H₁) (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (vInv_id : ∀ a : O₂, vInv (edgeId V₂ a) = edgeId V₁ (G.obj a))
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f)
    {a b : O₂} (f : Edge H₂ a b) :
    comapIsoInvMap D F vMap vMap_id vMap_comp G hGF vInv hvGF (D.vId f) =
      ((D.comap F vMap vMap_id vMap_comp).vId (G.map f)).cast
        rfl rfl (vInv_id a).symm (vInv_id b).symm := by
  apply comapIsoInvMap_eq_of_heq
  refine HEq.trans ?_ (Cell.cast_heq ..).symm
  rw [StrictDoubleCategory.comap_vId]
  obtain ⟨ho, hh, _⟩ := comapIso_inv_boundaries hGF hvGF
  exact (D.vId_congr_heq f (ho a).symm (ho b).symm (hh f).symm).symm.trans
    (Cell.cast_heq ..).symm

private theorem comapIso_inv_map_hComp
    (G : @Functor O₂ H₂ O₁ H₁) (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f)
    {a b c d e f : O₂} {p : Edge H₂ a b} {q : Edge H₂ b c} {r : Edge H₂ d e} {t : Edge H₂ e f}
    {l : Edge V₂ a d} {m : Edge V₂ b e} {n : Edge V₂ c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    comapIsoInvMap D F vMap vMap_id vMap_comp G hGF vInv hvGF (D.hComp α β) =
      ((D.comap F vMap vMap_id vMap_comp).hComp
        (comapIsoInvMap D F vMap vMap_id vMap_comp G hGF vInv hvGF α)
        (comapIsoInvMap D F vMap vMap_id vMap_comp G hGF vInv hvGF β)).cast
        (G.map_comp p q).symm (G.map_comp r t).symm rfl rfl := by
  apply comapIsoInvMap_eq_of_heq
  refine HEq.trans ?_ (Cell.cast_heq ..).symm
  rw [StrictDoubleCategory.comap_hComp]
  obtain ⟨ho, hh, hv⟩ := comapIso_inv_boundaries hGF hvGF
  refine (D.hComp_heq (ho a) (ho b) (ho c) (ho d) (ho e) (ho f)
    (hh p) (hh q) (hh r) (hh t) (hv l) (hv m) (hv n)
    (comapIsoInvMap_heq D F vMap vMap_id vMap_comp G hGF vInv hvGF α).symm
    (comapIsoInvMap_heq D F vMap vMap_id vMap_comp G hGF vInv hvGF β).symm).trans ?_
  exact (Cell.cast_heq ..).symm

private theorem comapIso_inv_map_vComp
    (G : @Functor O₂ H₂ O₁ H₁) (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (vInv_comp : ∀ {a b c : O₂} (f : Edge V₂ a b) (g : Edge V₂ b c),
      vInv (edgeComp V₂ f g) = edgeComp V₁ (vInv f) (vInv g))
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f)
    {a b c d e f : O₂} {p : Edge H₂ a b} {q : Edge H₂ c d} {r : Edge H₂ e f}
    {l : Edge V₂ a c} {m : Edge V₂ b d} {n : Edge V₂ c e} {t : Edge V₂ d f}
    (α : D.Cell p q l m) (β : D.Cell q r n t) :
    comapIsoInvMap D F vMap vMap_id vMap_comp G hGF vInv hvGF (D.vComp α β) =
      ((D.comap F vMap vMap_id vMap_comp).vComp
        (comapIsoInvMap D F vMap vMap_id vMap_comp G hGF vInv hvGF α)
        (comapIsoInvMap D F vMap vMap_id vMap_comp G hGF vInv hvGF β)).cast
        rfl rfl (vInv_comp l n).symm (vInv_comp m t).symm := by
  apply comapIsoInvMap_eq_of_heq
  refine HEq.trans ?_ (Cell.cast_heq ..).symm
  rw [StrictDoubleCategory.comap_vComp]
  obtain ⟨ho, hh, hv⟩ := comapIso_inv_boundaries hGF hvGF
  refine (D.vComp_heq (ho a) (ho b) (ho c) (ho d) (ho e) (ho f)
    (hh p) (hh q) (hh r) (hv l) (hv m) (hv n) (hv t)
    (comapIsoInvMap_heq D F vMap vMap_id vMap_comp G hGF vInv hvGF α).symm
    (comapIsoInvMap_heq D F vMap vMap_id vMap_comp G hGF vInv hvGF β).symm).trans ?_
  exact (Cell.cast_heq ..).symm

/-- Promote the pullback projection `comapProjection` to a strict double isomorphism when the
horizontal functor and vertical edge map have strict two-sided inverses. -/
def comapIso
    (G : @Functor O₂ H₂ O₁ H₁)
    (hFG : @Functor.comp O₁ H₁ O₂ H₂ O₁ H₁ F G = @Functor.id O₁ H₁)
    (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (hvFG : ∀ {a b : O₁} (f : Edge V₁ a b),
      edgeCast V₁ (congrArg (fun K ↦ K.obj a) hFG) (congrArg (fun K ↦ K.obj b) hFG)
        (vInv (vMap f)) = f)
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f) :
    StrictDoubleIso (D.comap F vMap vMap_id vMap_comp) D where
  hom := D.comapProjection F vMap vMap_id vMap_comp
  inv :=
    { obj := G.obj
      hMap := G.map
      hMap_id := G.map_id
      hMap_comp := G.map_comp
      vMap := vInv
      vMap_id := comapIso_vInv_id hFG hGF vMap_id vInv hvFG hvGF
      vMap_comp := comapIso_vInv_comp hFG hGF vMap_comp vInv hvFG hvGF
      map := comapIsoInvMap D F vMap vMap_id vMap_comp G hGF vInv hvGF
      map_hId := comapIso_inv_map_hId D F vMap vMap_id vMap_comp G hGF vInv hvGF
      map_vId := comapIso_inv_map_vId D F vMap vMap_id vMap_comp G hGF vInv
        (comapIso_vInv_id hFG hGF vMap_id vInv hvFG hvGF) hvGF
      map_hComp := comapIso_inv_map_hComp D F vMap vMap_id vMap_comp G hGF vInv hvGF
      map_vComp := comapIso_inv_map_vComp D F vMap vMap_id vMap_comp G hGF vInv
        (comapIso_vInv_comp hFG hGF vMap_comp vInv hvFG hvGF) hvGF }
  hom_inv_id := StrictDoubleFunctor.ext
    (fun a ↦ congrArg (fun K ↦ K.obj a) hFG)
    (fun f ↦ edgeCast_functor_map hFG f)
    (fun f ↦ hvFG f)
    (fun α ↦ by
      apply eq_of_heq
      refine (Cell.castObj_heq ..).trans ?_
      simp only [StrictDoubleFunctor.comp_map, StrictDoubleFunctor.id_map, comapProjection_map]
      exact comapIsoInvMap_heq D F vMap vMap_id vMap_comp G hGF vInv hvGF α)
  inv_hom_id := StrictDoubleFunctor.ext
    (fun a ↦ congrArg (fun K ↦ K.obj a) hGF)
    (fun f ↦ edgeCast_functor_map hGF f)
    (fun f ↦ hvGF f)
    (fun α ↦ by
      apply eq_of_heq
      refine (Cell.castObj_heq ..).trans ?_
      simp only [StrictDoubleFunctor.comp_map, StrictDoubleFunctor.id_map, comapProjection_map]
      exact comapIsoInvMap_heq D F vMap vMap_id vMap_comp G hGF vInv hvGF α)

@[simp]
theorem comapIso_hom (G : @Functor O₂ H₂ O₁ H₁)
    (hFG : @Functor.comp O₁ H₁ O₂ H₂ O₁ H₁ F G = @Functor.id O₁ H₁)
    (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (hvFG : ∀ {a b : O₁} (f : Edge V₁ a b),
      edgeCast V₁ (congrArg (fun K ↦ K.obj a) hFG) (congrArg (fun K ↦ K.obj b) hFG)
        (vInv (vMap f)) = f)
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f) :
    (D.comapIso F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF).hom =
      D.comapProjection F vMap vMap_id vMap_comp := (rfl)

@[simp]
theorem comapIso_inv_obj (G : @Functor O₂ H₂ O₁ H₁)
    (hFG : @Functor.comp O₁ H₁ O₂ H₂ O₁ H₁ F G = @Functor.id O₁ H₁)
    (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (hvFG : ∀ {a b : O₁} (f : Edge V₁ a b),
      edgeCast V₁ (congrArg (fun K ↦ K.obj a) hFG) (congrArg (fun K ↦ K.obj b) hFG)
        (vInv (vMap f)) = f)
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f)
    (a : O₂) :
    (D.comapIso F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF).inv.obj a = G.obj a := (rfl)

@[simp]
theorem comapIso_inv_hMap (G : @Functor O₂ H₂ O₁ H₁)
    (hFG : @Functor.comp O₁ H₁ O₂ H₂ O₁ H₁ F G = @Functor.id O₁ H₁)
    (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (hvFG : ∀ {a b : O₁} (f : Edge V₁ a b),
      edgeCast V₁ (congrArg (fun K ↦ K.obj a) hFG) (congrArg (fun K ↦ K.obj b) hFG)
        (vInv (vMap f)) = f)
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f)
    {a b : O₂} (f : Edge H₂ a b) :
    (D.comapIso F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF).inv.hMap f =
      edgeCast H₁
        (D.comapIso_inv_obj F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF a).symm
        (D.comapIso_inv_obj F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF b).symm
        (G.map f) :=
  (rfl)

@[simp]
theorem comapIso_inv_vMap (G : @Functor O₂ H₂ O₁ H₁)
    (hFG : @Functor.comp O₁ H₁ O₂ H₂ O₁ H₁ F G = @Functor.id O₁ H₁)
    (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (hvFG : ∀ {a b : O₁} (f : Edge V₁ a b),
      edgeCast V₁ (congrArg (fun K ↦ K.obj a) hFG) (congrArg (fun K ↦ K.obj b) hFG)
        (vInv (vMap f)) = f)
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f)
    {a b : O₂} (f : Edge V₂ a b) :
    (D.comapIso F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF).inv.vMap f =
      edgeCast V₁
        (D.comapIso_inv_obj F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF a).symm
        (D.comapIso_inv_obj F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF b).symm
        (vInv f) :=
  (rfl)

/-- The inverse of `comapIso` sends a cell `α` to `α` transported along the equality `G ⋙ F = 𝟭`,
after identifying its boundary with `G.obj`, `G.map` and `vInv`. -/
@[simp]
theorem comapIso_inv_map (G : @Functor O₂ H₂ O₁ H₁)
    (hFG : @Functor.comp O₁ H₁ O₂ H₂ O₁ H₁ F G = @Functor.id O₁ H₁)
    (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (hvFG : ∀ {a b : O₁} (f : Edge V₁ a b),
      edgeCast V₁ (congrArg (fun K ↦ K.obj a) hFG) (congrArg (fun K ↦ K.obj b) hFG)
        (vInv (vMap f)) = f)
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f)
    {a b c d : O₂} {p : Edge H₂ a b} {q : Edge H₂ c d} {l : Edge V₂ a c} {r : Edge V₂ b d}
    (α : D.Cell p q l r) :
    (D.comapIso F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF).inv.map α =
      Cell.castObj (D := (D.comap F vMap vMap_id vMap_comp).toDoubleCategoryStruct)
        (D.comapIso_inv_obj F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF a).symm
        (D.comapIso_inv_obj F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF b).symm
        (D.comapIso_inv_obj F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF c).symm
        (D.comapIso_inv_obj F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF d).symm
        (D.comapIso_inv_hMap F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF p).symm
        (D.comapIso_inv_hMap F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF q).symm
        (D.comapIso_inv_vMap F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF l).symm
        (D.comapIso_inv_vMap F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF r).symm
        (α.castObj
          (congrArg (fun K ↦ K.obj a) hGF).symm (congrArg (fun K ↦ K.obj b) hGF).symm
          (congrArg (fun K ↦ K.obj c) hGF).symm (congrArg (fun K ↦ K.obj d) hGF).symm
          ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj a) hGF)
            (congrArg (fun K ↦ K.obj b) hGF) (F.map (G.map p)) p).1
            (edgeCast_functor_map hGF p)).symm
          ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj c) hGF)
            (congrArg (fun K ↦ K.obj d) hGF) (F.map (G.map q)) q).1
            (edgeCast_functor_map hGF q)).symm
          ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj a) hGF)
            (congrArg (fun K ↦ K.obj c) hGF) (vMap (vInv l)) l).1 (hvGF l)).symm
          ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj b) hGF)
            (congrArg (fun K ↦ K.obj d) hGF) (vMap (vInv r)) r).1 (hvGF r)).symm) := by
  apply eq_of_heq
  dsimp only [comapIso]
  refine (comapIsoInvMap_heq D F vMap vMap_id vMap_comp G hGF vInv hvGF α).trans ?_
  refine HEq.trans ?_ (Cell.castObj_heq ..).symm
  exact (Cell.castObj_heq ..).symm

end ComapIso

end StrictDoubleCategory

end TauCeti
