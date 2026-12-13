/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Functor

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

private theorem comapIso_comp_map {Oₐ : Type*} {Hₐ : Category Oₐ} {O_b : Type*} {H_b : Category O_b}
    {F : @Functor Oₐ Hₐ O_b H_b} {G : @Functor O_b H_b Oₐ Hₐ}
    (hFG : @Functor.comp Oₐ Hₐ O_b H_b Oₐ Hₐ F G = @Functor.id Oₐ Hₐ)
    {a b : Oₐ} (f : Edge Hₐ a b) :
    edgeCast Hₐ (congrArg (fun K ↦ K.obj a) hFG) (congrArg (fun K ↦ K.obj b) hFG)
      (G.map (F.map f)) = f := by
  let : Category Oₐ := Hₐ
  exact (Quiver.Hom.cast_eq_iff_heq _ _ _ _).2
    (congr_arg_heq (fun K : @Functor Oₐ Hₐ Oₐ Hₐ ↦ K.map f) hFG)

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

private theorem comapIso_inv_map_hId
    (G : @Functor O₂ H₂ O₁ H₁) (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f)
    {a b : O₂} (f : Edge V₂ a b) :
    (D.hId f).castObj (congrArg (fun K ↦ K.obj a) hGF).symm
      (congrArg (fun K ↦ K.obj a) hGF).symm (congrArg (fun K ↦ K.obj b) hGF).symm
      (congrArg (fun K ↦ K.obj b) hGF).symm
      ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj a) hGF)
        (congrArg (fun K ↦ K.obj a) hGF) (F.map (G.map (edgeId H₂ a))) (edgeId H₂ a)).1
        (comapIso_comp_map hGF (edgeId H₂ a))).symm
      ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj b) hGF)
        (congrArg (fun K ↦ K.obj b) hGF) (F.map (G.map (edgeId H₂ b))) (edgeId H₂ b)).1
        (comapIso_comp_map hGF (edgeId H₂ b))).symm
      ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj a) hGF)
        (congrArg (fun K ↦ K.obj b) hGF) (vMap (vInv f)) f).1 (hvGF f)).symm
      ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj a) hGF)
        (congrArg (fun K ↦ K.obj b) hGF) (vMap (vInv f)) f).1 (hvGF f)).symm =
      ((D.comap F vMap vMap_id vMap_comp).hId (vInv f)).cast
        (G.map_id a).symm (G.map_id b).symm rfl rfl := by
  dsimp only [StrictDoubleCategory.comap]
  rw [DoubleCategoryStruct.comap_cast]
  dsimp only [DoubleCategoryStruct.comap]
  rw [Cell.castObj_eq_iff_heq]
  have ha : F.obj (G.obj a) = a := congrArg (fun K ↦ K.obj a) hGF
  have hb : F.obj (G.obj b) = b := congrArg (fun K ↦ K.obj b) hGF
  refine (D.hId_congr_heq f ha hb ?_).symm.trans ((Cell.cast_heq ..).trans (Cell.cast_heq ..)).symm
  let : Category O₂ := V₂
  exact (Quiver.Hom.cast_eq_iff_heq _ _ _ _).1 (hvGF f)

private theorem comapIso_inv_map_vId
    (G : @Functor O₂ H₂ O₁ H₁) (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (vInv_id : ∀ a : O₂, vInv (edgeId V₂ a) = edgeId V₁ (G.obj a))
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f)
    {a b : O₂} (f : Edge H₂ a b) :
    (D.vId f).castObj (congrArg (fun K ↦ K.obj a) hGF).symm
      (congrArg (fun K ↦ K.obj b) hGF).symm (congrArg (fun K ↦ K.obj a) hGF).symm
      (congrArg (fun K ↦ K.obj b) hGF).symm
      ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj a) hGF)
        (congrArg (fun K ↦ K.obj b) hGF) (F.map (G.map f)) f).1
        (comapIso_comp_map hGF f)).symm
      ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj a) hGF)
        (congrArg (fun K ↦ K.obj b) hGF) (F.map (G.map f)) f).1
        (comapIso_comp_map hGF f)).symm
      ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj a) hGF)
        (congrArg (fun K ↦ K.obj a) hGF) (vMap (vInv (edgeId V₂ a))) (edgeId V₂ a)).1
        (hvGF (edgeId V₂ a))).symm
      ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj b) hGF)
        (congrArg (fun K ↦ K.obj b) hGF) (vMap (vInv (edgeId V₂ b))) (edgeId V₂ b)).1
        (hvGF (edgeId V₂ b))).symm =
      ((D.comap F vMap vMap_id vMap_comp).vId (G.map f)).cast
        rfl rfl (vInv_id a).symm (vInv_id b).symm := by
  dsimp only [StrictDoubleCategory.comap]
  rw [DoubleCategoryStruct.comap_cast]
  dsimp only [DoubleCategoryStruct.comap]
  rw [Cell.castObj_eq_iff_heq]
  have ha : F.obj (G.obj a) = a := congrArg (fun K ↦ K.obj a) hGF
  have hb : F.obj (G.obj b) = b := congrArg (fun K ↦ K.obj b) hGF
  refine (D.vId_congr_heq f ha hb ?_).symm.trans ((Cell.cast_heq ..).trans (Cell.cast_heq ..)).symm
  exact congr_arg_heq (fun K : @Functor O₂ H₂ O₂ H₂ ↦ K.map f) hGF

private theorem comapIso_inv_map_hComp
    (G : @Functor O₂ H₂ O₁ H₁) (hGF : @Functor.comp O₂ H₂ O₁ H₁ O₂ H₂ G F = @Functor.id O₂ H₂)
    (vInv : {a b : O₂} → Edge V₂ a b → Edge V₁ (G.obj a) (G.obj b))
    (hvGF : ∀ {a b : O₂} (f : Edge V₂ a b),
      edgeCast V₂ (congrArg (fun K ↦ K.obj a) hGF) (congrArg (fun K ↦ K.obj b) hGF)
        (vMap (vInv f)) = f)
    {a b c d e f : O₂} {p : Edge H₂ a b} {q : Edge H₂ b c} {r : Edge H₂ d e} {t : Edge H₂ e f}
    {l : Edge V₂ a d} {m : Edge V₂ b e} {n : Edge V₂ c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    (D.hComp α β).castObj (congrArg (fun K ↦ K.obj a) hGF).symm
      (congrArg (fun K ↦ K.obj c) hGF).symm (congrArg (fun K ↦ K.obj d) hGF).symm
      (congrArg (fun K ↦ K.obj f) hGF).symm
      ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj a) hGF)
        (congrArg (fun K ↦ K.obj c) hGF) (F.map (G.map (edgeComp H₂ p q))) (edgeComp H₂ p q)).1
        (comapIso_comp_map hGF (edgeComp H₂ p q))).symm
      ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj d) hGF)
        (congrArg (fun K ↦ K.obj f) hGF) (F.map (G.map (edgeComp H₂ r t))) (edgeComp H₂ r t)).1
        (comapIso_comp_map hGF (edgeComp H₂ r t))).symm
      ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj a) hGF)
        (congrArg (fun K ↦ K.obj d) hGF) (vMap (vInv l)) l).1 (hvGF l)).symm
      ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj c) hGF)
        (congrArg (fun K ↦ K.obj f) hGF) (vMap (vInv n)) n).1 (hvGF n)).symm =
      ((D.comap F vMap vMap_id vMap_comp).hComp
        ((D.comapCellEquiv F vMap vMap_id vMap_comp _ _ _ _).symm
          (α.castObj (congrArg (fun K ↦ K.obj a) hGF).symm (congrArg (fun K ↦ K.obj b) hGF).symm
            (congrArg (fun K ↦ K.obj d) hGF).symm (congrArg (fun K ↦ K.obj e) hGF).symm
            ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj a) hGF)
              (congrArg (fun K ↦ K.obj b) hGF) (F.map (G.map p)) p).1
              (comapIso_comp_map hGF p)).symm
            ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj d) hGF)
              (congrArg (fun K ↦ K.obj e) hGF) (F.map (G.map r)) r).1
              (comapIso_comp_map hGF r)).symm
            ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj a) hGF)
              (congrArg (fun K ↦ K.obj d) hGF) (vMap (vInv l)) l).1 (hvGF l)).symm
            ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj b) hGF)
              (congrArg (fun K ↦ K.obj e) hGF) (vMap (vInv m)) m).1 (hvGF m)).symm))
        ((D.comapCellEquiv F vMap vMap_id vMap_comp _ _ _ _).symm
          (β.castObj (congrArg (fun K ↦ K.obj b) hGF).symm (congrArg (fun K ↦ K.obj c) hGF).symm
            (congrArg (fun K ↦ K.obj e) hGF).symm (congrArg (fun K ↦ K.obj f) hGF).symm
            ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj b) hGF)
              (congrArg (fun K ↦ K.obj c) hGF) (F.map (G.map q)) q).1
              (comapIso_comp_map hGF q)).symm
            ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj e) hGF)
              (congrArg (fun K ↦ K.obj f) hGF) (F.map (G.map t)) t).1
              (comapIso_comp_map hGF t)).symm
            ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj b) hGF)
              (congrArg (fun K ↦ K.obj e) hGF) (vMap (vInv m)) m).1 (hvGF m)).symm
            ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj c) hGF)
              (congrArg (fun K ↦ K.obj f) hGF) (vMap (vInv n)) n).1 (hvGF n)).symm))).cast
        (G.map_comp p q).symm (G.map_comp r t).symm rfl rfl := by
  dsimp only [StrictDoubleCategory.comap]
  rw [DoubleCategoryStruct.comap_cast]
  dsimp only [DoubleCategoryStruct.comap]
  rw [Cell.castObj_eq_iff_heq]
  have ho : ∀ x : O₂, x = F.obj (G.obj x) := fun x ↦ (congrArg (fun K ↦ K.obj x) hGF).symm
  have hh : ∀ {x y : O₂} (u : Edge H₂ x y), u ≍ F.map (G.map u) := fun u ↦
    (congr_arg_heq (fun K : @Functor O₂ H₂ O₂ H₂ ↦ K.map u) hGF).symm
  have hv : ∀ {x y : O₂} (u : Edge V₂ x y), u ≍ vMap (vInv u) := fun u ↦ by
    let : Category O₂ := V₂
    exact ((Quiver.Hom.cast_eq_iff_heq _ _ _ _).1 (hvGF u)).symm
  exact (D.hComp_heq (ho a) (ho b) (ho c) (ho d) (ho e) (ho f)
    (hh p) (hh q) (hh r) (hh t) (hv l) (hv m) (hv n)
    (Cell.castObj_heq ..).symm (Cell.castObj_heq ..).symm).trans
    ((Cell.cast_heq ..).trans (Cell.cast_heq ..)).symm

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
    (D.vComp α β).castObj (congrArg (fun K ↦ K.obj a) hGF).symm
      (congrArg (fun K ↦ K.obj b) hGF).symm (congrArg (fun K ↦ K.obj e) hGF).symm
      (congrArg (fun K ↦ K.obj f) hGF).symm
      ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj a) hGF)
        (congrArg (fun K ↦ K.obj b) hGF) (F.map (G.map p)) p).1
        (comapIso_comp_map hGF p)).symm
      ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj e) hGF)
        (congrArg (fun K ↦ K.obj f) hGF) (F.map (G.map r)) r).1
        (comapIso_comp_map hGF r)).symm
      ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj a) hGF)
        (congrArg (fun K ↦ K.obj e) hGF) (vMap (vInv (edgeComp V₂ l n))) (edgeComp V₂ l n)).1
        (hvGF (edgeComp V₂ l n))).symm
      ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj b) hGF)
        (congrArg (fun K ↦ K.obj f) hGF) (vMap (vInv (edgeComp V₂ m t))) (edgeComp V₂ m t)).1
        (hvGF (edgeComp V₂ m t))).symm =
      ((D.comap F vMap vMap_id vMap_comp).vComp
        ((D.comapCellEquiv F vMap vMap_id vMap_comp _ _ _ _).symm
          (α.castObj (congrArg (fun K ↦ K.obj a) hGF).symm (congrArg (fun K ↦ K.obj b) hGF).symm
            (congrArg (fun K ↦ K.obj c) hGF).symm (congrArg (fun K ↦ K.obj d) hGF).symm
            ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj a) hGF)
              (congrArg (fun K ↦ K.obj b) hGF) (F.map (G.map p)) p).1
              (comapIso_comp_map hGF p)).symm
            ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj c) hGF)
              (congrArg (fun K ↦ K.obj d) hGF) (F.map (G.map q)) q).1
              (comapIso_comp_map hGF q)).symm
            ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj a) hGF)
              (congrArg (fun K ↦ K.obj c) hGF) (vMap (vInv l)) l).1 (hvGF l)).symm
            ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj b) hGF)
              (congrArg (fun K ↦ K.obj d) hGF) (vMap (vInv m)) m).1 (hvGF m)).symm))
        ((D.comapCellEquiv F vMap vMap_id vMap_comp _ _ _ _).symm
          (β.castObj (congrArg (fun K ↦ K.obj c) hGF).symm (congrArg (fun K ↦ K.obj d) hGF).symm
            (congrArg (fun K ↦ K.obj e) hGF).symm (congrArg (fun K ↦ K.obj f) hGF).symm
            ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj c) hGF)
              (congrArg (fun K ↦ K.obj d) hGF) (F.map (G.map q)) q).1
              (comapIso_comp_map hGF q)).symm
            ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj e) hGF)
              (congrArg (fun K ↦ K.obj f) hGF) (F.map (G.map r)) r).1
              (comapIso_comp_map hGF r)).symm
            ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj c) hGF)
              (congrArg (fun K ↦ K.obj e) hGF) (vMap (vInv n)) n).1 (hvGF n)).symm
            ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj d) hGF)
              (congrArg (fun K ↦ K.obj f) hGF) (vMap (vInv t)) t).1 (hvGF t)).symm))).cast
        rfl rfl (vInv_comp l n).symm (vInv_comp m t).symm := by
  dsimp only [StrictDoubleCategory.comap]
  rw [DoubleCategoryStruct.comap_cast]
  dsimp only [DoubleCategoryStruct.comap]
  rw [Cell.castObj_eq_iff_heq]
  have ho : ∀ x : O₂, x = F.obj (G.obj x) := fun x ↦ (congrArg (fun K ↦ K.obj x) hGF).symm
  have hh : ∀ {x y : O₂} (u : Edge H₂ x y), u ≍ F.map (G.map u) := fun u ↦
    (congr_arg_heq (fun K : @Functor O₂ H₂ O₂ H₂ ↦ K.map u) hGF).symm
  have hv : ∀ {x y : O₂} (u : Edge V₂ x y), u ≍ vMap (vInv u) := fun u ↦ by
    let : Category O₂ := V₂
    exact ((Quiver.Hom.cast_eq_iff_heq _ _ _ _).1 (hvGF u)).symm
  exact (D.vComp_heq (ho a) (ho b) (ho c) (ho d) (ho e) (ho f)
    (hh p) (hh q) (hh r) (hv l) (hv m) (hv n) (hv t)
    (Cell.castObj_heq ..).symm (Cell.castObj_heq ..).symm).trans
    ((Cell.cast_heq ..).trans (Cell.cast_heq ..)).symm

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
      map {a b c d p q l r} α := α.castObj
        (congrArg (fun K ↦ K.obj a) hGF).symm (congrArg (fun K ↦ K.obj b) hGF).symm
        (congrArg (fun K ↦ K.obj c) hGF).symm (congrArg (fun K ↦ K.obj d) hGF).symm
        ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj a) hGF)
          (congrArg (fun K ↦ K.obj b) hGF) (F.map (G.map p)) p).1 (by
          let : Category O₂ := H₂
          exact (Quiver.Hom.cast_eq_iff_heq _ _ _ _).2
            (congr_arg_heq (fun K : @Functor O₂ H₂ O₂ H₂ ↦ K.map p) hGF))).symm
        ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj c) hGF)
          (congrArg (fun K ↦ K.obj d) hGF) (F.map (G.map q)) q).1 (by
          let : Category O₂ := H₂
          exact (Quiver.Hom.cast_eq_iff_heq _ _ _ _).2
            (congr_arg_heq (fun K : @Functor O₂ H₂ O₂ H₂ ↦ K.map q) hGF))).symm
        ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj a) hGF)
          (congrArg (fun K ↦ K.obj c) hGF) (vMap (vInv l)) l).1 (hvGF l)).symm
        ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj b) hGF)
          (congrArg (fun K ↦ K.obj d) hGF) (vMap (vInv r)) r).1 (hvGF r)).symm
      map_hId := comapIso_inv_map_hId D F vMap vMap_id vMap_comp G hGF vInv hvGF
      map_vId := comapIso_inv_map_vId D F vMap vMap_id vMap_comp G hGF vInv
        (comapIso_vInv_id hFG hGF vMap_id vInv hvFG hvGF) hvGF
      map_hComp := comapIso_inv_map_hComp D F vMap vMap_id vMap_comp G hGF vInv hvGF
      map_vComp := comapIso_inv_map_vComp D F vMap vMap_id vMap_comp G hGF vInv
        (comapIso_vInv_comp hFG hGF vMap_comp vInv hvFG hvGF) hvGF }
  hom_inv_id := StrictDoubleFunctor.ext
    (fun a ↦ congrArg (fun K ↦ K.obj a) hFG)
    (fun f ↦ comapIso_comp_map hFG f)
    (fun f ↦ hvFG f)
    (fun α ↦ by
      apply eq_of_heq
      refine (Cell.castObj_heq ..).trans ?_
      simp only [StrictDoubleFunctor.comp_map, StrictDoubleFunctor.id_map]
      exact Cell.castObj_heq ..)
  inv_hom_id := StrictDoubleFunctor.ext
    (fun a ↦ congrArg (fun K ↦ K.obj a) hGF)
    (fun f ↦ comapIso_comp_map hGF f)
    (fun f ↦ hvGF f)
    (fun α ↦ by
      apply eq_of_heq
      refine (Cell.castObj_heq ..).trans ?_
      simp only [StrictDoubleFunctor.comp_map, StrictDoubleFunctor.id_map]
      exact Cell.castObj_heq ..)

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
    edgeCast H₁
      (D.comapIso_inv_obj F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF a)
      (D.comapIso_inv_obj F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF b)
      ((D.comapIso F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF).inv.hMap f) = G.map f :=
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
    edgeCast V₁
      (D.comapIso_inv_obj F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF a)
      (D.comapIso_inv_obj F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF b)
      ((D.comapIso F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF).inv.vMap f) = vInv f :=
  (rfl)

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
    ((D.comapIso F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF).inv.map α).castObj
      (D.comapIso_inv_obj F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF a)
      (D.comapIso_inv_obj F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF b)
      (D.comapIso_inv_obj F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF c)
      (D.comapIso_inv_obj F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF d)
      (D.comapIso_inv_hMap F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF p)
      (D.comapIso_inv_hMap F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF q)
      (D.comapIso_inv_vMap F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF l)
      (D.comapIso_inv_vMap F vMap vMap_id vMap_comp G hFG hGF vInv hvFG hvGF r) =
      α.castObj
        (congrArg (fun K ↦ K.obj a) hGF).symm (congrArg (fun K ↦ K.obj b) hGF).symm
        (congrArg (fun K ↦ K.obj c) hGF).symm (congrArg (fun K ↦ K.obj d) hGF).symm
        ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj a) hGF)
          (congrArg (fun K ↦ K.obj b) hGF) (F.map (G.map p)) p).1 (by
          let : Category O₂ := H₂
          exact (Quiver.Hom.cast_eq_iff_heq _ _ _ _).2
            (congr_arg_heq (fun K : @Functor O₂ H₂ O₂ H₂ ↦ K.map p) hGF))).symm
        ((edgeCast_eq_iff H₂ (congrArg (fun K ↦ K.obj c) hGF)
          (congrArg (fun K ↦ K.obj d) hGF) (F.map (G.map q)) q).1 (by
          let : Category O₂ := H₂
          exact (Quiver.Hom.cast_eq_iff_heq _ _ _ _).2
            (congr_arg_heq (fun K : @Functor O₂ H₂ O₂ H₂ ↦ K.map q) hGF))).symm
        ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj a) hGF)
          (congrArg (fun K ↦ K.obj c) hGF) (vMap (vInv l)) l).1 (hvGF l)).symm
        ((edgeCast_eq_iff V₂ (congrArg (fun K ↦ K.obj b) hGF)
          (congrArg (fun K ↦ K.obj d) hGF) (vMap (vInv r)) r).1 (hvGF r)).symm := by
  apply eq_of_heq
  refine (Cell.castObj_heq ..).trans ?_
  dsimp only [comapIso]
  exact (Cell.castObj_heq ..).trans (Cell.castObj_heq ..).symm

end ComapIso

end StrictDoubleCategory

end TauCeti
