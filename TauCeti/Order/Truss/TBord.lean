/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Truss.Bordism
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# The category of 1-trusses and bordisms

`TauCeti.TBord` is the category whose objects are the nonempty coordinate 1-trusses `𝕋(n, d)` and
whose morphisms are the bordisms between them. Composition is relational composition
(`OneTruss.IsBordism.comp`) and the identity of `𝕋(n, d)` is its face order
(`OneTruss.isBordism_le`). Every finite nonempty 1-truss is isomorphic to exactly one coordinate
1-truss by a unique isomorphism (`OneTruss.isoCoord`, `OneTruss.nonempty_iso_coord_iff`), which is
how an arbitrary finite nonempty 1-truss is read as an object of `TBord`; taking the coordinate
models as objects makes the category skeletal on the nose.

* `TBord.Hom.ext_singFun`: a morphism of `TBord` is determined by its singular function, and
  `TBord.singFun_id`, `TBord.singFun_comp` say that singular functions compose covariantly;
  `TBord.regFun_id`, `TBord.regFun_comp` say that regular functions compose contravariantly.
* `TBord.isTerminalTrivialClosed`: the trivial closed 1-truss `𝕋(1, 0)`, a single point, is
  terminal. `TBord.isInitialTrivialOpen`: the trivial open 1-truss `𝕋(1, 1)`, a single open
  interval, is initial.

## References

* C. Dorn and C. L. Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Chapter 2:
  Observation 2.44, Notation 2.45 and Observation 2.46.
-/

public section

namespace TauCeti

open CategoryTheory Limits OneTruss

/-- The objects of the category of 1-trusses and bordisms: the nonempty coordinate 1-trusses
`𝕋(n, d)`, recorded by their number of elements `n ≥ 1` and the dimension `d` of their first
element. -/
@[ext]
structure TBord : Type where
  /-- The number of elements of the coordinate 1-truss. -/
  card : ℕ
  /-- The dimension of the frame-minimum of the coordinate 1-truss. -/
  dim : Fin 2
  /-- A coordinate 1-truss in `TBord` is nonempty. -/
  card_ne_zero : card ≠ 0

namespace TBord

instance (X : TBord) : NeZero X.card :=
  ⟨X.card_ne_zero⟩

/-- The carrier `Fin n` of the coordinate 1-truss `𝕋(n, d)` underlying an object of `TBord`, with
its face order as `PartialOrder` instance. -/
abbrev Carrier (X : TBord) : Type :=
  Coord X.card X.dim

/-- The coordinate 1-truss `𝕋(n, d)` underlying an object of `TBord`. -/
noncomputable abbrev truss (X : TBord) : OneTruss X.Carrier :=
  coord X.card X.dim

/-- A morphism of `TBord`: a bordism between the underlying coordinate 1-trusses. -/
@[ext]
structure Hom (X Y : TBord) where
  /-- The relation between the elements of the source and of the target. -/
  rel : X.Carrier → Y.Carrier → Prop
  /-- The relation is a bordism. -/
  isBordism : X.truss.IsBordism Y.truss rel

/-- **The category `TBord` of 1-trusses and bordisms.** The identity of `𝕋(n, d)` is its face
order and the composite of bordisms is their relational composite. -/
instance : Category TBord where
  Hom := Hom
  id X := ⟨(· ≤ ·), X.truss.isBordism_le⟩
  comp f g := ⟨Relation.Comp f.rel g.rel, f.isBordism.comp g.isBordism⟩
  id_comp f := Hom.ext f.isBordism.le_comp
  comp_id f := Hom.ext f.isBordism.comp_le
  assoc _ _ _ := Hom.ext Relation.comp_assoc

variable {X Y Z : TBord}

/-- Morphisms of `TBord` are equal when their relations are. -/
@[ext]
lemma hom_ext {f g : X ⟶ Y} (h : f.rel = g.rel) : f = g :=
  Hom.ext h

/-- The identity of `𝕋(n, d)` in `TBord` is its face order. -/
@[simp]
lemma id_rel (X : TBord) : (𝟙 X : X ⟶ X).rel = (· ≤ ·) :=
  (rfl)

/-- Composition in `TBord` is relational composition. -/
@[simp]
lemma comp_rel (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).rel = Relation.Comp f.rel g.rel :=
  (rfl)

/-- **Singular determination in `TBord`.** A morphism of `TBord` is determined by its singular
function. -/
lemma Hom.ext_singFun {f g : X ⟶ Y} (h : f.isBordism.singFun = g.isBordism.singFun) : f = g :=
  hom_ext <| funext₂ fun _ _ => propext <| by
    rw [f.isBordism.rel_iff_singRel, g.isBordism.rel_iff_singRel, h]

/-- The singular function of an identity of `TBord` is the identity. -/
lemma singFun_id (X : TBord) : (𝟙 X : X ⟶ X).isBordism.singFun = id :=
  X.truss.singFun_isBordism_le

/-- Singular functions compose covariantly: `sing_(f ≫ g) = sing_g ∘ sing_f`. -/
@[simp]
lemma singFun_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).isBordism.singFun = g.isBordism.singFun ∘ f.isBordism.singFun :=
  f.isBordism.singFun_comp g.isBordism

/-- The regular function of an identity of `TBord` is the identity. -/
lemma regFun_id (X : TBord) : (𝟙 X : X ⟶ X).isBordism.regFun = id :=
  X.truss.regFun_isBordism_le

/-- Regular functions compose contravariantly: `reg^(f ≫ g) = reg^f ∘ reg^g`. -/
@[simp]
lemma regFun_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).isBordism.regFun = f.isBordism.regFun ∘ g.isBordism.regFun :=
  f.isBordism.regFun_comp g.isBordism

/-! ### The trivial 1-trusses -/

/-- The trivial closed 1-truss `𝕋(1, 0)`: a single point. -/
def trivialClosed : TBord :=
  ⟨1, 0, one_ne_zero⟩

/-- The trivial open 1-truss `𝕋(1, 1)`: a single open interval. -/
def trivialOpen : TBord :=
  ⟨1, 1, one_ne_zero⟩

@[simp]
lemma trivialClosed_card : trivialClosed.card = 1 :=
  (rfl)

@[simp]
lemma trivialClosed_dim : trivialClosed.dim = 0 :=
  (rfl)

@[simp]
lemma trivialOpen_card : trivialOpen.card = 1 :=
  (rfl)

@[simp]
lemma trivialOpen_dim : trivialOpen.dim = 1 :=
  (rfl)

/-- The element of the trivial closed 1-truss is singular. -/
lemma mem_sing_trivialClosed (x : trivialClosed.Carrier) : x ∈ trivialClosed.truss.sing := by
  have hx : (Coord.toFin x : ℕ) < 1 := trivialClosed_card ▸ (Coord.toFin x).isLt
  have hd : (trivialClosed.dim : ℕ) = 0 := by simp
  rw [mem_sing_iff, Fin.ext_iff, val_coord_dim]
  simp only [Fin.val_zero]
  omega

/-- The element of the trivial open 1-truss is regular. -/
lemma mem_reg_trivialOpen (x : trivialOpen.Carrier) : x ∈ trivialOpen.truss.reg := by
  have hx : (Coord.toFin x : ℕ) < 1 := trivialOpen_card ▸ (Coord.toFin x).isLt
  have hd : (trivialOpen.dim : ℕ) = 1 := by simp
  rw [mem_reg_iff, Fin.ext_iff, val_coord_dim]
  simp only [Fin.val_one]
  omega

/-- The point of the trivial closed 1-truss, as a singular element. -/
private noncomputable def trivialClosedPt : trivialClosed.truss.sing :=
  ⟨(coord 1 0).endMin, mem_sing_trivialClosed _⟩

private lemma subsingleton_trivialClosed : Subsingleton trivialClosed.Carrier :=
  ⟨fun _ _ => Coord.toFin.injective (Subsingleton.elim (α := Fin 1) _ _)⟩

/-- The constant map to the point of `𝕋(1, 0)` is a singular function. -/
private lemma isSingFun_const (X : TBord) :
    X.truss.IsSingFun trivialClosed.truss fun _ => trivialClosedPt where
  mono _ _ _ := le_rfl
  isMin _ _ := (trivialClosed.truss.isMin_toFrame_iff).2 rfl
  isMax _ _ := (trivialClosed.truss.isMax_toFrame_iff).2
    (subsingleton_trivialClosed.elim _ _)

/-- The trivial closed 1-truss `𝕋(1, 0)` is terminal in `TBord`: from every 1-truss there is a
unique bordism to a point. -/
noncomputable def isTerminalTrivialClosed : IsTerminal trivialClosed :=
  IsTerminal.ofUniqueHom (fun X => ⟨_, (isSingFun_const X).isBordism⟩) fun _ _ =>
    Hom.ext_singFun <| funext fun _ => Subtype.ext (subsingleton_trivialClosed.elim _ _)

private lemma isEmpty_sing_trivialOpen : IsEmpty trivialOpen.truss.sing :=
  ⟨fun a => notMem_reg_iff.2 a.property (mem_reg_trivialOpen a)⟩

/-- The trivial open 1-truss `𝕋(1, 1)` is initial in `TBord`: from a single open interval there
is a unique bordism to every 1-truss. -/
noncomputable def isInitialTrivialOpen : IsInitial trivialOpen :=
  haveI := isEmpty_sing_trivialOpen
  IsInitial.ofUniqueHom
    (fun Y => ⟨_, (⟨fun a => isEmptyElim a, fun a => isEmptyElim a, fun a => isEmptyElim a⟩ :
      trivialOpen.truss.IsSingFun Y.truss isEmptyElim).isBordism⟩)
    fun _ _ => Hom.ext_singFun <| funext isEmptyElim

end TBord

end TauCeti
