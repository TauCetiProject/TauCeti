/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Truss.Bordism
public import TauCeti.Order.Truss.Invertible
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Skeletal

/-!
# The category of 1-trusses and bordisms

`TauCeti.TBord` is the category whose objects are the nonempty coordinate 1-trusses `𝕋(n, d)` and
whose morphisms are the bordisms between them. Composition is relational composition
(`OneTruss.IsBordism.comp`) and the identity of `𝕋(n, d)` is its face order
(`OneTruss.isBordism_le`). Every finite nonempty 1-truss is isomorphic to exactly one coordinate
1-truss by a unique isomorphism (`OneTruss.isoCoord`, `OneTruss.nonempty_iso_coord_iff`), which is
how an arbitrary finite nonempty 1-truss is read as an object of `TBord`: the objects are unique
representatives of the 1-trusses up to isomorphism of 1-trusses. By the characterization of
invertible bordisms in `TauCeti.Order.Truss.Invertible`, `TBord` is
skeletal: isomorphic objects are equal, and the only automorphism of an object is the identity.

* `TBord.Hom.ext_singFun`: a morphism of `TBord` is determined by its singular function, and
  `TBord.singFun_id`, `TBord.singFun_comp` say that singular functions compose covariantly;
  `TBord.regFun_id`, `TBord.regFun_comp` say that regular functions compose contravariantly.
* `TBord.isTerminalTrivialClosed`: the trivial closed 1-truss `𝕋(1, 0)`, a single point, is
  terminal. `TBord.isInitialTrivialOpen`: the trivial open 1-truss `𝕋(1, 1)`, a single open
  interval, is initial.
* `TBord.isIso_iff_isInvertible`: a morphism of `TBord` is an isomorphism if and only if its
  underlying bordism is invertible. `TBord.skeletal`: isomorphic objects of `TBord` are equal,
  `TBord.eq_of_isIso`: there is at most one isomorphism between two objects, and
  `TBord.eq_id_of_isIso`: an automorphism of `TBord` is the identity.

## References

* C. Dorn and C. L. Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Chapter 2:
  Observation 2.44, Notation 2.45, Observation 2.46 and Remark 2.47.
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

/-- The carrier of the coordinate 1-truss `𝕋(n, d)` underlying an object of `TBord`: a copy of
`Fin n` whose `PartialOrder` instance is the face order. Use `OneTruss.Coord.toFin` to pass between
the two types. -/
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

/-- The open 1-truss `𝕋(3, 1)`: two regular endpoints and one singular middle element. -/
def threeOpen : TBord := ⟨3, 1, by decide⟩

/-- `TBord.threeOpen` has three elements. -/
@[simp] lemma threeOpen_card : threeOpen.card = 3 := (rfl)

/-- The dimension parameter of the open three-element truss is one. -/
@[simp] lemma threeOpen_dim : threeOpen.dim = 1 := (rfl)

/-- The element of the trivial closed 1-truss is singular. -/
@[simp]
lemma mem_sing_trivialClosed (x : trivialClosed.Carrier) : x ∈ trivialClosed.truss.sing :=
  mem_sing_iff.2 (coord_one_dim (d := 0) x)

/-- The element of the trivial open 1-truss is regular. -/
@[simp]
lemma mem_reg_trivialOpen (x : trivialOpen.Carrier) : x ∈ trivialOpen.truss.reg :=
  mem_reg_iff.2 (coord_one_dim (d := 1) x)

/-- The trivial closed 1-truss has only one element. -/
instance : Subsingleton trivialClosed.Carrier :=
  inferInstanceAs (Subsingleton (Coord 1 0))

/-- The trivial open 1-truss has only one element. -/
instance : Subsingleton trivialOpen.Carrier :=
  inferInstanceAs (Subsingleton (Coord 1 1))

/-- The trivial closed 1-truss has no regular elements. -/
instance : IsEmpty trivialClosed.truss.reg :=
  ⟨fun a => notMem_sing_iff.2 a.property (mem_sing_trivialClosed a)⟩

/-- The trivial open 1-truss has no singular elements. -/
instance : IsEmpty trivialOpen.truss.sing :=
  ⟨fun a => notMem_reg_iff.2 a.property (mem_reg_trivialOpen a)⟩

/-- The point of the trivial closed 1-truss, as a singular element. -/
private noncomputable def trivialClosedPt : trivialClosed.truss.sing :=
  ⟨trivialClosed.truss.endMin, mem_sing_trivialClosed _⟩

/-- The constant map to the point of `𝕋(1, 0)` is a singular function. -/
private lemma isSingFun_const (X : TBord) :
    X.truss.IsSingFun trivialClosed.truss fun _ => trivialClosedPt where
  mono _ _ _ := le_rfl
  isMin _ _ := (trivialClosed.truss.isMin_toFrame_iff).2 (Subsingleton.elim _ _)
  isMax _ _ := (trivialClosed.truss.isMax_toFrame_iff).2 (Subsingleton.elim _ _)

/-- The trivial closed 1-truss `𝕋(1, 0)` is terminal in `TBord`: from every 1-truss there is a
unique bordism to a point. -/
noncomputable def isTerminalTrivialClosed : IsTerminal trivialClosed :=
  IsTerminal.ofUniqueHom (fun X => ⟨_, (isSingFun_const X).isBordism⟩) fun _ _ =>
    Hom.ext_singFun <| funext fun _ => Subtype.ext (Subsingleton.elim _ _)

/-- The trivial open 1-truss `𝕋(1, 1)` is initial in `TBord`: from a single open interval there
is a unique bordism to every 1-truss. -/
noncomputable def isInitialTrivialOpen : IsInitial trivialOpen :=
  IsInitial.ofUniqueHom
    (fun Y => ⟨_, (⟨fun a => isEmptyElim a, fun a => isEmptyElim a, fun a => isEmptyElim a⟩ :
      trivialOpen.truss.IsSingFun Y.truss isEmptyElim).isBordism⟩)
    fun _ _ => Hom.ext_singFun <| funext isEmptyElim

end TBord

/-! ### `TBord` is skeletal -/

namespace TBord

variable {X Y : TBord}

/-- A morphism of `TBord` is an isomorphism if and only if its underlying bordism is
invertible, that is, has a two-sided inverse bordism for relational composition. -/
lemma isIso_iff_isInvertible (f : X ⟶ Y) : IsIso f ↔ f.isBordism.IsInvertible := by
  rw [OneTruss.IsBordism.isInvertible_iff]
  constructor
  · intro _
    refine ⟨(inv f).rel, (inv f).isBordism, ?_, ?_⟩
    · rw [← comp_rel, ← id_rel, IsIso.hom_inv_id]
    · rw [← comp_rel, ← id_rel, IsIso.inv_hom_id]
  · rintro ⟨R', h', hc, hc'⟩
    exact ⟨⟨⟨R', h'⟩, hom_ext ((comp_rel f ⟨R', h'⟩).trans (hc.trans (id_rel X).symm)),
      hom_ext ((comp_rel ⟨R', h'⟩ f).trans (hc'.trans (id_rel Y).symm))⟩⟩

/-- An isomorphism of `TBord` is the bordism of an isomorphism of the underlying 1-trusses. -/
lemma exists_iso_rel_of_isIso (f : X ⟶ Y) [IsIso f] :
    ∃ φ : X.truss.Iso Y.truss, f.rel = φ.rel := by
  exact f.isBordism.exists_iso_rel_of_isInvertible ((isIso_iff_isInvertible f).1 ‹_›)

/-- **`TBord` is skeletal.** Any two isomorphic objects of `TBord`, the category of nonempty
coordinate 1-trusses and bordisms, are equal. -/
theorem skeletal : Skeletal TBord := by
  rintro X Y ⟨e⟩
  obtain ⟨φ, _⟩ := exists_iso_rel_of_isIso e.hom
  have := (OneTruss.nonempty_iso_coord_coord_iff (n := X.card) (d := X.dim)).1 ⟨φ⟩
  exact TBord.ext this.1 this.2

/-- There is at most one isomorphism between two objects of `TBord`. -/
lemma eq_of_isIso (f g : X ⟶ Y) [IsIso f] [IsIso g] : f = g :=
  hom_ext (f.isBordism.eq_of_isInvertible g.isBordism ((isIso_iff_isInvertible f).1 ‹_›)
    ((isIso_iff_isInvertible g).1 ‹_›))

/-- The only automorphism of an object of `TBord` is the identity. -/
lemma eq_id_of_isIso (f : X ⟶ X) [IsIso f] : f = 𝟙 X :=
  eq_of_isIso f (𝟙 X)

end TBord

end TauCeti
