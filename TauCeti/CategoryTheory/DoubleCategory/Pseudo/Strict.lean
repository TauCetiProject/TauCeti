/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import TauCeti.CategoryTheory.DoubleCategory.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.CommutativeSquares
public import TauCeti.CategoryTheory.DoubleCategory.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Iso

/-!
# Strict pseudo double categories and strict double categories

A pseudo double category is *strict* (`TauCeti.PseudoDoubleCategory.Strict`) when loose identities
and loose composition satisfy strict unitality and associativity and the unitors and associator are
equality morphisms in the globular hom-categories. This matches `CategoryTheory.Bicategory.Strict`
on `TauCeti.LooseBicat D`, and we establish the equivalence `strict_iff_looseBicat_strict`.

Every strict double category `S` in the sense of `TauCeti.StrictDoubleCategory` (with its vertical
edge category designated tight and its horizontal edge category designated loose; use `S.transpose`
to designate the horizontal edges tight) induces a strict pseudo double category
`TauCeti.OfStrictDouble S`, and conversely every strict pseudo double category `D` gives a
`TauCeti.StrictDoubleCategory` (`TauCeti.PseudoDoubleCategory.Strict.toStrictDoubleCategory D`).
Both round trips are constructed:
* `TauCeti.OfStrictDouble.strictDoubleIso`: a strict double isomorphism between `S` and the strict
  double category associated to `OfStrictDouble S`.
* Mutually inverse strict pseudofunctors between `LooseBicat D` and `LooseBicat (OfStrictDouble S)`,
  and between `LooseBicat (OfStrictDouble S)` and `S.HorizontalBicategory`.

Finally, for the double category of commutative squares `TauCeti.CommSqDbl C` of a category `C`,
every cell type is a subsingleton, `LooseBicat (CommSqDbl C)` is locally discrete, and mutually
inverse strict pseudofunctors identify `LooseBicat (CommSqDbl C)` with `LocallyDiscrete C`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2.
* M. Grandis and R. Paré, *Limits in double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **40** (1999), no. 3, 162–220, §1.
* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; arXiv:2506.23651.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Loose-boundary cell transport -/

section CellCastLoose

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]
  {a b c d : D} {m m' m'' : Loose a b} {n n' n'' : Loose c d} {f : a ⟶ c} {g : b ⟶ d}

/-- Transport a cell along equalities of its top and bottom loose boundaries. -/
def _root_.TauCeti.PseudoDoubleCategoryStruct.Cell.castLoose
    (α : Cell m n f g) (hm : m = m') (hn : n = n') : Cell m' n' f g := by
  subst hm hn
  exact α

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Cell.castLoose_rfl (α : Cell m n f g) :
    α.castLoose rfl rfl = α :=
  (rfl)

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Cell.castLoose_castLoose
    (α : Cell m n f g) (hm : m = m') (hn : n = n') (hm' : m' = m'') (hn' : n' = n'') :
    (α.castLoose hm hn).castLoose hm' hn' = α.castLoose (hm.trans hm') (hn.trans hn') := by
  subst hm hn hm' hn'
  rfl

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Cell.castLoose_inj
    (hm : m = m') (hn : n = n') {α β : Cell m n f g} :
    α.castLoose hm hn = β.castLoose hm hn ↔ α = β := by
  subst hm hn
  rfl

theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Cell.castLoose_heq
    (α : Cell m n f g) (hm : m = m') (hn : n = n') : α.castLoose hm hn ≍ α := by
  subst hm hn
  rfl

/-- Move loose-boundary transport across an equality using the symmetric boundary equalities. -/
theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Cell.castLoose_eq_iff
    (α : Cell m n f g) (β : Cell m' n' f g) (hm : m = m') (hn : n = n') :
    α.castLoose hm hn = β ↔ α = β.castLoose hm.symm hn.symm := by
  subst hm hn
  rfl

end CellCastLoose

theorem vcomp_eqToHom_eq_eqToHom_vcomp_iff {D : Type u} [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] {a b c d : D}
    {m m' : Loose a b} {n n' : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (hm : m = m') (hn : n = n') (α : Cell m n f g) (β : Cell m' n' f g) :
    vcomp α (eqToHom (C := LooseHom c d) hn) (Category.comp_id f) (Category.comp_id g) =
      vcomp (eqToHom (C := LooseHom a b) hm) β (Category.id_comp f) (Category.id_comp g) ↔
      α = β.castLoose hm.symm hn.symm := by
  subst hm hn
  simp [eqToHom_refl]

/-! ### Strict pseudo double categories -/

namespace PseudoDoubleCategory

/-- A pseudo double category is strict when loose composition is strictly unital and associative
and the left unitor, right unitor, and associator cells are `eqToHom` in the globular
hom-categories. -/
class Strict (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] : Prop where
  /-- Loose identities are strict left units for loose composition. -/
  looseId_comp : ∀ {a b : D} (m : Loose a b), looseId a ⊙ m = m := by cat_disch
  /-- Loose identities are strict right units for loose composition. -/
  looseComp_id : ∀ {a b : D} (m : Loose a b), m ⊙ looseId b = m := by cat_disch
  /-- Loose composition is strictly associative. -/
  looseComp_assoc : ∀ {a b c d : D} (m : Loose a b) (n : Loose b c) (p : Loose c d),
    (m ⊙ n) ⊙ p = m ⊙ (n ⊙ p) := by cat_disch
  /-- The left unitor is the equality morphism in `LooseHom`. -/
  leftUnitor_eqToHom : ∀ {a b : D} (m : Loose a b),
    leftUnitor m = eqToHom (C := LooseHom a b) (looseId_comp m) := by cat_disch
  /-- The right unitor is the equality morphism in `LooseHom`. -/
  rightUnitor_eqToHom : ∀ {a b : D} (m : Loose a b),
    rightUnitor m = eqToHom (C := LooseHom a b) (looseComp_id m) := by cat_disch
  /-- The associator is the equality morphism in `LooseHom`. -/
  associator_eqToHom : ∀ {a b c d : D} (m : Loose a b) (n : Loose b c) (p : Loose c d),
    associator m n p = eqToHom (C := LooseHom a d) (looseComp_assoc m n p) := by cat_disch

section StrictLemmas

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
  [PseudoDoubleCategory.Strict D]

theorem leftUnitorIso_toIso_eq_eqToIso {a b : D} (m : Loose a b) :
    (leftUnitorIso m).toIso = eqToIso (C := LooseHom a b) (Strict.looseId_comp m) :=
  Iso.ext (by simp [Strict.leftUnitor_eqToHom])

theorem rightUnitorIso_toIso_eq_eqToIso {a b : D} (m : Loose a b) :
    (rightUnitorIso m).toIso = eqToIso (C := LooseHom a b) (Strict.looseComp_id m) :=
  Iso.ext (by simp [Strict.rightUnitor_eqToHom])

theorem associatorIso_toIso_eq_eqToIso {a b c d : D}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    (associatorIso m n p).toIso = eqToIso (C := LooseHom a d) (Strict.looseComp_assoc m n p) :=
  Iso.ext (by simp [Strict.associator_eqToHom])

@[simp]
theorem leftUnitorInv_eqToHom {a b : D} (m : Loose a b) :
    leftUnitorInv m = eqToHom (C := LooseHom a b) (Strict.looseId_comp m).symm := by
  simpa using congrArg Iso.inv (leftUnitorIso_toIso_eq_eqToIso m)

@[simp]
theorem rightUnitorInv_eqToHom {a b : D} (m : Loose a b) :
    rightUnitorInv m = eqToHom (C := LooseHom a b) (Strict.looseComp_id m).symm := by
  simpa using congrArg Iso.inv (rightUnitorIso_toIso_eq_eqToIso m)

@[simp]
theorem associatorInv_eqToHom {a b c d : D} (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    associatorInv m n p = eqToHom (C := LooseHom a d) (Strict.looseComp_assoc m n p).symm := by
  simpa using congrArg Iso.inv (associatorIso_toIso_eq_eqToIso m n p)

end StrictLemmas

end PseudoDoubleCategory

section LooseBicatStrict

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The loose bicategory of a strict pseudo double category is strict. -/
instance LooseBicat.strict [PseudoDoubleCategory.Strict D] :
    Bicategory.Strict (LooseBicat D) where
  id_comp m := PseudoDoubleCategory.Strict.looseId_comp m
  comp_id m := PseudoDoubleCategory.Strict.looseComp_id m
  assoc m n p := PseudoDoubleCategory.Strict.looseComp_assoc m n p
  leftUnitor_eqToIso m := PseudoDoubleCategory.leftUnitorIso_toIso_eq_eqToIso m
  rightUnitor_eqToIso m := PseudoDoubleCategory.rightUnitorIso_toIso_eq_eqToIso m
  associator_eqToIso m n p := PseudoDoubleCategory.associatorIso_toIso_eq_eqToIso m n p

/-- A pseudo double category whose loose bicategory is strict is itself strict. -/
theorem PseudoDoubleCategory.Strict.of_looseBicat [Bicategory.Strict (LooseBicat D)] :
    PseudoDoubleCategory.Strict D where
  looseId_comp {a b} m :=
    Bicategory.Strict.id_comp (a := (⟨a⟩ : LooseBicat D)) (b := (⟨b⟩ : LooseBicat D)) m
  looseComp_id {a b} m :=
    Bicategory.Strict.comp_id (a := (⟨a⟩ : LooseBicat D)) (b := (⟨b⟩ : LooseBicat D)) m
  looseComp_assoc {a b c d} m n p :=
    Bicategory.Strict.assoc (a := (⟨a⟩ : LooseBicat D)) (b := (⟨b⟩ : LooseBicat D))
      (c := (⟨c⟩ : LooseBicat D)) (d := (⟨d⟩ : LooseBicat D)) m n p
  leftUnitor_eqToHom {a b} m := by
    simpa using congrArg Iso.hom
      (Bicategory.Strict.leftUnitor_eqToIso
        (a := (⟨a⟩ : LooseBicat D)) (b := (⟨b⟩ : LooseBicat D)) m)
  rightUnitor_eqToHom {a b} m := by
    simpa using congrArg Iso.hom
      (Bicategory.Strict.rightUnitor_eqToIso
        (a := (⟨a⟩ : LooseBicat D)) (b := (⟨b⟩ : LooseBicat D)) m)
  associator_eqToHom {a b c d} m n p := by
    simpa using congrArg Iso.hom
      (Bicategory.Strict.associator_eqToIso (a := (⟨a⟩ : LooseBicat D)) (b := (⟨b⟩ : LooseBicat D))
        (c := (⟨c⟩ : LooseBicat D)) (d := (⟨d⟩ : LooseBicat D)) m n p)

/-- A pseudo double category is strict iff its loose bicategory is strict. -/
theorem PseudoDoubleCategory.strict_iff_looseBicat_strict :
    PseudoDoubleCategory.Strict D ↔ Bicategory.Strict (LooseBicat D) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ PseudoDoubleCategory.Strict.of_looseBicat⟩

end LooseBicatStrict

/-! ### From a strict pseudo double category to a strict double category -/

namespace PseudoDoubleCategory.Strict

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
  [PseudoDoubleCategory.Strict D]

/-- The loose arrow category on `D` for a strict pseudo double category. This is a `def` rather
than an instance so it does not compete with the tight `Category` instance on `D`.
Exposed so `Edge (looseCategory D) a b` computes directly to `Loose a b`. -/
@[expose, implicit_reducible]
def looseCategory : Category.{w} D where
  Hom := Loose
  id := looseId
  comp := looseComp
  id_comp := looseId_comp
  comp_id := looseComp_id
  assoc := looseComp_assoc

/-- The `DoubleCategoryStruct` associated to a strict pseudo double category `D`, with
horizontal edges `looseCategory D` and vertical edges the tight category `D`. -/
@[expose]
def toStrictDoubleStruct :
    DoubleCategoryStruct.{x} D (looseCategory D) (inferInstance : Category.{v} D) where
  Cell p q l r := Cell p q l r
  hId := unitCell
  vId := cellId
  hComp := hcomp
  vComp α β := vcomp α β rfl rfl

/-- The `StrictDoubleCategory` associated to a strict pseudo double category `D`, with
horizontal edges `looseCategory D` and vertical edges the tight category `D`.
Exposed so its cells and operations compute directly to those of `D`. -/
@[expose]
def toStrictDoubleCategory :
    StrictDoubleCategory.{x} D (looseCategory D) (inferInstance : Category.{v} D) where
  toDoubleCategoryStruct := toStrictDoubleStruct D
  hId_hComp {a b c d p q l r} α := by
    refine (DoubleCategoryStruct.Cell.eq_cast_iff_heq (D := toStrictDoubleStruct D)
      _ _ _ _ _ _).2 ?_
    have h := PseudoDoubleCategory.leftUnitor_naturality α
    rw [leftUnitor_eqToHom (D := D) p, leftUnitor_eqToHom (D := D) q] at h
    exact (heq_of_eq ((vcomp_eqToHom_eq_eqToHom_vcomp_iff _ _ _ _).1 h)).trans
      (Cell.castLoose_heq _ _ _)
  hComp_hId {a b c d p q l r} α := by
    refine (DoubleCategoryStruct.Cell.eq_cast_iff_heq (D := toStrictDoubleStruct D)
      _ _ _ _ _ _).2 ?_
    have h := PseudoDoubleCategory.rightUnitor_naturality α
    rw [rightUnitor_eqToHom (D := D) p, rightUnitor_eqToHom (D := D) q] at h
    exact (heq_of_eq ((vcomp_eqToHom_eq_eqToHom_vcomp_iff _ _ _ _).1 h)).trans
      (Cell.castLoose_heq _ _ _)
  vId_vComp {a b c d p q l r} α :=
    (DoubleCategoryStruct.Cell.eq_cast_iff_heq (D := toStrictDoubleStruct D) _ _ _ _ _ _).2
      ((PseudoDoubleCategory.vcomp_heq_vcomp (cellId p) α rfl rfl
        (Category.id_comp l) (Category.id_comp r)).trans
        (heq_of_eq (PseudoDoubleCategory.id_vcomp α)))
  vComp_vId {a b c d p q l r} α :=
    (DoubleCategoryStruct.Cell.eq_cast_iff_heq (D := toStrictDoubleStruct D) _ _ _ _ _ _).2
      ((PseudoDoubleCategory.vcomp_heq_vcomp α (cellId q) rfl rfl
        (Category.comp_id l) (Category.comp_id r)).trans
        (heq_of_eq (PseudoDoubleCategory.vcomp_id α)))
  hComp_assoc {a b c d e f g k p q r p' q' r' l m n t} α β γ := by
    refine (DoubleCategoryStruct.Cell.eq_cast_iff_heq (D := toStrictDoubleStruct D)
      _ _ _ _ _ _).2 ?_
    have h := PseudoDoubleCategory.associator_naturality α β γ
    rw [associator_eqToHom (D := D) p q r, associator_eqToHom (D := D) p' q' r'] at h
    exact (heq_of_eq ((vcomp_eqToHom_eq_eqToHom_vcomp_iff _ _ _ _).1 h)).trans
      (Cell.castLoose_heq _ _ _)
  vComp_assoc {a b c d e f g k p q r t l m n l' m' n'} α β γ :=
    (DoubleCategoryStruct.Cell.eq_cast_iff_heq (D := toStrictDoubleStruct D) _ _ _ _ _ _).2
      ((heq_of_eq (PseudoDoubleCategory.vcomp_assoc α β γ rfl rfl rfl rfl
        rfl rfl (Category.assoc l m n).symm (Category.assoc l' m' n').symm)).trans
        (PseudoDoubleCategory.vcomp_heq_vcomp α (vcomp β γ rfl rfl)
          (Category.assoc l m n).symm (Category.assoc l' m' n').symm rfl rfl))
  interchange α β γ δ := (PseudoDoubleCategory.interchange α γ β δ rfl rfl rfl).symm
  hId_comp f g := (PseudoDoubleCategory.unitCell_comp f g rfl).symm
  vId_comp f g := (PseudoDoubleCategory.hcomp_cellId f g).symm
  hId_id a := PseudoDoubleCategory.unitCell_id a

@[simp]
theorem toStrictDoubleCategory_Cell {a b c d : D}
    (p : Loose a b) (q : Loose c d) (l : a ⟶ c) (r : b ⟶ d) :
    (toStrictDoubleCategory D).Cell p q l r = Cell p q l r :=
  (rfl)

@[simp]
theorem toStrictDoubleCategory_hId {a b : D} (f : a ⟶ b) :
    (toStrictDoubleCategory D).hId f = unitCell f :=
  (rfl)

@[simp]
theorem toStrictDoubleCategory_vId {a b : D} (f : Loose a b) :
    (toStrictDoubleCategory D).vId f = cellId f :=
  (rfl)

@[simp]
theorem toStrictDoubleCategory_hComp {a b c d e f : D}
    {p : Loose a b} {q : Loose b c} {r : Loose d e} {t : Loose e f}
    {l : a ⟶ d} {m : b ⟶ e} {n : c ⟶ f} (α : Cell p r l m) (β : Cell q t m n) :
    (toStrictDoubleCategory D).hComp α β = hcomp α β :=
  (rfl)

@[simp]
theorem toStrictDoubleCategory_vComp {a b c d e f : D}
    {p : Loose a b} {q : Loose c d} {r : Loose e f}
    {l : a ⟶ c} {m : b ⟶ d} {n : c ⟶ e} {t : d ⟶ f}
    (α : Cell p q l m) (β : Cell q r n t) :
    (toStrictDoubleCategory D).vComp α β = vcomp α β rfl rfl :=
  (rfl)

end PseudoDoubleCategory.Strict

/-! ### From a strict double category to a strict pseudo double category -/

/-- Wrap the object type of a `StrictDoubleCategory` to equip it with a `PseudoDoubleCategory`
instance whose tight arrows are the vertical edges and whose loose arrows are the horizontal
edges. Apply this to `S.transpose` to designate the horizontal edges as tight instead. -/
@[ext]
structure OfStrictDouble {O : Type u} {H : Category.{w} O} {V : Category.{v} O}
    (S : StrictDoubleCategory.{x} O H V) where
  /-- The underlying object of the strict double category. -/
  obj : O

namespace OfStrictDouble

open StrictDoubleCategory DoubleCategoryStruct

section Category

variable {O : Type u} {H : Category.{w} O} {V : Category.{v} O}
  (S : StrictDoubleCategory.{x} O H V)

instance instCategory : Category.{v} (OfStrictDouble S) where
  Hom a b := Edge V a.obj b.obj
  id a := edgeId V a.obj
  comp f g := edgeComp V f g
  id_comp := Category.id_comp (self := V)
  comp_id := Category.comp_id (self := V)
  assoc := Category.assoc (self := V)

@[simp]
theorem id_def (a : OfStrictDouble S) : (𝟙 a : a ⟶ a) = edgeId V a.obj :=
  (rfl)

@[simp]
theorem comp_def {a b c : OfStrictDouble S} (f : a ⟶ b) (g : b ⟶ c) :
    f ≫ g = edgeComp V f g :=
  (rfl)

end Category

section PseudoDoubleCategory

variable {O : Type u} {H : Category.{w} O} {V : Category.{v} O}
  (S : StrictDoubleCategory.{x} O H V)

/-- Vertical identity cell transported along an equality of horizontal edges. -/
@[expose]
def vIdCast {a b : O} {p q : Edge H a b} (h : p = q) :
    S.Cell p q (edgeId V a) (edgeId V b) :=
  (S.vId q).cast h.symm rfl rfl rfl

private theorem vIdCast_rfl {a b : O} (p : Edge H a b) :
    vIdCast S (rfl : p = p) = S.vId p :=
  rfl

private theorem vComp_vIdCast_vIdCast {a b : O} {p q r : Edge H a b}
    (h₁ : p = q) (h₂ : q = r)
    (hl : edgeComp V (edgeId V a) (edgeId V a) = edgeId V a)
    (hr : edgeComp V (edgeId V b) (edgeId V b) = edgeId V b) :
    (S.vComp (vIdCast S h₁) (vIdCast S h₂)).cast rfl rfl hl hr = vIdCast S (h₁.trans h₂) := by
  subst h₁ h₂
  simp [vIdCast]

private theorem vComp_cast_vIdCast {a b c d : O} {p p' : Edge H a b} {q q' q'' : Edge H c d}
    {l : Edge V a c} {r : Edge V b d}
    (α : S.Cell p q l r) (hp : p = p') (hq : q = q') (hq' : q' = q'')
    (hl : edgeComp V l (edgeId V c) = l) (hr : edgeComp V r (edgeId V d) = r) :
    (S.vComp (α.cast hp hq rfl rfl) (vIdCast S hq')).cast rfl rfl hl hr =
      α.cast hp (hq.trans hq') rfl rfl := by
  subst hp hq hq'
  simp [vIdCast]

private theorem vIdCast_vComp {a b c d : O} {p p' : Edge H a b} {q : Edge H c d}
    {l : Edge V a c} {r : Edge V b d} (h : p' = p) (α : S.Cell p q l r)
    (hl : edgeComp V (edgeId V a) l = l) (hr : edgeComp V (edgeId V b) r = r) :
    (S.vComp (vIdCast S h) α).cast rfl rfl hl hr = α.cast h.symm rfl rfl rfl := by
  subst h
  simp [vIdCast]

private theorem hComp_vIdCast_left {a b c : O} {p p' : Edge H a b} (h : p = p') (q : Edge H b c) :
    S.hComp (vIdCast S h) (S.vId q) =
      vIdCast S (congrArg (fun x ↦ edgeComp H x q) h) := by
  subst h
  simp [vIdCast, ← S.vId_comp]

private theorem hComp_vIdCast_right {a b c : O} (p : Edge H a b) {q q' : Edge H b c} (h : q = q') :
    S.hComp (S.vId p) (vIdCast S h) =
      vIdCast S (congrArg (edgeComp H p) h) := by
  subst h
  simp [vIdCast, ← S.vId_comp]

private theorem ofStrict_vcomp_assoc {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : OfStrictDouble S}
    {m₀ : Edge H a₀.obj b₀.obj} {m₁ : Edge H a₁.obj b₁.obj}
    {m₂ : Edge H a₂.obj b₂.obj} {m₃ : Edge H a₃.obj b₃.obj}
    {f₁ : a₀ ⟶ a₁} {g₁ : b₀ ⟶ b₁} {f₂ : a₁ ⟶ a₂} {g₂ : b₁ ⟶ b₂}
    {f₃ : a₂ ⟶ a₃} {g₃ : b₂ ⟶ b₃} {f₁₂ : a₀ ⟶ a₂} {g₁₂ : b₀ ⟶ b₂}
    {f₂₃ : a₁ ⟶ a₃} {g₂₃ : b₁ ⟶ b₃} {f₁₂₃ : a₀ ⟶ a₃} {g₁₂₃ : b₀ ⟶ b₃}
    (α : S.Cell m₀ m₁ f₁ g₁) (β : S.Cell m₁ m₂ f₂ g₂) (γ : S.Cell m₂ m₃ f₃ g₃)
    (hf₁₂ : f₁ ≫ f₂ = f₁₂) (hg₁₂ : g₁ ≫ g₂ = g₁₂) (hf₂₃ : f₂ ≫ f₃ = f₂₃) (hg₂₃ : g₂ ≫ g₃ = g₂₃)
    (hf : f₁₂ ≫ f₃ = f₁₂₃) (hg : g₁₂ ≫ g₃ = g₁₂₃)
    (hf' : f₁ ≫ f₂₃ = f₁₂₃) (hg' : g₁ ≫ g₂₃ = g₁₂₃) :
    ((S.vComp ((S.vComp α β).cast rfl rfl hf₁₂ hg₁₂) γ).cast rfl rfl hf hg) =
      (S.vComp α ((S.vComp β γ).cast rfl rfl hf₂₃ hg₂₃)).cast rfl rfl hf' hg' := by
  subst hf₁₂ hg₁₂ hf₂₃ hg₂₃
  simp [S.vComp_assoc]

private theorem ofStrict_leftUnitor_naturality {a b c d : OfStrictDouble S}
    {m : Edge H a.obj b.obj} {n : Edge H c.obj d.obj} {f : a ⟶ c} {g : b ⟶ d}
    (α : S.Cell m n f g) :
    (S.vComp (S.hComp (S.hId f) α) (vIdCast S (Category.id_comp (self := H) n))).cast rfl rfl
        (Category.comp_id f) (Category.comp_id g) =
      (S.vComp (vIdCast S (Category.id_comp (self := H) m)) α).cast rfl rfl
        (Category.id_comp f) (Category.id_comp g) := by
  rw [S.hId_hComp, vComp_cast_vIdCast, vIdCast_vComp]

private theorem ofStrict_rightUnitor_naturality {a b c d : OfStrictDouble S}
    {m : Edge H a.obj b.obj} {n : Edge H c.obj d.obj} {f : a ⟶ c} {g : b ⟶ d}
    (α : S.Cell m n f g) :
    (S.vComp (S.hComp α (S.hId g)) (vIdCast S (Category.comp_id (self := H) n))).cast rfl rfl
        (Category.comp_id f) (Category.comp_id g) =
      (S.vComp (vIdCast S (Category.comp_id (self := H) m)) α).cast rfl rfl
        (Category.id_comp f) (Category.id_comp g) := by
  rw [S.hComp_hId, vComp_cast_vIdCast, vIdCast_vComp]

private theorem ofStrict_associator_naturality {a b c d a' b' c' d' : OfStrictDouble S}
    {m : Edge H a.obj b.obj} {m' : Edge H b.obj c.obj} {m'' : Edge H c.obj d.obj}
    {n : Edge H a'.obj b'.obj} {n' : Edge H b'.obj c'.obj} {n'' : Edge H c'.obj d'.obj}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {k : d ⟶ d'}
    (α : S.Cell m n f g) (β : S.Cell m' n' g h) (γ : S.Cell m'' n'' h k) :
    (S.vComp (S.hComp (S.hComp α β) γ) (vIdCast S (Category.assoc (self := H) n n' n''))).cast
        rfl rfl (Category.comp_id f) (Category.comp_id k) =
      (S.vComp (vIdCast S (Category.assoc (self := H) m m' m''))
        (S.hComp α (S.hComp β γ))).cast rfl rfl (Category.id_comp f) (Category.id_comp k) := by
  rw [S.hComp_assoc, vComp_cast_vIdCast, vIdCast_vComp]

private theorem ofStrict_pentagon {a b c d e : OfStrictDouble S}
    (m : Edge H a.obj b.obj) (n : Edge H b.obj c.obj)
    (p : Edge H c.obj d.obj) (q : Edge H d.obj e.obj) :
    (S.vComp
        ((S.vComp (S.hComp (vIdCast S (Category.assoc (self := H) m n p)) (S.vId q))
          (vIdCast S (Category.assoc (self := H) m (edgeComp H n p) q))).cast rfl rfl
            (Category.id_comp _) (Category.id_comp _))
        (S.hComp (S.vId m) (vIdCast S (Category.assoc (self := H) n p q)))).cast rfl rfl
        (Category.id_comp _) (Category.id_comp _) =
      (S.vComp (vIdCast S (Category.assoc (self := H) (edgeComp H m n) p q))
        (vIdCast S (Category.assoc (self := H) m n (edgeComp H p q)))).cast rfl rfl
        (Category.id_comp _) (Category.id_comp _) := by
  rw [hComp_vIdCast_left, hComp_vIdCast_right, vComp_vIdCast_vIdCast,
    vComp_vIdCast_vIdCast, vComp_vIdCast_vIdCast]

private theorem ofStrict_triangle {a b c : OfStrictDouble S}
    (m : Edge H a.obj b.obj) (n : Edge H b.obj c.obj) :
    (S.vComp (vIdCast S (Category.assoc (self := H) m (edgeId H b.obj) n))
      (S.hComp (S.vId m) (vIdCast S (Category.id_comp (self := H) n)))).cast rfl rfl
        (Category.id_comp _) (Category.id_comp _) =
      S.hComp (vIdCast S (Category.comp_id (self := H) m)) (S.vId n) := by
  rw [hComp_vIdCast_right, hComp_vIdCast_left, vComp_vIdCast_vIdCast]

private theorem ofStrict_id_vcomp {a b c d : OfStrictDouble S}
    {m : Edge H a.obj b.obj} {n : Edge H c.obj d.obj} {f : a ⟶ c} {g : b ⟶ d}
    (α : S.Cell m n f g) :
    (S.vComp (S.vId m) α).cast rfl rfl (Category.id_comp f) (Category.id_comp g) = α := by
  rw [S.vId_vComp, Cell.cast_cast, Cell.cast_rfl]

private theorem ofStrict_vcomp_id {a b c d : OfStrictDouble S}
    {m : Edge H a.obj b.obj} {n : Edge H c.obj d.obj} {f : a ⟶ c} {g : b ⟶ d}
    (α : S.Cell m n f g) :
    (S.vComp α (S.vId n)).cast rfl rfl (Category.comp_id f) (Category.comp_id g) = α := by
  rw [S.vComp_vId, Cell.cast_cast, Cell.cast_rfl]

instance instPseudoDoubleCategoryStruct :
    PseudoDoubleCategoryStruct.{u, v, w, x} (OfStrictDouble S) where
  Loose a b := Edge H a.obj b.obj
  Cell m n f g := S.Cell m n f g
  looseId a := edgeId H a.obj
  looseComp m n := edgeComp H m n
  cellId m := S.vId m
  vcomp α β hf hg := (S.vComp α β).cast rfl rfl hf hg
  unitCell f := S.hId f
  hcomp α β := S.hComp α β
  leftUnitor m := vIdCast S (Category.id_comp (self := H) m)
  leftUnitorInv m := vIdCast S (Category.id_comp (self := H) m).symm
  rightUnitor m := vIdCast S (Category.comp_id (self := H) m)
  rightUnitorInv m := vIdCast S (Category.comp_id (self := H) m).symm
  associator m n p := vIdCast S (Category.assoc (self := H) m n p)
  associatorInv m n p := vIdCast S (Category.assoc (self := H) m n p).symm

/-- A strict double category induces a pseudo double category on `OfStrictDouble S`, with
vertical edges as tight arrows and horizontal edges as loose arrows. -/
instance instPseudoDoubleCategory : PseudoDoubleCategory.{u, v, w, x} (OfStrictDouble S) where
  id_vcomp α := by exact ofStrict_id_vcomp S α
  vcomp_id α := by exact ofStrict_vcomp_id S α
  vcomp_assoc α β γ hf₁₂ hg₁₂ hf₂₃ hg₂₃ hf hg hf' hg' := by
    exact ofStrict_vcomp_assoc S α β γ hf₁₂ hg₁₂ hf₂₃ hg₂₃ hf hg hf' hg'
  unitCell_id a := by exact S.hId_id a.obj
  unitCell_comp f g h := by subst h; exact (S.hId_comp f g).symm
  hcomp_cellId m m' := by exact (S.vId_comp m m').symm
  interchange α α' β β' hf hg hh := by subst hf hg hh; simp [vcomp, hcomp, S.interchange]
  leftUnitor_vcomp_inv m := by exact (vComp_vIdCast_vIdCast S _ _ _ _).trans (vIdCast_rfl S _)
  leftUnitorInv_vcomp m := by exact (vComp_vIdCast_vIdCast S _ _ _ _).trans (vIdCast_rfl S _)
  rightUnitor_vcomp_inv m := by exact (vComp_vIdCast_vIdCast S _ _ _ _).trans (vIdCast_rfl S _)
  rightUnitorInv_vcomp m := by exact (vComp_vIdCast_vIdCast S _ _ _ _).trans (vIdCast_rfl S _)
  associator_vcomp_inv m n p := by exact (vComp_vIdCast_vIdCast S _ _ _ _).trans (vIdCast_rfl S _)
  associatorInv_vcomp m n p := by exact (vComp_vIdCast_vIdCast S _ _ _ _).trans (vIdCast_rfl S _)
  leftUnitor_naturality α := by exact ofStrict_leftUnitor_naturality S α
  rightUnitor_naturality α := by exact ofStrict_rightUnitor_naturality S α
  associator_naturality α β γ := by exact ofStrict_associator_naturality S α β γ
  pentagon m n p q := by exact ofStrict_pentagon S m n p q
  triangle m n := by exact ofStrict_triangle S m n

variable {S}

@[simp]
theorem looseId_def (a : OfStrictDouble S) : looseId a = edgeId H a.obj :=
  (rfl)

@[simp]
theorem looseComp_def {a b c : OfStrictDouble S}
    (m : Loose a b) (n : Loose b c) : m ⊙ n = edgeComp H m n :=
  (rfl)

@[simp]
theorem cellId_def {a b : OfStrictDouble S} (m : Loose a b) : cellId m = S.vId m :=
  (rfl)

@[simp]
theorem vcomp_def {a b c d e e' : OfStrictDouble S}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : Cell m n f g) (β : Cell n p f' g') (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    vcomp α β hf hg = (S.vComp α β).cast rfl rfl hf hg :=
  (rfl)

@[simp]
theorem unitCell_def {a c : OfStrictDouble S} (f : a ⟶ c) : unitCell f = S.hId f :=
  (rfl)

@[simp]
theorem hcomp_def {a b c a' b' c' : OfStrictDouble S}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h) : hcomp α β = S.hComp α β :=
  (rfl)

theorem vIdCast_eq_eqToHom {a b : OfStrictDouble S} {p q : Loose a b} (h : p = q) :
    vIdCast S h = eqToHom (C := LooseHom a b) h := by
  subst h
  simp [vIdCast, LooseHom.id_def]

/-- The pseudo double category associated to a strict double category is strict. -/
instance : PseudoDoubleCategory.Strict (OfStrictDouble S) where
  looseId_comp m := Category.id_comp (self := H) m
  looseComp_id m := Category.comp_id (self := H) m
  looseComp_assoc m n p := Category.assoc (self := H) m n p
  leftUnitor_eqToHom m := vIdCast_eq_eqToHom (Category.id_comp (self := H) m)
  rightUnitor_eqToHom m := vIdCast_eq_eqToHom (Category.comp_id (self := H) m)
  associator_eqToHom m n p := vIdCast_eq_eqToHom (Category.assoc (self := H) m n p)

end PseudoDoubleCategory

/-! ### Round-trip comparisons and horizontal bicategory -/

section RoundTrip

variable {O : Type u} {H : Category.{w} O} {V : Category.{v} O}
  (S : StrictDoubleCategory.{x} O H V)

/-- A strict double category `S` is strictly double-isomorphic to the strict double category
recovered from `OfStrictDouble S`. -/
@[expose]
def strictDoubleIso :
    StrictDoubleIso S (PseudoDoubleCategory.Strict.toStrictDoubleCategory (OfStrictDouble S)) where
  hom :=
    { obj := OfStrictDouble.mk
      hMap f := f
      hMap_id _ := rfl
      hMap_comp _ _ := rfl
      vMap f := f
      vMap_id _ := rfl
      vMap_comp _ _ := rfl
      map α := α
      map_hId _ := rfl
      map_vId _ := rfl
      map_hComp _ _ := rfl
      map_vComp _ _ := rfl }
  inv :=
    { obj := OfStrictDouble.obj
      hMap f := f
      hMap_id _ := rfl
      hMap_comp _ _ := rfl
      vMap f := f
      vMap_id _ := rfl
      vMap_comp _ _ := rfl
      map α := α
      map_hId _ := rfl
      map_vId _ := rfl
      map_hComp _ _ := rfl
      map_vComp _ _ := rfl }
  hom_inv_id := StrictDoubleFunctor.hext (fun _ ↦ rfl) (fun _ ↦ .rfl) (fun _ ↦ .rfl)
    (fun _ ↦ .rfl)
  inv_hom_id := StrictDoubleFunctor.hext (fun _ ↦ rfl) (fun _ ↦ .rfl) (fun _ ↦ .rfl)
    (fun _ ↦ .rfl)

@[simp]
theorem strictDoubleIso_hom_obj (a : O) : (strictDoubleIso S).hom.obj a = ⟨a⟩ :=
  (rfl)

@[simp]
theorem strictDoubleIso_inv_obj (a : OfStrictDouble S) : (strictDoubleIso S).inv.obj a = a.obj :=
  (rfl)

/-- The identity equivalence between `LooseBicat (OfStrictDouble S)` and the horizontal globular
bicategory `S.HorizontalBicategory`, in the forward direction. -/
@[expose]
def toHorizontalBicategory :
    StrictPseudofunctor (LooseBicat (OfStrictDouble S)) S.HorizontalBicategory :=
  StrictPseudofunctor.mk'' {
    obj a := ⟨a.obj.obj⟩
    map m := ⟨m⟩
    map₂ α := ⟨α⟩
    map₂_id {a b} m := StrictDoubleCategory.HorizontalGlobular.hom_ext
      (((LooseHom.id_def (a := a.obj) (b := b.obj) m).trans (cellId_def m)).trans
        (StrictDoubleCategory.HorizontalGlobular.id_cell (D := S) ⟨m⟩).symm)
    map₂_comp {a b} {m n p} α β := StrictDoubleCategory.HorizontalGlobular.hom_ext
      ((LooseHom.comp_def (a := a.obj) (b := b.obj) α β).trans
        (StrictDoubleCategory.HorizontalGlobular.comp_cell
          (⟨α⟩ : (⟨m⟩ : S.HorizontalGlobular _ _) ⟶ ⟨n⟩)
          (⟨β⟩ : (⟨n⟩ : S.HorizontalGlobular _ _) ⟶ ⟨p⟩)).symm)
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left _ _ _ _ := by
      apply StrictDoubleCategory.HorizontalGlobular.hom_ext
      simp [LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def]
    map₂_whisker_right _ _ := by
      apply StrictDoubleCategory.HorizontalGlobular.hom_ext
      simp [LooseBicat.whiskerRight_def, Globular.whiskerRight_def] }

/-- The identity equivalence between `S.HorizontalBicategory` and `LooseBicat (OfStrictDouble S)`,
in the reverse direction. -/
@[expose]
def ofHorizontalBicategory :
    StrictPseudofunctor S.HorizontalBicategory (LooseBicat (OfStrictDouble S)) :=
  StrictPseudofunctor.mk'' {
    obj a := ⟨⟨a.obj⟩⟩
    map m := m.edge
    map₂ α := α.cell
    map₂_id {a b} m := (StrictDoubleCategory.HorizontalGlobular.id_cell m).trans
      (LooseHom.id_def (a := (⟨a.obj⟩ : OfStrictDouble S)) (b := ⟨b.obj⟩) m.edge).symm
    map₂_comp {a b} {m n p} α β := (StrictDoubleCategory.HorizontalGlobular.comp_cell α β).trans
      (LooseHom.comp_def (a := (⟨a.obj⟩ : OfStrictDouble S)) (b := ⟨b.obj⟩) α.cell β.cell).symm
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left _ _ _ _ := by
      simp [LooseBicat.whiskerLeft_def, Globular.whiskerLeft_def]
    map₂_whisker_right _ _ := by
      simp [LooseBicat.whiskerRight_def, Globular.whiskerRight_def] }

@[simp]
theorem toHorizontalBicategory_obj (a : LooseBicat (OfStrictDouble S)) :
    (toHorizontalBicategory S).obj a = ⟨a.obj.obj⟩ :=
  (rfl)

@[simp]
theorem toHorizontalBicategory_map {a b : LooseBicat (OfStrictDouble S)} (m : a ⟶ b) :
    (toHorizontalBicategory S).map m = ⟨m⟩ :=
  (rfl)

@[simp]
theorem toHorizontalBicategory_map₂ {a b : LooseBicat (OfStrictDouble S)}
    {m n : a ⟶ b} (α : m ⟶ n) :
    (toHorizontalBicategory S).map₂ α = ⟨α⟩ :=
  (rfl)

@[simp]
theorem ofHorizontalBicategory_obj (a : S.HorizontalBicategory) :
    (ofHorizontalBicategory S).obj a = ⟨⟨a.obj⟩⟩ :=
  (rfl)

@[simp]
theorem ofHorizontalBicategory_map {a b : S.HorizontalBicategory} (m : a ⟶ b) :
    (ofHorizontalBicategory S).map m = m.edge :=
  (rfl)

@[simp]
theorem ofHorizontalBicategory_map₂ {a b : S.HorizontalBicategory} {m n : a ⟶ b} (α : m ⟶ n) :
    (ofHorizontalBicategory S).map₂ α = α.cell :=
  (rfl)

@[simp]
theorem toHorizontalBicategory_comp_ofHorizontalBicategory :
    (toHorizontalBicategory S).comp (ofHorizontalBicategory S) = StrictPseudofunctor.id _ :=
  StrictPseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ .rfl) (fun _ ↦ by simp; rfl)

@[simp]
theorem ofHorizontalBicategory_comp_toHorizontalBicategory :
    (ofHorizontalBicategory S).comp (toHorizontalBicategory S) = StrictPseudofunctor.id _ :=
  StrictPseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ .rfl) (fun α ↦ by cases α; simp; rfl)

end RoundTrip

end OfStrictDouble

section DoubleRoundTrip

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
  [PseudoDoubleCategory.Strict D]

/-- The tight-category isomorphism from `D` to `OfStrictDouble (toStrictDoubleCategory D)`. -/
@[expose]
def PseudoDoubleCategory.Strict.toOfStrictDoubleFunctor :
    D ⥤ OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D) where
  obj := OfStrictDouble.mk
  map f := f

/-- The inverse tight-category isomorphism from `OfStrictDouble (toStrictDoubleCategory D)` to
`D`. -/
@[expose]
def PseudoDoubleCategory.Strict.ofStrictDoubleFunctor :
    OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D) ⥤ D where
  obj := OfStrictDouble.obj
  map f := f

@[simp]
theorem PseudoDoubleCategory.Strict.toOfStrictDoubleFunctor_obj (a : D) :
    (PseudoDoubleCategory.Strict.toOfStrictDoubleFunctor D).obj a = ⟨a⟩ :=
  rfl

@[simp]
theorem PseudoDoubleCategory.Strict.toOfStrictDoubleFunctor_map {a b : D} (f : a ⟶ b) :
    (PseudoDoubleCategory.Strict.toOfStrictDoubleFunctor D).map f = f :=
  rfl

@[simp]
theorem PseudoDoubleCategory.Strict.ofStrictDoubleFunctor_obj
    (a : OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)) :
    (PseudoDoubleCategory.Strict.ofStrictDoubleFunctor D).obj a = a.obj :=
  rfl

@[simp]
theorem PseudoDoubleCategory.Strict.ofStrictDoubleFunctor_map
    {a b : OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)} (f : a ⟶ b) :
    (PseudoDoubleCategory.Strict.ofStrictDoubleFunctor D).map f = f :=
  rfl

@[simp]
theorem PseudoDoubleCategory.Strict.toOfStrictDoubleFunctor_comp_ofStrictDoubleFunctor :
    PseudoDoubleCategory.Strict.toOfStrictDoubleFunctor D ⋙
      PseudoDoubleCategory.Strict.ofStrictDoubleFunctor D = 𝟭 D :=
  rfl

@[simp]
theorem PseudoDoubleCategory.Strict.ofStrictDoubleFunctor_comp_toOfStrictDoubleFunctor :
    PseudoDoubleCategory.Strict.ofStrictDoubleFunctor D ⋙
      PseudoDoubleCategory.Strict.toOfStrictDoubleFunctor D =
      𝟭 (OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)) :=
  rfl

variable {D}

private theorem vIdCast_toStrict_eq_eqToHom {a b : D} {p q : Loose a b} (h : p = q) :
    OfStrictDouble.vIdCast (PseudoDoubleCategory.Strict.toStrictDoubleCategory D) h =
      eqToHom (C := LooseHom a b) h := by
  subst h
  simp only [OfStrictDouble.vIdCast, PseudoDoubleCategory.Strict.toStrictDoubleCategory_vId]
  exact (DoubleCategoryStruct.Cell.cast_rfl _).trans (LooseHom.id_def p).symm

@[simp]
theorem PseudoDoubleCategory.Strict.ofStrictDouble_cellId
    {a b : OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)} (m : Loose a b) :
    cellId m = cellId (D := D) m :=
  rfl

@[simp]
theorem PseudoDoubleCategory.Strict.ofStrictDouble_unitCell
    {a c : OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)} (f : a ⟶ c) :
    unitCell f = unitCell (D := D) f :=
  rfl

@[simp]
theorem PseudoDoubleCategory.Strict.ofStrictDouble_hcomp
    {a b c a' b' c' : OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h) :
    hcomp α β = hcomp (D := D) α β :=
  rfl

theorem PseudoDoubleCategory.Strict.ofStrictDouble_vcomp
    {a b c d e e' : OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : Cell m n f g) (β : Cell n p f' g') (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    vcomp α β hf hg = vcomp (D := D) α β hf hg := by
  subst hf hg
  have h₁ : vcomp α β rfl rfl = (PseudoDoubleCategory.Strict.toStrictDoubleCategory D).vComp α β :=
    (OfStrictDouble.vcomp_def α β rfl rfl).trans (DoubleCategoryStruct.Cell.cast_rfl _)
  exact h₁.trans (PseudoDoubleCategory.Strict.toStrictDoubleCategory_vComp D α β)

@[simp]
theorem PseudoDoubleCategory.Strict.ofStrictDouble_whiskerLeft
    {a b c : OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)}
    (m : Loose a b) {n n' : Loose b c} (α : Globular n n') :
    Globular.whiskerLeft m α =
      Globular.whiskerLeft (D := D) (m : Loose a.obj b.obj) (α : Globular (D := D) n n') :=
  (Globular.whiskerLeft_def m α).trans
    ((OfStrictDouble.hcomp_def (cellId m) α).trans
      ((congrArg (fun x ↦ (PseudoDoubleCategory.Strict.toStrictDoubleCategory D).hComp x α)
        (OfStrictDouble.cellId_def m)).trans
        ((PseudoDoubleCategory.Strict.toStrictDoubleCategory_hComp D (cellId (D := D) m) α).trans
          (Globular.whiskerLeft_def (D := D) (m : Loose a.obj b.obj) α).symm)))

@[simp]
theorem PseudoDoubleCategory.Strict.ofStrictDouble_whiskerRight
    {a b c : OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)}
    {m m' : Loose a b} (α : Globular m m') (n : Loose b c) :
    Globular.whiskerRight α n =
      Globular.whiskerRight (D := D) (α : Globular (D := D) m m') (n : Loose b.obj c.obj) :=
  (Globular.whiskerRight_def α n).trans
    ((OfStrictDouble.hcomp_def α (cellId n)).trans
      ((congrArg (fun x ↦ (PseudoDoubleCategory.Strict.toStrictDoubleCategory D).hComp α x)
        (OfStrictDouble.cellId_def n)).trans
        ((PseudoDoubleCategory.Strict.toStrictDoubleCategory_hComp D α (cellId (D := D) n)).trans
          (Globular.whiskerRight_def (D := D) α (n : Loose b.obj c.obj)).symm)))

@[simp]
theorem PseudoDoubleCategory.Strict.ofStrictDouble_leftUnitor
    {a b : OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)} (m : Loose a b) :
    leftUnitor m = leftUnitor (D := D) m :=
  (vIdCast_toStrict_eq_eqToHom (D := D) _).trans
    (PseudoDoubleCategory.Strict.leftUnitor_eqToHom (D := D) m).symm

theorem PseudoDoubleCategory.Strict.ofStrictDouble_leftUnitorInv
    {a b : OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)} (m : Loose a b) :
    leftUnitorInv m = leftUnitorInv (D := D) m :=
  (vIdCast_toStrict_eq_eqToHom (D := D) _).trans
    (PseudoDoubleCategory.leftUnitorInv_eqToHom (D := D) m).symm

@[simp]
theorem PseudoDoubleCategory.Strict.ofStrictDouble_rightUnitor
    {a b : OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)} (m : Loose a b) :
    rightUnitor m = rightUnitor (D := D) m :=
  (vIdCast_toStrict_eq_eqToHom (D := D) _).trans
    (PseudoDoubleCategory.Strict.rightUnitor_eqToHom (D := D) m).symm

theorem PseudoDoubleCategory.Strict.ofStrictDouble_rightUnitorInv
    {a b : OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)} (m : Loose a b) :
    rightUnitorInv m = rightUnitorInv (D := D) m :=
  (vIdCast_toStrict_eq_eqToHom (D := D) _).trans
    (PseudoDoubleCategory.rightUnitorInv_eqToHom (D := D) m).symm

@[simp]
theorem PseudoDoubleCategory.Strict.ofStrictDouble_associator
    {a b c d : OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    associator m n p = associator (D := D) m n p :=
  (vIdCast_toStrict_eq_eqToHom (D := D) _).trans
    (PseudoDoubleCategory.Strict.associator_eqToHom (D := D) m n p).symm

theorem PseudoDoubleCategory.Strict.ofStrictDouble_associatorInv
    {a b c d : OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)}
    (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    associatorInv m n p = associatorInv (D := D) m n p :=
  (vIdCast_toStrict_eq_eqToHom (D := D) _).trans
    (PseudoDoubleCategory.associatorInv_eqToHom (D := D) m n p).symm

variable (D)

/-- The strict pseudofunctor identifying `LooseBicat D` with
`LooseBicat (OfStrictDouble (toStrictDoubleCategory D))`. -/
@[expose]
def PseudoDoubleCategory.Strict.toOfStrictDoubleBicat :
    StrictPseudofunctor (LooseBicat D)
      (LooseBicat (OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D))) :=
  StrictPseudofunctor.mk'' {
    obj a := ⟨⟨a.obj⟩⟩
    map m := m
    map₂ α := α
    map₂_id {a b} m :=
      (LooseHom.id_def (D := D) (a := a.obj) (b := b.obj) m).trans
        (LooseHom.id_def
          (D := OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D))
          (a := ⟨a.obj⟩) (b := ⟨b.obj⟩) m).symm
    map₂_comp {a b} {m n p} α β :=
      (LooseHom.comp_def (D := D) (a := a.obj) (b := b.obj) α β).trans
        ((ofStrictDouble_vcomp _ _ _ _).symm.trans
          (LooseHom.comp_def
            (D := OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D))
            (a := ⟨a.obj⟩) (b := ⟨b.obj⟩) α β).symm)
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left {a b c} m {n n'} α := by
      have hEq : ∀ {X Y : (⟨⟨a.obj⟩⟩ : LooseBicat
          (OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D))) ⟶ ⟨⟨c.obj⟩⟩}
          (h₁ : X = X) (h₂ : Y = Y) (f : X ⟶ Y), f = eqToHom h₁ ≫ f ≫ eqToHom h₂ :=
        fun _ _ _ ↦ by simp
      exact ((((LooseBicat.whiskerLeft_def (D := D) m α).trans
        (PseudoDoubleCategory.Strict.ofStrictDouble_whiskerLeft (D := D)
          (a := ⟨a.obj⟩) (b := ⟨b.obj⟩) (c := ⟨c.obj⟩) m α).symm).trans
        (LooseBicat.whiskerLeft_def
          (D := OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D))
          (a := ⟨⟨a.obj⟩⟩) (b := ⟨⟨b.obj⟩⟩) (c := ⟨⟨c.obj⟩⟩) m α).symm).trans
        (hEq _ _ _))
    map₂_whisker_right {a b c} {m m'} α n := by
      have hEq : ∀ {X Y : (⟨⟨a.obj⟩⟩ : LooseBicat
          (OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D))) ⟶ ⟨⟨c.obj⟩⟩}
          (h₁ : X = X) (h₂ : Y = Y) (f : X ⟶ Y), f = eqToHom h₁ ≫ f ≫ eqToHom h₂ :=
        fun _ _ _ ↦ by simp
      exact ((((LooseBicat.whiskerRight_def (D := D) α n).trans
        (PseudoDoubleCategory.Strict.ofStrictDouble_whiskerRight (D := D)
          (a := ⟨a.obj⟩) (b := ⟨b.obj⟩) (c := ⟨c.obj⟩) α n).symm).trans
        (LooseBicat.whiskerRight_def
          (D := OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D))
          (a := ⟨⟨a.obj⟩⟩) (b := ⟨⟨b.obj⟩⟩) (c := ⟨⟨c.obj⟩⟩) α n).symm).trans
        (hEq _ _ _)) }

/-- The inverse strict pseudofunctor identifying
`LooseBicat (OfStrictDouble (toStrictDoubleCategory D))` with `LooseBicat D`. -/
@[expose]
def PseudoDoubleCategory.Strict.ofStrictDoubleBicat :
    StrictPseudofunctor
      (LooseBicat (OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)))
      (LooseBicat D) :=
  StrictPseudofunctor.mk'' {
    obj a := ⟨a.obj.obj⟩
    map m := m
    map₂ α := α
    map₂_id {a b} m :=
      (LooseHom.id_def
        (D := OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D))
        (a := a.obj) (b := b.obj) m).trans
        (LooseHom.id_def (D := D) (a := a.obj.obj) (b := b.obj.obj) m).symm
    map₂_comp {a b} {m n p} α β :=
      (LooseHom.comp_def
        (D := OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D))
        (a := a.obj) (b := b.obj) α β).trans
        ((PseudoDoubleCategory.Strict.ofStrictDouble_vcomp (D := D) _ _ _ _).trans
          (LooseHom.comp_def (D := D) (a := a.obj.obj) (b := b.obj.obj) α β).symm)
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left {a b c} m {n n'} α := by
      have hEq : ∀ {X Y : (⟨a.obj.obj⟩ : LooseBicat D) ⟶ ⟨c.obj.obj⟩} (h₁ : X = X) (h₂ : Y = Y)
          (f : X ⟶ Y), f = eqToHom h₁ ≫ f ≫ eqToHom h₂ := fun _ _ _ ↦ by simp
      exact ((((LooseBicat.whiskerLeft_def
        (D := OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D))
        m α).trans (PseudoDoubleCategory.Strict.ofStrictDouble_whiskerLeft (D := D) m α)).trans
        (LooseBicat.whiskerLeft_def (D := D)
          (a := ⟨a.obj.obj⟩) (b := ⟨b.obj.obj⟩) (c := ⟨c.obj.obj⟩) m α).symm).trans
        (hEq _ _ _))
    map₂_whisker_right {a b c} {m m'} α n := by
      have hEq : ∀ {X Y : (⟨a.obj.obj⟩ : LooseBicat D) ⟶ ⟨c.obj.obj⟩} (h₁ : X = X) (h₂ : Y = Y)
          (f : X ⟶ Y), f = eqToHom h₁ ≫ f ≫ eqToHom h₂ := fun _ _ _ ↦ by simp
      exact ((((LooseBicat.whiskerRight_def
        (D := OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D))
        α n).trans (PseudoDoubleCategory.Strict.ofStrictDouble_whiskerRight (D := D) α n)).trans
        (LooseBicat.whiskerRight_def (D := D)
          (a := ⟨a.obj.obj⟩) (b := ⟨b.obj.obj⟩) (c := ⟨c.obj.obj⟩) α n).symm).trans
        (hEq _ _ _)) }

@[simp]
theorem PseudoDoubleCategory.Strict.toOfStrictDoubleBicat_obj (a : LooseBicat D) :
    (PseudoDoubleCategory.Strict.toOfStrictDoubleBicat D).obj a = ⟨⟨a.obj⟩⟩ :=
  (rfl)

@[simp]
theorem PseudoDoubleCategory.Strict.toOfStrictDoubleBicat_map {a b : LooseBicat D} (m : a ⟶ b) :
    (PseudoDoubleCategory.Strict.toOfStrictDoubleBicat D).map m = m :=
  (rfl)

@[simp]
theorem PseudoDoubleCategory.Strict.toOfStrictDoubleBicat_map₂ {a b : LooseBicat D}
    {m n : a ⟶ b} (α : m ⟶ n) :
    (PseudoDoubleCategory.Strict.toOfStrictDoubleBicat D).map₂ α = α :=
  (rfl)

@[simp]
theorem PseudoDoubleCategory.Strict.ofStrictDoubleBicat_obj
    (a : LooseBicat (OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D))) :
    (PseudoDoubleCategory.Strict.ofStrictDoubleBicat D).obj a = ⟨a.obj.obj⟩ :=
  (rfl)

@[simp]
theorem PseudoDoubleCategory.Strict.ofStrictDoubleBicat_map
    {a b : LooseBicat (OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D))}
    (m : a ⟶ b) :
    (PseudoDoubleCategory.Strict.ofStrictDoubleBicat D).map m = m :=
  (rfl)

@[simp]
theorem PseudoDoubleCategory.Strict.ofStrictDoubleBicat_map₂
    {a b : LooseBicat (OfStrictDouble (PseudoDoubleCategory.Strict.toStrictDoubleCategory D))}
    {m n : a ⟶ b} (α : m ⟶ n) :
    (PseudoDoubleCategory.Strict.ofStrictDoubleBicat D).map₂ α = α :=
  (rfl)

@[simp]
theorem PseudoDoubleCategory.Strict.toOfStrictDoubleBicat_comp_ofStrictDoubleBicat :
    (PseudoDoubleCategory.Strict.toOfStrictDoubleBicat D).comp
      (PseudoDoubleCategory.Strict.ofStrictDoubleBicat D) = StrictPseudofunctor.id _ :=
  StrictPseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ .rfl) (fun _ ↦ by simp; rfl)

@[simp]
theorem PseudoDoubleCategory.Strict.ofStrictDoubleBicat_comp_toOfStrictDoubleBicat :
    (PseudoDoubleCategory.Strict.ofStrictDoubleBicat D).comp
      (PseudoDoubleCategory.Strict.toOfStrictDoubleBicat D) = StrictPseudofunctor.id _ :=
  StrictPseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ .rfl) (fun _ ↦ by simp; rfl)

end DoubleRoundTrip

/-! ### The double category of commutative squares -/

/-- The strict pseudo double category of commutative squares in a category `C`. -/
abbrev CommSqDbl (C : Type u) [Category.{v} C] :=
  OfStrictDouble (StrictDoubleCategory.commutativeSquares C)

namespace CommSqDbl

variable {C : Type u} [Category.{v} C]

instance subsingletonCell {a b c d : CommSqDbl C}
    (m : Loose a b) (n : Loose c d) (f : a ⟶ c) (g : b ⟶ d) :
    Subsingleton (Cell m n f g) :=
  inferInstanceAs (Subsingleton ((StrictDoubleCategory.commutativeSquares C).Cell m n f g))

instance isLocallyDiscreteLooseBicat :
    Bicategory.IsLocallyDiscrete (LooseBicat (CommSqDbl C)) := fun _ _ ↦
  { subsingleton := fun _ _ ↦
      inferInstanceAs (Subsingleton ((StrictDoubleCategory.commutativeSquares C).Cell _ _ _ _))
    eq_of_hom := fun α ↦ by
      have h := StrictDoubleCategory.commutativeSquares.w α
      simpa using h }

variable (C)

/-- The strict pseudofunctor identifying `LooseBicat (CommSqDbl C)` with `LocallyDiscrete C`. -/
@[expose]
def toLocallyDiscrete :
    StrictPseudofunctor (LooseBicat (CommSqDbl C)) (LocallyDiscrete C) :=
  StrictPseudofunctor.mk'' {
    obj a := ⟨a.obj.obj⟩
    map f := f.toLoc
    map₂ α := eqToHom (Discrete.ext (by
      have h := StrictDoubleCategory.commutativeSquares.w α
      simpa using h))
    map₂_id _ := Subsingleton.elim _ _
    map₂_comp _ _ := Subsingleton.elim _ _
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left _ _ _ _ := Subsingleton.elim _ _
    map₂_whisker_right _ _ := Subsingleton.elim _ _ }

/-- The inverse strict pseudofunctor identifying `LocallyDiscrete C` with
`LooseBicat (CommSqDbl C)`. -/
@[expose]
noncomputable def ofLocallyDiscrete :
    StrictPseudofunctor (LocallyDiscrete C) (LooseBicat (CommSqDbl C)) :=
  StrictPseudofunctor.mk'' {
    obj a := ⟨⟨a.as⟩⟩
    map f := f.as
    map₂ α := (StrictDoubleCategory.commutativeSquares.cellEquiv _ _ _ _).symm
      ⟨by simp [Discrete.eq_of_hom α]⟩
    map₂_id _ := Subsingleton.elim _ _
    map₂_comp _ _ := Subsingleton.elim _ _
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left _ _ _ _ := Subsingleton.elim _ _
    map₂_whisker_right _ _ := Subsingleton.elim _ _ }

@[simp]
theorem toLocallyDiscrete_obj (a : LooseBicat (CommSqDbl C)) :
    (toLocallyDiscrete C).obj a = ⟨a.obj.obj⟩ :=
  (rfl)

@[simp]
theorem toLocallyDiscrete_map {a b : LooseBicat (CommSqDbl C)} (f : a ⟶ b) :
    (toLocallyDiscrete C).map f = f.toLoc :=
  (rfl)

@[simp]
theorem ofLocallyDiscrete_obj (a : LocallyDiscrete C) :
    (ofLocallyDiscrete C).obj a = ⟨⟨a.as⟩⟩ :=
  (rfl)

@[simp]
theorem ofLocallyDiscrete_map {a b : LocallyDiscrete C} (f : a ⟶ b) :
    (ofLocallyDiscrete C).map f = f.as :=
  (rfl)

@[simp]
theorem toLocallyDiscrete_comp_ofLocallyDiscrete :
    (toLocallyDiscrete C).comp (ofLocallyDiscrete C) = StrictPseudofunctor.id _ :=
  StrictPseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ .rfl) (fun _ ↦ by
    simp only [StrictPseudofunctor.comp_map₂, StrictPseudofunctor.id_map₂]
    exact heq_of_eq (Subsingleton.elim _ _))

@[simp]
theorem ofLocallyDiscrete_comp_toLocallyDiscrete :
    (ofLocallyDiscrete C).comp (toLocallyDiscrete C) = StrictPseudofunctor.id _ :=
  StrictPseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ .rfl) (fun _ ↦ by
    simp only [StrictPseudofunctor.comp_map₂, StrictPseudofunctor.id_map₂]
    exact heq_of_eq (Subsingleton.elim _ _))

end CommSqDbl

end TauCeti
