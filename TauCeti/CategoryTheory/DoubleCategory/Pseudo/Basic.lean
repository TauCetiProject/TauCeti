/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EqToHom

/-!
# Pseudo double categories: data, axioms, frame transport, and globular cells

A pseudo double category on a category `D` consists of:
* objects and *tight* arrows forming the category `D`,
* *loose* arrows (also called proarrows) `m : Loose a b` between objects `a b : D`, with loose
  identities `looseId a` and loose composition `m ⊙ n`, associative and unital up to coherent
  globular isomorphism, and
* *cells* `Cell m n f g` with boundary `(top, bottom, left, right)`:

```text
        m
   a ───/──→ b
   │         │
 f │    α    │ g
   ↓         ↓
   c ───/──→ d
        n
```

where `m : Loose a b` and `n : Loose c d` are loose arrows and `f : a ⟶ c` and `g : b ⟶ d` are
tight frames. Cells compose strictly along loose arrows (*tight composition* `vcomp`) and weakly
along tight arrows (*loose composition* `hcomp`).

Terminology varies across the literature: tight and loose correspond to Shulman's "vertical" and
"horizontal", Grandis–Paré's "horizontal" and "vertical" (reversed), and Lambert's "arrow" and
"proarrow".

Tight composition of cells takes implicit composite frames determined by auto-parameter proofs
of the two frame equalities (as in the proof arguments of Mathlib's `Pseudofunctor.mapComp'`),
avoiding heterogeneous equality or `eqToHom` casts in the axioms.

## Main declarations

* `TauCeti.PseudoDoubleCategoryStruct`: the operations of a pseudo double category on a category
  `D`, together with the scoped notation `m ⊙ n` for `looseComp m n`.
* `TauCeti.PseudoDoubleCategory`: the axioms of a pseudo double category, including tight
  unitality and associativity, functoriality of `unitCell` and `hcomp`, the interchange law,
  naturality of the unitors and associator against all cells, and the pentagon and triangle
  identities.
* `TauCeti.PseudoDoubleCategoryStruct.Loose.cast`: transport of a loose arrow along equalities of
  its endpoints.
* `TauCeti.PseudoDoubleCategoryStruct.Cell.cast`: transport of a cell along equalities of its
  two tight frames, with compatibility lemmas for `vcomp`, `hcomp`, and `unitCell`.
  `TauCeti.PseudoDoubleCategoryStruct.Cell.castEndpoints` also transports endpoints.
* `TauCeti.Globular`: globular cells (cells with identity tight frames), with identity, tight
  composition, whiskering, interchange, naturality, pentagon, and triangle.
* `TauCeti.LooseHom`: the category of loose arrows with fixed endpoints and globular cells.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Definition 2.1. Note that the printed text of Definition 2.1 has `R(M ⊙ N) = RM`; the
  correct equation is `R(M ⊙ N) = RN`.
* M. Grandis and R. Paré, *Limits in double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **40** (1999), no. 3, 162–220, §1.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory

/-- The operations of a pseudo double category whose tight arrows are the morphisms of the
category `D`. The axioms are given by `TauCeti.PseudoDoubleCategory`. -/
class PseudoDoubleCategoryStruct (D : Type u) [Category.{v} D] where
  /-- Loose arrows (proarrows) between objects of `D`. -/
  Loose : D → D → Type w
  /-- Cells with boundary `(top, bottom, left, right)`, where `top` and `bottom` are loose
  arrows and `left` and `right` are the tight frames. -/
  Cell : ∀ {a b c d : D}, Loose a b → Loose c d → (a ⟶ c) → (b ⟶ d) → Type x
  /-- The loose identity on an object `a`. -/
  looseId : ∀ a : D, Loose a a
  /-- Loose composition of loose arrows, in diagrammatic order. -/
  looseComp : ∀ {a b c : D}, Loose a b → Loose b c → Loose a c
  /-- The tight identity cell on a loose arrow. -/
  cellId : ∀ {a b : D} (m : Loose a b), Cell m m (𝟙 a) (𝟙 b)
  /-- Tight composition of cells, taking the composite frames and proofs of the frame equalities
  as auto-parameters. -/
  vcomp : ∀ {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'},
    Cell m n f g → Cell n p f' g' →
    (hf : f ≫ f' = f'' := by cat_disch) → (hg : g ≫ g' = g'' := by cat_disch) →
    Cell m p f'' g''
  /-- The unit cell of a tight arrow `f : a ⟶ c`. -/
  unitCell : ∀ {a c : D} (f : a ⟶ c), Cell (looseId a) (looseId c) f f
  /-- Loose composition of cells along a common tight frame. -/
  hcomp : ∀ {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'},
    Cell m n f g → Cell m' n' g h → Cell (looseComp m m') (looseComp n n') f h
  /-- The left unitor, as a globular cell. -/
  leftUnitor : ∀ {a b : D} (m : Loose a b), Cell (looseComp (looseId a) m) m (𝟙 a) (𝟙 b)
  /-- The inverse of the left unitor. -/
  leftUnitorInv : ∀ {a b : D} (m : Loose a b), Cell m (looseComp (looseId a) m) (𝟙 a) (𝟙 b)
  /-- The right unitor, as a globular cell. -/
  rightUnitor : ∀ {a b : D} (m : Loose a b), Cell (looseComp m (looseId b)) m (𝟙 a) (𝟙 b)
  /-- The inverse of the right unitor. -/
  rightUnitorInv : ∀ {a b : D} (m : Loose a b), Cell m (looseComp m (looseId b)) (𝟙 a) (𝟙 b)
  /-- The associator, as a globular cell. -/
  associator : ∀ {a b c d : D} (m : Loose a b) (n : Loose b c) (p : Loose c d),
    Cell (looseComp (looseComp m n) p) (looseComp m (looseComp n p)) (𝟙 a) (𝟙 d)
  /-- The inverse of the associator. -/
  associatorInv : ∀ {a b c d : D} (m : Loose a b) (n : Loose b c) (p : Loose c d),
    Cell (looseComp m (looseComp n p)) (looseComp (looseComp m n) p) (𝟙 a) (𝟙 d)

namespace PseudoDoubleCategoryStruct

@[inherit_doc] scoped infixl:80 " ⊙ " => PseudoDoubleCategoryStruct.looseComp

end PseudoDoubleCategoryStruct

open PseudoDoubleCategoryStruct

/-- A pseudo double category whose tight arrows are the morphisms of the category `D`: the
operations of `TauCeti.PseudoDoubleCategoryStruct` subject to the coherence and functoriality
axioms of Shulman, Definition 2.1. -/
class PseudoDoubleCategory (D : Type u) [Category.{v} D] extends
    PseudoDoubleCategoryStruct.{u, v, w, x} D where
  /-- Left unit law for tight composition of cells. -/
  id_vcomp : ∀ {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g),
    vcomp (cellId m) α (Category.id_comp f) (Category.id_comp g) = α
  /-- Right unit law for tight composition of cells. -/
  vcomp_id : ∀ {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g),
    vcomp α (cellId n) (Category.comp_id f) (Category.comp_id g) = α
  /-- Associativity of tight composition of cells, for every choice of intermediate and total
  composite frames. -/
  vcomp_assoc : ∀ {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : D}
    {m₀ : Loose a₀ b₀} {m₁ : Loose a₁ b₁} {m₂ : Loose a₂ b₂} {m₃ : Loose a₃ b₃}
    {f₁ : a₀ ⟶ a₁} {g₁ : b₀ ⟶ b₁} {f₂ : a₁ ⟶ a₂} {g₂ : b₁ ⟶ b₂} {f₃ : a₂ ⟶ a₃} {g₃ : b₂ ⟶ b₃}
    {f₁₂ : a₀ ⟶ a₂} {g₁₂ : b₀ ⟶ b₂} {f₂₃ : a₁ ⟶ a₃} {g₂₃ : b₁ ⟶ b₃}
    {f₁₂₃ : a₀ ⟶ a₃} {g₁₂₃ : b₀ ⟶ b₃}
    (α : Cell m₀ m₁ f₁ g₁) (β : Cell m₁ m₂ f₂ g₂) (γ : Cell m₂ m₃ f₃ g₃)
    (hf₁₂ : f₁ ≫ f₂ = f₁₂ := by cat_disch) (hg₁₂ : g₁ ≫ g₂ = g₁₂ := by cat_disch)
    (hf₂₃ : f₂ ≫ f₃ = f₂₃ := by cat_disch) (hg₂₃ : g₂ ≫ g₃ = g₂₃ := by cat_disch)
    (hf : f₁₂ ≫ f₃ = f₁₂₃ := by cat_disch) (hg : g₁₂ ≫ g₃ = g₁₂₃ := by cat_disch)
    (hf' : f₁ ≫ f₂₃ = f₁₂₃ := by cat_disch) (hg' : g₁ ≫ g₂₃ = g₁₂₃ := by cat_disch),
    vcomp (vcomp α β hf₁₂ hg₁₂) γ hf hg = vcomp α (vcomp β γ hf₂₃ hg₂₃) hf' hg'
  /-- The unit cell of an identity tight arrow is an identity cell. -/
  unitCell_id : ∀ a : D, unitCell (𝟙 a) = cellId (looseId a)
  /-- The unit cell of a tight composite is the tight composite of unit cells. -/
  unitCell_comp : ∀ {a b c : D} {fg : a ⟶ c} (f : a ⟶ b) (g : b ⟶ c)
    (h : f ≫ g = fg := by cat_disch),
    vcomp (unitCell f) (unitCell g) h h = unitCell fg
  /-- Loose composition of cells preserves identity cells. -/
  hcomp_cellId : ∀ {a b c : D} (m : Loose a b) (m' : Loose b c),
    hcomp (cellId m) (cellId m') = cellId (looseComp m m')
  /-- The middle-four interchange law for tight and loose composition of cells. -/
  interchange : ∀ {a b c a' b' c' a'' b'' c'' : D}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {p : Loose a'' b''} {p' : Loose b'' c''}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {f' : a' ⟶ a''} {g' : b' ⟶ b''} {h' : c' ⟶ c''}
    {f'' : a ⟶ a''} {g'' : b ⟶ b''} {h'' : c ⟶ c''}
    (α : Cell m n f g) (α' : Cell n p f' g') (β : Cell m' n' g h) (β' : Cell n' p' g' h')
    (hf : f ≫ f' = f'' := by cat_disch) (hg : g ≫ g' = g'' := by cat_disch)
    (hh : h ≫ h' = h'' := by cat_disch),
    hcomp (vcomp α α' hf hg) (vcomp β β' hg hh) = vcomp (hcomp α β) (hcomp α' β') hf hh
  /-- The left unitor followed by its inverse is the identity cell. -/
  leftUnitor_vcomp_inv : ∀ {a b : D} (m : Loose a b),
    vcomp (leftUnitor m) (leftUnitorInv m) (Category.id_comp _) (Category.id_comp _) =
      cellId (looseComp (looseId a) m)
  /-- The inverse of the left unitor followed by the left unitor is the identity cell. -/
  leftUnitorInv_vcomp : ∀ {a b : D} (m : Loose a b),
    vcomp (leftUnitorInv m) (leftUnitor m) (Category.id_comp _) (Category.id_comp _) = cellId m
  /-- The right unitor followed by its inverse is the identity cell. -/
  rightUnitor_vcomp_inv : ∀ {a b : D} (m : Loose a b),
    vcomp (rightUnitor m) (rightUnitorInv m) (Category.id_comp _) (Category.id_comp _) =
      cellId (looseComp m (looseId b))
  /-- The inverse of the right unitor followed by the right unitor is the identity cell. -/
  rightUnitorInv_vcomp : ∀ {a b : D} (m : Loose a b),
    vcomp (rightUnitorInv m) (rightUnitor m) (Category.id_comp _) (Category.id_comp _) = cellId m
  /-- The associator followed by its inverse is the identity cell. -/
  associator_vcomp_inv : ∀ {a b c d : D} (m : Loose a b) (n : Loose b c) (p : Loose c d),
    vcomp (associator m n p) (associatorInv m n p) (Category.id_comp _) (Category.id_comp _) =
      cellId (looseComp (looseComp m n) p)
  /-- The inverse of the associator followed by the associator is the identity cell. -/
  associatorInv_vcomp : ∀ {a b c d : D} (m : Loose a b) (n : Loose b c) (p : Loose c d),
    vcomp (associatorInv m n p) (associator m n p) (Category.id_comp _) (Category.id_comp _) =
      cellId (looseComp m (looseComp n p))
  /-- Naturality of the left unitor against an arbitrary cell. -/
  leftUnitor_naturality : ∀ {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g),
    vcomp (hcomp (unitCell f) α) (leftUnitor n) (Category.comp_id f) (Category.comp_id g) =
      vcomp (leftUnitor m) α (Category.id_comp f) (Category.id_comp g)
  /-- Naturality of the right unitor against an arbitrary cell. -/
  rightUnitor_naturality : ∀ {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g),
    vcomp (hcomp α (unitCell g)) (rightUnitor n) (Category.comp_id f) (Category.comp_id g) =
      vcomp (rightUnitor m) α (Category.id_comp f) (Category.id_comp g)
  /-- Naturality of the associator against arbitrary cells. -/
  associator_naturality : ∀ {a b c d a' b' c' d' : D}
    {m : Loose a b} {m' : Loose b c} {m'' : Loose c d}
    {n : Loose a' b'} {n' : Loose b' c'} {n'' : Loose c' d'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} {k : d ⟶ d'}
    (α : Cell m n f g) (β : Cell m' n' g h) (γ : Cell m'' n'' h k),
    vcomp (hcomp (hcomp α β) γ) (associator n n' n'') (Category.comp_id f) (Category.comp_id k) =
      vcomp (associator m m' m'') (hcomp α (hcomp β γ)) (Category.id_comp f) (Category.id_comp k)
  /-- The pentagon identity for globular associators. -/
  pentagon : ∀ {a b c d e : D} (m : Loose a b) (n : Loose b c) (p : Loose c d) (q : Loose d e),
    vcomp
        (vcomp (hcomp (associator m n p) (cellId q)) (associator m (looseComp n p) q)
          (Category.id_comp _) (Category.id_comp _))
        (hcomp (cellId m) (associator n p q)) (Category.id_comp _) (Category.id_comp _) =
      vcomp (associator (looseComp m n) p q) (associator m n (looseComp p q))
        (Category.id_comp _) (Category.id_comp _)
  /-- The triangle identity for globular unitors and associator. -/
  triangle : ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
    vcomp (associator m (looseId b) n) (hcomp (cellId m) (leftUnitor n))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (rightUnitor m) (cellId n)

attribute [simp] PseudoDoubleCategory.id_vcomp PseudoDoubleCategory.vcomp_id
  PseudoDoubleCategory.unitCell_id PseudoDoubleCategory.unitCell_comp
  PseudoDoubleCategory.hcomp_cellId PseudoDoubleCategory.interchange
  PseudoDoubleCategory.leftUnitor_vcomp_inv PseudoDoubleCategory.leftUnitorInv_vcomp
  PseudoDoubleCategory.rightUnitor_vcomp_inv PseudoDoubleCategory.rightUnitorInv_vcomp
  PseudoDoubleCategory.associator_vcomp_inv PseudoDoubleCategory.associatorInv_vcomp
  PseudoDoubleCategory.leftUnitor_naturality PseudoDoubleCategory.rightUnitor_naturality
  PseudoDoubleCategory.associator_naturality

/-! ### Endpoint transport for loose arrows -/

section LooseCast

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]
  {a a' a'' b b' b'' : D}

/-- Transport a loose arrow along equalities of its source and target objects.
Its body is exposed so cells with reflexively transported boundaries retain their types. -/
@[expose]
def _root_.TauCeti.PseudoDoubleCategoryStruct.Loose.cast
    (m : Loose a b) (ha : a = a') (hb : b = b') : Loose a' b' := by
  subst ha hb
  exact m

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Loose.cast_rfl (m : Loose a b) :
    m.cast rfl rfl = m := by
  rfl

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Loose.cast_cast
    (m : Loose a b) (ha : a = a') (hb : b = b') (ha' : a' = a'') (hb' : b' = b'') :
    (m.cast ha hb).cast ha' hb' = m.cast (ha.trans ha') (hb.trans hb') := by
  subst ha hb ha' hb'
  rfl

theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Loose.cast_heq
    (m : Loose a b) (ha : a = a') (hb : b = b') : m.cast ha hb ≍ m := by
  subst ha hb
  rfl

theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Loose.cast_eq_iff_heq
    (m : Loose a b) (n : Loose a' b') (ha : a = a') (hb : b = b') :
    m.cast ha hb = n ↔ m ≍ n := by
  subst ha hb
  exact heq_iff_eq.symm

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Loose.cast_inj
    (ha : a = a') (hb : b = b') {m n : Loose a b} :
    m.cast ha hb = n.cast ha hb ↔ m = n := by
  subst ha hb
  rfl

end LooseCast

/-! ### Endpoint transport for cells -/

section CellEndpoints

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]
  {a b c d a' b' c' d' : D} {m : Loose a b} {n : Loose c d}
  {f : a ⟶ c} {g : b ⟶ d} {f' : a' ⟶ c'} {g' : b' ⟶ d'}

/-- Transport a cell along endpoint equalities and heterogeneous equalities of its tight frames. -/
def _root_.TauCeti.PseudoDoubleCategoryStruct.Cell.castEndpoints (α : Cell m n f g)
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (hf : f ≍ f') (hg : g ≍ g') : Cell (m.cast ha hb) (n.cast hc hd) f' g' := by
  subst ha hb hc hd
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact α

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Cell.castEndpoints_rfl (α : Cell m n f g) :
    α.castEndpoints rfl rfl rfl rfl HEq.rfl HEq.rfl = α := by
  rfl

theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Cell.castEndpoints_heq (α : Cell m n f g)
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (hf : f ≍ f') (hg : g ≍ g') : α.castEndpoints ha hb hc hd hf hg ≍ α := by
  subst ha hb hc hd
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

end CellEndpoints

/-! ### Frame transport for cells -/

section CellCast

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]
  {a b c d : D} {m : Loose a b} {n : Loose c d}
  {f f' f'' : a ⟶ c} {g g' g'' : b ⟶ d}

/-- Transport a cell along equalities of its two tight frames. -/
def _root_.TauCeti.PseudoDoubleCategoryStruct.Cell.cast
    (α : Cell m n f g) (hf : f = f') (hg : g = g') : Cell m n f' g' := by
  subst hf hg
  exact α

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Cell.cast_rfl (α : Cell m n f g) :
    α.cast rfl rfl = α := by
  rfl

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Cell.cast_cast
    (α : Cell m n f g) (hf : f = f') (hg : g = g') (hf' : f' = f'') (hg' : g' = g'') :
    (α.cast hf hg).cast hf' hg' = α.cast (hf.trans hf') (hg.trans hg') := by
  subst hf hg hf' hg'
  rfl

theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Cell.cast_heq
    (α : Cell m n f g) (hf : f = f') (hg : g = g') : α.cast hf hg ≍ α := by
  subst hf hg
  rfl

theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Cell.cast_eq_iff_heq
    (α : Cell m n f g) (β : Cell m n f' g') (hf : f = f') (hg : g = g') :
    α.cast hf hg = β ↔ α ≍ β := by
  subst hf hg
  exact heq_iff_eq.symm

theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Cell.eq_cast_iff_heq
    (α : Cell m n f' g') (β : Cell m n f g) (hf : f = f') (hg : g = g') :
    α = β.cast hf hg ↔ α ≍ β := by
  subst hf hg
  exact heq_iff_eq.symm

/-- Move frame transport across an equality using the symmetric frame equalities. -/
theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Cell.cast_eq_iff
    (α : Cell m n f g) (β : Cell m n f' g') (hf : f = f') (hg : g = g') :
    α.cast hf hg = β ↔ α = β.cast hf.symm hg.symm := by
  subst hf hg
  rfl

@[simp]
theorem _root_.TauCeti.PseudoDoubleCategoryStruct.Cell.cast_inj
    (hf : f = f') (hg : g = g') {α β : Cell m n f g} :
    α.cast hf hg = β.cast hf hg ↔ α = β := by
  subst hf hg
  rfl

end CellCast

namespace PseudoDoubleCategory

section CompCast

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

@[simp]
theorem cast_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {f₁ f₂ : a ⟶ e} {g₁ g₂ : b ⟶ e'}
    (α : Cell m n f g) (β : Cell n p f' g')
    (hf₁ : f ≫ f' = f₁) (hg₁ : g ≫ g' = g₁) (hf₂ : f₁ = f₂) (hg₂ : g₁ = g₂) :
    (vcomp α β hf₁ hg₁).cast hf₂ hg₂ = vcomp α β (hf₁.trans hf₂) (hg₁.trans hg₂) := by
  subst hf₂ hg₂
  rfl

@[simp]
theorem vcomp_cast_left {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f₁ f₂ : a ⟶ c} {g₁ g₂ : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : Cell m n f₁ g₁) (β : Cell n p f' g')
    (hf₁ : f₁ = f₂) (hg₁ : g₁ = g₂) (hf : f₂ ≫ f' = f'') (hg : g₂ ≫ g' = g'') :
    vcomp (α.cast hf₁ hg₁) β hf hg = vcomp α β (by rw [hf₁, hf]) (by rw [hg₁, hg]) := by
  subst hf₁ hg₁
  rfl

@[simp]
theorem vcomp_cast_right {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f₁ f₂ : c ⟶ e} {g₁ g₂ : d ⟶ e'} {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : Cell m n f g) (β : Cell n p f₁ g₁)
    (hf₂ : f₁ = f₂) (hg₂ : g₁ = g₂) (hf : f ≫ f₂ = f'') (hg : g ≫ g₂ = g'') :
    vcomp α (β.cast hf₂ hg₂) hf hg = vcomp α β (by rw [hf₂, hf]) (by rw [hg₂, hg]) := by
  subst hf₂ hg₂
  rfl

theorem vcomp_cast {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f₁ f₂ : a ⟶ c} {g₁ g₂ : b ⟶ d} {f₁' f₂' : c ⟶ e} {g₁' g₂' : d ⟶ e'}
    {f'' : a ⟶ e} {g'' : b ⟶ e'}
    (α : Cell m n f₁ g₁) (β : Cell n p f₁' g₁')
    (hf₁ : f₁ = f₂) (hg₁ : g₁ = g₂) (hf₂ : f₁' = f₂') (hg₂ : g₁' = g₂')
    (hf : f₂ ≫ f₂' = f'') (hg : g₂ ≫ g₂' = g'') :
    vcomp (α.cast hf₁ hg₁) (β.cast hf₂ hg₂) hf hg =
      vcomp α β (by rw [hf₁, hf₂, hf]) (by rw [hg₁, hg₂, hg]) := by
  subst hf₁ hg₁ hf₂ hg₂
  rfl

/-- Tight composition respects heterogeneous equality of cells and equality of their boundaries. -/
theorem vcomp_heq_of_heq {D : Type u} [Category.{v} D]
    [PseudoDoubleCategoryStruct.{u, v, w, x} D]
    {a b c d e e' : D} {m₁ m₂ : PseudoDoubleCategoryStruct.Loose a b}
    {n₁ n₂ : PseudoDoubleCategoryStruct.Loose c d}
    {p₁ p₂ : PseudoDoubleCategoryStruct.Loose e e'}
    {f₁ f₂ : a ⟶ c} {g₁ g₂ : b ⟶ d} {f₁' f₂' : c ⟶ e} {g₁' g₂' : d ⟶ e'}
    {fh₁ : a ⟶ e} {gh₁ : b ⟶ e'} {fh₂ : a ⟶ e} {gh₂ : b ⟶ e'}
    {α₁ : PseudoDoubleCategoryStruct.Cell m₁ n₁ f₁ g₁}
    {β₁ : PseudoDoubleCategoryStruct.Cell n₁ p₁ f₁' g₁'}
    {α₂ : PseudoDoubleCategoryStruct.Cell m₂ n₂ f₂ g₂}
    {β₂ : PseudoDoubleCategoryStruct.Cell n₂ p₂ f₂' g₂'}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (hp : p₁ = p₂)
    (hf₁ : f₁ = f₂) (hg₁ : g₁ = g₂) (hf₁' : f₁' = f₂') (hg₁' : g₁' = g₂')
    (hα : α₁ ≍ α₂) (hβ : β₁ ≍ β₂)
    (heq₁ : f₁ ≫ f₁' = fh₁) (heg₁ : g₁ ≫ g₁' = gh₁)
    (heq₂ : f₂ ≫ f₂' = fh₂) (heg₂ : g₂ ≫ g₂' = gh₂) :
    PseudoDoubleCategoryStruct.vcomp α₁ β₁ heq₁ heg₁ ≍
      PseudoDoubleCategoryStruct.vcomp α₂ β₂ heq₂ heg₂ := by
  subst hm hn hp hf₁ hg₁ hf₁' hg₁' heq₁ heg₁ heq₂ heg₂
  obtain rfl := eq_of_heq hα
  obtain rfl := eq_of_heq hβ
  rfl

/-- Tight composition is independent of the choice of composite frames and equality proofs, up to
heterogeneous equality. -/
theorem vcomp_heq_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {f₁ f₂ : a ⟶ e} {g₁ g₂ : b ⟶ e'}
    (α : Cell m n f g) (β : Cell n p f' g')
    (hf₁ : f ≫ f' = f₁) (hg₁ : g ≫ g' = g₁) (hf₂ : f ≫ f' = f₂) (hg₂ : g ≫ g' = g₂) :
    vcomp α β hf₁ hg₁ ≍ vcomp α β hf₂ hg₂ :=
  vcomp_heq_of_heq rfl rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl hf₁ hg₁ hf₂ hg₂

/-- Loose composition respects heterogeneous equality of cells and equality of their boundaries. -/
theorem hcomp_heq_of_heq {D : Type u} [Category.{v} D]
    [PseudoDoubleCategoryStruct.{u, v, w, x} D]
    {a b c a' b' c' : D} {m₁ m₂ : PseudoDoubleCategoryStruct.Loose a b}
    {n₁ n₂ : PseudoDoubleCategoryStruct.Loose b c}
    {m₁' m₂' : PseudoDoubleCategoryStruct.Loose a' b'}
    {n₁' n₂' : PseudoDoubleCategoryStruct.Loose b' c'}
    {f₁ f₂ : a ⟶ a'} {g₁ g₂ : b ⟶ b'} {h₁ h₂ : c ⟶ c'}
    {α₁ : PseudoDoubleCategoryStruct.Cell m₁ m₁' f₁ g₁}
    {β₁ : PseudoDoubleCategoryStruct.Cell n₁ n₁' g₁ h₁}
    {α₂ : PseudoDoubleCategoryStruct.Cell m₂ m₂' f₂ g₂}
    {β₂ : PseudoDoubleCategoryStruct.Cell n₂ n₂' g₂ h₂}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (hm' : m₁' = m₂') (hn' : n₁' = n₂')
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂)
    (hα : α₁ ≍ α₂) (hβ : β₁ ≍ β₂) :
    PseudoDoubleCategoryStruct.hcomp α₁ β₁ ≍ PseudoDoubleCategoryStruct.hcomp α₂ β₂ := by
  subst hm hn hm' hn' hf hg hh
  obtain rfl := eq_of_heq hα
  obtain rfl := eq_of_heq hβ
  rfl

/-- Associator cells respect equality of their three loose arrows. -/
theorem associator_heq_of_eq {D : Type u} [Category.{v} D]
    [PseudoDoubleCategoryStruct.{u, v, w, x} D] {a b c d : D}
    {m m' : PseudoDoubleCategoryStruct.Loose a b}
    {n n' : PseudoDoubleCategoryStruct.Loose b c}
    {p p' : PseudoDoubleCategoryStruct.Loose c d}
    (hm : m = m') (hn : n = n') (hp : p = p') :
    PseudoDoubleCategoryStruct.associator m n p ≍
      PseudoDoubleCategoryStruct.associator m' n' p' := by
  subst hm hn hp; rfl

@[simp]
theorem hcomp_cast {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'}
    {f f' : a ⟶ a'} {g g' : b ⟶ b'} {h h' : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h)
    (hf : f = f') (hg : g = g') (hh : h = h') :
    hcomp (α.cast hf hg) (β.cast hg hh) = (hcomp α β).cast hf hh := by
  subst hf hg hh
  rfl

@[simp]
theorem hcomp_cast_left {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'}
    {f f' : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h) (hf : f = f') :
    hcomp (α.cast hf rfl) β = (hcomp α β).cast hf rfl := by
  subst hf
  rfl

@[simp]
theorem hcomp_cast_right {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h h' : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h) (hh : h = h') :
    hcomp α (β.cast rfl hh) = (hcomp α β).cast rfl hh := by
  subst hh
  rfl

@[simp]
theorem cast_unitCell {a c : D} {f f' : a ⟶ c} (hf : f = f') :
    (unitCell f).cast hf hf = unitCell f' := by
  subst hf
  rfl

end CompCast

end PseudoDoubleCategory

/-! ### Globular cells -/

/-- Globular cells: cells whose left and right tight frames are identities. -/
abbrev Globular {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]
    {a b : D} (m n : Loose a b) : Type x :=
  Cell m n (𝟙 a) (𝟙 b)

namespace Globular

section Struct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- The identity globular cell on a loose arrow. -/
def id {a b : D} (m : Loose a b) : Globular m m :=
  cellId m

theorem id_def {a b : D} (m : Loose a b) : Globular.id m = cellId m := (rfl)

/-- Tight composition of globular cells. -/
def comp {a b : D} {m n p : Loose a b} (α : Globular m n) (β : Globular n p) : Globular m p :=
  vcomp α β (Category.id_comp _) (Category.id_comp _)

theorem comp_def {a b : D} {m n p : Loose a b} (α : Globular m n) (β : Globular n p) :
    Globular.comp α β = vcomp α β (Category.id_comp _) (Category.id_comp _) := (rfl)

/-- Left whiskering of a globular cell by a loose arrow. -/
def whiskerLeft {a b c : D} (m : Loose a b) {n n' : Loose b c} (β : Globular n n') :
    Globular (m ⊙ n) (m ⊙ n') :=
  hcomp (cellId m) β

theorem whiskerLeft_def {a b c : D} (m : Loose a b) {n n' : Loose b c} (β : Globular n n') :
    Globular.whiskerLeft m β = hcomp (cellId m) β := (rfl)

/-- Right whiskering of a globular cell by a loose arrow. -/
def whiskerRight {a b c : D} {m m' : Loose a b} (α : Globular m m') (n : Loose b c) :
    Globular (m ⊙ n) (m' ⊙ n) :=
  hcomp α (cellId n)

theorem whiskerRight_def {a b c : D} {m m' : Loose a b} (α : Globular m m') (n : Loose b c) :
    Globular.whiskerRight α n = hcomp α (cellId n) := (rfl)

end Struct

section Lawful

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

@[simp]
theorem id_comp {a b : D} {m n : Loose a b} (α : Globular m n) :
    Globular.comp (Globular.id m) α = α := by
  simp [id_def, comp_def]

@[simp]
theorem comp_id {a b : D} {m n : Loose a b} (α : Globular m n) :
    Globular.comp α (Globular.id n) = α := by
  simp [id_def, comp_def]

@[simp]
theorem comp_assoc {a b : D} {m n p q : Loose a b}
    (α : Globular m n) (β : Globular n p) (γ : Globular p q) :
    Globular.comp (Globular.comp α β) γ = Globular.comp α (Globular.comp β γ) :=
  PseudoDoubleCategory.vcomp_assoc α β γ _ _ _ _ _ _ _ _

/-- Associativity when a globular composite is followed by an arbitrary framed cell. -/
@[simp]
theorem comp_vcomp {a b c d : D} {m n p : Loose a b} {q : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Globular m n) (β : Globular n p) (γ : Cell p q f g) :
    vcomp (Globular.comp α β) γ (Category.id_comp _) (Category.id_comp _) =
      vcomp α (vcomp β γ (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) :=
  PseudoDoubleCategory.vcomp_assoc α β γ _ _ _ _ _ _ _ _

/-- Associativity when an arbitrary framed cell is followed by a globular composite. -/
theorem vcomp_comp {a b c d : D} {m : Loose a b} {n p q : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) (β : Globular n p) (γ : Globular p q) :
    vcomp α (Globular.comp β γ) (Category.comp_id _) (Category.comp_id _) =
      vcomp (vcomp α β (Category.comp_id _) (Category.comp_id _)) γ
        (Category.comp_id _) (Category.comp_id _) :=
  (PseudoDoubleCategory.vcomp_assoc α β γ _ _ _ _ _ _ _ _).symm

/-- Associativity for a framed cell between two globular cells. -/
theorem vcomp_assoc {a b c d : D} {m n : Loose a b} {p q : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Globular m n) (β : Cell n p f g) (γ : Globular p q) :
    vcomp (vcomp α β (Category.id_comp _) (Category.id_comp _)) γ
        (Category.comp_id _) (Category.comp_id _) =
      vcomp α (vcomp β γ (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) :=
  PseudoDoubleCategory.vcomp_assoc α β γ _ _ _ _ _ _ _ _

@[simp]
theorem whiskerLeft_id {a b c : D} (m : Loose a b) (n : Loose b c) :
    Globular.whiskerLeft m (Globular.id n) = Globular.id (m ⊙ n) := by
  simp [whiskerLeft_def, id_def]

@[simp]
theorem whiskerLeft_comp {a b c : D} (m : Loose a b) {n₁ n₂ n₃ : Loose b c}
    (β₁ : Globular n₁ n₂) (β₂ : Globular n₂ n₃) :
    Globular.whiskerLeft m (Globular.comp β₁ β₂) =
      Globular.comp (Globular.whiskerLeft m β₁) (Globular.whiskerLeft m β₂) := by
  simp only [whiskerLeft_def, comp_def]
  nth_rw 1 [← PseudoDoubleCategory.id_vcomp (cellId m)]
  rw [PseudoDoubleCategory.interchange]

@[simp]
theorem id_whiskerRight {a b c : D} (m : Loose a b) (n : Loose b c) :
    Globular.whiskerRight (Globular.id m) n = Globular.id (m ⊙ n) := by
  simp [whiskerRight_def, id_def]

@[simp]
theorem comp_whiskerRight {a b c : D} {m₁ m₂ m₃ : Loose a b}
    (α₁ : Globular m₁ m₂) (α₂ : Globular m₂ m₃) (n : Loose b c) :
    Globular.whiskerRight (Globular.comp α₁ α₂) n =
      Globular.comp (Globular.whiskerRight α₁ n) (Globular.whiskerRight α₂ n) := by
  simp only [whiskerRight_def, comp_def]
  nth_rw 1 [← PseudoDoubleCategory.id_vcomp (cellId n)]
  rw [PseudoDoubleCategory.interchange]

/-- Left and right whiskering satisfy the exchange law. -/
theorem whisker_exchange {a b c : D} {m m' : Loose a b} {n n' : Loose b c}
    (α : Globular m m') (β : Globular n n') :
    Globular.comp (Globular.whiskerLeft m β) (Globular.whiskerRight α n') =
      Globular.comp (Globular.whiskerRight α n) (Globular.whiskerLeft m' β) := by
  simp [whiskerLeft_def, whiskerRight_def, comp_def, ← PseudoDoubleCategory.interchange]

/-- Loose composition factors as left whiskering followed by right whiskering. -/
theorem hcomp_eq_whiskerLeft_comp_whiskerRight {a b c : D} {m m' : Loose a b} {n n' : Loose b c}
    (α : Globular m m') (β : Globular n n') :
    hcomp α β = Globular.comp (Globular.whiskerLeft m β) (Globular.whiskerRight α n') := by
  simp [whiskerLeft_def, whiskerRight_def, comp_def, ← PseudoDoubleCategory.interchange]

/-- Loose composition factors as right whiskering followed by left whiskering. -/
theorem hcomp_eq_whiskerRight_comp_whiskerLeft {a b c : D} {m m' : Loose a b} {n n' : Loose b c}
    (α : Globular m m') (β : Globular n n') :
    hcomp α β = Globular.comp (Globular.whiskerRight α n) (Globular.whiskerLeft m' β) := by
  rw [hcomp_eq_whiskerLeft_comp_whiskerRight, whisker_exchange]

theorem leftUnitor_naturality {a b : D} {m n : Loose a b} (α : Globular m n) :
    Globular.comp (Globular.whiskerLeft (looseId a) α) (leftUnitor n) =
      Globular.comp (leftUnitor m) α := by
  simpa [comp_def, whiskerLeft_def] using PseudoDoubleCategory.leftUnitor_naturality α

theorem rightUnitor_naturality {a b : D} {m n : Loose a b} (α : Globular m n) :
    Globular.comp (Globular.whiskerRight α (looseId b)) (rightUnitor n) =
      Globular.comp (rightUnitor m) α := by
  simpa [comp_def, whiskerRight_def] using PseudoDoubleCategory.rightUnitor_naturality α

theorem associator_naturality_left {a b c d : D} {m m' : Loose a b}
    (α : Globular m m') (n : Loose b c) (p : Loose c d) :
    Globular.comp (Globular.whiskerRight (Globular.whiskerRight α n) p) (associator m' n p) =
      Globular.comp (associator m n p) (Globular.whiskerRight α (n ⊙ p)) := by
  simp [comp_def, whiskerRight_def]

theorem associator_naturality_middle {a b c d : D} (m : Loose a b) {n n' : Loose b c}
    (β : Globular n n') (p : Loose c d) :
    Globular.comp (Globular.whiskerRight (Globular.whiskerLeft m β) p) (associator m n' p) =
      Globular.comp (associator m n p) (Globular.whiskerLeft m (Globular.whiskerRight β p)) := by
  simp [comp_def, whiskerLeft_def, whiskerRight_def]

theorem associator_naturality_right {a b c d : D} (m : Loose a b) (n : Loose b c)
    {p p' : Loose c d} (γ : Globular p p') :
    Globular.comp (Globular.whiskerLeft (m ⊙ n) γ) (associator m n p') =
      Globular.comp (associator m n p) (Globular.whiskerLeft m (Globular.whiskerLeft n γ)) := by
  simp only [comp_def, whiskerLeft_def]
  rw [← PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.associator_naturality]

/-- The pentagon identity for globular associators. -/
theorem pentagon {a b c d e : D} (m : Loose a b) (n : Loose b c) (p : Loose c d) (q : Loose d e) :
    Globular.comp
        (Globular.comp (Globular.whiskerRight (associator m n p) q) (associator m (n ⊙ p) q))
        (Globular.whiskerLeft m (associator n p q)) =
      Globular.comp (associator (m ⊙ n) p q) (associator m n (p ⊙ q)) :=
  PseudoDoubleCategory.pentagon m n p q

/-- The triangle identity for globular unitors and associators. -/
theorem triangle {a b c : D} (m : Loose a b) (n : Loose b c) :
    Globular.comp (associator m (looseId b) n) (Globular.whiskerLeft m (leftUnitor n)) =
      Globular.whiskerRight (rightUnitor m) n :=
  PseudoDoubleCategory.triangle m n

end Lawful

end Globular

namespace PseudoDoubleCategory

section Reassociate

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Reassociate pasting with a globular first cell, preserving the middle cell's frames. -/
theorem vcomp_assoc_globular_left {a b c d e f : D}
    {m₀ m₁ : Loose a b} {m₂ : Loose c d} {m₃ : Loose e f}
    {l : a ⟶ c} {r : b ⟶ d} {l' : c ⟶ e} {r' : d ⟶ f}
    {l₂₃ l₁₂₃ : a ⟶ e} {r₂₃ r₁₂₃ : b ⟶ f}
    (α : Globular m₀ m₁) (β : Cell m₁ m₂ l r) (γ : Cell m₂ m₃ l' r')
    (hl : l ≫ l' = l₂₃) (hr : r ≫ r' = r₂₃)
    (hl' : 𝟙 a ≫ l₂₃ = l₁₂₃) (hr' : 𝟙 b ≫ r₂₃ = r₁₂₃) :
    vcomp α (vcomp β γ hl hr) hl' hr' =
      vcomp (vcomp α β (Category.id_comp _) (Category.id_comp _)) γ
        (hl.trans ((Category.id_comp _).symm.trans hl'))
        (hr.trans ((Category.id_comp _).symm.trans hr')) := by
  exact
    (vcomp_assoc α β γ (Category.id_comp _) (Category.id_comp _) hl hr _ _ hl' hr').symm

/-- Reassociate pasting with a globular middle cell, preserving the first cell's frames. -/
theorem vcomp_assoc_globular_middle {a b c d e f : D}
    {m₀ : Loose a b} {m₁ m₂ : Loose c d} {m₃ : Loose e f}
    {l : a ⟶ c} {r : b ⟶ d} {l' l₂₃ : c ⟶ e} {r' r₂₃ : d ⟶ f}
    {l₁₂₃ : a ⟶ e} {r₁₂₃ : b ⟶ f}
    (α : Cell m₀ m₁ l r) (β : Globular m₁ m₂) (γ : Cell m₂ m₃ l' r')
    (hl : 𝟙 c ≫ l' = l₂₃) (hr : 𝟙 d ≫ r' = r₂₃)
    (hl' : l ≫ l₂₃ = l₁₂₃) (hr' : r ≫ r₂₃ = r₁₂₃) :
    vcomp α (vcomp β γ hl hr) hl' hr' =
      vcomp (vcomp α β (Category.comp_id _) (Category.comp_id _)) γ
        (by simpa only [Category.id_comp] using (congrArg (l ≫ ·) hl).trans hl')
        (by simpa only [Category.id_comp] using (congrArg (r ≫ ·) hr).trans hr') :=
  (vcomp_assoc α β γ (Category.comp_id _) (Category.comp_id _) hl hr _ _ hl' hr').symm

/-- Reassociate pasting with a globular last cell and a literal first composite frame. -/
theorem vcomp_assoc_globular_right {a b c d e f : D}
    {m₀ : Loose a b} {m₁ : Loose c d} {m₂ m₃ : Loose e f}
    {l : a ⟶ c} {r : b ⟶ d} {l' l₂₃ : c ⟶ e} {r' r₂₃ : d ⟶ f}
    {l₁₂₃ : a ⟶ e} {r₁₂₃ : b ⟶ f}
    (α : Cell m₀ m₁ l r) (β : Cell m₁ m₂ l' r') (γ : Globular m₂ m₃)
    (hl : l' ≫ 𝟙 e = l₂₃) (hr : r' ≫ 𝟙 f = r₂₃)
    (hl' : l ≫ l₂₃ = l₁₂₃) (hr' : r ≫ r₂₃ = r₁₂₃) :
    vcomp α (vcomp β γ hl hr) hl' hr' =
      vcomp (vcomp α β rfl rfl) γ
        (by simpa only [Category.comp_id] using (congrArg (l ≫ ·) hl).trans hl')
        (by simpa only [Category.comp_id] using (congrArg (r ≫ ·) hr).trans hr') :=
  (vcomp_assoc α β γ rfl rfl hl hr _ _ hl' hr').symm

/-- Reassociate to the right when the middle cell is globular, retaining the last frames. -/
theorem vcomp_assoc_right_globular_middle {a b c d e f : D}
    {m₀ : Loose a b} {m₁ m₂ : Loose c d} {m₃ : Loose e f}
    {l l₁₂ : a ⟶ c} {r r₁₂ : b ⟶ d} {l' : c ⟶ e} {r' : d ⟶ f}
    {l₁₂₃ : a ⟶ e} {r₁₂₃ : b ⟶ f}
    (α : Cell m₀ m₁ l r) (β : Globular m₁ m₂) (γ : Cell m₂ m₃ l' r')
    (hl : l ≫ 𝟙 c = l₁₂) (hr : r ≫ 𝟙 d = r₁₂)
    (hl' : l₁₂ ≫ l' = l₁₂₃) (hr' : r₁₂ ≫ r' = r₁₂₃) :
    vcomp (vcomp α β hl hr) γ hl' hr' =
      vcomp α (vcomp β γ (Category.id_comp _) (Category.id_comp _))
        (by simpa only [Category.comp_id] using (congrArg (· ≫ l') hl).trans hl')
        (by simpa only [Category.comp_id] using (congrArg (· ≫ r') hr).trans hr') :=
  vcomp_assoc α β γ hl hr (Category.id_comp _) (Category.id_comp _) hl' hr' _ _

/-- Reassociate to the right when the last cell is globular, retaining the middle frames. -/
theorem vcomp_assoc_right_globular_right {a b c d e f : D}
    {m₀ : Loose a b} {m₁ : Loose c d} {m₂ m₃ : Loose e f}
    {l : a ⟶ c} {r : b ⟶ d} {l' : c ⟶ e} {r' : d ⟶ f}
    {l₁₂ l₁₂₃ : a ⟶ e} {r₁₂ r₁₂₃ : b ⟶ f}
    (α : Cell m₀ m₁ l r) (β : Cell m₁ m₂ l' r') (γ : Globular m₂ m₃)
    (hl : l ≫ l' = l₁₂) (hr : r ≫ r' = r₁₂)
    (hl' : l₁₂ ≫ 𝟙 e = l₁₂₃) (hr' : r₁₂ ≫ 𝟙 f = r₁₂₃) :
    vcomp (vcomp α β hl hr) γ hl' hr' =
      vcomp α (vcomp β γ (Category.comp_id _) (Category.comp_id _))
        (hl.trans ((Category.comp_id _).symm.trans hl'))
        (hr.trans ((Category.comp_id _).symm.trans hr')) :=
  vcomp_assoc α β γ hl hr (Category.comp_id _) (Category.comp_id _) hl' hr' _ _

/-- Reassociate to the right when the first cell is globular, retaining the total frames. -/
theorem vcomp_assoc_right_globular_left {a b c d e f : D}
    {m₀ m₁ : Loose a b} {m₂ : Loose c d} {m₃ : Loose e f}
    {l l₁₂ : a ⟶ c} {r r₁₂ : b ⟶ d} {l' : c ⟶ e} {r' : d ⟶ f}
    {l₁₂₃ : a ⟶ e} {r₁₂₃ : b ⟶ f}
    (α : Globular m₀ m₁) (β : Cell m₁ m₂ l r) (γ : Cell m₂ m₃ l' r')
    (hl : 𝟙 a ≫ l = l₁₂) (hr : 𝟙 b ≫ r = r₁₂)
    (hl' : l₁₂ ≫ l' = l₁₂₃) (hr' : r₁₂ ≫ r' = r₁₂₃) :
    vcomp (vcomp α β hl hr) γ hl' hr' =
      vcomp α (vcomp β γ
        (by simpa only [Category.id_comp] using (congrArg (· ≫ l') hl).trans hl')
        (by simpa only [Category.id_comp] using (congrArg (· ≫ r') hr).trans hr'))
        (Category.id_comp _) (Category.id_comp _) :=
  vcomp_assoc α β γ hl hr _ _ hl' hr' (Category.id_comp _) (Category.id_comp _)

/-- Decompose a horizontal composite of two cells each sandwiched by globular cells into a
vertical composite of the outer globular horizontal composites around `hcomp α β`. -/
theorem hcomp_vcomp_vcomp_globular {a a' b b' c c' : D}
    {m₀ m₁ : Loose a b} {n₁ n₂ : Loose a' b'} {p₀ p₁ : Loose b c} {q₁ q₂ : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (u₁ : Globular m₀ m₁) (α : Cell m₁ n₁ f g) (u₂ : Globular n₁ n₂)
    (v₁ : Globular p₀ p₁) (β : Cell p₁ q₁ g h) (v₂ : Globular q₁ q₂) :
    hcomp
        (vcomp (vcomp u₁ α (Category.id_comp f) (Category.id_comp g)) u₂
          (Category.comp_id f) (Category.comp_id g))
        (vcomp (vcomp v₁ β (Category.id_comp g) (Category.id_comp h)) v₂
          (Category.comp_id g) (Category.comp_id h)) =
      vcomp (hcomp u₁ v₁)
        (vcomp (hcomp α β) (hcomp u₂ v₂) (Category.comp_id f) (Category.comp_id h))
        (Category.id_comp f) (Category.id_comp h) := by
  rw [interchange, interchange, vcomp_assoc_right_globular_left]

/-- Decompose a horizontal composite of `vcomp u α` and `vcomp β v` where `u` and `v` are
globular. -/
theorem hcomp_vcomp_globular_left_right {a a' b b' c c' : D}
    {m₀ m₁ : Loose a b} {n₁ : Loose a' b'} {p₁ : Loose b c} {q₁ q₂ : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (u : Globular m₀ m₁) (α : Cell m₁ n₁ f g) (β : Cell p₁ q₁ g h) (v : Globular q₁ q₂)
    {hf₁ : 𝟙 a ≫ f = f} {hg₁ : 𝟙 b ≫ g = g} {hg₂ : g ≫ 𝟙 b' = g} {hh₂ : h ≫ 𝟙 c' = h} :
    hcomp (vcomp u α hf₁ hg₁) (vcomp β v hg₂ hh₂) =
      vcomp (Globular.whiskerRight u p₁)
        (vcomp (hcomp α β) (Globular.whiskerLeft n₁ v)
          (Category.comp_id f) (Category.comp_id h))
        (Category.id_comp f) (Category.id_comp h) := by
  simpa only [vcomp_id, id_vcomp, ← Globular.whiskerRight_def, ← Globular.whiskerLeft_def] using
    hcomp_vcomp_vcomp_globular u α (cellId n₁) (cellId p₁) β v

/-- Decompose a horizontal composite of `vcomp α u` and `vcomp v β` where `u` and `v` are
globular. -/
theorem hcomp_vcomp_globular_right_left {a a' b b' c c' : D}
    {m₁ : Loose a b} {n₁ n₂ : Loose a' b'} {p₀ p₁ : Loose b c} {q₁ : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : Cell m₁ n₁ f g) (u : Globular n₁ n₂) (v : Globular p₀ p₁) (β : Cell p₁ q₁ g h)
    {hf₁ : f ≫ 𝟙 a' = f} {hg₁ : g ≫ 𝟙 b' = g} {hg₂ : 𝟙 b ≫ g = g} {hh₂ : 𝟙 c ≫ h = h} :
    hcomp (vcomp α u hf₁ hg₁) (vcomp v β hg₂ hh₂) =
      vcomp (Globular.whiskerLeft m₁ v)
        (vcomp (hcomp α β) (Globular.whiskerRight u q₁)
          (Category.comp_id f) (Category.comp_id h))
        (Category.id_comp f) (Category.id_comp h) := by
  simpa only [vcomp_id, id_vcomp, ← Globular.whiskerRight_def, ← Globular.whiskerLeft_def] using
    hcomp_vcomp_vcomp_globular (cellId m₁) α u v β (cellId q₁)

/-- Decompose a horizontal composite of `vcomp u α` and `vcomp β v` into `Globular.comp` form
when the outer tight morphisms `f : a ⟶ a` and `h : c ⟶ c` satisfy `f = 𝟙 a` and `h = 𝟙 c`, which
makes the middle horizontal composite `hcomp α β` globular after casting. -/
theorem hcomp_vcomp_globular_left_right_of_eq_id {a b c b' : D}
    {m₀ m₁ : Loose a b} {n₁ : Loose a b'} {p₁ : Loose b c} {q₁ q₂ : Loose b' c}
    {f : a ⟶ a} {g : b ⟶ b'} {h : c ⟶ c}
    (u : Globular m₀ m₁) (α : Cell m₁ n₁ f g) (β : Cell p₁ q₁ g h) (v : Globular q₁ q₂)
    (hf : f = 𝟙 a := by cat_disch) (hh : h = 𝟙 c := by cat_disch)
    {hf₁ : 𝟙 a ≫ f = 𝟙 a} {hg₁ : 𝟙 b ≫ g = g}
    {hg₂ : g ≫ 𝟙 b' = g} {hh₂ : h ≫ 𝟙 c = 𝟙 c} :
    hcomp (vcomp u α hf₁ hg₁) (vcomp β v hg₂ hh₂) =
      Globular.comp (Globular.whiskerRight u p₁)
        (Globular.comp ((hcomp α β).cast hf hh) (Globular.whiskerLeft n₁ v)) := by
  subst hf hh
  simpa only [Cell.cast_rfl, ← Globular.comp_def] using
    hcomp_vcomp_globular_left_right u α β v

/-- Decompose a horizontal composite of `vcomp α u` and `vcomp v β` into `Globular.comp` form
when the outer tight morphisms `f : a ⟶ a` and `h : c ⟶ c` satisfy `f = 𝟙 a` and `h = 𝟙 c`, which
makes the middle horizontal composite `hcomp α β` globular after casting. -/
theorem hcomp_vcomp_globular_right_left_of_eq_id {a b c b' : D}
    {m₁ : Loose a b} {n₁ n₂ : Loose a b'} {p₀ p₁ : Loose b c} {q₁ : Loose b' c}
    {f : a ⟶ a} {g : b ⟶ b'} {h : c ⟶ c}
    (α : Cell m₁ n₁ f g) (u : Globular n₁ n₂) (v : Globular p₀ p₁) (β : Cell p₁ q₁ g h)
    (hf : f = 𝟙 a := by cat_disch) (hh : h = 𝟙 c := by cat_disch)
    {hf₁ : f ≫ 𝟙 a = 𝟙 a} {hg₁ : g ≫ 𝟙 b' = g}
    {hg₂ : 𝟙 b ≫ g = g} {hh₂ : 𝟙 c ≫ h = 𝟙 c} :
    hcomp (vcomp α u hf₁ hg₁) (vcomp v β hg₂ hh₂) =
      Globular.comp (Globular.whiskerLeft m₁ v)
        (Globular.comp ((hcomp α β).cast hf hh) (Globular.whiskerRight u q₁)) := by
  subst hf hh
  simpa only [Cell.cast_rfl, ← Globular.comp_def] using
    hcomp_vcomp_globular_right_left α u v β

/-- Factor a globular cell `u` off the top of the right factor in a horizontal composite with
`cellId m`, casting the tight frames of `cellId m` to `f` and `g` (`hf : f = 𝟙 a`,
`hg : g = 𝟙 b`). -/
theorem hcomp_cellId_vcomp_globular_left {a b c c' : D}
    (m : Loose a b) {p₀ p₁ : Loose b c} {q₁ : Loose b c'}
    {f : a ⟶ a} {g : b ⟶ b} {h h' : c ⟶ c'}
    (u : Globular p₀ p₁) (β : Cell p₁ q₁ g h)
    (hf : f = 𝟙 a := by cat_disch) (hg : g = 𝟙 b := by cat_disch)
    {hg' : 𝟙 b ≫ g = 𝟙 b} (hh' : 𝟙 c ≫ h = h') :
    hcomp (cellId m) (vcomp u β hg' hh') =
      vcomp (Globular.whiskerLeft m u) (hcomp ((cellId m).cast hf.symm hg.symm) β)
        (by rw [Category.id_comp, hf]) hh' := by
  subst hf hg
  obtain rfl := (Category.id_comp h).symm.trans hh'
  simpa only [Cell.cast_rfl, hcomp_cellId, vcomp_id, id_vcomp, Globular.whiskerLeft_def] using
    hcomp_vcomp_vcomp_globular (cellId m) (cellId m) (cellId m) u β (cellId q₁)

/-- Factor a globular cell `u` off the top of the left factor in a horizontal composite with
`cellId p`, casting the tight frames of `cellId p` to `g` and `h` (`hg : g = 𝟙 b`,
`hh : h = 𝟙 c`). -/
theorem hcomp_vcomp_globular_left_cellId {a a' b c : D}
    {m₀ m₁ : Loose a b} {n₁ : Loose a' b} (p : Loose b c)
    {f f' : a ⟶ a'} {g : b ⟶ b} {h : c ⟶ c}
    (u : Globular m₀ m₁) (α : Cell m₁ n₁ f g)
    (hg : g = 𝟙 b := by cat_disch) (hh : h = 𝟙 c := by cat_disch)
    (hf' : 𝟙 a ≫ f = f') {hg' : 𝟙 b ≫ g = 𝟙 b} :
    hcomp (vcomp u α hf' hg') (cellId p) =
      vcomp (Globular.whiskerRight u p) (hcomp α ((cellId p).cast hg.symm hh.symm))
        hf' (by rw [Category.id_comp, hh]) := by
  subst hg hh
  obtain rfl := (Category.id_comp f).symm.trans hf'
  simpa only [Cell.cast_rfl, hcomp_cellId, vcomp_id, id_vcomp, Globular.whiskerRight_def] using
    hcomp_vcomp_vcomp_globular u α (cellId n₁) (cellId p) (cellId p) (cellId p)

/-- Factor a globular cell `u` off the bottom of the left factor in a horizontal composite with
`cellId p`, casting the tight frames of `cellId p` to `g` and `h` (`hg : g = 𝟙 b`,
`hh : h = 𝟙 c`). -/
theorem hcomp_vcomp_globular_right_cellId {a a' b c : D}
    {m₁ : Loose a b} {n₁ n₂ : Loose a' b} (p : Loose b c)
    {f f' : a ⟶ a'} {g : b ⟶ b} {h : c ⟶ c}
    (α : Cell m₁ n₁ f g) (u : Globular n₁ n₂)
    (hg : g = 𝟙 b := by cat_disch) (hh : h = 𝟙 c := by cat_disch)
    (hf' : f ≫ 𝟙 a' = f') {hg' : g ≫ 𝟙 b = 𝟙 b} :
    hcomp (vcomp α u hf' hg') (cellId p) =
      vcomp (hcomp α ((cellId p).cast hg.symm hh.symm)) (Globular.whiskerRight u p)
        hf' (by rw [hh, Category.comp_id]) := by
  subst hg hh
  obtain rfl := (Category.comp_id f).symm.trans hf'
  simpa only [Cell.cast_rfl, hcomp_cellId, vcomp_id, id_vcomp, Globular.whiskerRight_def] using
    hcomp_vcomp_vcomp_globular (cellId m₁) α u (cellId p) (cellId p) (cellId p)

/-- Factor a globular cell `u` off the bottom of the right factor in a horizontal composite with
`cellId m`, casting the tight frames of `cellId m` to `f` and `g` (`hf : f = 𝟙 a`,
`hg : g = 𝟙 b`). -/
theorem hcomp_cellId_vcomp_globular_right {a b c c' : D}
    (m : Loose a b) {p₁ : Loose b c} {q₁ q₂ : Loose b c'}
    {f : a ⟶ a} {g : b ⟶ b} {h h' : c ⟶ c'}
    (β : Cell p₁ q₁ g h) (u : Globular q₁ q₂)
    (hf : f = 𝟙 a := by cat_disch) (hg : g = 𝟙 b := by cat_disch)
    {hg' : g ≫ 𝟙 b = 𝟙 b} (hh' : h ≫ 𝟙 c' = h') :
    hcomp (cellId m) (vcomp β u hg' hh') =
      vcomp (hcomp ((cellId m).cast hf.symm hg.symm) β) (Globular.whiskerLeft m u)
        (by rw [hf, Category.comp_id]) hh' := by
  subst hf hg
  obtain rfl := (Category.comp_id h).symm.trans hh'
  simpa only [Cell.cast_rfl, hcomp_cellId, vcomp_id, id_vcomp, Globular.whiskerLeft_def] using
    hcomp_vcomp_vcomp_globular (cellId m) (cellId m) (cellId m) (cellId p₁) β u

end Reassociate

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A naturality square with globular sides commutes up to heterogeneous equality before
normalizing its composite tight frames. -/
theorem vcomp_naturality_heq {a b c d : D} {m m' : Loose a b} {n n' : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) (β : Cell m' n' f g)
    (η : Globular m m') (θ : Globular n n')
    (h : vcomp α θ (Category.comp_id _) (Category.comp_id _) =
      vcomp η β (Category.id_comp _) (Category.id_comp _)) :
    vcomp α θ rfl rfl ≍ vcomp η β rfl rfl :=
  (vcomp_heq_vcomp _ _ rfl rfl (Category.comp_id _) (Category.comp_id _)).trans
    ((heq_of_eq h).trans
      (vcomp_heq_vcomp _ _ (Category.id_comp _) (Category.id_comp _) rfl rfl))

end PseudoDoubleCategory

/-! ### The globular hom-category -/

section LooseHom

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Loose arrows with fixed endpoints, viewed as objects of their globular hom-category.
The body is exposed so a loose arrow can be used directly as an object of this category. -/
@[expose, implicit_reducible]
def LooseHom (a b : D) : Type w := Loose a b

instance LooseHom.category {a b : D} : Category.{x} (LooseHom a b) where
  Hom m n := Globular m n
  id m := Globular.id m
  comp α β := Globular.comp α β
  id_comp := Globular.id_comp
  comp_id := Globular.comp_id
  assoc := Globular.comp_assoc

@[simp]
theorem LooseHom.id_def {a b : D} (m : LooseHom a b) : 𝟙 m = cellId m :=
  Globular.id_def m

@[simp]
theorem LooseHom.comp_def {a b : D} {m n p : LooseHom a b} (α : m ⟶ n) (β : n ⟶ p) :
    α ≫ β = vcomp α β (Category.id_comp _) (Category.id_comp _) :=
  Globular.comp_def α β

end LooseHom

namespace PseudoDoubleCategory

/-- A naturality square with equality globular sides commutes exactly when its cells agree
heterogeneously. -/
theorem vcomp_eqToHom_eq_eqToHom_vcomp_iff_heq {D : Type u} [Category.{v} D]
    [PseudoDoubleCategory.{u, v, w, x} D] {a b c d : D}
    {m m' : Loose a b} {n n' : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (hm : m = m') (hn : n = n') (α : Cell m n f g) (β : Cell m' n' f g) :
    vcomp α (eqToHom (C := LooseHom c d) hn) (Category.comp_id f) (Category.comp_id g) =
      vcomp (eqToHom (C := LooseHom a b) hm) β (Category.id_comp f) (Category.id_comp g) ↔
      α ≍ β := by
  subst hm hn
  simp [eqToHom_refl]

end PseudoDoubleCategory

end TauCeti
