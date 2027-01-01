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
* `TauCeti.LooseHom`: the category of loose arrows with fixed endpoints and globular cells,
  together with endpoint transport (`LooseHom.castFunctor`) and equality-frame conversion
  (`LooseHom.globularOfEqToHom`).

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

/-- Vertically composing a frame-cast globular cell on the left with a globular cell transports
the frame cast outside `Globular.comp`. -/
theorem vcomp_cast_left {a b : D} {m n p : Loose a b} {f f' : a ⟶ a} {g g' : b ⟶ b}
    (α : Globular m n) (β : Globular n p) (hf : 𝟙 a = f) (hg : 𝟙 b = g)
    (hf' : f ≫ 𝟙 a = f') (hg' : g ≫ 𝟙 b = g') :
    vcomp (α.cast hf hg) β hf' hg' =
      (Globular.comp α β).cast (hf.trans ((Category.comp_id f).symm.trans hf'))
        (hg.trans ((Category.comp_id g).symm.trans hg')) := by
  subst hf hg
  have h1 : f' = 𝟙 a := hf'.symm.trans (Category.comp_id _)
  have h2 : g' = 𝟙 b := hg'.symm.trans (Category.comp_id _)
  subst h1 h2
  rfl

/-- Vertically composing a globular cell on the left with a frame-cast globular cell transports
the frame cast outside `Globular.comp`. -/
theorem vcomp_cast_right {a b : D} {m n p : Loose a b} {f f' : a ⟶ a} {g g' : b ⟶ b}
    (α : Globular m n) (β : Globular n p) (hf : 𝟙 a = f) (hg : 𝟙 b = g)
    (hf' : 𝟙 a ≫ f = f') (hg' : 𝟙 b ≫ g = g') :
    vcomp α (β.cast hf hg) hf' hg' =
      (Globular.comp α β).cast (hf.trans ((Category.id_comp f).symm.trans hf'))
        (hg.trans ((Category.id_comp g).symm.trans hg')) := by
  subst hf hg
  have h1 : f' = 𝟙 a := hf'.symm.trans (Category.id_comp _)
  have h2 : g' = 𝟙 b := hg'.symm.trans (Category.id_comp _)
  subst h1 h2
  rfl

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

namespace Globular

/-- Equality cells compose by transitivity of the loose-arrow equalities. -/
@[simp]
theorem eqToHom_trans {a b : D} {m n p : LooseHom a b} (h : m = n) (k : n = p) :
    Globular.comp (eqToHom h) (eqToHom k) = eqToHom (h.trans k) :=
  CategoryTheory.eqToHom_trans h k

/-- Left whiskering of an equality cell is the equality cell of the loose composites. -/
@[simp]
theorem whiskerLeft_eqToHom {a b c : D} (m : Loose a b) {n p : LooseHom b c} (h : n = p) :
    Globular.whiskerLeft m (eqToHom h) = eqToHom (C := LooseHom a c) (congrArg (m ⊙ ·) h) := by
  cases h
  exact whiskerLeft_id m n

/-- Right whiskering of an equality cell is the equality cell of the loose composites. -/
@[simp]
theorem eqToHom_whiskerRight {a b c : D} {m n : LooseHom a b} (h : m = n) (p : Loose b c) :
    Globular.whiskerRight (eqToHom h) p = eqToHom (C := LooseHom a c) (congrArg (· ⊙ p) h) := by
  cases h
  exact id_whiskerRight m p

end Globular

/-- Transport the globular hom-category along equalities of its two endpoints. -/
-- Exposed so `(LooseHom.castFunctor ha hb).obj m` reduces definitionally to `m.cast ha hb` in
-- morphism types (such as `castFunctor_map`, `globularOfEqToHom_naturality`,
-- `globularOfEqToHom_vcomp`, and `PrelaxTightTrans.toHomNatTrans`).
@[expose]
def LooseHom.castFunctor {a b a' b' : D} (ha : a = a') (hb : b = b') :
    LooseHom a b ⥤ LooseHom a' b' where
  obj m := m.cast ha hb
  map α := α.castEndpoints ha hb ha hb (by subst ha; rfl) (by subst hb; rfl)
  map_id _ := by subst ha hb; rfl
  map_comp _ _ := by subst ha hb; rfl

@[simp]
theorem LooseHom.castFunctor_rfl (a b : D) :
    LooseHom.castFunctor (rfl : a = a) (rfl : b = b) = 𝟭 _ :=
  (rfl)

@[simp]
theorem LooseHom.castFunctor_obj {a b a' b' : D} (ha : a = a') (hb : b = b')
    (m : LooseHom a b) : (LooseHom.castFunctor ha hb).obj m = m.cast ha hb :=
  (rfl)

@[simp]
theorem LooseHom.castFunctor_map {a b a' b' : D} (ha : a = a') (hb : b = b')
    {m n : LooseHom a b} (α : m ⟶ n) :
    (LooseHom.castFunctor ha hb).map α =
      α.castEndpoints ha hb ha hb (by subst ha; rfl) (by subst hb; rfl) :=
  (rfl)

/-- Endpoint transport does not change the underlying cell, up to heterogeneous equality. -/
theorem LooseHom.castFunctor_map_heq {a b a' b' : D} (ha : a = a') (hb : b = b')
    {m n : LooseHom a b} (α : m ⟶ n) : (LooseHom.castFunctor ha hb).map α ≍ α :=
  Cell.castEndpoints_heq α ha hb ha hb _ _

/-- Consecutive endpoint transports compose to transport along the composite equalities. -/
@[simp]
theorem LooseHom.castFunctor_comp_castFunctor {a b a' b' a'' b'' : D}
    (ha : a = a') (hb : b = b') (ha' : a' = a'') (hb' : b' = b'') :
    LooseHom.castFunctor ha hb ⋙ LooseHom.castFunctor ha' hb' =
      LooseHom.castFunctor (ha.trans ha') (hb.trans hb') := by
  subst ha hb ha' hb'
  exact Functor.id_comp _

/-- Regard a cell with equality frames as a globular cell by transporting its lower edge. -/
def LooseHom.globularOfEqToHom {a b c d : D} (ha : a = c) (hb : b = d)
    {m : LooseHom a b} {n : LooseHom c d} (α : Cell m n (eqToHom ha) (eqToHom hb)) :
    Globular m (n.cast ha.symm hb.symm) :=
  α.castEndpoints rfl rfl ha.symm hb.symm (eqToHom_heq_id_dom _ _ ha) (eqToHom_heq_id_dom _ _ hb)

@[simp]
theorem LooseHom.globularOfEqToHom_rfl {a b : D} {m n : LooseHom a b} (α : Globular m n) :
    LooseHom.globularOfEqToHom rfl rfl α = α :=
  (rfl)

/-- The globular cell obtained from equality frames retains the original cell. -/
theorem LooseHom.globularOfEqToHom_heq {a b c d : D} (ha : a = c) (hb : b = d)
    {m : LooseHom a b} {n : LooseHom c d} (α : Cell m n (eqToHom ha) (eqToHom hb)) :
    LooseHom.globularOfEqToHom ha hb α ≍ α :=
  Cell.castEndpoints_heq α rfl rfl ha.symm hb.symm _ _

/-- Equality-frame transport detects equality of cells. -/
@[simp]
theorem LooseHom.globularOfEqToHom_inj {a b c d : D} (ha : a = c) (hb : b = d)
    {m : LooseHom a b} {n : LooseHom c d}
    {α β : Cell m n (eqToHom ha) (eqToHom hb)} :
    LooseHom.globularOfEqToHom ha hb α = LooseHom.globularOfEqToHom ha hb β ↔ α = β := by
  subst ha hb
  rfl

/-- A commuting square with equality frames gives a naturality square in a hom-category. -/
theorem LooseHom.globularOfEqToHom_naturality {a b c d : D} (ha : a = c) (hb : b = d)
    {m m' : LooseHom a b} {n n' : LooseHom c d}
    (α : m ⟶ m') (β : n ⟶ n')
    (η : Cell m n (eqToHom ha) (eqToHom hb))
    (θ : Cell m' n' (eqToHom ha) (eqToHom hb))
    (h : vcomp α θ (Category.id_comp _) (Category.id_comp _) =
      vcomp η β (Category.comp_id _) (Category.comp_id _)) :
    α ≫ LooseHom.globularOfEqToHom ha hb θ =
      LooseHom.globularOfEqToHom ha hb η ≫ (LooseHom.castFunctor ha.symm hb.symm).map β := by
  subst ha hb
  exact (LooseHom.comp_def α θ).trans (h.trans (LooseHom.comp_def η β).symm)

/-- Vertical composition of equality-frame cells corresponds to composition of their globular
transports in the hom-category. -/
theorem LooseHom.globularOfEqToHom_vcomp {a b c d e e' : D}
    (ha₁ : a = c) (hb₁ : b = d) (ha₂ : c = e) (hb₂ : d = e')
    {m : LooseHom a b} {n : LooseHom c d} {p : LooseHom e e'}
    (α : Cell m n (eqToHom ha₁) (eqToHom hb₁))
    (β : Cell n p (eqToHom ha₂) (eqToHom hb₂)) :
    LooseHom.globularOfEqToHom (ha₁.trans ha₂) (hb₁.trans hb₂)
        (vcomp α β (eqToHom_trans ha₁ ha₂) (eqToHom_trans hb₁ hb₂)) =
      LooseHom.globularOfEqToHom ha₁ hb₁ α ≫
        (LooseHom.castFunctor ha₁.symm hb₁.symm).map (LooseHom.globularOfEqToHom ha₂ hb₂ β) ≫
        eqToHom (Loose.cast_cast p ha₂.symm hb₂.symm ha₁.symm hb₁.symm) := by
  subst ha₁ hb₁ ha₂ hb₂
  dsimp only [LooseHom.castFunctor]
  apply eq_of_heq
  refine (LooseHom.globularOfEqToHom_heq _ _ _).trans ?_
  rw [LooseHom.comp_def, LooseHom.comp_def]
  refine (PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl rfl rfl rfl rfl ?_ ?_ _ _ _ _).symm
  · exact LooseHom.globularOfEqToHom_heq _ _ _
  · refine (PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl rfl rfl rfl rfl
      ((Cell.castEndpoints_heq _ _ _ _ _ _ _).trans (LooseHom.globularOfEqToHom_heq _ _ _))
      ((eqToHom_heq_id_dom _ _ _).trans (heq_of_eq (LooseHom.id_def _)))
      _ _ (Category.comp_id _) (Category.comp_id _)).trans ?_
    exact heq_of_eq (PseudoDoubleCategory.vcomp_id β)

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

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Right whiskering by an identity cell preserves tight composition. -/
theorem hcomp_vcomp_cellId {a₁ a₂ a₃ b c : D}
    {m₁ : Loose a₁ b} {m₂ : Loose a₂ b} {m₃ : Loose a₃ b} {q : Loose b c}
    {f₁ : a₁ ⟶ a₂} {f₂ : a₂ ⟶ a₃} {f₃ : a₁ ⟶ a₃} (hf : f₁ ≫ f₂ = f₃)
    (α : Cell m₁ m₂ f₁ (𝟙 b)) (β : Cell m₂ m₃ f₂ (𝟙 b)) :
    hcomp (vcomp α β hf (Category.id_comp (𝟙 b))) (cellId q) =
      vcomp (hcomp α (cellId q)) (hcomp β (cellId q)) hf (Category.id_comp (𝟙 c)) := by
  have hi := PseudoDoubleCategory.interchange α β (cellId q) (cellId q)
    hf (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 c))
  rw [PseudoDoubleCategory.vcomp_id] at hi
  exact hi

/-- Loose composition with a tight composite on the right factors as a tight composite of loose
composites, with the second factor whiskered on the left by the identity cell on `n`. -/
theorem hcomp_vcomp_right {a b c a' b' d' c' : D}
    {m : Loose a b} {n : Loose a' b'} {m' : Loose b c} {n₁' : Loose b' d'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h₁ : c ⟶ d'} {h₂ : d' ⟶ c'} {h₃ : c ⟶ c'}
    (α : Cell m n f g) (β₁ : Cell m' n₁' g h₁) (β₂ : Cell n₁' n' (𝟙 b') h₂) (hh : h₁ ≫ h₂ = h₃) :
    hcomp α (vcomp β₁ β₂ (Category.comp_id g) hh) =
      vcomp (hcomp α β₁) (hcomp (cellId n) β₂) (Category.comp_id f) hh := by
  have hi := PseudoDoubleCategory.interchange α (cellId n) β₁ β₂
    (Category.comp_id f) (Category.comp_id g) hh
  rw [PseudoDoubleCategory.vcomp_id] at hi
  exact hi

/-- Interchange two horizontal composites whose right factors are cast identity cells on `q`. -/
theorem vcomp_hcomp_cellId_cast_right
    {a₁ a₂ a₃ b c : D} {m₁ : Loose a₁ b} {m₂ : Loose a₂ b} {m₃ : Loose a₃ b} {q : Loose b c}
    {f₁ : a₁ ⟶ a₂} {f₂ : a₂ ⟶ a₃} {f₃ : a₁ ⟶ a₃}
    {g₁ g₂ : b ⟶ b} {h₁ h₂ h₃ : c ⟶ c}
    (α : Cell m₁ m₂ f₁ g₁) (β : Cell m₂ m₃ f₂ g₂)
    (hg₁ : 𝟙 b = g₁) (hh₁ : 𝟙 c = h₁) (hg₂ : 𝟙 b = g₂) (hh₂ : 𝟙 c = h₂)
    (hf : f₁ ≫ f₂ = f₃) (hh : h₁ ≫ h₂ = h₃) :
    vcomp (hcomp α ((cellId q).cast hg₁ hh₁)) (hcomp β ((cellId q).cast hg₂ hh₂)) hf hh =
      (hcomp (vcomp α β hf (by rw [← hg₁, ← hg₂, Category.id_comp])) (cellId q)).cast
        rfl (by rw [← hh, ← hh₁, ← hh₂, Category.id_comp]) := by
  subst hg₁ hh₁ hg₂ hh₂
  obtain rfl : h₃ = 𝟙 c := hh.symm.trans (Category.id_comp _)
  simp only [Cell.cast_rfl]
  exact (hcomp_vcomp_cellId hf α β).symm

/-- Interchange two horizontal composites whose left factors are cast identity cells on `q`. -/
theorem vcomp_hcomp_cellId_cast_left
    {a b c₁ c₂ c₃ : D} {q : Loose a b} {m₁ : Loose b c₁} {m₂ : Loose b c₂} {m₃ : Loose b c₃}
    {f₁ f₂ f₃ : a ⟶ a} {g₁ g₂ : b ⟶ b}
    {h₁ : c₁ ⟶ c₂} {h₂ : c₂ ⟶ c₃} {h₃ : c₁ ⟶ c₃}
    (α : Cell m₁ m₂ g₁ h₁) (β : Cell m₂ m₃ g₂ h₂)
    (hf₁ : 𝟙 a = f₁) (hg₁ : 𝟙 b = g₁) (hf₂ : 𝟙 a = f₂) (hg₂ : 𝟙 b = g₂)
    (hf : f₁ ≫ f₂ = f₃) (hh : h₁ ≫ h₂ = h₃) :
    vcomp (hcomp ((cellId q).cast hf₁ hg₁) α) (hcomp ((cellId q).cast hf₂ hg₂) β) hf hh =
      (hcomp (cellId q) (vcomp α β (by rw [← hg₁, ← hg₂, Category.id_comp]) hh)).cast
        (by rw [← hf, ← hf₁, ← hf₂, Category.id_comp]) rfl := by
  subst hf₁ hg₁ hf₂ hg₂
  obtain rfl : f₃ = 𝟙 a := hf.symm.trans (Category.id_comp _)
  simp only [Cell.cast_rfl]
  have hi := interchange (cellId q) (cellId q) α β
    (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) hh
  rw [vcomp_id] at hi
  exact hi.symm

/-- Horizontal composition of `vcomp α u` on the left with `vcomp v β` on the right, for globular
`α` and `β`, factors by whiskering `α` before `hcomp u v` and `β` after it. -/
theorem hcomp_vcomp_globular_left_right
    {a b c a' b' c' : D} {m₀ m₁ : Loose a b} {n : Loose b c} {p : Loose a' b'}
    {m₂ m₃ : Loose b' c'} {f₁ f₁' : a ⟶ a'} {f₂ : b ⟶ b'} {f₃ f₃' : c ⟶ c'}
    (α : Globular m₀ m₁) (u : Cell m₁ p f₁ f₂) (v : Cell n m₂ f₂ f₃) (β : Globular m₂ m₃)
    (hf₁ : 𝟙 a ≫ f₁ = f₁') (hf₃ : f₃ ≫ 𝟙 c' = f₃') :
    hcomp (vcomp α u hf₁ (Category.id_comp f₂)) (vcomp v β (Category.comp_id f₂) hf₃) =
      vcomp
        (vcomp (Globular.whiskerRight α n) (hcomp u v) hf₁ (Category.id_comp f₃))
        (Globular.whiskerLeft p β) (Category.comp_id f₁') hf₃ := by
  have ih1 :
      vcomp (hcomp α (cellId n)) (hcomp u v) hf₁ (Category.id_comp f₃) =
        hcomp (vcomp α u hf₁ (Category.id_comp f₂))
          (vcomp (cellId n) v (Category.id_comp f₂) (Category.id_comp f₃)) :=
    (interchange _ _ _ _ _ _ _).symm
  have ih2 :
      vcomp
        (hcomp (vcomp α u hf₁ (Category.id_comp f₂))
          (vcomp (cellId n) v (Category.id_comp f₂) (Category.id_comp f₃)))
        (hcomp (cellId p) β) (Category.comp_id f₁') hf₃ =
      hcomp
        (vcomp (vcomp α u hf₁ (Category.id_comp f₂)) (cellId p)
          (Category.comp_id f₁') (Category.comp_id f₂))
        (vcomp (vcomp (cellId n) v (Category.id_comp f₂) (Category.id_comp f₃)) β
          (Category.comp_id f₂) hf₃) :=
    (interchange _ _ _ _ _ _ _).symm
  symm
  rw [Globular.whiskerRight_def, Globular.whiskerLeft_def, ih1, ih2, id_vcomp, vcomp_id]

/-- Horizontal composition of `vcomp v β` on the left with `vcomp α u` on the right, for globular
`α` and `β`, factors by whiskering `α` before `hcomp v u` and `β` after it. -/
theorem hcomp_vcomp_globular_right_left
    {a b c a' b' c' : D} {n : Loose a b} {m₀ m₁ : Loose b c} {m₂ m₃ : Loose a' b'}
    {p : Loose b' c'} {f₁ f₁' : a ⟶ a'} {f₂ : b ⟶ b'} {f₃ f₃' : c ⟶ c'}
    (v : Cell n m₂ f₁ f₂) (β : Globular m₂ m₃) (α : Globular m₀ m₁) (u : Cell m₁ p f₂ f₃)
    (hf₁ : f₁ ≫ 𝟙 a' = f₁') (hf₃ : 𝟙 c ≫ f₃ = f₃') :
    hcomp (vcomp v β hf₁ (Category.comp_id f₂)) (vcomp α u (Category.id_comp f₂) hf₃) =
      vcomp
        (vcomp (Globular.whiskerLeft n α) (hcomp v u) (Category.id_comp f₁) hf₃)
        (Globular.whiskerRight β p) hf₁ (Category.comp_id f₃') := by
  have ih1 :
      vcomp (hcomp (cellId n) α) (hcomp v u) (Category.id_comp f₁) hf₃ =
        hcomp (vcomp (cellId n) v (Category.id_comp f₁) (Category.id_comp f₂))
          (vcomp α u (Category.id_comp f₂) hf₃) :=
    (interchange _ _ _ _ _ _ _).symm
  have ih2 :
      vcomp
        (hcomp (vcomp (cellId n) v (Category.id_comp f₁) (Category.id_comp f₂))
          (vcomp α u (Category.id_comp f₂) hf₃))
        (hcomp β (cellId p)) hf₁ (Category.comp_id f₃') =
      hcomp
        (vcomp (vcomp (cellId n) v (Category.id_comp f₁) (Category.id_comp f₂)) β
          hf₁ (Category.comp_id f₂))
        (vcomp (vcomp α u (Category.id_comp f₂) hf₃) (cellId p)
          (Category.comp_id f₂) (Category.comp_id f₃')) :=
    (interchange _ _ _ _ _ _ _).symm
  symm
  rw [Globular.whiskerLeft_def, Globular.whiskerRight_def, ih1, ih2, id_vcomp, vcomp_id]

/-- Horizontal composition of a cell `u` conjugated by globular cells `α` and `β` on the left with
a cell `v` on the right factors by whiskering `α` before `hcomp u v` and `β` after it. -/
theorem hcomp_vcomp_globular_vcomp_globular_left
    {a b c a' b' c' : D} {m₀ m₁ : Loose a b} {p₀ p₁ : Loose a' b'} {n : Loose b c}
    {q : Loose b' c'} {f₁ : a ⟶ a'} {f₂ : b ⟶ b'} {f₃ : c ⟶ c'}
    (α : Globular m₀ m₁) (u : Cell m₁ p₀ f₁ f₂) (β : Globular p₀ p₁) (v : Cell n q f₂ f₃) :
    hcomp (vcomp (vcomp α u (Category.id_comp f₁) (Category.id_comp f₂)) β
        (Category.comp_id f₁) (Category.comp_id f₂)) v =
      vcomp (vcomp (Globular.whiskerRight α n) (hcomp u v)
          (Category.id_comp f₁) (Category.id_comp f₃))
        (Globular.whiskerRight β q) (Category.comp_id f₁) (Category.comp_id f₃) := by
  have ih1 := interchange (vcomp α u (Category.id_comp f₁) (Category.id_comp f₂)) β
    (vcomp (cellId n) v (Category.id_comp f₂) (Category.id_comp f₃)) (cellId q)
    (Category.comp_id f₁) (Category.comp_id f₂) (Category.comp_id f₃)
  have ih2 := interchange α u (cellId n) v
    (Category.id_comp f₁) (Category.id_comp f₂) (Category.id_comp f₃)
  rw [id_vcomp, vcomp_id] at ih1
  rw [id_vcomp] at ih2
  rw [ih1, ih2, Globular.whiskerRight_def, Globular.whiskerRight_def]

/-- Horizontal composition of a cell `u` on the left with a cell `v` conjugated by globular cells
`α` and `β` on the right factors by whiskering `α` before `hcomp u v` and `β` after it. -/
theorem hcomp_vcomp_globular_vcomp_globular_right
    {a b c a' b' c' : D} {m : Loose a b} {p : Loose a' b'} {n₀ n₁ : Loose b c}
    {q₀ q₁ : Loose b' c'} {f₁ : a ⟶ a'} {f₂ : b ⟶ b'} {f₃ : c ⟶ c'}
    (u : Cell m p f₁ f₂) (α : Globular n₀ n₁) (v : Cell n₁ q₀ f₂ f₃) (β : Globular q₀ q₁) :
    hcomp u (vcomp (vcomp α v (Category.id_comp f₂) (Category.id_comp f₃)) β
        (Category.comp_id f₂) (Category.comp_id f₃)) =
      vcomp (vcomp (Globular.whiskerLeft m α) (hcomp u v)
          (Category.id_comp f₁) (Category.id_comp f₃))
        (Globular.whiskerLeft p β) (Category.comp_id f₁) (Category.comp_id f₃) := by
  have ih1 := interchange (vcomp (cellId m) u (Category.id_comp f₁) (Category.id_comp f₂))
    (cellId p) (vcomp α v (Category.id_comp f₂) (Category.id_comp f₃)) β
    (Category.comp_id f₁) (Category.comp_id f₂) (Category.comp_id f₃)
  have ih2 := interchange (cellId m) u α v
    (Category.id_comp f₁) (Category.id_comp f₂) (Category.id_comp f₃)
  rw [id_vcomp, vcomp_id] at ih1
  rw [id_vcomp] at ih2
  rw [ih1, ih2, Globular.whiskerLeft_def, Globular.whiskerLeft_def]

/-- An equality of globular composites yields the corresponding equality of `vcomp` composites with
arbitrary identity-composite frame proofs. -/
theorem vcomp_eq_of_globular {a b : D} {m n₁ n₂ p : Loose a b}
    (α₁ : Globular m n₁) (β₁ : Globular n₁ p) (α₂ : Globular m n₂) (β₂ : Globular n₂ p)
    (h : Globular.comp α₁ β₁ = Globular.comp α₂ β₂)
    {f : a ⟶ a} {g : b ⟶ b} (hf : 𝟙 a ≫ 𝟙 a = f) (hg : 𝟙 b ≫ 𝟙 b = g) :
    vcomp α₁ β₁ hf hg = vcomp α₂ β₂ hf hg := by
  obtain rfl : f = 𝟙 a := hf.symm.trans (Category.id_comp _)
  obtain rfl : g = 𝟙 b := hg.symm.trans (Category.id_comp _)
  simpa only [Globular.comp_def] using h

/-- A right-nested triple globular composite with arbitrary identity-composite frame proofs equals
the target globular cell cast along the composite frame equalities. -/
theorem vcomp_vcomp_globular_eq_cast {a b : D} {m n p q : Loose a b}
    (α : Globular m n) (β : Globular n p) (γ : Globular p q) (δ : Globular m q)
    (h : Globular.comp α (Globular.comp β γ) = δ)
    {f₁₂ f : a ⟶ a} {g₁₂ g : b ⟶ b}
    (hf₁ : 𝟙 a ≫ 𝟙 a = f₁₂) (hg₁ : 𝟙 b ≫ 𝟙 b = g₁₂)
    (hf₂ : 𝟙 a ≫ f₁₂ = f) (hg₂ : 𝟙 b ≫ g₁₂ = g) :
    vcomp α (vcomp β γ hf₁ hg₁) hf₂ hg₂ =
      δ.cast (by rw [← hf₂, ← hf₁, Category.id_comp, Category.id_comp])
        (by rw [← hg₂, ← hg₁, Category.id_comp, Category.id_comp]) := by
  obtain rfl : f₁₂ = 𝟙 a := hf₁.symm.trans (Category.id_comp _)
  obtain rfl : g₁₂ = 𝟙 b := hg₁.symm.trans (Category.id_comp _)
  obtain rfl : f = 𝟙 a := hf₂.symm.trans (Category.id_comp _)
  obtain rfl : g = 𝟙 b := hg₂.symm.trans (Category.id_comp _)
  simp only [Cell.cast_rfl]
  simpa only [Globular.comp_def] using h

end PseudoDoubleCategory

end TauCeti
