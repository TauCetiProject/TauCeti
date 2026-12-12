/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adj.Strict
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Mate
public import TauCeti.CategoryTheory.DoubleCategory.Quintet.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Comap
public import TauCeti.CategoryTheory.DoubleCategory.Transport

/-!
# Ordinary double categories of adjoint squares

In a strict bicategory, fully specified adjunctions form an ordinary category. Using
these as vertical edges and the original arrows as horizontal edges gives the strict
double category of left-adjoint squares. Taking mates replaces its cells by right-adjoint
squares and gives a strict double isomorphism, with the same objects and edges.

Both right-adjoint pastings are the usual whiskering formulas, including the reversed
order of right adjoints in vertical composition. The double-category laws are inherited
from quintet squares and transported through Mathlib's mate equivalence.

## References

* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), Proposition 2.2. Our vertical edges point
  along left adjoints; their displayed vertical arrows point along right adjoints.
* Yuma Mizuno and Joël Riou's mate equivalence and pasting theorems in Mathlib.
-/

public section

universe w v u

namespace TauCeti.Bicategory

open CategoryTheory CategoryTheory.Bicategory StrictDoubleCategory

variable (B : Type u) [CategoryTheory.Bicategory.{w, v} B]
  [CategoryTheory.Bicategory.Strict B]

/-- The ordinary strict double category of left-adjoint squares. Vertical edges retain
both adjoints and their specified unit and counit. The body computes its cell boundaries. -/
@[expose]
def ordinaryLeftAdjointDoubleCategory :
    StrictDoubleCategory.{w} B (StrictBicategory.category B) (adjunctionCategory B) :=
  (quintet B).comap (Functor.id B) (fun f ↦ f.l) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

namespace ordinaryLeftAdjointDoubleCategory

variable {B} {a b c d : B}

/-- Construct or evaluate an ordinary left-adjoint square as its ambient 2-cell. -/
def cellEquiv (p : a ⟶ b) (q : c ⟶ d) (l : Adj.Hom a c) (r : Adj.Hom b d) :
    (ordinaryLeftAdjointDoubleCategory B).Cell p q l r ≃ (p ≫ r.l ⟶ l.l ≫ q) :=
  quintet.cellEquiv p q l.l r.l

/-- Horizontal identity squares use the left and inverse right unitors. -/
@[simp]
theorem cellEquiv_hId (l : Adj.Hom a b) :
    cellEquiv (𝟙 a) (𝟙 b) l l ((ordinaryLeftAdjointDoubleCategory B).hId l) =
      (λ_ l.l).hom ≫ (ρ_ l.l).inv := by
  dsimp only [cellEquiv, ordinaryLeftAdjointDoubleCategory, StrictDoubleCategory.comap,
    DoubleCategoryStruct.comap]
  erw [DoubleCategoryStruct.Cell.cast_rfl, quintet.cellEquiv_hId]

/-- Vertical identity squares use the right and inverse left unitors. -/
@[simp]
theorem cellEquiv_vId (p : a ⟶ b) :
    cellEquiv p p (Adj.Hom.mk (Adjunction.id a)) (Adj.Hom.mk (Adjunction.id b))
      ((ordinaryLeftAdjointDoubleCategory B).vId p) =
        (ρ_ p).hom ≫ (λ_ p).inv := by
  dsimp only [cellEquiv, ordinaryLeftAdjointDoubleCategory, StrictDoubleCategory.comap,
    DoubleCategoryStruct.comap]
  erw [DoubleCategoryStruct.Cell.cast_rfl, quintet.cellEquiv_vId]

/-- Horizontal double-category pasting is Mathlib's vertical left-square pasting. -/
@[simp]
theorem cellEquiv_hComp {a b c d e f : B} {p : a ⟶ b} {q : b ⟶ c}
    {r : d ⟶ e} {t : e ⟶ f} {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (ordinaryLeftAdjointDoubleCategory B).Cell p r l m)
    (β : (ordinaryLeftAdjointDoubleCategory B).Cell q t m n) :
    cellEquiv (p ≫ q) (r ≫ t) l n ((ordinaryLeftAdjointDoubleCategory B).hComp α β) =
      leftAdjointSquare.vcomp (cellEquiv p r l m α) (cellEquiv q t m n β) := by
  dsimp only [cellEquiv, ordinaryLeftAdjointDoubleCategory, StrictDoubleCategory.comap,
    DoubleCategoryStruct.comap]
  erw [DoubleCategoryStruct.Cell.cast_rfl, quintet.cellEquiv_hComp]
  rfl

/-- Vertical pasting composes the full specified adjunctions. -/
@[simp]
theorem cellEquiv_vComp {a b c d e f : B} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : Adj.Hom a c} {m : Adj.Hom b d} {n : Adj.Hom c e} {t : Adj.Hom d f}
    (α : (ordinaryLeftAdjointDoubleCategory B).Cell p q l m)
    (β : (ordinaryLeftAdjointDoubleCategory B).Cell q r n t) :
    cellEquiv p r (Adj.Hom.mk (l.adj.comp n.adj)) (Adj.Hom.mk (m.adj.comp t.adj))
      ((ordinaryLeftAdjointDoubleCategory B).vComp α β) =
        leftAdjointSquare.hcomp (cellEquiv p q l m α) (cellEquiv q r n t β) := by
  dsimp only [cellEquiv, ordinaryLeftAdjointDoubleCategory, StrictDoubleCategory.comap,
    DoubleCategoryStruct.comap]
  erw [DoubleCategoryStruct.Cell.cast_rfl, quintet.cellEquiv_vComp]
  rfl

variable (B) in
/-- The cell equivalence for ordinary adjoint squares is Mathlib's mate equivalence. -/
def mateCellEquiv {a b c d : B} {p : a ⟶ b} {q : c ⟶ d}
    {l : Adj.Hom a c} {r : Adj.Hom b d} :
    (ordinaryLeftAdjointDoubleCategory B).Cell p q l r ≃ (l.r ≫ p ⟶ q ≫ r.r) :=
  (cellEquiv p q l r).trans (mateEquiv l.adj r.adj)

end ordinaryLeftAdjointDoubleCategory

/-- The ordinary strict double category of right-adjoint squares, with vertical edges
still oriented along the left adjoints. Its cells are genuine ambient 2-cells. -/
@[expose]
def ordinaryRightAdjointDoubleCategory :
    StrictDoubleCategory.{w} B (StrictBicategory.category B) (adjunctionCategory B) :=
  (ordinaryLeftAdjointDoubleCategory B).transport
    (ordinaryLeftAdjointDoubleCategory.mateCellEquiv B)

/-- Taking mates gives a strict double isomorphism between the ordinary adjoint-square
double categories. Both inverse laws are equalities of full strict double functors. -/
@[expose]
def ordinaryMatesDoubleIso :
    StrictDoubleIso (ordinaryLeftAdjointDoubleCategory B)
      (ordinaryRightAdjointDoubleCategory B) :=
  (ordinaryLeftAdjointDoubleCategory B).transportIso
    (ordinaryLeftAdjointDoubleCategory.mateCellEquiv B)

namespace ordinaryRightAdjointDoubleCategory

variable {B} {a b c d : B} {p : a ⟶ b} {q : c ⟶ d}
  {l : Adj.Hom a c} {r : Adj.Hom b d}

/-- The forward square map takes the original mate on this boundary. -/
theorem mates_map (α : (ordinaryLeftAdjointDoubleCategory B).Cell p q l r) :
    (ordinaryMatesDoubleIso B).hom.map α =
      mateEquiv l.adj r.adj (ordinaryLeftAdjointDoubleCategory.cellEquiv p q l r α) := (rfl)

/-- The inverse square map takes the inverse mate and restores the left-square carrier. -/
theorem mates_inv_map (β : (ordinaryRightAdjointDoubleCategory B).Cell p q l r) :
    (ordinaryMatesDoubleIso B).inv.map β =
      (ordinaryLeftAdjointDoubleCategory.cellEquiv p q l r).symm
        ((mateEquiv l.adj r.adj).symm β) := (rfl)

/-- The inverse after mates fixes every left-adjoint square on its original boundary. -/
@[simp]
theorem mates_inv_map_map (α : (ordinaryLeftAdjointDoubleCategory B).Cell p q l r) :
    (ordinaryMatesDoubleIso B).inv.map ((ordinaryMatesDoubleIso B).hom.map α) = α :=
  (ordinaryLeftAdjointDoubleCategory B).transportIso_inv_map_hom_map _ α

/-- Mates after the inverse fixes every right-adjoint square on its original boundary. -/
@[simp]
theorem mates_map_inv_map (β : (ordinaryRightAdjointDoubleCategory B).Cell p q l r) :
    (ordinaryMatesDoubleIso B).hom.map ((ordinaryMatesDoubleIso B).inv.map β) = β :=
  (ordinaryLeftAdjointDoubleCategory B).transportIso_hom_map_inv_map _ β

/-- The square map takes the horizontal identity square of a specified adjunction to the
horizontal identity right-adjoint square, without boundary casts. -/
@[simp↓]
theorem mates_map_hId (l : Adj.Hom a b) :
    (ordinaryMatesDoubleIso B).hom.map ((ordinaryLeftAdjointDoubleCategory B).hId l) =
      (ordinaryRightAdjointDoubleCategory B).hId l :=
  (ordinaryLeftAdjointDoubleCategory B).transportIso_hom_map_hId _ l

/-- The square map takes the vertical identity square of an arrow to the vertical identity
right-adjoint square, without boundary casts. -/
@[simp↓]
theorem mates_map_vId (p : a ⟶ b) :
    (ordinaryMatesDoubleIso B).hom.map ((ordinaryLeftAdjointDoubleCategory B).vId p) =
      (ordinaryRightAdjointDoubleCategory B).vId p :=
  (ordinaryLeftAdjointDoubleCategory B).transportIso_hom_map_vId _ p

/-- The square map preserves horizontal pasting: the mate of a horizontal composite is the
horizontal composite of the mates, without boundary casts. -/
@[simp↓]
theorem mates_map_hComp {a b c d e f : B} {p : a ⟶ b} {q : b ⟶ c}
    {r : d ⟶ e} {t : e ⟶ f} {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (ordinaryLeftAdjointDoubleCategory B).Cell p r l m)
    (β : (ordinaryLeftAdjointDoubleCategory B).Cell q t m n) :
    (ordinaryMatesDoubleIso B).hom.map ((ordinaryLeftAdjointDoubleCategory B).hComp α β) =
      (ordinaryRightAdjointDoubleCategory B).hComp ((ordinaryMatesDoubleIso B).hom.map α)
        ((ordinaryMatesDoubleIso B).hom.map β) :=
  (ordinaryLeftAdjointDoubleCategory B).transportIso_hom_map_hComp _ α β

/-- The square map preserves vertical pasting: the mate of a vertical composite is the
vertical composite of the mates, without boundary casts. -/
@[simp↓]
theorem mates_map_vComp {a b c d e f : B} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : Adj.Hom a c} {m : Adj.Hom b d} {n : Adj.Hom c e} {t : Adj.Hom d f}
    (α : (ordinaryLeftAdjointDoubleCategory B).Cell p q l m)
    (β : (ordinaryLeftAdjointDoubleCategory B).Cell q r n t) :
    (ordinaryMatesDoubleIso B).hom.map ((ordinaryLeftAdjointDoubleCategory B).vComp α β) =
      (ordinaryRightAdjointDoubleCategory B).vComp ((ordinaryMatesDoubleIso B).hom.map α)
        ((ordinaryMatesDoubleIso B).hom.map β) :=
  (ordinaryLeftAdjointDoubleCategory B).transportIso_hom_map_vComp _ α β

/-- The inverse square map takes the horizontal identity right-adjoint square back to the
horizontal identity left-adjoint square, without boundary casts. -/
@[simp↓]
theorem mates_inv_map_hId (l : Adj.Hom a b) :
    (ordinaryMatesDoubleIso B).inv.map ((ordinaryRightAdjointDoubleCategory B).hId l) =
      (ordinaryLeftAdjointDoubleCategory B).hId l :=
  (ordinaryLeftAdjointDoubleCategory B).transportIso_inv_map_hId _ l

/-- The inverse square map takes the vertical identity right-adjoint square back to the
vertical identity left-adjoint square, without boundary casts. -/
@[simp↓]
theorem mates_inv_map_vId (p : a ⟶ b) :
    (ordinaryMatesDoubleIso B).inv.map ((ordinaryRightAdjointDoubleCategory B).vId p) =
      (ordinaryLeftAdjointDoubleCategory B).vId p :=
  (ordinaryLeftAdjointDoubleCategory B).transportIso_inv_map_vId _ p

/-- The inverse square map preserves horizontal pasting: the inverse mate of a horizontal
composite is the horizontal composite of the inverse mates, without boundary casts. -/
@[simp↓]
theorem mates_inv_map_hComp {a b c d e f : B} {p : a ⟶ b} {q : b ⟶ c}
    {r : d ⟶ e} {t : e ⟶ f} {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (ordinaryRightAdjointDoubleCategory B).Cell p r l m)
    (β : (ordinaryRightAdjointDoubleCategory B).Cell q t m n) :
    (ordinaryMatesDoubleIso B).inv.map ((ordinaryRightAdjointDoubleCategory B).hComp α β) =
      (ordinaryLeftAdjointDoubleCategory B).hComp ((ordinaryMatesDoubleIso B).inv.map α)
        ((ordinaryMatesDoubleIso B).inv.map β) :=
  (ordinaryLeftAdjointDoubleCategory B).transportIso_inv_map_hComp _ α β

/-- The inverse square map preserves vertical pasting: the inverse mate of a vertical
composite is the vertical composite of the inverse mates, without boundary casts. -/
@[simp↓]
theorem mates_inv_map_vComp {a b c d e f : B} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : Adj.Hom a c} {m : Adj.Hom b d} {n : Adj.Hom c e} {t : Adj.Hom d f}
    (α : (ordinaryRightAdjointDoubleCategory B).Cell p q l m)
    (β : (ordinaryRightAdjointDoubleCategory B).Cell q r n t) :
    (ordinaryMatesDoubleIso B).inv.map ((ordinaryRightAdjointDoubleCategory B).vComp α β) =
      (ordinaryLeftAdjointDoubleCategory B).vComp ((ordinaryMatesDoubleIso B).inv.map α)
        ((ordinaryMatesDoubleIso B).inv.map β) :=
  (ordinaryLeftAdjointDoubleCategory B).transportIso_inv_map_vComp _ α β

/-- Horizontal identities have the right and inverse left unitors of the right adjoint. -/
@[simp]
theorem hId (l : Adj.Hom a b) :
    (ordinaryRightAdjointDoubleCategory B).hId l =
      (ρ_ l.r).hom ≫ (λ_ l.r).inv := by
  dsimp only [ordinaryRightAdjointDoubleCategory, StrictDoubleCategory.transport,
    DoubleCategoryStruct.transport, ordinaryLeftAdjointDoubleCategory.mateCellEquiv,
    Equiv.trans_apply]
  rw [ordinaryLeftAdjointDoubleCategory.cellEquiv_hId,
    mateEquiv_leftUnitor_hom_rightUnitor_inv]

/-- Vertical identities have the left and inverse right unitors of the horizontal edge. -/
@[simp]
theorem vId (p : a ⟶ b) :
    (ordinaryRightAdjointDoubleCategory B).vId p =
      (λ_ p).hom ≫ (ρ_ p).inv := by
  dsimp only [ordinaryRightAdjointDoubleCategory, StrictDoubleCategory.transport,
    DoubleCategoryStruct.transport, ordinaryLeftAdjointDoubleCategory.mateCellEquiv,
    Equiv.trans_apply]
  erw [ordinaryLeftAdjointDoubleCategory.cellEquiv_vId]
  -- The explicitly supplied vertical edge category has the specified identity adjunction.
  change mateEquiv (Adjunction.id a) (Adjunction.id b)
    ((ρ_ p).hom ≫ (λ_ p).inv) = _
  simpa only [Category.id_comp] using mateEquiv_adjunction_id (𝟙 p)

/-- Horizontal pasting is the usual right-adjoint pasting formula. -/
theorem hComp_def {a b c d e f : B} {p : a ⟶ b} {q : b ⟶ c}
    {r : d ⟶ e} {t : e ⟶ f} {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (ordinaryRightAdjointDoubleCategory B).Cell p r l m)
    (β : (ordinaryRightAdjointDoubleCategory B).Cell q t m n) :
    (ordinaryRightAdjointDoubleCategory B).hComp α β = rightAdjointSquare.vcomp α β := by
  obtain ⟨α, rfl⟩ := (ordinaryLeftAdjointDoubleCategory.mateCellEquiv B).surjective α
  obtain ⟨β, rfl⟩ := (ordinaryLeftAdjointDoubleCategory.mateCellEquiv B).surjective β
  have h := (ordinaryMatesDoubleIso B).hom.map_hComp α β
  erw [DoubleCategoryStruct.Cell.cast_rfl, mates_map,
    ordinaryLeftAdjointDoubleCategory.cellEquiv_hComp] at h
  exact h.symm.trans (mateEquiv_vcomp l.adj m.adj n.adj _ _)

/-- Vertical pasting composes right adjoints in reverse order and uses their usual
whiskering formula. The edge composite retains the specified unit and counit. -/
theorem vComp_def {a b c d e f : B} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : Adj.Hom a c} {m : Adj.Hom b d} {n : Adj.Hom c e} {t : Adj.Hom d f}
    (α : (ordinaryRightAdjointDoubleCategory B).Cell p q l m)
    (β : (ordinaryRightAdjointDoubleCategory B).Cell q r n t) :
    (ordinaryRightAdjointDoubleCategory B).vComp α β = rightAdjointSquare.hcomp α β := by
  obtain ⟨α, rfl⟩ := (ordinaryLeftAdjointDoubleCategory.mateCellEquiv B).surjective α
  obtain ⟨β, rfl⟩ := (ordinaryLeftAdjointDoubleCategory.mateCellEquiv B).surjective β
  have h := (ordinaryMatesDoubleIso B).hom.map_vComp α β
  erw [DoubleCategoryStruct.Cell.cast_rfl, mates_map,
    ordinaryLeftAdjointDoubleCategory.cellEquiv_vComp] at h
  exact h.symm.trans (mateEquiv_hcomp l.adj m.adj n.adj t.adj _ _)

end ordinaryRightAdjointDoubleCategory

end TauCeti.Bicategory
