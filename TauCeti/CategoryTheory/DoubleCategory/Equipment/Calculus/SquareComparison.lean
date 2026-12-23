/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Adjunction
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.BeckChevalley
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Square comparison cells and the loose-composite Beck–Chevalley formula

Given a commutative square `s : CommSq h f p u` (`h ≫ p = f ≫ u`) of tight arrows equipped with
companions and conjoints, there is a canonical left square comparison cell
`TauCeti.commSqLeftComparison : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose)`. By loose
duality, a commutative square `t : CommSq k g q v` yields the right square comparison cell
`TauCeti.commSqRightComparison : Globular (K'.loose ⊙ G.loose) (Q.loose ⊙ V'.loose)`.

We characterize both comparison cells by their universal pasting equations, by pasting with
companion/conjoint units and counits into `unitCell`, and as bicategorical mates
(`Bicategory.mateEquiv`) of the canonical companion composition isomorphisms. Using the five-fold
associator isomorphism `TauCeti.nestedLooseCompIso`, we show that the Beck–Chevalley comparison
`Restriction.beckChevalley` (and its equipment specialization `IsEquipment.beckChevalley`) is the
loose composite of the left square comparison cell, `cellId m`, and the right square comparison
cell. In particular, invertibility of both square comparison cells implies invertibility of the
Beck–Chevalley comparison.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Theorem 4.1 and §5.
* M. Lambert, *Quantification in double-categorical database schemas*,
  [arXiv:2608.00913v2](https://arxiv.org/abs/2608.00913v2), Discussion 5.4.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Opposite PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-! ### Five-fold associator isomorphism -/

section NestedLooseComp

/-- The canonical globular isomorphism reassociating a five-fold loose composite from the
extension-of-restriction bracketing `(p ⊙ ((q ⊙ m) ⊙ r)) ⊙ s` to the loose-composite bracketing
`((p ⊙ q) ⊙ m) ⊙ (r ⊙ s)`. -/
def nestedLooseCompIso {a b c d e f : D}
    (p : Loose a b) (q : Loose b c) (m : Loose c d) (r : Loose d e) (s : Loose e f) :
    Iso (C := LooseHom a f) ((p ⊙ ((q ⊙ m) ⊙ r)) ⊙ s) (((p ⊙ q) ⊙ m) ⊙ (r ⊙ s)) :=
  let p' : (⟨a⟩ : LooseBicat D) ⟶ ⟨b⟩ := p
  let q' : (⟨b⟩ : LooseBicat D) ⟶ ⟨c⟩ := q
  let m' : (⟨c⟩ : LooseBicat D) ⟶ ⟨d⟩ := m
  let r' : (⟨d⟩ : LooseBicat D) ⟶ ⟨e⟩ := r
  let s' : (⟨e⟩ : LooseBicat D) ⟶ ⟨f⟩ := s
  ((α_ p' (q' ≫ m') r').symm ▷ᵢ s') ≪≫
    (((α_ p' q' m').symm ▷ᵢ r') ▷ᵢ s') ≪≫
    (α_ ((p' ≫ q') ≫ m') r' s')

/-- Explicit cell expansion of `(nestedLooseCompIso p q m r s).hom`. -/
theorem nestedLooseCompIso_hom {a b c d e f : D}
    (p : Loose a b) (q : Loose b c) (m : Loose c d) (r : Loose d e) (s : Loose e f) :
    (nestedLooseCompIso p q m r s).hom =
      Globular.comp (hcomp (associatorInv p (q ⊙ m) r) (cellId s))
        (Globular.comp (hcomp (hcomp (associatorInv p q m) (cellId r)) (cellId s))
          (associator ((p ⊙ q) ⊙ m) r s)) := by
  simp only [nestedLooseCompIso, Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.symm_hom,
    LooseHom.comp_def, LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerRight_def, Globular.comp_def, Globular.whiskerRight_def]
  -- Reassociate the two globular composites; LooseBicat 1-cell compositions reduce to `⊙`.
  rfl

/-- Explicit cell expansion of `(nestedLooseCompIso p q m r s).inv`. -/
theorem nestedLooseCompIso_inv {a b c d e f : D}
    (p : Loose a b) (q : Loose b c) (m : Loose c d) (r : Loose d e) (s : Loose e f) :
    (nestedLooseCompIso p q m r s).inv =
      Globular.comp (associatorInv ((p ⊙ q) ⊙ m) r s)
        (Globular.comp (hcomp (hcomp (associator p q m) (cellId r)) (cellId s))
          (hcomp (associator p (q ⊙ m) r) (cellId s))) := by
  simp only [nestedLooseCompIso, Iso.trans_inv, Bicategory.whiskerRightIso_inv, Iso.symm_inv,
    LooseHom.comp_def, LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerRight_def, Globular.comp_def, Globular.whiskerRight_def]
  exact PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 f)
    (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 f)

private theorem tightOp_unop_nestedLooseCompIso_hom {a b c d e f : D}
    (p : Loose a b) (q : Loose b c) (m : Loose c d) (r : Loose d e) (s : Loose e f) :
    TightOp.Cell.unop
        (nestedLooseCompIso (TightOp.opLoose p) (TightOp.opLoose q) (TightOp.opLoose m)
          (TightOp.opLoose r) (TightOp.opLoose s)).hom =
      (nestedLooseCompIso p q m r s).inv := by
  rw [nestedLooseCompIso_hom, nestedLooseCompIso_inv]
  simp only [Globular.comp_def]
  exact PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 f)
    (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 f)

/-- Naturality of `(nestedLooseCompIso p q m r s).hom` with respect to five arbitrary cells. -/
theorem nestedLooseCompIso_naturality {a b c d e f a' b' c' d' e' f' : D}
    {p : Loose a b} {q : Loose b c} {m : Loose c d} {r : Loose d e} {s : Loose e f}
    {p' : Loose a' b'} {q' : Loose b' c'} {m' : Loose c' d'} {r' : Loose d' e'} {s' : Loose e' f'}
    {fa : a ⟶ a'} {fb : b ⟶ b'} {fc : c ⟶ c'} {fd : d ⟶ d'} {fe : e ⟶ e'} {ff : f ⟶ f'}
    (α : Cell p p' fa fb) (β : Cell q q' fb fc) (γ : Cell m m' fc fd)
    (δ : Cell r r' fd fe) (ε : Cell s s' fe ff) :
    vcomp (hcomp (hcomp α (hcomp (hcomp β γ) δ)) ε) (nestedLooseCompIso p' q' m' r' s').hom
        (Category.comp_id fa) (Category.comp_id ff) =
      vcomp (nestedLooseCompIso p q m r s).hom (hcomp (hcomp (hcomp α β) γ) (hcomp δ ε))
        (Category.id_comp fa) (Category.id_comp ff) := by
  rw [nestedLooseCompIso_hom, nestedLooseCompIso_hom]
  simp only [Globular.comp_def]
  have s1 :
      vcomp (hcomp (hcomp α (hcomp (hcomp β γ) δ)) ε)
          (hcomp (associatorInv p' (q' ⊙ m') r') (cellId s'))
          (Category.comp_id fa) (Category.comp_id ff) =
        vcomp (hcomp (associatorInv p (q ⊙ m) r) (cellId s))
          (hcomp (hcomp (hcomp α (hcomp β γ)) δ) ε)
          (Category.id_comp fa) (Category.id_comp ff) := by
    rw [← PseudoDoubleCategory.interchange (hg := Category.comp_id fe),
      PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.associatorInv_naturality α (hcomp β γ) δ,
      ← PseudoDoubleCategory.id_vcomp ε,
      PseudoDoubleCategory.interchange (hg := Category.id_comp fe),
      PseudoDoubleCategory.id_vcomp]
  have s2 :
      vcomp (hcomp (hcomp (hcomp α (hcomp β γ)) δ) ε)
          (hcomp (hcomp (associatorInv p' q' m') (cellId r')) (cellId s'))
          (Category.comp_id fa) (Category.comp_id ff) =
        vcomp (hcomp (hcomp (associatorInv p q m) (cellId r)) (cellId s))
          (hcomp (hcomp (hcomp (hcomp α β) γ) δ) ε)
          (Category.id_comp fa) (Category.id_comp ff) := by
    rw [← PseudoDoubleCategory.interchange (hg := Category.comp_id fe),
      ← PseudoDoubleCategory.interchange (hg := Category.comp_id fd),
      PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.associatorInv_naturality α β γ,
      ← PseudoDoubleCategory.id_vcomp δ, ← PseudoDoubleCategory.id_vcomp ε,
      PseudoDoubleCategory.interchange (hg := Category.id_comp fd),
      PseudoDoubleCategory.interchange (hg := Category.id_comp fe),
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.id_vcomp]
  rw [← PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := fa) (g₁₂ := ff), s1,
    PseudoDoubleCategory.vcomp_assoc _ _ _ (f₂₃ := fa) (g₂₃ := ff),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp (hcomp α (hcomp β γ)) δ) ε) _ _
      (f₁₂ := fa) (g₁₂ := ff),
    s2, PseudoDoubleCategory.vcomp_assoc _ _ _ (f₂₃ := fa) (g₂₃ := ff),
    PseudoDoubleCategory.associator_naturality (hcomp (hcomp α β) γ) δ ε,
    ← PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 f),
    ← PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 f)]
  exact congrArg (vcomp · _ (Category.id_comp fa) (Category.id_comp ff))
    (PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 f) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 f))

private theorem unitorInv_vcomp_nestedLooseCompIso_hom {a b c d : D}
    (h₁ : Loose a b) (m : Loose b c) (k' : Loose c d) :
    vcomp (vcomp (leftUnitorInv ((h₁ ⊙ m) ⊙ k'))
        (rightUnitorInv (looseId a ⊙ ((h₁ ⊙ m) ⊙ k')))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)))
        (nestedLooseCompIso (looseId a) h₁ m k' (looseId d)).hom
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 d)) =
      hcomp (hcomp (leftUnitorInv h₁) (cellId m)) (rightUnitorInv k') := by
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let c' : LooseBicat D := ⟨c⟩; let d' : LooseBicat D := ⟨d⟩
  let h' : a' ⟶ b' := h₁; let m' : b' ⟶ c' := m; let k'' : c' ⟶ d' := k'
  have hcoherence :
      ((λ_ ((h' ≫ m') ≫ k'')).inv ≫ (ρ_ (𝟙 a' ≫ ((h' ≫ m') ≫ k''))).inv) ≫
          ((α_ (𝟙 a') (h' ≫ m') k'').inv ▷ 𝟙 d' ≫
            ((α_ (𝟙 a') h' m').inv ▷ k'') ▷ 𝟙 d' ≫
            (α_ ((𝟙 a' ≫ h') ≫ m') k'' (𝟙 d')).hom) =
        ((λ_ h').inv ▷ m') ▷ k'' ≫ ((𝟙 a' ≫ h') ≫ m') ◁ (ρ_ k'').inv := by
    bicategory
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerRight_def, Globular.whiskerLeft_def,
    a', b', c', d', h', m', k''] at hcoherence
  rw [← PseudoDoubleCategory.interchange
      (hf := Category.id_comp _) (hg := Category.id_comp _) (hh := Category.id_comp _),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp] at hcoherence
  rw [nestedLooseCompIso_hom]
  simp only [Globular.comp_def] at hcoherence ⊢
  exact hcoherence

private theorem ofConjointCompanion_cell_vcomp_nestedLooseCompIso_hom
    {a' a b' b x' y' : D} {f : a' ⟶ x'} {g : b' ⟶ y'} {h : a' ⟶ a} {k : b' ⟶ b}
    (F' : Conjoint f) (H : Companion h) (m : Loose a b) (K' : Conjoint k) (G : Companion g) :
    vcomp (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G).cell
        (nestedLooseCompIso F'.loose H.loose m K'.loose G.loose).hom
        (Category.comp_id f) (Category.comp_id g) =
      hcomp (hcomp (Extension.ofConjointLeft F' H.loose).cell (cellId m))
        (Extension.ofCompanionRight K'.loose G).cell := by
  refine (congrArg
      (vcomp · (nestedLooseCompIso F'.loose H.loose m K'.loose G.loose).hom
        (Category.comp_id f) (Category.comp_id g))
      (Extension.ofConjointCompanion_cell_eq F' ((H.loose ⊙ m) ⊙ K'.loose) G)).trans ?_
  refine Eq.trans ?_
    (congrArg (fun c => hcomp (hcomp c (cellId m)) (Extension.ofCompanionRight K'.loose G).cell)
      (Extension.ofConjointLeft_cell F' H.loose).symm)
  refine Eq.trans ?_
    (congrArg (hcomp (hcomp (vcomp (leftUnitorInv H.loose)
        (hcomp F'.unit (cellId H.loose)) (Category.id_comp f) (Category.comp_id (𝟙 a)))
        (cellId m)) ·)
      (Extension.ofCompanionRight_cell K'.loose G).symm)
  rw [PseudoDoubleCategory.vcomp_assoc _ _ _ (f₂₃ := f) (g₂₃ := g),
    ← PseudoDoubleCategory.hcomp_cellId (H.loose ⊙ m) K'.loose,
    ← PseudoDoubleCategory.hcomp_cellId H.loose m,
    nestedLooseCompIso_naturality F'.unit (cellId H.loose) (cellId m) (cellId K'.loose) G.unit,
    ← PseudoDoubleCategory.vcomp_assoc _ _ _ (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 b'),
    unitorInv_vcomp_nestedLooseCompIso_hom,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f)
      (hg := Category.id_comp (𝟙 b)) (hh := Category.id_comp g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp f)
      (hg := Category.id_comp (𝟙 a)) (hh := Category.id_comp (𝟙 b)),
    PseudoDoubleCategory.id_vcomp]

private theorem nestedLooseCompIso_inv_vcomp_ofCompanionConjoint_cell
    {a b x' y' x y : D} {u : x' ⟶ x} {v : y' ⟶ y} {p : a ⟶ x} {q : b ⟶ y}
    (U : Companion u) (P' : Conjoint p) (m : Loose a b) (Q : Companion q) (V' : Conjoint v) :
    vcomp (nestedLooseCompIso U.loose P'.loose m Q.loose V'.loose).inv
        (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V').cell
        (Category.id_comp u) (Category.id_comp v) =
      hcomp (hcomp (Restriction.ofCompanionLeft U P'.loose).cell (cellId m))
        (Restriction.ofConjointRight Q.loose V').cell := by
  have h := congrArg TightOp.Cell.unop
    (ofConjointCompanion_cell_vcomp_nestedLooseCompIso_hom
      ((Conjoint.tightOpEquivCompanion u).symm U)
      ((Companion.tightOpEquivConjoint p).symm P')
      (TightOp.opLoose m)
      ((Conjoint.tightOpEquivCompanion q).symm Q)
      ((Companion.tightOpEquivConjoint v).symm V'))
  refine (congrArg
      (vcomp · (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V').cell
        (Category.id_comp u) (Category.id_comp v))
      (tightOp_unop_nestedLooseCompIso_hom U.loose P'.loose m Q.loose V'.loose).symm).trans ?_
  exact h

end NestedLooseComp

/-! ### Left and right square comparison cells (choice-free) -/

section SquareComparisons

/-- The canonical left square comparison cell `f^* ⊙ h_! ⇒ u_! ⊙ p^*` associated to a
commutative square `h ≫ p = f ≫ u` of tight arrows equipped with companions and conjoints. -/
def commSqLeftComparison {a' a x' x : D} {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}
    (H : Companion h) (F' : Conjoint f) (P' : Conjoint p) (U : Companion u)
    (s : CommSq h f p u) : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose) :=
  (Restriction.ofCompanionLeft U P'.loose).lift
    ((Extension.ofConjointLeft F' H.loose).desc
      (vcomp H.counit P'.unit rfl (Category.id_comp (𝟙 a)))
      s.w.symm (Category.id_comp (𝟙 a)))
    (Category.id_comp u) (Category.id_comp (𝟙 a))

/-- The universal pasting equation characterizing `commSqLeftComparison`. -/
theorem ofConjointLeft_cell_vcomp_commSqLeftComparison_vcomp_ofCompanionLeft_cell
    {a' a x' x : D} {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}
    (H : Companion h) (F' : Conjoint f) (P' : Conjoint p) (U : Companion u)
    (s : CommSq h f p u) :
    vcomp (Extension.ofConjointLeft F' H.loose).cell
        (vcomp (commSqLeftComparison H F' P' U s)
          (Restriction.ofCompanionLeft U P'.loose).cell
          (Category.id_comp u) (Category.id_comp (𝟙 a)))
        s.w.symm (Category.id_comp (𝟙 a)) =
      vcomp H.counit P'.unit rfl (Category.id_comp (𝟙 a)) := by
  dsimp only [commSqLeftComparison]
  exact (congrArg (vcomp (Extension.ofConjointLeft F' H.loose).cell ·
      s.w.symm (Category.id_comp (𝟙 a)))
    ((Restriction.ofCompanionLeft U P'.loose).lift_vcomp _
      (Category.id_comp u) (Category.id_comp (𝟙 a)))).trans
    ((Extension.ofConjointLeft F' H.loose).vcomp_desc _
      s.w.symm (Category.id_comp (𝟙 a)))

/-- The universal pasting equation uniquely determines `commSqLeftComparison`. -/
theorem commSqLeftComparison_unique {a' a x' x : D}
    {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}
    (H : Companion h) (F' : Conjoint f) (P' : Conjoint p) (U : Companion u)
    (s : CommSq h f p u) (β : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose))
    (hβ : vcomp (Extension.ofConjointLeft F' H.loose).cell
        (vcomp β (Restriction.ofCompanionLeft U P'.loose).cell
          (Category.id_comp u) (Category.id_comp (𝟙 a)))
        s.w.symm (Category.id_comp (𝟙 a)) =
      vcomp H.counit P'.unit rfl (Category.id_comp (𝟙 a))) :
    β = commSqLeftComparison H F' P' U s := by
  have hc := (Restriction.ofCompanionLeft U P'.loose).isCartesianCell
  have ho := (Extension.ofConjointLeft F' H.loose).isOpcartesianCell
  apply IsCartesianCell.vcomp_ext (Restriction.ofCompanionLeft U P'.loose).cell
    (Category.id_comp u) (Category.id_comp (𝟙 a))
  apply IsOpcartesianCell.vcomp_ext (Extension.ofConjointLeft F' H.loose).cell
    s.w.symm (Category.id_comp (𝟙 a))
  exact hβ.trans
    (ofConjointLeft_cell_vcomp_commSqLeftComparison_vcomp_ofCompanionLeft_cell H F' P' U s).symm

/-- Pasting `commSqLeftComparison` between the companion/conjoint unit and counit cells recovers
`unitCell (h ≫ p)`. -/
theorem unit_vcomp_commSqLeftComparison_vcomp_counit {a' a x' x : D}
    {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}
    (H : Companion h) (F' : Conjoint f) (P' : Conjoint p) (U : Companion u)
    (s : CommSq h f p u) :
    vcomp (vcomp H.unit (Extension.ofConjointLeft F' H.loose).cell
          (Category.id_comp f) (Category.comp_id h))
        (vcomp (commSqLeftComparison H F' P' U s)
          (vcomp (Restriction.ofCompanionLeft U P'.loose).cell P'.counit
            (Category.comp_id u) (Category.id_comp p))
          (Category.id_comp u) (Category.id_comp p))
        s.w.symm rfl =
      unitCell (h ≫ p) := by
  let eL : Cell H.loose (F'.loose ⊙ H.loose) f (𝟙 a) :=
    (Extension.ofConjointLeft F' H.loose).cell
  let rL : Cell (U.loose ⊙ P'.loose) P'.loose u (𝟙 a) :=
    (Restriction.ofCompanionLeft U P'.loose).cell
  have hpast : vcomp eL (vcomp (commSqLeftComparison H F' P' U s) rL
      (Category.id_comp u) (Category.id_comp (𝟙 a))) s.w.symm (Category.id_comp (𝟙 a)) =
      vcomp H.counit P'.unit rfl (Category.id_comp (𝟙 a)) :=
    ofConjointLeft_cell_vcomp_commSqLeftComparison_vcomp_ofCompanionLeft_cell H F' P' U s
  -- Re-index `Extension.ofConjointLeft`/`Restriction.ofCompanionLeft` cells to `⊙` via `let`
  -- so `vcomp_assoc` matches at `implicit` transparency.
  change vcomp (vcomp H.unit eL (Category.id_comp f) (Category.comp_id h))
    (vcomp (commSqLeftComparison H F' P' U s)
      (vcomp rL P'.counit (Category.comp_id u) (Category.id_comp p))
      (Category.id_comp u) (Category.id_comp p))
    s.w.symm rfl = unitCell (h ≫ p)
  rw [← PseudoDoubleCategory.vcomp_assoc (commSqLeftComparison H F' P' U s) rL P'.counit
      (f₁₂ := u) (g₁₂ := 𝟙 a) (f₂₃ := u) (g₂₃ := p),
    PseudoDoubleCategory.vcomp_assoc H.unit eL _ (f₁₂ := f) (g₁₂ := h) (f₂₃ := h ≫ p) (g₂₃ := p)
      (hf₂₃ := s.w.symm) (hf := s.w.symm),
    ← PseudoDoubleCategory.vcomp_assoc eL _ P'.counit
      (f₁₂ := h ≫ p) (g₁₂ := 𝟙 a) (f₂₃ := u) (g₂₃ := p)
      (hf₁₂ := s.w.symm) (hf' := s.w.symm),
    hpast, PseudoDoubleCategory.vcomp_assoc H.counit P'.unit P'.counit (f₂₃ := p) (g₂₃ := p),
    P'.unit_vcomp_counit,
    ← PseudoDoubleCategory.vcomp_assoc H.unit H.counit (unitCell p) (f₁₂ := h) (g₁₂ := h),
    H.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp h p rfl]

/-- The `unitCell (h ≫ p)` pasting equation also uniquely determines `commSqLeftComparison`. -/
theorem commSqLeftComparison_unique_of_unitCell {a' a x' x : D}
    {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}
    (H : Companion h) (F' : Conjoint f) (P' : Conjoint p) (U : Companion u)
    (s : CommSq h f p u) (β : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose))
    (hβ : vcomp (vcomp H.unit (Extension.ofConjointLeft F' H.loose).cell
            (Category.id_comp f) (Category.comp_id h))
          (vcomp β (vcomp (Restriction.ofCompanionLeft U P'.loose).cell P'.counit
              (Category.comp_id u) (Category.id_comp p))
            (Category.id_comp u) (Category.id_comp p))
          s.w.symm rfl =
        unitCell (h ≫ p)) :
    β = commSqLeftComparison H F' P' U s := by
  have hc : IsCartesianCell (vcomp (Restriction.ofCompanionLeft U P'.loose).cell P'.counit
      (Category.comp_id u) (Category.id_comp p)) :=
    isCartesianCell_vcomp_of_eq _ _ (Category.comp_id u) (Category.id_comp p)
  have ho : IsOpcartesianCell (vcomp H.unit (Extension.ofConjointLeft F' H.loose).cell
      (Category.id_comp f) (Category.comp_id h)) :=
    isOpcartesianCell_vcomp_of_eq _ _ (Category.id_comp f) (Category.comp_id h)
  apply IsCartesianCell.vcomp_ext
    (vcomp (Restriction.ofCompanionLeft U P'.loose).cell P'.counit
      (Category.comp_id u) (Category.id_comp p))
    (Category.id_comp u) (Category.id_comp p)
  apply IsOpcartesianCell.vcomp_ext
    (vcomp H.unit (Extension.ofConjointLeft F' H.loose).cell
      (Category.id_comp f) (Category.comp_id h))
    s.w.symm rfl
  exact hβ.trans (unit_vcomp_commSqLeftComparison_vcomp_counit H F' P' U s).symm

private theorem ofCompanionLeft_cell_vcomp_conjoint_counit {a' a x' : D} {u : a' ⟶ a} {p : x' ⟶ a}
    (U : Companion u) (P' : Conjoint p) :
    vcomp (Restriction.ofCompanionLeft U P'.loose).cell P'.counit
        (Category.comp_id u) (Category.id_comp p) =
      vcomp (Restriction.ofConjointRight U.loose P').cell U.counit
        (Category.id_comp u) (Category.comp_id p) := by
  have hL :
      vcomp (Restriction.ofCompanionLeft U P'.loose).cell P'.counit
          (Category.comp_id u) (Category.id_comp p) =
        vcomp (hcomp U.counit P'.counit) (leftUnitor (looseId a))
          (Category.comp_id u) (Category.comp_id p) := by
    -- Expose `U.loose ⊙ P'.loose` in the `vcomp` index so `vcomp_assoc` matches.
    change vcomp (vcomp (hcomp U.counit (cellId P'.loose)) (leftUnitor P'.loose)
        (Category.comp_id u) (Category.comp_id (𝟙 x'))) P'.counit
      (Category.comp_id u) (Category.id_comp p) = _
    rw [PseudoDoubleCategory.vcomp_assoc (hcomp U.counit (cellId P'.loose))
        (leftUnitor P'.loose) P'.counit (f₂₃ := 𝟙 a) (g₂₃ := p),
      ← PseudoDoubleCategory.leftUnitor_naturality P'.counit,
      ← PseudoDoubleCategory.vcomp_assoc (hcomp U.counit (cellId P'.loose))
        (hcomp (unitCell (𝟙 a)) P'.counit) (leftUnitor (looseId a)) (f₁₂ := u) (g₁₂ := p),
      ← PseudoDoubleCategory.interchange (hf := Category.comp_id u) (hg := Category.id_comp (𝟙 a))
        (hh := Category.id_comp p),
      PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.id_vcomp]
  have hR :
      vcomp (Restriction.ofConjointRight U.loose P').cell U.counit
          (Category.id_comp u) (Category.comp_id p) =
        vcomp (hcomp U.counit P'.counit) (rightUnitor (looseId a))
          (Category.comp_id u) (Category.comp_id p) := by
    -- Expose `U.loose ⊙ P'.loose` in the `vcomp` index so `vcomp_assoc` matches.
    change vcomp (vcomp (hcomp (cellId U.loose) P'.counit) (rightUnitor U.loose)
        (Category.comp_id (𝟙 a')) (Category.comp_id p)) U.counit
      (Category.id_comp u) (Category.comp_id p) = _
    rw [PseudoDoubleCategory.vcomp_assoc (hcomp (cellId U.loose) P'.counit)
        (rightUnitor U.loose) U.counit (f₂₃ := u) (g₂₃ := 𝟙 a),
      ← PseudoDoubleCategory.rightUnitor_naturality U.counit,
      ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId U.loose) P'.counit)
        (hcomp U.counit (unitCell (𝟙 a))) (rightUnitor (looseId a)) (f₁₂ := u) (g₁₂ := p),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp u) (hg := Category.comp_id (𝟙 a))
        (hh := Category.comp_id p),
      PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.id_vcomp]
  rw [hL, hR, PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId]

private theorem companion_unit_vcomp_ofCompanionRight_cell {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F : Companion f) (G : Companion g) :
    vcomp F.unit (Extension.ofCompanionRight F.loose G).cell
        (Category.comp_id (𝟙 a)) rfl =
      (F.comp G).unit := by
  refine (congrArg (vcomp F.unit · (Category.comp_id (𝟙 a)) rfl)
    (Extension.ofCompanionRight_cell F.loose G)).trans ?_
  rw [Companion.comp_unit]
  exact (PseudoDoubleCategory.vcomp_assoc F.unit (rightUnitorInv F.loose)
    (hcomp (cellId F.loose) G.unit) (f₁₂ := 𝟙 a) (g₁₂ := f)
    (f₂₃ := 𝟙 a) (g₂₃ := g)).symm

private theorem ofCompanionLeft_cell_vcomp_ofConjointRight_counit_assoc {a' a x' x : D}
    {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}
    (F : Companion f) (U : Companion u) (P' : Conjoint p) :
    vcomp (associator F.loose U.loose P'.loose)
        (vcomp (Restriction.ofCompanionLeft F (U.loose ⊙ P'.loose)).cell
          (vcomp (Restriction.ofConjointRight U.loose P').cell U.counit
            (Category.id_comp u) (Category.comp_id p))
          rfl (Category.id_comp p))
        (Category.id_comp (f ≫ u)) (Category.id_comp p) =
      vcomp (Restriction.ofConjointRight (F.loose ⊙ U.loose) P').cell
        (F.comp U).counit (Category.id_comp (f ≫ u)) (Category.comp_id p) := by
  let rF : Cell (F.loose ⊙ (U.loose ⊙ P'.loose)) (U.loose ⊙ P'.loose) f (𝟙 a) :=
    (Restriction.ofCompanionLeft F (U.loose ⊙ P'.loose)).cell
  let rP : Cell (U.loose ⊙ P'.loose) U.loose (𝟙 x') p :=
    (Restriction.ofConjointRight U.loose P').cell
  let rFP : Cell ((F.loose ⊙ U.loose) ⊙ P'.loose) (F.loose ⊙ U.loose) (𝟙 a') p :=
    (Restriction.ofConjointRight (F.loose ⊙ U.loose) P').cell
  let rFU : Cell (F.loose ⊙ U.loose) U.loose f (𝟙 x) :=
    (Restriction.ofCompanionLeft F U.loose).cell
  let cFU : Cell (F.loose ⊙ U.loose) (looseId x) (f ≫ u) (𝟙 x) := (F.comp U).counit
  have hswap : vcomp (associator F.loose U.loose P'.loose)
      (vcomp rF rP (Category.comp_id f) (Category.id_comp p))
      (Category.id_comp f) (Category.id_comp p) =
      vcomp rFP rFU (Category.id_comp f) (Category.comp_id p) :=
    Restriction.associator_vcomp_ofCompanionLeft_cell_vcomp_ofConjointRight_cell F U.loose P'
  have hFUc : cFU = vcomp rFU U.counit rfl (Category.comp_id (𝟙 x)) := rfl
  -- Re-index the one-sided restriction cells to `⊙` via `let` so `vcomp_assoc` matches.
  change vcomp (associator F.loose U.loose P'.loose)
    (vcomp rF (vcomp rP U.counit (Category.id_comp u) (Category.comp_id p))
      rfl (Category.id_comp p))
    (Category.id_comp (f ≫ u)) (Category.id_comp p) =
    vcomp rFP cFU (Category.id_comp (f ≫ u)) (Category.comp_id p)
  rw [← PseudoDoubleCategory.vcomp_assoc rF rP U.counit
      (f₁₂ := f) (g₁₂ := p) (f₂₃ := u) (g₂₃ := p),
    ← PseudoDoubleCategory.vcomp_assoc (associator F.loose U.loose P'.loose) _ U.counit
      (f₁₂ := f) (g₁₂ := p) (f₂₃ := f ≫ u) (g₂₃ := p),
    hswap,
    PseudoDoubleCategory.vcomp_assoc rFP rFU U.counit
      (f₁₂ := f) (g₁₂ := p) (f₂₃ := f ≫ u) (g₂₃ := 𝟙 x),
    ← hFUc]

private theorem ofCompanionLeft_cell_vcomp_conjoint_counit_assoc {a' a x' x : D}
    {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}
    (F : Companion f) (U : Companion u) (P' : Conjoint p) :
    vcomp (associator F.loose U.loose P'.loose)
        (vcomp (Restriction.ofCompanionLeft F (U.loose ⊙ P'.loose)).cell
          (vcomp (Restriction.ofCompanionLeft U P'.loose).cell P'.counit
            (Category.comp_id u) (Category.id_comp p))
          rfl (Category.id_comp p))
        (Category.id_comp (f ≫ u)) (Category.id_comp p) =
      vcomp (Restriction.ofConjointRight (F.loose ⊙ U.loose) P').cell
        (F.comp U).counit (Category.id_comp (f ≫ u)) (Category.comp_id p) :=
  (congrArg (fun c => vcomp (associator F.loose U.loose P'.loose)
      (vcomp (Restriction.ofCompanionLeft F (U.loose ⊙ P'.loose)).cell c rfl (Category.id_comp p))
      (Category.id_comp (f ≫ u)) (Category.id_comp p))
    (ofCompanionLeft_cell_vcomp_conjoint_counit U P')).trans
    (ofCompanionLeft_cell_vcomp_ofConjointRight_counit_assoc F U P')

private theorem comp_uniqueUpToIso_hom_vcomp_counit {a b c d : D}
    {f : a ⟶ b} {g : b ⟶ d} {h : a ⟶ c} {k : c ⟶ d}
    (F : Companion f) (G : Companion g) (H : Companion h) (K : Companion k)
    (w : h ≫ k = f ≫ g) :
    vcomp ((F.comp G).uniqueUpToIso ((H.comp K).cast w)).hom (H.comp K).counit
        ((Category.id_comp (h ≫ k)).trans w) (Category.id_comp (𝟙 d)) =
      (F.comp G).counit := by
  have e : vcomp ((F.comp G).uniqueUpToIso ((H.comp K).cast w)).hom
      ((H.comp K).counit.cast w rfl)
      (Category.id_comp (f ≫ g)) (Category.id_comp (𝟙 d)) = (F.comp G).counit :=
    Companion.uniqueUpToIso_hom_vcomp_counit (F.comp G) ((H.comp K).cast w)
  exact (PseudoDoubleCategory.vcomp_cast_right
    (α := ((F.comp G).uniqueUpToIso ((H.comp K).cast w)).hom)
    (β := (H.comp K).counit) w rfl
    (Category.id_comp (f ≫ g)) (Category.id_comp (𝟙 d))).symm.trans e

/-- Shared 6-step `vcomp_assoc` pasting reduction behind both `commSqLeftComparison_eq_mateEquiv`
and `commSqRightComparison_eq_mateEquiv`. -/
private theorem vcomp_mate_pasting
    {a₀ a₁ a₂ b₂ : D}
    {m₀ m₆ m₇ : Loose a₀ a₁} {m₁ m₂ : Loose a₂ a₁} {m₈ m₉ : Loose a₀ b₂}
    {h : a₀ ⟶ a₁} {f : a₀ ⟶ a₂} {p : a₁ ⟶ b₂} {u : a₂ ⟶ b₂} {hp tot : a₀ ⟶ b₂}
    (uA : Cell (looseId a₀) m₀ (𝟙 a₀) h) (eL : Cell m₀ m₁ f (𝟙 a₁))
    (m₁cell : Cell m₁ m₂ (𝟙 a₂) (𝟙 a₁)) (r₂ : Cell m₂ (looseId b₂) u p)
    (β : Cell m₀ m₆ (𝟙 a₀) (𝟙 a₁)) (rF : Cell m₆ m₂ f (𝟙 a₁))
    (γ : Cell m₀ m₇ (𝟙 a₀) (𝟙 a₁)) (ass : Cell m₇ m₆ (𝟙 a₀) (𝟙 a₁))
    (rP : Cell m₇ m₈ (𝟙 a₀) p) (eR : Cell m₀ m₉ (𝟙 a₀) p)
    (α : Cell m₉ m₈ (𝟙 a₀) (𝟙 b₂)) (c₁ : Cell m₈ (looseId b₂) (f ≫ u) (𝟙 b₂))
    (c₂ : Cell m₉ (looseId b₂) hp (𝟙 b₂)) (u₂ : Cell (looseId a₀) m₉ (𝟙 a₀) hp)
    (wh : f ≫ u = tot) (wfp : f ≫ u = hp) (wg : h ≫ p = tot) (wht : hp = tot)
    (hβ : vcomp γ ass (Category.id_comp (𝟙 a₀)) (Category.id_comp (𝟙 a₁)) = β)
    (h1 : vcomp eL m₁cell (Category.comp_id f) (Category.id_comp (𝟙 a₁)) =
      vcomp β rF (Category.id_comp f) (Category.comp_id (𝟙 a₁)))
    (h2 : vcomp ass (vcomp rF r₂ rfl (Category.id_comp p))
        (Category.id_comp (f ≫ u)) (Category.id_comp p) =
      vcomp rP c₁ (Category.id_comp (f ≫ u)) (Category.comp_id p))
    (h3 : vcomp γ rP (Category.id_comp (𝟙 a₀)) (Category.id_comp p) =
      vcomp eR α (Category.id_comp (𝟙 a₀)) (Category.comp_id p))
    (h4 : vcomp α c₁ ((Category.id_comp (f ≫ u)).trans wfp) (Category.id_comp (𝟙 b₂)) = c₂)
    (h5 : vcomp uA eR (Category.comp_id (𝟙 a₀)) (wg.trans wht.symm) = u₂) :
    vcomp (vcomp uA eL (Category.id_comp f) (Category.comp_id h))
        (vcomp m₁cell r₂ (Category.id_comp u) (Category.id_comp p)) wh wg =
      vcomp u₂ c₂ ((Category.id_comp hp).trans wht) ((Category.comp_id hp).trans wht) := by
  subst hβ; subst wht
  rw [PseudoDoubleCategory.vcomp_assoc uA eL _ (f₁₂ := f) (g₁₂ := h) (f₂₃ := hp) (g₂₃ := p)
      (hf₂₃ := wh) (hf := wh) (hg := wg) (hg' := wg),
    ← PseudoDoubleCategory.vcomp_assoc eL m₁cell r₂ (f₁₂ := f) (g₁₂ := 𝟙 a₁) (f₂₃ := u) (g₂₃ := p)
      (hf := wh) (hf' := wh),
    h1, PseudoDoubleCategory.vcomp_assoc _ rF r₂ (f₁₂ := f) (g₁₂ := 𝟙 a₁) (f₂₃ := f ≫ u) (g₂₃ := p)
      (hf := wh) (hf' := (Category.id_comp (f ≫ u)).trans wfp),
    PseudoDoubleCategory.vcomp_assoc γ ass _ (f₁₂ := 𝟙 a₀) (g₁₂ := 𝟙 a₁) (f₂₃ := f ≫ u) (g₂₃ := p)
      (hf := (Category.id_comp (f ≫ u)).trans wfp) (hf' := (Category.id_comp (f ≫ u)).trans wfp),
    h2, ← PseudoDoubleCategory.vcomp_assoc γ rP c₁
      (f₁₂ := 𝟙 a₀) (g₁₂ := p) (f₂₃ := f ≫ u) (g₂₃ := p)
      (hf := (Category.id_comp (f ≫ u)).trans wfp) (hf' := (Category.id_comp (f ≫ u)).trans wfp),
    h3, PseudoDoubleCategory.vcomp_assoc eR α c₁ (f₁₂ := 𝟙 a₀) (g₁₂ := p) (f₂₃ := hp) (g₂₃ := 𝟙 b₂)
      (hf₂₃ := (Category.id_comp (f ≫ u)).trans wfp) (hf := (Category.id_comp (f ≫ u)).trans wfp)
      (hf' := Category.id_comp hp),
    h4, ← PseudoDoubleCategory.vcomp_assoc uA eR c₂ (f₁₂ := 𝟙 a₀) (g₁₂ := hp) (f₂₃ := hp) (g₂₃ := p)
      (hf := Category.id_comp hp) (hf' := Category.id_comp hp),
    h5]

/-- `commSqLeftComparison` is the bicategorical mate of the canonical companion composition
isomorphism `(H.comp P).uniqueUpToIso ((F.comp U).cast s.w.symm)`. -/
theorem commSqLeftComparison_eq_mateEquiv {a' a x' x : D}
    {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}
    (H : Companion h) (F : Companion f) (F' : Conjoint f)
    (P : Companion p) (P' : Conjoint p) (U : Companion u) (s : CommSq h f p u) :
    commSqLeftComparison H F' P' U s =
      Bicategory.mateEquiv (F.adjunction F') (P.adjunction P')
        ((H.comp P).uniqueUpToIso ((F.comp U).cast s.w.symm)).hom := by
  let h' : LooseBicat.mk a' ⟶ LooseBicat.mk a := H.loose
  let f' : LooseBicat.mk a' ⟶ LooseBicat.mk x' := F.loose
  let p' : LooseBicat.mk a ⟶ LooseBicat.mk x := P.loose
  let u' : LooseBicat.mk x' ⟶ LooseBicat.mk x := U.loose
  let α : h' ≫ p' ⟶ f' ≫ u' := ((H.comp P).uniqueUpToIso ((F.comp U).cast s.w.symm)).hom
  have hm := Bicategory.mateEquiv_apply (F.adjunction F') (P.adjunction P') α
  simp only [LooseBicat.hom_comp_def, LooseBicat.associator_hom] at hm
  let eL : Cell H.loose (F'.loose ⊙ H.loose) f (𝟙 a) := (Extension.ofConjointLeft F' H.loose).cell
  let rL : Cell (U.loose ⊙ P'.loose) P'.loose u (𝟙 a) :=
    (Restriction.ofCompanionLeft U P'.loose).cell
  let rF : Cell (F.loose ⊙ (U.loose ⊙ P'.loose)) (U.loose ⊙ P'.loose) f (𝟙 a) :=
    (Restriction.ofCompanionLeft F (U.loose ⊙ P'.loose)).cell
  let rP : Cell ((F.loose ⊙ U.loose) ⊙ P'.loose) (F.loose ⊙ U.loose) (𝟙 a') p :=
    (Restriction.ofConjointRight (F.loose ⊙ U.loose) P').cell
  let eR : Cell H.loose (H.loose ⊙ P.loose) (𝟙 a') p := (Extension.ofCompanionRight H.loose P).cell
  let cFU : Cell (F.loose ⊙ U.loose) (looseId x) (f ≫ u) (𝟙 x) := (F.comp U).counit
  let cHP : Cell (H.loose ⊙ P.loose) (looseId x) (h ≫ p) (𝟙 x) := (H.comp P).counit
  let β := vcomp ((P.adjunction P').homEquiv₂ α) (associator F.loose U.loose P'.loose)
    (Category.id_comp (𝟙 a')) (Category.id_comp (𝟙 a))
  symm
  apply commSqLeftComparison_unique_of_unitCell
  refine (congrArg (fun c => vcomp (vcomp H.unit eL (Category.id_comp f) (Category.comp_id h))
    (vcomp c (vcomp rL P'.counit (Category.comp_id u) (Category.id_comp p))
      (Category.id_comp u) (Category.id_comp p)) s.w.symm rfl) hm).trans ?_
  refine (vcomp_mate_pasting H.unit eL ((F.adjunction F').homEquiv₁ β)
    (vcomp rL P'.counit (Category.comp_id u) (Category.id_comp p)) β rF
    ((P.adjunction P').homEquiv₂ α) (associator F.loose U.loose P'.loose) rP eR α cFU cHP
    (H.comp P).unit s.w.symm s.w.symm rfl rfl rfl
    (Extension.ofConjointLeft_cell_vcomp_homEquiv₁ F F' β)
    (ofCompanionLeft_cell_vcomp_conjoint_counit_assoc F U P')
    (Restriction.homEquiv₂_vcomp_ofConjointRight_cell P P' α)
    (comp_uniqueUpToIso_hom_vcomp_counit H P F U s.w.symm)
    (companion_unit_vcomp_ofCompanionRight_cell H P)).trans ?_
  exact (H.comp P).unit_vcomp_counit

/-- On a vertically degenerate identity square, `commSqLeftComparison` reduces to
`Globular.comp (leftUnitor H.loose) (rightUnitorInv H.loose)`. -/
theorem commSqLeftComparison_vert_id {a' a : D} {h : a' ⟶ a} (H : Companion h)
    (s : CommSq h (𝟙 a') (𝟙 a) h) :
    commSqLeftComparison H (Conjoint.id a') (Conjoint.id a) H s =
      Globular.comp (leftUnitor H.loose) (rightUnitorInv H.loose) := by
  symm
  apply commSqLeftComparison_unique (H := H) (F' := Conjoint.id a') (P' := Conjoint.id a) (U := H)
  -- Expose `looseId a' ⊙ H.loose` and `H.loose ⊙ looseId a` in the `vcomp` indices.
  change vcomp (n := looseId a' ⊙ H.loose)
      (Extension.ofConjointLeft (Conjoint.id a') H.loose).cell
      (vcomp (m := looseId a' ⊙ H.loose) (n := H.loose ⊙ looseId a)
        (Globular.comp (m := looseId a' ⊙ H.loose) (n := H.loose) (p := H.loose ⊙ looseId a)
          (leftUnitor H.loose) (rightUnitorInv H.loose))
        (Restriction.ofCompanionLeft H (Conjoint.id a).loose).cell
        (Category.id_comp h) (Category.id_comp (𝟙 a)))
      s.w.symm (Category.id_comp (𝟙 a)) =
    vcomp H.counit (Conjoint.id a).unit rfl (Category.id_comp (𝟙 a))
  rw [Globular.comp_def, Extension.ofConjointLeft_cell, Restriction.ofCompanionLeft_cell]
  dsimp only [Conjoint.id]
  rw [PseudoDoubleCategory.vcomp_assoc (leftUnitor H.loose) (rightUnitorInv H.loose) _
      (f₂₃ := h) (g₂₃ := 𝟙 a),
    PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId,
    ← PseudoDoubleCategory.unitCell_id a,
    PseudoDoubleCategory.rightUnitor_naturality H.counit,
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv H.loose) (rightUnitor H.loose) H.counit
      (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 a),
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv H.loose) (leftUnitor H.loose) H.counit
      (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 a),
    PseudoDoubleCategory.leftUnitorInv_vcomp]
  rw [PseudoDoubleCategory.unitCell_id]
  exact (Cell.cast_inj (Category.comp_id h) rfl).mp (by
    simp only [PseudoDoubleCategory.cast_vcomp, PseudoDoubleCategory.id_vcomp,
      PseudoDoubleCategory.vcomp_id])

/-- On a horizontally degenerate identity square, `commSqLeftComparison` reduces to
`Globular.comp (rightUnitor F'.loose) (leftUnitorInv F'.loose)`. -/
theorem commSqLeftComparison_horiz_id {a x : D} {f : a ⟶ x} (F' : Conjoint f)
    (s : CommSq (𝟙 a) f f (𝟙 x)) :
    commSqLeftComparison (Companion.id a) F' F' (Companion.id x) s =
      Globular.comp (rightUnitor F'.loose) (leftUnitorInv F'.loose) := by
  symm
  apply commSqLeftComparison_unique (H := Companion.id a) (F' := F') (P' := F')
    (U := Companion.id x)
  -- Expose `F'.loose ⊙ looseId a` and `looseId x ⊙ F'.loose` in the `vcomp` indices.
  change vcomp (n := F'.loose ⊙ looseId a)
      (Extension.ofConjointLeft F' (Companion.id a).loose).cell
      (vcomp (m := F'.loose ⊙ looseId a) (n := looseId x ⊙ F'.loose)
        (Globular.comp (m := F'.loose ⊙ looseId a) (n := F'.loose) (p := looseId x ⊙ F'.loose)
          (rightUnitor F'.loose) (leftUnitorInv F'.loose))
        (Restriction.ofCompanionLeft (Companion.id x) F'.loose).cell
        (Category.id_comp (𝟙 x)) (Category.id_comp (𝟙 a)))
      s.w.symm (Category.id_comp (𝟙 a)) =
    vcomp (Companion.id a).counit F'.unit rfl (Category.id_comp (𝟙 a))
  rw [Globular.comp_def, Extension.ofConjointLeft_cell, Restriction.ofCompanionLeft_cell]
  dsimp only [Companion.id]
  rw [PseudoDoubleCategory.vcomp_assoc (rightUnitor F'.loose) (leftUnitorInv F'.loose) _
      (f₂₃ := 𝟙 x) (g₂₃ := 𝟙 a),
    PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id,
    PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (looseId a))
      (hcomp F'.unit (cellId (looseId a))) (rightUnitor F'.loose)
      (f₁₂ := f) (g₁₂ := 𝟙 a) (f₂₃ := f) (g₂₃ := 𝟙 a),
    PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    ← PseudoDoubleCategory.unitCell_id a]
  exact (Cell.cast_inj (Category.id_comp f) rfl).mp (by
    simp only [PseudoDoubleCategory.cast_vcomp]
    rw [PseudoDoubleCategory.rightUnitor_naturality F'.unit,
      ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a)) (rightUnitor (looseId a))
        F'.unit (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a),
      PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.id_vcomp,
      PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp])

/-- The canonical right square comparison cell `k^* ⊙ g_! ⇒ q_! ⊙ v^*` associated to a
commutative square `k ≫ q = g ≫ v` of tight arrows equipped with companions and conjoints,
defined as the loose dual of `commSqLeftComparison`. -/
def commSqRightComparison {b' b y' y : D} {k : b' ⟶ b} {g : b' ⟶ y'} {q : b ⟶ y} {v : y' ⟶ y}
    (K' : Conjoint k) (G : Companion g) (Q : Companion q) (V' : Conjoint v)
    (t : CommSq k g q v) : Globular (K'.loose ⊙ G.loose) (Q.loose ⊙ V'.loose) :=
  LooseOp.Cell.unlop
    (commSqLeftComparison
      ((Companion.looseOpEquivConjoint k).symm K')
      ((Conjoint.looseOpEquivCompanion g).symm G)
      ((Conjoint.looseOpEquivCompanion q).symm Q)
      ((Companion.looseOpEquivConjoint v).symm V')
      ⟨congrArg LooseOp.lopHom t.w⟩)

/-- The universal pasting equation characterizing `commSqRightComparison`. -/
theorem ofCompanionRight_cell_vcomp_commSqRightComparison_vcomp_ofConjointRight_cell
    {b' b y' y : D} {k : b' ⟶ b} {g : b' ⟶ y'} {q : b ⟶ y} {v : y' ⟶ y}
    (K' : Conjoint k) (G : Companion g) (Q : Companion q) (V' : Conjoint v)
    (t : CommSq k g q v) :
    vcomp (Extension.ofCompanionRight K'.loose G).cell
        (vcomp (commSqRightComparison K' G Q V' t)
          (Restriction.ofConjointRight Q.loose V').cell
          (Category.id_comp (𝟙 b)) (Category.id_comp v))
        (Category.id_comp (𝟙 b)) t.w.symm =
      vcomp K'.counit Q.unit (Category.id_comp (𝟙 b)) rfl :=
  congrArg LooseOp.Cell.unlop
    (ofConjointLeft_cell_vcomp_commSqLeftComparison_vcomp_ofCompanionLeft_cell
      ((Companion.looseOpEquivConjoint k).symm K')
      ((Conjoint.looseOpEquivCompanion g).symm G)
      ((Conjoint.looseOpEquivCompanion q).symm Q)
      ((Companion.looseOpEquivConjoint v).symm V')
      ⟨congrArg LooseOp.lopHom t.w⟩)

/-- The universal pasting equation uniquely determines `commSqRightComparison`. -/
theorem commSqRightComparison_unique {b' b y' y : D}
    {k : b' ⟶ b} {g : b' ⟶ y'} {q : b ⟶ y} {v : y' ⟶ y}
    (K' : Conjoint k) (G : Companion g) (Q : Companion q) (V' : Conjoint v)
    (t : CommSq k g q v) (β : Globular (K'.loose ⊙ G.loose) (Q.loose ⊙ V'.loose))
    (hβ : vcomp (Extension.ofCompanionRight K'.loose G).cell
        (vcomp β (Restriction.ofConjointRight Q.loose V').cell
          (Category.id_comp (𝟙 b)) (Category.id_comp v))
        (Category.id_comp (𝟙 b)) t.w.symm =
      vcomp K'.counit Q.unit (Category.id_comp (𝟙 b)) rfl) :
    β = commSqRightComparison K' G Q V' t := by
  have hc := (Restriction.ofConjointRight Q.loose V').isCartesianCell
  have ho := (Extension.ofCompanionRight K'.loose G).isOpcartesianCell
  apply IsCartesianCell.vcomp_ext (Restriction.ofConjointRight Q.loose V').cell
    (Category.id_comp (𝟙 b)) (Category.id_comp v)
  apply IsOpcartesianCell.vcomp_ext (Extension.ofCompanionRight K'.loose G).cell
    (Category.id_comp (𝟙 b)) t.w.symm
  exact hβ.trans
    (ofCompanionRight_cell_vcomp_commSqRightComparison_vcomp_ofConjointRight_cell
      K' G Q V' t).symm

/-- Pasting `commSqRightComparison` between the companion/conjoint unit and counit cells recovers
`unitCell (k ≫ q)`. -/
theorem unit_vcomp_commSqRightComparison_vcomp_counit {b' b y' y : D}
    {k : b' ⟶ b} {g : b' ⟶ y'} {q : b ⟶ y} {v : y' ⟶ y}
    (K' : Conjoint k) (G : Companion g) (Q : Companion q) (V' : Conjoint v)
    (t : CommSq k g q v) :
    vcomp (vcomp K'.unit (Extension.ofCompanionRight K'.loose G).cell
          (Category.comp_id k) (Category.id_comp g))
        (vcomp (commSqRightComparison K' G Q V' t)
          (vcomp (Restriction.ofConjointRight Q.loose V').cell Q.counit
            (Category.id_comp q) (Category.comp_id v))
          (Category.id_comp q) (Category.id_comp v))
        rfl t.w.symm =
      unitCell (k ≫ q) :=
  congrArg LooseOp.Cell.unlop
    (unit_vcomp_commSqLeftComparison_vcomp_counit
      ((Companion.looseOpEquivConjoint k).symm K')
      ((Conjoint.looseOpEquivCompanion g).symm G)
      ((Conjoint.looseOpEquivCompanion q).symm Q)
      ((Companion.looseOpEquivConjoint v).symm V')
      ⟨congrArg LooseOp.lopHom t.w⟩)

/-- The `unitCell (k ≫ q)` pasting equation also uniquely determines `commSqRightComparison`. -/
theorem commSqRightComparison_unique_of_unitCell {b' b y' y : D}
    {k : b' ⟶ b} {g : b' ⟶ y'} {q : b ⟶ y} {v : y' ⟶ y}
    (K' : Conjoint k) (G : Companion g) (Q : Companion q) (V' : Conjoint v)
    (t : CommSq k g q v) (β : Globular (K'.loose ⊙ G.loose) (Q.loose ⊙ V'.loose))
    (hβ : vcomp (vcomp K'.unit (Extension.ofCompanionRight K'.loose G).cell
            (Category.comp_id k) (Category.id_comp g))
          (vcomp β (vcomp (Restriction.ofConjointRight Q.loose V').cell Q.counit
              (Category.id_comp q) (Category.comp_id v))
            (Category.id_comp q) (Category.id_comp v))
          rfl t.w.symm =
        unitCell (k ≫ q)) :
    β = commSqRightComparison K' G Q V' t := by
  have hc : IsCartesianCell (vcomp (Restriction.ofConjointRight Q.loose V').cell Q.counit
      (Category.id_comp q) (Category.comp_id v)) :=
    isCartesianCell_vcomp_of_eq _ _ (Category.id_comp q) (Category.comp_id v)
  have ho : IsOpcartesianCell (vcomp K'.unit (Extension.ofCompanionRight K'.loose G).cell
      (Category.comp_id k) (Category.id_comp g)) :=
    isOpcartesianCell_vcomp_of_eq _ _ (Category.comp_id k) (Category.id_comp g)
  apply IsCartesianCell.vcomp_ext
    (vcomp (Restriction.ofConjointRight Q.loose V').cell Q.counit
      (Category.id_comp q) (Category.comp_id v))
    (Category.id_comp q) (Category.id_comp v)
  apply IsOpcartesianCell.vcomp_ext
    (vcomp K'.unit (Extension.ofCompanionRight K'.loose G).cell
      (Category.comp_id k) (Category.id_comp g))
    rfl t.w.symm
  exact hβ.trans (unit_vcomp_commSqRightComparison_vcomp_counit K' G Q V' t).symm

private theorem companion_unit_vcomp_ofConjointLeft_eq_conjoint_unit_vcomp_ofCompanionRight
    {b' b y' : D} {k : b' ⟶ b} {g : b' ⟶ y'} (K' : Conjoint k) (G : Companion g) :
    vcomp G.unit (Extension.ofConjointLeft K' G.loose).cell
        (Category.id_comp k) (Category.comp_id g) =
      vcomp K'.unit (Extension.ofCompanionRight K'.loose G).cell
        (Category.comp_id k) (Category.id_comp g) := by
  -- Expose `K'.loose ⊙ G.loose` in both `vcomp` indices so `vcomp_assoc` matches.
  change vcomp (p := K'.loose ⊙ G.loose) G.unit (Extension.ofConjointLeft K' G.loose).cell
      (Category.id_comp k) (Category.comp_id g) =
    vcomp (p := K'.loose ⊙ G.loose) K'.unit (Extension.ofCompanionRight K'.loose G).cell
      (Category.comp_id k) (Category.id_comp g)
  rw [Extension.ofConjointLeft_cell, Extension.ofCompanionRight_cell,
    ← PseudoDoubleCategory.vcomp_assoc G.unit (leftUnitorInv G.loose)
      (hcomp K'.unit (cellId G.loose)) (f₁₂ := 𝟙 b') (g₁₂ := g),
    ← PseudoDoubleCategory.vcomp_assoc K'.unit (rightUnitorInv K'.loose)
      (hcomp (cellId K'.loose) G.unit) (f₁₂ := k) (g₁₂ := 𝟙 b'),
    PseudoDoubleCategory.leftUnitorInv_naturality G.unit,
    PseudoDoubleCategory.rightUnitorInv_naturality K'.unit,
    PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (looseId b')) (hcomp (unitCell (𝟙 b')) G.unit)
      (hcomp K'.unit (cellId G.loose)) (f₂₃ := k) (g₂₃ := g),
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId b')) (hcomp K'.unit (unitCell (𝟙 b')))
      (hcomp (cellId K'.loose) G.unit) (f₂₃ := k) (g₂₃ := g),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp k) (hg := Category.id_comp (𝟙 b'))
      (hh := Category.comp_id g),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id k) (hg := Category.id_comp (𝟙 b'))
      (hh := Category.id_comp g),
    PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id,
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.leftUnitorInv_looseId_eq_rightUnitorInv_looseId]

/-- `commSqRightComparison` is the bicategorical mate of the canonical companion composition
isomorphism `(G.comp V).uniqueUpToIso ((K.comp Q).cast t.w)`. -/
theorem commSqRightComparison_eq_mateEquiv {b' b y' y : D}
    {k : b' ⟶ b} {g : b' ⟶ y'} {q : b ⟶ y} {v : y' ⟶ y}
    (K : Companion k) (K' : Conjoint k) (G : Companion g)
    (Q : Companion q) (V : Companion v) (V' : Conjoint v) (t : CommSq k g q v) :
    commSqRightComparison K' G Q V' t =
      Bicategory.mateEquiv (K.adjunction K') (V.adjunction V')
        ((G.comp V).uniqueUpToIso ((K.comp Q).cast t.w)).hom := by
  let g' : LooseBicat.mk b' ⟶ LooseBicat.mk y' := G.loose
  let v' : LooseBicat.mk y' ⟶ LooseBicat.mk y := V.loose
  let k' : LooseBicat.mk b' ⟶ LooseBicat.mk b := K.loose
  let q' : LooseBicat.mk b ⟶ LooseBicat.mk y := Q.loose
  let α : g' ≫ v' ⟶ k' ≫ q' := ((G.comp V).uniqueUpToIso ((K.comp Q).cast t.w)).hom
  have hm := Bicategory.mateEquiv_apply (K.adjunction K') (V.adjunction V') α
  simp only [LooseBicat.hom_comp_def, LooseBicat.associator_hom] at hm
  -- Re-index via `let`-bound `⊙`-typed cells so `vcomp_assoc` matches at `implicit` level.
  let eL : Cell G.loose (K'.loose ⊙ G.loose) k (𝟙 y') :=
    (Extension.ofConjointLeft K' G.loose).cell
  let rR : Cell (Q.loose ⊙ V'.loose) Q.loose (𝟙 b) v :=
    (Restriction.ofConjointRight Q.loose V').cell
  let rK : Cell (K.loose ⊙ (Q.loose ⊙ V'.loose)) (Q.loose ⊙ V'.loose) k (𝟙 y') :=
    (Restriction.ofCompanionLeft K (Q.loose ⊙ V'.loose)).cell
  let rKQ : Cell ((K.loose ⊙ Q.loose) ⊙ V'.loose) (K.loose ⊙ Q.loose) (𝟙 b') v :=
    (Restriction.ofConjointRight (K.loose ⊙ Q.loose) V').cell
  let eGV : Cell G.loose (G.loose ⊙ V.loose) (𝟙 b') v :=
    (Extension.ofCompanionRight G.loose V).cell
  let cKQ : Cell (K.loose ⊙ Q.loose) (looseId y) (k ≫ q) (𝟙 y) := (K.comp Q).counit
  let cGV : Cell (G.loose ⊙ V.loose) (looseId y) (g ≫ v) (𝟙 y) := (G.comp V).counit
  let β := vcomp ((V.adjunction V').homEquiv₂ α) (associator K.loose Q.loose V'.loose)
    (Category.id_comp (𝟙 b')) (Category.id_comp (𝟙 y'))
  symm
  apply commSqRightComparison_unique_of_unitCell
  rw [← companion_unit_vcomp_ofConjointLeft_eq_conjoint_unit_vcomp_ofCompanionRight K' G]
  refine (congrArg (fun c => vcomp (vcomp G.unit eL (Category.id_comp k) (Category.comp_id g))
    (vcomp c (vcomp rR Q.counit (Category.id_comp q) (Category.comp_id v))
      (Category.id_comp q) (Category.id_comp v)) rfl t.w.symm) hm).trans ?_
  refine (vcomp_mate_pasting G.unit eL ((K.adjunction K').homEquiv₁ β)
    (vcomp rR Q.counit (Category.id_comp q) (Category.comp_id v)) β rK
    ((V.adjunction V').homEquiv₂ α) (associator K.loose Q.loose V'.loose) rKQ eGV α cKQ cGV
    (G.comp V).unit rfl t.w t.w.symm t.w.symm rfl
    (Extension.ofConjointLeft_cell_vcomp_homEquiv₁ K K' β)
    (ofCompanionLeft_cell_vcomp_ofConjointRight_counit_assoc K Q V')
    (Restriction.homEquiv₂_vcomp_ofConjointRight_cell V V' α)
    (comp_uniqueUpToIso_hom_vcomp_counit G V K Q t.w)
    (companion_unit_vcomp_ofCompanionRight_cell G V)).trans ?_
  dsimp only [cGV]
  exact (PseudoDoubleCategory.cast_vcomp (n := G.loose ⊙ V.loose) (G.comp V).unit
    (G.comp V).counit (Category.id_comp (g ≫ v)) (Category.comp_id (g ≫ v))
    t.w.symm t.w.symm).symm.trans
    ((congrArg (fun c => c.cast t.w.symm t.w.symm) (G.comp V).unit_vcomp_counit).trans
      (PseudoDoubleCategory.cast_unitCell t.w.symm))

/-- On a vertically degenerate identity square, `commSqRightComparison` reduces to
`Globular.comp (rightUnitor K'.loose) (leftUnitorInv K'.loose)`. -/
theorem commSqRightComparison_vert_id {b' b : D} {k : b' ⟶ b} (K' : Conjoint k)
    (t : CommSq k (𝟙 b') (𝟙 b) k) :
    commSqRightComparison K' (Companion.id b') (Companion.id b) K' t =
      Globular.comp (rightUnitor K'.loose) (leftUnitorInv K'.loose) := by
  have h := congrArg LooseOp.Cell.unlop
    (commSqLeftComparison_vert_id ((Companion.looseOpEquivConjoint k).symm K')
      ⟨congrArg LooseOp.lopHom t.w⟩)
  simp only [LooseOp.unlop_globular_comp, LooseOp.unlop_leftUnitor,
    LooseOp.unlop_rightUnitorInv] at h
  exact h

/-- On a horizontally degenerate identity square, `commSqRightComparison` reduces to
`Globular.comp (leftUnitor G.loose) (rightUnitorInv G.loose)`. -/
theorem commSqRightComparison_horiz_id {b y : D} {g : b ⟶ y} (G : Companion g)
    (t : CommSq (𝟙 b) g g (𝟙 y)) :
    commSqRightComparison (Conjoint.id b) G G (Conjoint.id y) t =
      Globular.comp (leftUnitor G.loose) (rightUnitorInv G.loose) := by
  have h := congrArg LooseOp.Cell.unlop
    (commSqLeftComparison_horiz_id ((Conjoint.looseOpEquivCompanion g).symm G)
      ⟨congrArg LooseOp.lopHom t.w⟩)
  simp only [LooseOp.unlop_globular_comp, LooseOp.unlop_rightUnitor,
    LooseOp.unlop_leftUnitorInv] at h
  exact h

end SquareComparisons

/-! ### Loose-composite formula for Beck–Chevalley (choice-free) -/

namespace Restriction

private theorem ofCompanionConjoint_cell_vcomp_ofConjointCompanion_cell
    {a' b' a b x y : D} {h : a' ⟶ a} {k : b' ⟶ b} {p : a ⟶ x} {q : b ⟶ y}
    (H : Companion h) (K' : Conjoint k) (P' : Conjoint p) (Q : Companion q) (m : Loose a b) :
    vcomp (Restriction.ofCompanionConjoint H m K').cell
        (Extension.ofConjointCompanion P' m Q).cell rfl rfl =
      vcomp (hcomp (hcomp H.counit (cellId m)) K'.counit)
        (hcomp (hcomp P'.unit (cellId m)) Q.unit) rfl rfl := by
  refine (congrArg (vcomp · (Extension.ofConjointCompanion P' m Q).cell rfl rfl)
    (Restriction.ofCompanionConjoint_cell_eq H m K')).trans ?_
  refine (congrArg (vcomp _ · rfl rfl)
    (Extension.ofConjointCompanion_cell_eq P' m Q)).trans ?_
  -- Expose concrete `⊙` loose arrows in the `vcomp` indices so `vcomp_assoc` matches.
  change vcomp (m := (H.loose ⊙ m) ⊙ K'.loose) (n := m) (p := (P'.loose ⊙ m) ⊙ Q.loose)
      (vcomp (hcomp (hcomp H.counit (cellId m)) K'.counit) (rightUnitor (looseId a ⊙ m))
        (Category.comp_id h) (Category.comp_id k) |>
        (vcomp · (leftUnitor m) (Category.comp_id h) (Category.comp_id k)))
      (vcomp (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
        (hcomp (hcomp P'.unit (cellId m)) Q.unit)
        (Category.id_comp p) (Category.id_comp q)) rfl rfl = _
  rw [PseudoDoubleCategory.vcomp_assoc _ (leftUnitor m) _ (f₂₃ := p) (g₂₃ := q),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitor m)
      (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
        (Category.id_comp _) (Category.id_comp _))
      (hcomp (hcomp P'.unit (cellId m)) Q.unit) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitor m) (leftUnitorInv m)
      (rightUnitorInv (looseId a ⊙ m)) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.leftUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp H.counit (cellId m)) K'.counit)
      (rightUnitor (looseId a ⊙ m)) _ (f₂₃ := p) (g₂₃ := q),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitor (looseId a ⊙ m))
      (rightUnitorInv (looseId a ⊙ m)) _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.rightUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp]

private theorem vcomp_hcomp_three_vcomp
    {a' a b b' x' x y y' : D} {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
    {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}
    {mL₁ : Loose a' a} {mL₂ mL₃ : Loose x' a} {mL₄ : Loose x a} {m : Loose a b}
    {mR₁ : Loose b b'} {mR₂ mR₃ : Loose b y'} {mR₄ : Loose b y}
    {mC₂ mC₄ : LooseHom x' y'}
    (eC : Cell (mL₁ ⊙ m ⊙ mR₁) mC₂ f g) (rC : Cell mC₄ (mL₄ ⊙ m ⊙ mR₄) u v)
    (i₁ : mC₂ ≅ mL₂ ⊙ m ⊙ mR₂) (i₂ : mC₄ ≅ mL₃ ⊙ m ⊙ mR₃)
    (eL : Cell mL₁ mL₂ f (𝟙 a)) (cL : Globular mL₂ mL₃) (rL : Cell mL₃ mL₄ u (𝟙 a))
    (eR : Cell mR₁ mR₂ (𝟙 b) g) (cR : Globular mR₂ mR₃) (rR : Cell mR₃ mR₄ (𝟙 b) v)
    (he : vcomp eC i₁.hom (Category.comp_id f) (Category.comp_id g) =
      hcomp (hcomp eL (cellId m)) eR)
    (hr : vcomp i₂.inv rC (Category.id_comp u) (Category.id_comp v) =
      hcomp (hcomp rL (cellId m)) rR)
    (wL : f ≫ u = h ≫ p) (wR : g ≫ v = k ≫ q) :
    vcomp eC
        (vcomp (vcomp i₁.hom (vcomp (hcomp (hcomp cL (cellId m)) cR) i₂.inv
            (Category.id_comp (𝟙 x')) (Category.id_comp (𝟙 y')))
          (Category.id_comp (𝟙 x')) (Category.id_comp (𝟙 y'))) rC
          (Category.id_comp u) (Category.id_comp v)) wL wR =
      hcomp (hcomp (vcomp eL (vcomp cL rL (Category.id_comp u) (Category.id_comp (𝟙 a)))
          wL (Category.id_comp (𝟙 a))) (cellId m))
        (vcomp eR (vcomp cR rR (Category.id_comp (𝟙 b)) (Category.id_comp v))
          (Category.id_comp (𝟙 b)) wR) := by
  rw [PseudoDoubleCategory.vcomp_assoc i₁.hom _ rC
      (f₁₂ := 𝟙 x') (g₁₂ := 𝟙 y') (f₂₃ := u) (g₂₃ := v),
    PseudoDoubleCategory.vcomp_assoc _ i₂.inv rC (f₁₂ := 𝟙 x') (g₁₂ := 𝟙 y') (f₂₃ := u) (g₂₃ := v),
    hr, ← PseudoDoubleCategory.vcomp_assoc eC i₁.hom _ (f₁₂ := f) (g₁₂ := g) (f₂₃ := u) (g₂₃ := v)
      (hf := wL) (hg := wR) (hf' := wL) (hg' := wR),
    he,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp u) (hg := Category.id_comp (𝟙 b))
      (hh := Category.id_comp v),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp u) (hg := Category.id_comp (𝟙 a))
      (hh := Category.id_comp (𝟙 b)), PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange (hf := wL) (hg := Category.id_comp (𝟙 b)) (hh := wR),
    ← PseudoDoubleCategory.interchange (hf := wL) (hg := Category.id_comp (𝟙 a))
      (hh := Category.id_comp (𝟙 b)), PseudoDoubleCategory.id_vcomp]

/-- Under the five-fold associator isomorphism `nestedLooseCompIso`, the Beck–Chevalley
comparison built from chosen companions and conjoints is the loose composite of the two square
comparison cells and `cellId m`. -/
theorem beckChevalley_ofCompanionConjoint
    {a' b' a b x' y' x y : D}
    {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
    {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}
    (H : Companion h) (K' : Conjoint k) (F' : Conjoint f) (G : Companion g)
    (P' : Conjoint p) (Q : Companion q) (U : Companion u) (V' : Conjoint v)
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    (Restriction.ofCompanionConjoint H m K').beckChevalley
        (Extension.ofConjointCompanion P' m Q)
        (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G)
        (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V') s t =
      Globular.comp (nestedLooseCompIso F'.loose H.loose m K'.loose G.loose).hom
        (Globular.comp
          (hcomp (hcomp (commSqLeftComparison H F' P' U s) (cellId m))
            (commSqRightComparison K' G Q V' t))
          (nestedLooseCompIso U.loose P'.loose m Q.loose V'.loose).inv) := by
  -- Re-index via `let`-bound `⊙`-typed cells so `vcomp_assoc` matches at `implicit` transparency.
  let eC : Cell ((H.loose ⊙ m) ⊙ K'.loose) (F'.loose ⊙ ((H.loose ⊙ m) ⊙ K'.loose) ⊙ G.loose) f g :=
    (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G).cell
  let rC : Cell (U.loose ⊙ ((P'.loose ⊙ m) ⊙ Q.loose) ⊙ V'.loose) ((P'.loose ⊙ m) ⊙ Q.loose) u v :=
    (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V').cell
  let eL : Cell H.loose (F'.loose ⊙ H.loose) f (𝟙 a) :=
    (Extension.ofConjointLeft F' H.loose).cell
  let eR : Cell K'.loose (K'.loose ⊙ G.loose) (𝟙 b) g :=
    (Extension.ofCompanionRight K'.loose G).cell
  let rL : Cell (U.loose ⊙ P'.loose) P'.loose u (𝟙 a) :=
    (Restriction.ofCompanionLeft U P'.loose).cell
  let rR : Cell (Q.loose ⊙ V'.loose) Q.loose (𝟙 b) v :=
    (Restriction.ofConjointRight Q.loose V').cell
  let i₁ := nestedLooseCompIso F'.loose H.loose m K'.loose G.loose
  let i₂ := nestedLooseCompIso U.loose P'.loose m Q.loose V'.loose
  let cL := commSqLeftComparison H F' P' U s
  let cR := commSqRightComparison K' G Q V' t
  have hr : vcomp i₂.inv rC (Category.id_comp u) (Category.id_comp v) =
      hcomp (hcomp rL (cellId m)) rR :=
    nestedLooseCompIso_inv_vcomp_ofCompanionConjoint_cell U P' m Q V'
  have he : vcomp eC i₁.hom (Category.comp_id f) (Category.comp_id g) =
      hcomp (hcomp eL (cellId m)) eR :=
    ofConjointCompanion_cell_vcomp_nestedLooseCompIso_hom F' H m K' G
  have hpL : vcomp eL (vcomp cL rL (Category.id_comp u) (Category.id_comp _)) s.w.symm
      (Category.id_comp _) = vcomp H.counit P'.unit rfl (Category.id_comp _) :=
    ofConjointLeft_cell_vcomp_commSqLeftComparison_vcomp_ofCompanionLeft_cell H F' P' U s
  have hpR : vcomp eR (vcomp cR rR (Category.id_comp _) (Category.id_comp v)) (Category.id_comp _)
      t.w.symm = vcomp K'.counit Q.unit (Category.id_comp _) rfl :=
    ofCompanionRight_cell_vcomp_commSqRightComparison_vcomp_ofConjointRight_cell K' G Q V' t
  symm
  apply Restriction.beckChevalley_unique
    (Restriction.ofCompanionConjoint H m K') (Extension.ofConjointCompanion P' m Q)
    (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G)
    (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V') s t
  simp only [Globular.comp_def]
  change vcomp eC
    (vcomp (vcomp i₁.hom (vcomp (hcomp (hcomp cL (cellId m)) cR) i₂.inv
        (Category.id_comp (𝟙 x')) (Category.id_comp (𝟙 y')))
      (Category.id_comp (𝟙 x')) (Category.id_comp (𝟙 y'))) rC
      (Category.id_comp u) (Category.id_comp v)) s.w.symm t.w.symm =
    vcomp (Restriction.ofCompanionConjoint H m K').cell
      (Extension.ofConjointCompanion P' m Q).cell rfl rfl
  rw [vcomp_hcomp_three_vcomp eC rC i₁ i₂ eL cL rL eR cR rR he hr s.w.symm t.w.symm,
    hpL, hpR, ofCompanionConjoint_cell_vcomp_ofConjointCompanion_cell H K' P' Q m,
    ← PseudoDoubleCategory.id_vcomp (cellId m),
    PseudoDoubleCategory.interchange (hf := rfl) (hg := Category.id_comp (𝟙 a))
      (hh := Category.id_comp (𝟙 b)),
    PseudoDoubleCategory.interchange (hf := rfl) (hg := Category.id_comp (𝟙 b)) (hh := rfl),
    PseudoDoubleCategory.id_vcomp (cellId m)]

/-- Conjugating `Restriction.beckChevalley` by `nestedLooseCompIso` recovers the loose composite
of the two square comparison cells and `cellId m`. -/
theorem beckChevalley_ofCompanionConjoint_conj
    {a' b' a b x' y' x y : D}
    {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
    {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}
    (H : Companion h) (K' : Conjoint k) (F' : Conjoint f) (G : Companion g)
    (P' : Conjoint p) (Q : Companion q) (U : Companion u) (V' : Conjoint v)
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    Globular.comp (nestedLooseCompIso F'.loose H.loose m K'.loose G.loose).inv
        (Globular.comp
          ((Restriction.ofCompanionConjoint H m K').beckChevalley
            (Extension.ofConjointCompanion P' m Q)
            (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G)
            (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V') s t)
          (nestedLooseCompIso U.loose P'.loose m Q.loose V'.loose).hom) =
      hcomp (hcomp (commSqLeftComparison H F' P' U s) (cellId m))
        (commSqRightComparison K' G Q V' t) := by
  rw [beckChevalley_ofCompanionConjoint]
  let i₁ := nestedLooseCompIso F'.loose H.loose m K'.loose G.loose
  let i₂ := nestedLooseCompIso U.loose P'.loose m Q.loose V'.loose
  let γ : @Quiver.Hom (LooseHom x' y') _
      (F'.loose ⊙ H.loose ⊙ m ⊙ (K'.loose ⊙ G.loose))
      (U.loose ⊙ P'.loose ⊙ m ⊙ (Q.loose ⊙ V'.loose)) :=
    hcomp (hcomp (commSqLeftComparison H F' P' U s) (cellId m))
      (commSqRightComparison K' G Q V' t)
  have h : i₁.inv ≫ (i₁.hom ≫ γ ≫ i₂.inv) ≫ i₂.hom = γ := by
    rw [← Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h1 : Globular.comp (Globular.comp i₁.hom (Globular.comp γ i₂.inv)) i₂.hom =
      (i₁.hom ≫ γ ≫ i₂.inv) ≫ i₂.hom := by
    simp only [Globular.comp_def, LooseHom.comp_def]
  exact (congrArg (Globular.comp i₁.inv) h1).trans (by
    simpa only [Globular.comp_def, LooseHom.comp_def] using h)

/-- If both square comparison cells are invertible, then the Beck–Chevalley comparison is
invertible. -/
theorem isIsoCell_beckChevalley_ofCompanionConjoint
    {a' b' a b x' y' x y : D}
    {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
    {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}
    (H : Companion h) (K' : Conjoint k) (F' : Conjoint f) (G : Companion g)
    (P' : Conjoint p) (Q : Companion q) (U : Companion u) (V' : Conjoint v)
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b)
    [IsIsoCell (commSqLeftComparison H F' P' U s)]
    [IsIsoCell (commSqRightComparison K' G Q V' t)] :
    IsIsoCell ((Restriction.ofCompanionConjoint H m K').beckChevalley
      (Extension.ofConjointCompanion P' m Q)
      (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G)
      (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V') s t) := by
  rw [beckChevalley_ofCompanionConjoint]
  let i₁ := nestedLooseCompIso F'.loose H.loose m K'.loose G.loose
  let i₂ := nestedLooseCompIso U.loose P'.loose m Q.loose V'.loose
  let γ := hcomp (hcomp (commSqLeftComparison H F' P' U s) (cellId m))
    (commSqRightComparison K' G Q V' t)
  have : IsIsoCell i₁.hom := Globular.isIsoCell_of_isIso i₁.hom
  have : IsIsoCell i₂.inv := Globular.isIsoCell_of_isIso i₂.inv
  have : IsIsoCell γ := inferInstance
  have : IsIsoCell (vcomp γ i₂.inv (Category.id_comp _) (Category.id_comp _)) :=
    isIsoCell_vcomp_of_eq γ i₂.inv _ _
  simp only [Globular.comp_def]
  exact isIsoCell_vcomp_of_eq i₁.hom
    (vcomp γ i₂.inv (Category.id_comp _) (Category.id_comp _)) _ _

end Restriction

/-! ### Equipment specialization -/

namespace IsEquipment

variable [IsEquipment D]
  {a' b' a b x' y' x y : D}
  {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
  {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}

/-- The left square comparison cell `f^* ⊙ h_! ⇒ u_! ⊙ p^*` in an equipment, using the chosen
companions and conjoints. -/
noncomputable def commSqLeftComparison (s : CommSq h f p u) :
    Globular ((Conjoint.choose f).loose ⊙ (Companion.choose h).loose)
      ((Companion.choose u).loose ⊙ (Conjoint.choose p).loose) :=
  TauCeti.commSqLeftComparison (Companion.choose h) (Conjoint.choose f)
    (Conjoint.choose p) (Companion.choose u) s

theorem commSqLeftComparison_def (s : CommSq h f p u) :
    commSqLeftComparison s =
      TauCeti.commSqLeftComparison (Companion.choose h) (Conjoint.choose f)
        (Conjoint.choose p) (Companion.choose u) s := (rfl)

theorem ofConjointLeft_cell_vcomp_commSqLeftComparison_vcomp_ofCompanionLeft_cell
    (s : CommSq h f p u) :
    vcomp (Extension.ofConjointLeft (Conjoint.choose f) (Companion.choose h).loose).cell
        (vcomp (commSqLeftComparison s)
          (Restriction.ofCompanionLeft (Companion.choose u) (Conjoint.choose p).loose).cell
          (Category.id_comp u) (Category.id_comp (𝟙 a)))
        s.w.symm (Category.id_comp (𝟙 a)) =
      vcomp (Companion.choose h).counit (Conjoint.choose p).unit rfl (Category.id_comp (𝟙 a)) :=
  TauCeti.ofConjointLeft_cell_vcomp_commSqLeftComparison_vcomp_ofCompanionLeft_cell
    (Companion.choose h) (Conjoint.choose f) (Conjoint.choose p) (Companion.choose u) s

theorem commSqLeftComparison_eq_mateEquiv (s : CommSq h f p u) :
    commSqLeftComparison s =
      Bicategory.mateEquiv ((Companion.choose f).adjunction (Conjoint.choose f))
        ((Companion.choose p).adjunction (Conjoint.choose p))
        (((Companion.choose h).comp (Companion.choose p)).uniqueUpToIso
          (((Companion.choose f).comp (Companion.choose u)).cast s.w.symm)).hom :=
  TauCeti.commSqLeftComparison_eq_mateEquiv (Companion.choose h) (Companion.choose f)
    (Conjoint.choose f) (Companion.choose p) (Conjoint.choose p) (Companion.choose u) s

/-- The right square comparison cell `k^* ⊙ g_! ⇒ q_! ⊙ v^*` in an equipment, using the chosen
companions and conjoints. -/
noncomputable def commSqRightComparison (t : CommSq k g q v) :
    Globular ((Conjoint.choose k).loose ⊙ (Companion.choose g).loose)
      ((Companion.choose q).loose ⊙ (Conjoint.choose v).loose) :=
  TauCeti.commSqRightComparison (Conjoint.choose k) (Companion.choose g)
    (Companion.choose q) (Conjoint.choose v) t

theorem commSqRightComparison_def (t : CommSq k g q v) :
    commSqRightComparison t =
      TauCeti.commSqRightComparison (Conjoint.choose k) (Companion.choose g)
        (Companion.choose q) (Conjoint.choose v) t := (rfl)

theorem ofCompanionRight_cell_vcomp_commSqRightComparison_vcomp_ofConjointRight_cell
    (t : CommSq k g q v) :
    vcomp (Extension.ofCompanionRight (Conjoint.choose k).loose (Companion.choose g)).cell
        (vcomp (commSqRightComparison t)
          (Restriction.ofConjointRight (Companion.choose q).loose (Conjoint.choose v)).cell
          (Category.id_comp (𝟙 b)) (Category.id_comp v))
        (Category.id_comp (𝟙 b)) t.w.symm =
      vcomp (Conjoint.choose k).counit (Companion.choose q).unit (Category.id_comp (𝟙 b)) rfl :=
  TauCeti.ofCompanionRight_cell_vcomp_commSqRightComparison_vcomp_ofConjointRight_cell
    (Conjoint.choose k) (Companion.choose g) (Companion.choose q) (Conjoint.choose v) t

theorem commSqRightComparison_eq_mateEquiv (t : CommSq k g q v) :
    commSqRightComparison t =
      Bicategory.mateEquiv ((Companion.choose k).adjunction (Conjoint.choose k))
        ((Companion.choose v).adjunction (Conjoint.choose v))
        (((Companion.choose g).comp (Companion.choose v)).uniqueUpToIso
          (((Companion.choose k).comp (Companion.choose q)).cast t.w)).hom :=
  TauCeti.commSqRightComparison_eq_mateEquiv (Companion.choose k) (Conjoint.choose k)
    (Companion.choose g) (Companion.choose q) (Companion.choose v) (Conjoint.choose v) t

private theorem beckChevalley_eq_ofCompanionConjoint
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    beckChevalley s t m =
      (Restriction.ofCompanionConjoint (Companion.choose h) m (Conjoint.choose k)).beckChevalley
        (Extension.ofConjointCompanion (Conjoint.choose p) m (Companion.choose q))
        (Extension.ofConjointCompanion (Conjoint.choose f) (restrict h m k) (Companion.choose g))
        (Restriction.ofCompanionConjoint (Companion.choose u) (extend p m q) (Conjoint.choose v))
        s t := by
  symm
  apply beckChevalley_unique
  rw [restrictCell_eq_ofCompanionConjoint, extendCell_eq_ofConjointCompanion,
    restrictCell_eq_ofCompanionConjoint, extendCell_eq_ofConjointCompanion]
  exact Restriction.cell_vcomp_beckChevalley_vcomp_cell
    (Restriction.ofCompanionConjoint (Companion.choose h) m (Conjoint.choose k))
    (Extension.ofConjointCompanion (Conjoint.choose p) m (Companion.choose q))
    (Extension.ofConjointCompanion (Conjoint.choose f) (restrict h m k) (Companion.choose g))
    (Restriction.ofCompanionConjoint (Companion.choose u) (extend p m q) (Conjoint.choose v)) s t

/-- Under `nestedLooseCompIso`, the equipment Beck–Chevalley comparison is the loose composite of
the left square comparison cell, `cellId m`, and the right square comparison cell. -/
theorem beckChevalley_eq_hcomp (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    beckChevalley s t m =
      Globular.comp
        (nestedLooseCompIso (Conjoint.choose f).loose (Companion.choose h).loose m
          (Conjoint.choose k).loose (Companion.choose g).loose).hom
        (Globular.comp
          (hcomp (hcomp (commSqLeftComparison s) (cellId m)) (commSqRightComparison t))
          (nestedLooseCompIso (Companion.choose u).loose (Conjoint.choose p).loose m
            (Companion.choose q).loose (Conjoint.choose v).loose).inv) := by
  rw [beckChevalley_eq_ofCompanionConjoint, commSqLeftComparison_def, commSqRightComparison_def]
  exact Restriction.beckChevalley_ofCompanionConjoint
    (Companion.choose h) (Conjoint.choose k) (Conjoint.choose f) (Companion.choose g)
    (Conjoint.choose p) (Companion.choose q) (Companion.choose u) (Conjoint.choose v) s t m

/-- Conjugating `IsEquipment.beckChevalley` by `nestedLooseCompIso` recovers the loose composite
of the left square comparison cell, `cellId m`, and the right square comparison cell. -/
theorem beckChevalley_conj_eq_hcomp (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    Globular.comp
        (nestedLooseCompIso (Conjoint.choose f).loose (Companion.choose h).loose m
          (Conjoint.choose k).loose (Companion.choose g).loose).inv
        (Globular.comp (beckChevalley s t m)
          (nestedLooseCompIso (Companion.choose u).loose (Conjoint.choose p).loose m
            (Companion.choose q).loose (Conjoint.choose v).loose).hom) =
      hcomp (hcomp (commSqLeftComparison s) (cellId m)) (commSqRightComparison t) := by
  rw [beckChevalley_eq_ofCompanionConjoint]
  exact Restriction.beckChevalley_ofCompanionConjoint_conj
    (Companion.choose h) (Conjoint.choose k) (Conjoint.choose f) (Companion.choose g)
    (Conjoint.choose p) (Companion.choose q) (Companion.choose u) (Conjoint.choose v) s t m

/-- If both square comparison cells are invertible, then the equipment Beck–Chevalley comparison
is an invertible cell. -/
theorem isIsoCell_beckChevalley_of_isIsoCell (s : CommSq h f p u) (t : CommSq k g q v)
    (m : Loose a b) [IsIsoCell (commSqLeftComparison s)] [IsIsoCell (commSqRightComparison t)] :
    IsIsoCell (beckChevalley s t m) := by
  rw [beckChevalley_eq_ofCompanionConjoint]
  have : IsIsoCell (TauCeti.commSqLeftComparison (Companion.choose h) (Conjoint.choose f)
      (Conjoint.choose p) (Companion.choose u) s) := by
    rw [← commSqLeftComparison_def]; infer_instance
  have : IsIsoCell (TauCeti.commSqRightComparison (Conjoint.choose k) (Companion.choose g)
      (Companion.choose q) (Conjoint.choose v) t) := by
    rw [← commSqRightComparison_def]; infer_instance
  exact Restriction.isIsoCell_beckChevalley_ofCompanionConjoint
    (Companion.choose h) (Conjoint.choose k) (Conjoint.choose f) (Companion.choose g)
    (Conjoint.choose p) (Companion.choose q) (Companion.choose u) (Conjoint.choose v) s t m

/-- If both square comparison cells are invertible in their globular hom-categories, then the
equipment Beck–Chevalley comparison is an isomorphism in `LooseHom x' y'`. -/
theorem isIso_beckChevalley_of_isIso (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b)
    [IsIso (C := LooseHom x' a) (commSqLeftComparison s)]
    [IsIso (C := LooseHom b y') (commSqRightComparison t)] :
    IsIso (C := LooseHom x' y') (beckChevalley s t m) := by
  have := Globular.isIsoCell_of_isIso (commSqLeftComparison s)
  have := Globular.isIsoCell_of_isIso (commSqRightComparison t)
  exact (Globular.isIsoCell_iff_isIso (beckChevalley s t m)).mp
    (isIsoCell_beckChevalley_of_isIsoCell s t m)

end IsEquipment

end TauCeti
