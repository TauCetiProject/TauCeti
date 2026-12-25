/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.BeckChevalley
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Mate

/-!
# Commuting-square comparisons and Beck–Chevalley as a loose composite

Given a commuting square `s : CommSq h f p u` of tight arrows with `h ≫ p = f ≫ u`, companions
`H : Companion h`, `U : Companion u` and conjoints `F' : Conjoint f`, `P' : Conjoint p`
determine a canonical globular comparison cell

```text
commSqComparison F' H U P' s : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose).
```

It is obtained by sliding the lifted cell `H.loose ⇒ U.loose` over `(f, p)` along `F'` and `P'`,
and is uniquely characterized by its pasting with the binding cells of `F'`, `H`, `U`, and `P'`.
When companions `F : Companion f` and `P : Companion p` are also present, it agrees with the mate
under `F.adjunction F'` and `P.adjunction P'` of the canonical isomorphism
`H.loose ⊙ P.loose ≅ F.loose ⊙ U.loose`.

For a pair of commuting squares `s : CommSq h f p u` and `t : CommSq k g q v` and any loose arrow
`m : Loose a b`, this identifies the Beck–Chevalley comparison
`extend f (restrict h m k) g ⟶ restrict u (extend p m q) v` with the loose composite

```text
(commSqComparison F' H U P' s ⊙ cellId m) ⊙ commSqComparison K' G Q V' t.flip
```

conjugated by the canonical five-factor associativity isomorphism
`PseudoDoubleCategory.fiveFactorReassoc`. In particular, the Beck–Chevalley comparison is
invertible whenever the two square comparison cells are invertible.

## Main declarations

* `TauCeti.commSqComparison`: the choice-free globular comparison cell
  `F'.loose ⊙ H.loose ⟶ U.loose ⊙ P'.loose` of a commuting tight square.
* `TauCeti.commSqComparison_unique`, `TauCeti.commSqComparison_unique_of_unit`: uniqueness from
  the counit and unit-to-counit pasting equations.
* `TauCeti.commSqComparison_eq_mateEquiv`: identification with `Bicategory.mateEquiv` of the
  companion composition isomorphism.
* `TauCeti.commSqComparison_looseOp`, `TauCeti.commSqComparison_congr`,
  `TauCeti.commSqComparison_id_vert`, `TauCeti.commSqComparison_id_horiz`: compatibility with
  loose duality, change of chosen companions/conjoints, and identity squares.
* `TauCeti.Restriction.beckChevalley_ofCompanionConjoint_eq_hcomp` and
  `TauCeti.IsEquipment.beckChevalley_eq_hcomp_commSqComparison`: the loose-composite formula for
  the Beck–Chevalley comparison (choice-free and for chosen equipment data).
* `TauCeti.Restriction.isIsoCell_beckChevalley_ofCompanionConjoint` and
  `TauCeti.IsEquipment.isIsoCell_beckChevalley`: invertibility of the Beck–Chevalley comparison
  from invertibility of the two square comparisons.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738
  ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2)), Theorem 4.1 and §5.
* M. Lambert, *Quantification in double-categorical database schemas*,
  [arXiv:2608.00913v2](https://arxiv.org/abs/2608.00913v2), Discussion 5.4.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Opposite PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-! ### Square comparison cells (choice-free) -/

section CommSqComparison

variable {a' a x' x : D} {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}

private def commSqCell (H : Companion h) (U : Companion u) (s : CommSq h f p u) :
    Cell H.loose U.loose f p :=
  vcomp
    ((Restriction.ofCompanionLeft U (looseId x)).lift
      (vcomp H.counit (unitCell p) s.w (Category.id_comp p)) rfl (Category.comp_id p))
    (rightUnitor U.loose) (Category.comp_id f) (Category.comp_id p)

private theorem commSqCell_vcomp_counit (H : Companion h) (U : Companion u) (s : CommSq h f p u) :
    vcomp (commSqCell H U s) U.counit rfl (Category.comp_id p) =
      vcomp H.counit (unitCell p) s.w (Category.id_comp p) := by
  have hlift := (Restriction.ofCompanionLeft U (looseId x)).lift_vcomp
    (vcomp H.counit (unitCell p) s.w (Category.id_comp p)) rfl (Category.comp_id p)
  rw [Restriction.ofCompanionLeft_looseId_cell] at hlift
  exact (PseudoDoubleCategory.vcomp_assoc _ (rightUnitor U.loose) U.counit
    (f₂₃ := u) (g₂₃ := 𝟙 x)).trans hlift

/-- The canonical globular comparison cell `F'.loose ⊙ H.loose ⟶ U.loose ⊙ P'.loose` induced by
a commuting square `s : CommSq h f p u` (`h ≫ p = f ≫ u`), companions `H` of `h` and `U` of `u`,
and conjoints `F'` of `f` and `P'` of `p`. -/
def commSqComparison (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose) :=
  slideConjointEquiv F' P' (commSqCell H U s)

private theorem ofConjointLeft_vcomp_vcomp_ofConjointRight_counit
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p)
    (β : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose)) :
    vcomp (Extension.ofConjointLeft F' H.loose).cell
        (vcomp β (vcomp (Restriction.ofConjointRight U.loose P').cell U.counit
            (Category.id_comp u) (Category.comp_id p))
          (Category.id_comp u) (Category.id_comp p))
        rfl (Category.id_comp p) =
      vcomp ((slideConjointEquiv F' P').symm β) U.counit rfl (Category.comp_id p) := by
  have h1 :
      vcomp β (vcomp (Restriction.ofConjointRight U.loose P').cell U.counit
          (Category.id_comp u) (Category.comp_id p))
        (Category.id_comp u) (Category.id_comp p) =
      vcomp (vcomp β (Restriction.ofConjointRight U.loose P').cell
          (Category.id_comp (𝟙 x')) (Category.id_comp p))
        U.counit (Category.id_comp u) (Category.comp_id p) :=
    (PseudoDoubleCategory.vcomp_assoc β (Restriction.ofConjointRight U.loose P').cell U.counit
      (f₁₂ := 𝟙 x') (g₁₂ := p) (f₂₃ := u) (g₂₃ := p) (f₁₂₃ := u) (g₁₂₃ := p)).symm
  have h2 :
      vcomp (Extension.ofConjointLeft F' H.loose).cell
        (vcomp (vcomp β (Restriction.ofConjointRight U.loose P').cell
            (Category.id_comp (𝟙 x')) (Category.id_comp p))
          U.counit (Category.id_comp u) (Category.comp_id p))
        rfl (Category.id_comp p) =
      vcomp (vcomp (Extension.ofConjointLeft F' H.loose).cell
          (vcomp β (Restriction.ofConjointRight U.loose P').cell
            (Category.id_comp (𝟙 x')) (Category.id_comp p))
          (Category.comp_id f) (Category.id_comp p))
        U.counit rfl (Category.comp_id p) :=
    (PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointLeft F' H.loose).cell
      (vcomp β (Restriction.ofConjointRight U.loose P').cell
        (Category.id_comp (𝟙 x')) (Category.id_comp p))
      U.counit (f₁₂ := f) (g₁₂ := p) (f₂₃ := u) (g₂₃ := p) (f₁₂₃ := f ≫ u) (g₁₂₃ := p)).symm
  have h3 :
      vcomp (Extension.ofConjointLeft F' H.loose).cell
        (vcomp β (Restriction.ofConjointRight U.loose P').cell
          (Category.id_comp (𝟙 x')) (Category.id_comp p))
        (Category.comp_id f) (Category.id_comp p) =
      (slideConjointEquiv F' P').symm β :=
    (PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointLeft F' H.loose).cell β
      (Restriction.ofConjointRight U.loose P').cell
      (f₁₂ := f) (g₁₂ := 𝟙 a) (f₂₃ := 𝟙 x') (g₂₃ := p) (f₁₂₃ := f) (g₁₂₃ := p)).symm.trans
      (slideConjointEquiv_symm_apply F' P' β).symm
  exact (congrArg (vcomp (Extension.ofConjointLeft F' H.loose).cell · rfl (Category.id_comp p))
    h1).trans (h2.trans (congrArg (vcomp · U.counit rfl (Category.comp_id p)) h3))

/-- Pasting `commSqComparison` between the left conjoint extension cell of `F'` and the right
conjoint restriction cell of `P'` followed by `U.counit` yields `vcomp H.counit (unitCell p)`. -/
theorem ofConjointLeft_vcomp_commSqComparison_vcomp_counit
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p) (s : CommSq h f p u) :
    vcomp (Extension.ofConjointLeft F' H.loose).cell
        (vcomp (commSqComparison F' H U P' s)
          (vcomp (Restriction.ofConjointRight U.loose P').cell U.counit
            (Category.id_comp u) (Category.comp_id p))
          (Category.id_comp u) (Category.id_comp p))
        rfl (Category.id_comp p) =
      vcomp H.counit (unitCell p) s.w (Category.id_comp p) := by
  rw [ofConjointLeft_vcomp_vcomp_ofConjointRight_counit, commSqComparison, Equiv.symm_apply_apply,
    commSqCell_vcomp_counit]

/-- Uniqueness of `commSqComparison` from its counit pasting equation. -/
theorem commSqComparison_unique
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p) (s : CommSq h f p u)
    (β : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose))
    (hβ : vcomp (Extension.ofConjointLeft F' H.loose).cell
        (vcomp β (vcomp (Restriction.ofConjointRight U.loose P').cell U.counit
            (Category.id_comp u) (Category.comp_id p))
          (Category.id_comp u) (Category.id_comp p))
        rfl (Category.id_comp p) =
      vcomp H.counit (unitCell p) s.w (Category.id_comp p)) :
    β = commSqComparison F' H U P' s := by
  apply (slideConjointEquiv F' P').symm.injective
  rw [commSqComparison, Equiv.symm_apply_apply]
  refine IsCartesianCell.vcomp_ext U.counit rfl (Category.comp_id p) ?_
  rw [commSqCell_vcomp_counit, ← ofConjointLeft_vcomp_vcomp_ofConjointRight_counit F' H U P' β, hβ]

/-- Pasting `commSqComparison` between the unit pasting of `H` and `F'` and the counit pasting
of `P'` and `U` yields `unitCell (f ≫ u)`. -/
theorem unit_vcomp_commSqComparison_vcomp_counit
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p) (s : CommSq h f p u) :
    vcomp
        (vcomp H.unit (Extension.ofConjointLeft F' H.loose).cell
          (Category.id_comp f) (Category.comp_id h))
        (vcomp (commSqComparison F' H U P' s)
          (vcomp (Restriction.ofConjointRight U.loose P').cell U.counit
            (Category.id_comp u) (Category.comp_id p))
          (Category.id_comp u) (Category.id_comp p))
        rfl s.w =
      unitCell (f ≫ u) := by
  refine (PseudoDoubleCategory.vcomp_assoc H.unit (Extension.ofConjointLeft F' H.loose).cell _
      (f₁₂ := f) (g₁₂ := h) (f₂₃ := f ≫ u) (g₂₃ := p)
      (hg₂₃ := Category.id_comp p) (hg := s.w) (hg' := s.w)).trans ?_
  rw [ofConjointLeft_vcomp_commSqComparison_vcomp_counit,
    ← PseudoDoubleCategory.vcomp_assoc H.unit H.counit (unitCell p)
      (f₁₂ := h) (g₁₂ := h) (f₂₃ := f ≫ u) (g₂₃ := p)
      (hf₂₃ := s.w) (hg₂₃ := Category.id_comp p)
      (hf := s.w) (hg := s.w) (hf' := Category.id_comp (f ≫ u)) (hg' := s.w),
    H.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp h p s.w]

/-- Uniqueness of `commSqComparison` from its symmetric unit-to-counit pasting equation. -/
theorem commSqComparison_unique_of_unit
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p) (s : CommSq h f p u)
    (β : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose))
    (hβ : vcomp
        (vcomp H.unit (Extension.ofConjointLeft F' H.loose).cell
          (Category.id_comp f) (Category.comp_id h))
        (vcomp β (vcomp (Restriction.ofConjointRight U.loose P').cell U.counit
            (Category.id_comp u) (Category.comp_id p))
          (Category.id_comp u) (Category.id_comp p))
        rfl s.w =
      unitCell (f ≫ u)) :
    β = commSqComparison F' H U P' s := by
  refine commSqComparison_unique F' H U P' s β ?_
  refine IsOpcartesianCell.vcomp_ext H.unit (Category.id_comp (f ≫ u)) s.w ?_
  have h1 := PseudoDoubleCategory.vcomp_assoc H.unit (Extension.ofConjointLeft F' H.loose).cell
    (vcomp β (vcomp (Restriction.ofConjointRight U.loose P').cell U.counit
      (Category.id_comp u) (Category.comp_id p)) (Category.id_comp u) (Category.id_comp p))
    (f₁₂ := f) (g₁₂ := h) (f₂₃ := f ≫ u) (g₂₃ := p) (f₁₂₃ := f ≫ u) (g₁₂₃ := f ≫ u)
    (hg₂₃ := Category.id_comp p) (hg := s.w) (hg' := s.w)
  have hunit : vcomp H.unit (vcomp H.counit (unitCell p) s.w (Category.id_comp p))
      (Category.id_comp (f ≫ u)) s.w = unitCell (f ≫ u) := by
    rw [← PseudoDoubleCategory.vcomp_assoc H.unit H.counit (unitCell p)
        (f₁₂ := h) (g₁₂ := h) (f₂₃ := f ≫ u) (g₂₃ := p)
        (hf₂₃ := s.w) (hg₂₃ := Category.id_comp p)
        (hf := s.w) (hg := s.w) (hf' := Category.id_comp (f ≫ u)) (hg' := s.w),
      H.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp h p s.w]
  exact h1.symm.trans (hβ.trans hunit.symm)

/-- Any cell `α : Cell H.loose U.loose f p` satisfying `vcomp α U.counit = vcomp H.counit
(unitCell p)` slides under `slideConjointEquiv` to `commSqComparison`. -/
theorem slideConjointEquiv_eq_commSqComparison_of_counit
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p) (s : CommSq h f p u)
    (α : Cell H.loose U.loose f p)
    (hα : vcomp α U.counit rfl (Category.comp_id p) =
      vcomp H.counit (unitCell p) s.w (Category.id_comp p)) :
    slideConjointEquiv F' P' α = commSqComparison F' H U P' s := by
  refine commSqComparison_unique F' H U P' s _ ?_
  rw [ofConjointLeft_vcomp_vcomp_ofConjointRight_counit, Equiv.symm_apply_apply]
  exact hα

/-- Loose duality sends `commSqComparison` of `s` to `commSqComparison` of the dual square. -/
theorem commSqComparison_looseOp
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p) (s : CommSq h f p u) :
    LooseOp.Cell.lop (commSqComparison F' H U P' s) =
      commSqComparison
        ((Conjoint.looseOpEquivCompanion h).symm H)
        ((Companion.looseOpEquivConjoint f).symm F')
        ((Companion.looseOpEquivConjoint p).symm P')
        ((Conjoint.looseOpEquivCompanion u).symm U)
        (show CommSq (LooseOp.lopHom f) (LooseOp.lopHom h) (LooseOp.lopHom u) (LooseOp.lopHom p)
          from ⟨LooseOp.hom_ext
            (by simpa only [LooseOp.hom_comp, LooseOp.hom_lopHom] using s.w.symm)⟩) := by
  refine commSqComparison_unique_of_unit (D := LooseOp D)
    ((Conjoint.looseOpEquivCompanion h).symm H)
    ((Companion.looseOpEquivConjoint f).symm F')
    ((Companion.looseOpEquivConjoint p).symm P')
    ((Conjoint.looseOpEquivCompanion u).symm U)
    (show CommSq (LooseOp.lopHom f) (LooseOp.lopHom h) (LooseOp.lopHom u) (LooseOp.lopHom p)
      from ⟨LooseOp.hom_ext
        (by simpa only [LooseOp.hom_comp, LooseOp.hom_lopHom] using s.w.symm)⟩)
    (LooseOp.Cell.lop (commSqComparison F' H U P' s)) ?_
  have hD :
      vcomp (vcomp F'.unit (Extension.ofCompanionRight F'.loose H).cell
          (Category.comp_id f) (Category.id_comp h))
        (vcomp (commSqComparison F' H U P' s)
          (vcomp (Restriction.ofCompanionLeft U P'.loose).cell P'.counit
            (Category.comp_id u) (Category.id_comp p))
          (Category.id_comp u) (Category.id_comp p))
        s.w.symm rfl =
      unitCell (h ≫ p) := by
    apply (Cell.cast_inj s.w s.w).mp
    rw [PseudoDoubleCategory.cast_vcomp, PseudoDoubleCategory.cast_unitCell]
    exact (congrArg₂ (fun x y ↦ vcomp x (vcomp (commSqComparison F' H U P' s) y
        (Category.id_comp u) (Category.id_comp p)) rfl s.w)
      (Extension.conjoint_unit_vcomp_ofCompanionRight_cell F' H)
      (Restriction.ofCompanionLeft_cell_vcomp_conjoint_counit U P')).trans
      (unit_vcomp_commSqComparison_vcomp_counit F' H U P' s)
  exact LooseOp.Cell.ext hD

/-- Pasting `commSqComparison` between the left conjoint extension cell of `F'` and the left
companion restriction cell of `U` on `P'.loose` gives `vcomp H.counit P'.unit`. -/
theorem ofConjointLeft_vcomp_commSqComparison_vcomp_ofCompanionLeft
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p) (s : CommSq h f p u) :
    vcomp (Extension.ofConjointLeft F' H.loose).cell
        (vcomp (commSqComparison F' H U P' s) (Restriction.ofCompanionLeft U P'.loose).cell
          (Category.id_comp u) (Category.id_comp (𝟙 a)))
        s.w.symm (Category.id_comp (𝟙 a)) =
      vcomp H.counit P'.unit rfl (Category.comp_id (𝟙 a)) := by
  refine IsCartesianCell.vcomp_ext P'.counit
    (by rw [Category.comp_id, s.w] : (h ≫ p) ≫ 𝟙 x = f ≫ u) (Category.id_comp p) ?_
  have h1 := PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointLeft F' H.loose).cell
    (vcomp (commSqComparison F' H U P' s) (Restriction.ofCompanionLeft U P'.loose).cell
      (Category.id_comp u) (Category.id_comp (𝟙 a)))
    P'.counit (f₁₂ := h ≫ p) (g₁₂ := 𝟙 a) (f₂₃ := u) (g₂₃ := p)
    (f₁₂₃ := f ≫ u) (g₁₂₃ := p)
    (hf₁₂ := s.w.symm) (hf := by rw [Category.comp_id, s.w]) (hf' := rfl)
  have h2 := PseudoDoubleCategory.vcomp_assoc (commSqComparison F' H U P' s)
    (Restriction.ofCompanionLeft U P'.loose).cell P'.counit
    (f₁₂ := u) (g₁₂ := 𝟙 a) (f₂₃ := u) (g₂₃ := p) (f₁₂₃ := u) (g₁₂₃ := p)
  refine h1.trans ?_
  refine (congrArg (fun z : Cell (F'.loose ⊙ H.loose) (looseId x) u p ↦
      vcomp (Extension.ofConjointLeft F' H.loose).cell z rfl (Category.id_comp p)) h2).trans ?_
  refine ((congrArg (fun z : Cell (U.loose ⊙ P'.loose) (looseId x) u p ↦
      vcomp (Extension.ofConjointLeft F' H.loose).cell
        (vcomp (commSqComparison F' H U P' s) z (Category.id_comp u) (Category.id_comp p))
        rfl (Category.id_comp p))
    (Restriction.ofCompanionLeft_cell_vcomp_conjoint_counit U P')).trans
    (ofConjointLeft_vcomp_commSqComparison_vcomp_counit F' H U P' s)).trans ?_
  have hunit := PseudoDoubleCategory.vcomp_assoc H.counit P'.unit P'.counit
    (f₁₂ := h ≫ p) (g₁₂ := 𝟙 a) (f₂₃ := p) (g₂₃ := p) (f₁₂₃ := f ≫ u) (g₁₂₃ := p)
    (hf₁₂ := rfl) (hg₁₂ := Category.comp_id (𝟙 a))
    (hf₂₃ := Category.comp_id p) (hg₂₃ := Category.id_comp p)
    (hf := by rw [Category.comp_id, s.w]) (hg := Category.id_comp p)
    (hf' := s.w) (hg' := Category.id_comp p)
  rw [P'.unit_vcomp_counit] at hunit
  exact hunit.symm

/-- Dual pasting of `commSqComparison` of a flipped square between the right companion extension
cell of `G` and the right conjoint restriction cell of `V'` on `Q.loose`. -/
theorem ofCompanionRight_vcomp_commSqComparison_vcomp_ofConjointRight
    {b' b y' y : D} {k : b' ⟶ b} {g : b' ⟶ y'} {q : b ⟶ y} {v : y' ⟶ y}
    (K' : Conjoint k) (G : Companion g) (Q : Companion q) (V' : Conjoint v) (t : CommSq k g q v) :
    vcomp (Extension.ofCompanionRight K'.loose G).cell
        (vcomp (commSqComparison K' G Q V' t.flip) (Restriction.ofConjointRight Q.loose V').cell
          (Category.id_comp (𝟙 b)) (Category.id_comp v))
        (Category.id_comp (𝟙 b)) t.w.symm =
      vcomp K'.counit Q.unit (Category.comp_id (𝟙 b)) rfl := by
  have h0 := congrArg LooseOp.Cell.unlop
    (ofConjointLeft_vcomp_commSqComparison_vcomp_ofCompanionLeft
      ((Conjoint.looseOpEquivCompanion g).symm G)
      ((Companion.looseOpEquivConjoint k).symm K')
      ((Companion.looseOpEquivConjoint v).symm V')
      ((Conjoint.looseOpEquivCompanion q).symm Q)
      (show CommSq (LooseOp.lopHom k) (LooseOp.lopHom g) (LooseOp.lopHom q) (LooseOp.lopHom v)
        from ⟨LooseOp.hom_ext
          (by simpa only [LooseOp.hom_comp, LooseOp.hom_lopHom] using t.w)⟩))
  rw [← commSqComparison_looseOp K' G Q V' t.flip] at h0
  simp only [LooseOp.unlop_vcomp, Conjoint.looseOpEquivCompanion_symm_unit,
    Companion.looseOpEquivConjoint_symm_counit] at h0
  exact h0

/-- When `f` and `p` also carry companions `F` and `P`, `commSqComparison` equals the mate of
the canonical companion-composition isomorphism `((H.comp P).cast s.w).uniqueUpToIso (F.comp U)`
under `F.adjunction F'` and `P.adjunction P'`. -/
theorem commSqComparison_eq_mateEquiv
    (F : Companion f) (F' : Conjoint f) (H : Companion h) (U : Companion u)
    (P : Companion p) (P' : Conjoint p) (s : CommSq h f p u) :
    commSqComparison F' H U P' s =
      Bicategory.mateEquiv (F.adjunction F') (P.adjunction P')
        (((H.comp P).cast s.w).uniqueUpToIso (F.comp U)).hom := by
  rw [← slideConjointEquiv_eq_commSqComparison_of_counit F' H U P' s (commSqCell H U s)
      (commSqCell_vcomp_counit H U s),
    slideConjointEquiv_eq_mateEquiv F F' P P' (commSqCell H U s),
    slideCompanionEquiv_eq_uniqueUpToIso_of_counit H U F P s.w (commSqCell H U s)
      (commSqCell_vcomp_counit H U s)]

private theorem ofConjointLeft_vcomp_hcomp_uniqueUpToIso
    (F₁' F₂' : Conjoint f) (H₁ H₂ : Companion h) :
    vcomp (Extension.ofConjointLeft F₂' H₂.loose).cell
        (hcomp (F₂'.uniqueUpToIso F₁').hom (H₂.uniqueUpToIso H₁).hom)
        (Category.comp_id f) (Category.comp_id (𝟙 a)) =
      vcomp (H₂.uniqueUpToIso H₁).hom (Extension.ofConjointLeft F₁' H₁.loose).cell
        (Category.id_comp f) (Category.id_comp (𝟙 a)) := by
  have hsplit : hcomp (F₂'.uniqueUpToIso F₁').hom (H₂.uniqueUpToIso H₁).hom =
      vcomp (hcomp (cellId F₂'.loose) (H₂.uniqueUpToIso H₁).hom)
        (hcomp (F₂'.uniqueUpToIso F₁').hom (cellId H₁.loose))
        (Category.id_comp (Iso.refl x').hom) (Category.id_comp (Iso.refl a).hom) := by
    rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp (Iso.refl x').hom)
        (hg := Category.id_comp (Iso.refl a').hom) (hh := Category.id_comp (Iso.refl a).hom),
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]
  have hF :
      vcomp (Extension.ofConjointLeft F₂' H₁.loose).cell
        (hcomp (F₂'.uniqueUpToIso F₁').hom (cellId H₁.loose))
        (Category.comp_id f) (Category.comp_id (𝟙 a)) =
      (Extension.ofConjointLeft F₁' H₁.loose).cell :=
    (PseudoDoubleCategory.vcomp_assoc (leftUnitorInv H₁.loose)
      (hcomp F₂'.unit (cellId H₁.loose))
      (hcomp (F₂'.uniqueUpToIso F₁').hom (cellId H₁.loose))
      (f₁₂ := f) (g₁₂ := 𝟙 a) (f₂₃ := f) (g₂₃ := 𝟙 a) (f₁₂₃ := f) (g₁₂₃ := 𝟙 a)).trans
      (congrArg (vcomp (leftUnitorInv H₁.loose) · (Category.id_comp f) (Category.id_comp (𝟙 a)))
        ((PseudoDoubleCategory.interchange F₂'.unit (F₂'.uniqueUpToIso F₁').hom
          (cellId H₁.loose) (cellId H₁.loose)
          (Category.comp_id f) (Category.comp_id (𝟙 a')) (Category.comp_id (𝟙 a))).symm.trans
          (congrArg₂ hcomp (Conjoint.unit_vcomp_uniqueUpToIso_hom F₂' F₁')
            (PseudoDoubleCategory.vcomp_id (cellId H₁.loose)))))
  exact (congrArg (vcomp (Extension.ofConjointLeft F₂' H₂.loose).cell ·
        (Category.comp_id f) (Category.comp_id (𝟙 a))) hsplit).trans
    ((PseudoDoubleCategory.vcomp_assoc (Extension.ofConjointLeft F₂' H₂.loose).cell
        (hcomp (cellId F₂'.loose) (H₂.uniqueUpToIso H₁).hom)
        (hcomp (F₂'.uniqueUpToIso F₁').hom (cellId H₁.loose))
        (f₁₂ := f) (g₁₂ := 𝟙 a) (f₂₃ := 𝟙 x') (g₂₃ := 𝟙 a) (f₁₂₃ := f) (g₁₂₃ := 𝟙 a)).symm.trans
    ((congrArg (vcomp · (hcomp (F₂'.uniqueUpToIso F₁').hom (cellId H₁.loose))
        (Category.comp_id f) (Category.comp_id (𝟙 a)))
        (Extension.ofConjointLeft_cell_vcomp_hcomp F₂' (H₂.uniqueUpToIso H₁).hom)).trans
    ((PseudoDoubleCategory.vcomp_assoc (H₂.uniqueUpToIso H₁).hom
        (Extension.ofConjointLeft F₂' H₁.loose).cell
        (hcomp (F₂'.uniqueUpToIso F₁').hom (cellId H₁.loose))
        (f₁₂ := f) (g₁₂ := 𝟙 a) (f₂₃ := f) (g₂₃ := 𝟙 a) (f₁₂₃ := f) (g₁₂₃ := 𝟙 a)).trans
    (congrArg (vcomp (H₂.uniqueUpToIso H₁).hom · (Category.id_comp f) (Category.id_comp (𝟙 a)))
      hF))))

private theorem unit_vcomp_ofConjointLeft_vcomp_uniqueUpToIso
    (F₁' F₂' : Conjoint f) (H₁ H₂ : Companion h) :
    vcomp (vcomp H₂.unit (Extension.ofConjointLeft F₂' H₂.loose).cell
        (Category.id_comp f) (Category.comp_id h))
      (hcomp (F₂'.uniqueUpToIso F₁').hom (H₂.uniqueUpToIso H₁).hom)
      (Category.comp_id f) (Category.comp_id h) =
    vcomp H₁.unit (Extension.ofConjointLeft F₁' H₁.loose).cell
      (Category.id_comp f) (Category.comp_id h) :=
  (PseudoDoubleCategory.vcomp_assoc H₂.unit (Extension.ofConjointLeft F₂' H₂.loose).cell
      (hcomp (F₂'.uniqueUpToIso F₁').hom (H₂.uniqueUpToIso H₁).hom)
      (f₁₂ := f) (g₁₂ := h) (f₂₃ := f) (g₂₃ := 𝟙 a) (f₁₂₃ := f) (g₁₂₃ := h)).trans
    ((congrArg (vcomp H₂.unit · (Category.id_comp f) (Category.comp_id h))
        (ofConjointLeft_vcomp_hcomp_uniqueUpToIso F₁' F₂' H₁ H₂)).trans
    ((PseudoDoubleCategory.vcomp_assoc H₂.unit (H₂.uniqueUpToIso H₁).hom
        (Extension.ofConjointLeft F₁' H₁.loose).cell
        (f₁₂ := 𝟙 a') (g₁₂ := h) (f₂₃ := f) (g₂₃ := 𝟙 a) (f₁₂₃ := f) (g₁₂₃ := h)).symm.trans
    (congrArg (vcomp · (Extension.ofConjointLeft F₁' H₁.loose).cell
        (Category.id_comp f) (Category.comp_id h))
      (Companion.unit_vcomp_uniqueUpToIso_hom H₂ H₁))))

private theorem hcomp_uniqueUpToIso_vcomp_ofConjointRight
    (U₁ U₂ : Companion u) (P₁' P₂' : Conjoint p) :
    vcomp (hcomp (U₁.uniqueUpToIso U₂).hom (P₁'.uniqueUpToIso P₂').hom)
        (Restriction.ofConjointRight U₂.loose P₂').cell
        (Category.id_comp (𝟙 x')) (Category.id_comp p) =
      vcomp (Restriction.ofConjointRight U₁.loose P₁').cell (U₁.uniqueUpToIso U₂).hom
        (Category.comp_id (𝟙 x')) (Category.comp_id p) := by
  have hsplit : hcomp (U₁.uniqueUpToIso U₂).hom (P₁'.uniqueUpToIso P₂').hom =
      vcomp (hcomp (cellId U₁.loose) (P₁'.uniqueUpToIso P₂').hom)
        (hcomp (U₁.uniqueUpToIso U₂).hom (cellId P₂'.loose))
        (Category.id_comp (Iso.refl x').hom) (Category.id_comp (Iso.refl a).hom) := by
    rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp (Iso.refl x').hom)
        (hg := Category.id_comp (Iso.refl x).hom) (hh := Category.id_comp (Iso.refl a).hom),
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]
  have hleft := Restriction.hcomp_vcomp_ofConjointRight_cell (U₁.uniqueUpToIso U₂).hom P₂'
  have hright :
      vcomp (hcomp (cellId U₁.loose) (P₁'.uniqueUpToIso P₂').hom)
        (Restriction.ofConjointRight U₁.loose P₂').cell
        (Category.id_comp (𝟙 x')) (Category.id_comp p) =
      (Restriction.ofConjointRight U₁.loose P₁').cell := by
    rw [Restriction.ofConjointRight_cell, Restriction.ofConjointRight_cell,
      ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (cellId U₁.loose) P₂'.counit)
        (rightUnitor U₁.loose) (f₁₂ := 𝟙 x') (g₁₂ := p) (f₂₃ := 𝟙 x') (g₂₃ := p),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 x'))
        (hg := Category.id_comp (𝟙 x)) (hh := Category.id_comp p),
      PseudoDoubleCategory.id_vcomp, Conjoint.uniqueUpToIso_hom_vcomp_counit]
  exact (congrArg (vcomp · (Restriction.ofConjointRight U₂.loose P₂').cell
        (Category.id_comp (𝟙 x')) (Category.id_comp p)) hsplit).trans
    ((PseudoDoubleCategory.vcomp_assoc
        (hcomp (cellId U₁.loose) (P₁'.uniqueUpToIso P₂').hom)
        (hcomp (U₁.uniqueUpToIso U₂).hom (cellId P₂'.loose))
        (Restriction.ofConjointRight U₂.loose P₂').cell
        (f₁₂ := 𝟙 x') (g₁₂ := 𝟙 a) (f₂₃ := 𝟙 x') (g₂₃ := p) (f₁₂₃ := 𝟙 x') (g₁₂₃ := p)).trans
    ((congrArg (vcomp (hcomp (cellId U₁.loose) (P₁'.uniqueUpToIso P₂').hom) ·
        (Category.id_comp (𝟙 x')) (Category.id_comp p)) hleft).trans
    ((PseudoDoubleCategory.vcomp_assoc
        (hcomp (cellId U₁.loose) (P₁'.uniqueUpToIso P₂').hom)
        (Restriction.ofConjointRight U₁.loose P₂').cell (U₁.uniqueUpToIso U₂).hom
        (f₁₂ := 𝟙 x') (g₁₂ := p) (f₂₃ := 𝟙 x') (g₂₃ := p) (f₁₂₃ := 𝟙 x') (g₁₂₃ := p)).symm.trans
    (congrArg (vcomp · (U₁.uniqueUpToIso U₂).hom
        (Category.comp_id (𝟙 x')) (Category.comp_id p)) hright))))

private theorem uniqueUpToIso_vcomp_ofConjointRight_vcomp_counit
    (U₁ U₂ : Companion u) (P₁' P₂' : Conjoint p) :
    vcomp (hcomp (U₁.uniqueUpToIso U₂).hom (P₁'.uniqueUpToIso P₂').hom)
      (vcomp (Restriction.ofConjointRight U₂.loose P₂').cell U₂.counit
        (Category.id_comp u) (Category.comp_id p))
      (Category.id_comp u) (Category.id_comp p) =
    vcomp (Restriction.ofConjointRight U₁.loose P₁').cell U₁.counit
      (Category.id_comp u) (Category.comp_id p) :=
  (PseudoDoubleCategory.vcomp_assoc
      (hcomp (U₁.uniqueUpToIso U₂).hom (P₁'.uniqueUpToIso P₂').hom)
      (Restriction.ofConjointRight U₂.loose P₂').cell U₂.counit
      (f₁₂ := 𝟙 x') (g₁₂ := p) (f₂₃ := u) (g₂₃ := p) (f₁₂₃ := u) (g₁₂₃ := p)).symm.trans
    ((congrArg (vcomp · U₂.counit (Category.id_comp u) (Category.comp_id p))
        (hcomp_uniqueUpToIso_vcomp_ofConjointRight U₁ U₂ P₁' P₂')).trans
    ((PseudoDoubleCategory.vcomp_assoc (Restriction.ofConjointRight U₁.loose P₁').cell
        (U₁.uniqueUpToIso U₂).hom U₂.counit
        (f₁₂ := 𝟙 x') (g₁₂ := p) (f₂₃ := u) (g₂₃ := 𝟙 x) (f₁₂₃ := u) (g₁₂₃ := p)).trans
    (congrArg (vcomp (Restriction.ofConjointRight U₁.loose P₁').cell ·
        (Category.id_comp u) (Category.comp_id p))
      (Companion.uniqueUpToIso_hom_vcomp_counit U₁ U₂))))

/-- Changing the chosen companions and conjoints conjugates `commSqComparison` by their canonical
comparison isomorphisms. -/
theorem commSqComparison_congr
    (F₁' F₂' : Conjoint f) (H₁ H₂ : Companion h) (U₁ U₂ : Companion u) (P₁' P₂' : Conjoint p)
    (s : CommSq h f p u) :
    commSqComparison F₂' H₂ U₂ P₂' s =
      Globular.comp (hcomp (F₂'.uniqueUpToIso F₁').hom (H₂.uniqueUpToIso H₁).hom)
        (Globular.comp (commSqComparison F₁' H₁ U₁ P₁' s)
          (hcomp (U₁.uniqueUpToIso U₂).hom (P₁'.uniqueUpToIso P₂').hom)) := by
  refine (commSqComparison_unique_of_unit F₂' H₂ U₂ P₂' s _ ?_).symm
  rw [Globular.comp_def, Globular.comp_def]
  let φ := hcomp (F₂'.uniqueUpToIso F₁').hom (H₂.uniqueUpToIso H₁).hom
  let ψ := hcomp (U₁.uniqueUpToIso U₂).hom (P₁'.uniqueUpToIso P₂').hom
  let C₁ := commSqComparison F₁' H₁ U₁ P₁' s
  let E₂ := vcomp H₂.unit (Extension.ofConjointLeft F₂' H₂.loose).cell
    (Category.id_comp f) (Category.comp_id h)
  let R₁ := vcomp (Restriction.ofConjointRight U₁.loose P₁').cell U₁.counit
    (Category.id_comp u) (Category.comp_id p)
  let R₂ := vcomp (Restriction.ofConjointRight U₂.loose P₂').cell U₂.counit
    (Category.id_comp u) (Category.comp_id p)
  have hR : vcomp (vcomp C₁ ψ (Category.comp_id _) (Category.comp_id _)) R₂
      (Category.id_comp u) (Category.id_comp p) =
      vcomp C₁ R₁ (Category.id_comp u) (Category.id_comp p) :=
    (PseudoDoubleCategory.vcomp_assoc C₁ ψ R₂
      (f₁₂ := 𝟙 x') (g₁₂ := 𝟙 a) (f₂₃ := u) (g₂₃ := p) (f₁₂₃ := u) (g₁₂₃ := p)).trans
      (congrArg (vcomp C₁ · (Category.id_comp u) (Category.id_comp p))
        (uniqueUpToIso_vcomp_ofConjointRight_vcomp_counit U₁ U₂ P₁' P₂'))
  have hφ : vcomp (vcomp φ (vcomp C₁ ψ (Category.comp_id _) (Category.comp_id _))
        (Category.comp_id _) (Category.comp_id _)) R₂ (Category.id_comp u) (Category.id_comp p) =
      vcomp φ (vcomp C₁ R₁ (Category.id_comp u) (Category.id_comp p))
        (Category.id_comp u) (Category.id_comp p) :=
    (PseudoDoubleCategory.vcomp_assoc φ (vcomp C₁ ψ (Category.comp_id _) (Category.comp_id _)) R₂
      (f₁₂ := 𝟙 x') (g₁₂ := 𝟙 a) (f₂₃ := u) (g₂₃ := p) (f₁₂₃ := u) (g₁₂₃ := p)).trans
      (congrArg (vcomp φ · (Category.id_comp u) (Category.id_comp p)) hR)
  exact (congrArg (vcomp E₂ · rfl s.w) hφ).trans
    ((PseudoDoubleCategory.vcomp_assoc E₂ φ (vcomp C₁ R₁ (Category.id_comp u) (Category.id_comp p))
      (f₁₂ := f) (g₁₂ := h) (f₂₃ := u) (g₂₃ := p) (f₁₂₃ := f ≫ u) (g₁₂₃ := f ≫ u)
      (hg₂₃ := Category.id_comp p) (hg := s.w) (hg' := s.w)).symm.trans
    ((congrArg (vcomp · (vcomp C₁ R₁ (Category.id_comp u) (Category.id_comp p)) rfl s.w)
      (unit_vcomp_ofConjointLeft_vcomp_uniqueUpToIso F₁' F₂' H₁ H₂)).trans
    (unit_vcomp_commSqComparison_vcomp_counit F₁' H₁ U₁ P₁' s)))

/-- On a square whose horizontal sides are identities, `commSqComparison` reduces to the unitor
comparison `leftUnitor H.loose` followed by `rightUnitorInv H.loose`. -/
theorem commSqComparison_id_vert (H : Companion h) :
    commSqComparison (Conjoint.id a') H H (Conjoint.id a) ⟨by simp⟩ =
      Globular.comp (leftUnitor H.loose) (rightUnitorInv H.loose) := by
  have hα : vcomp (cellId H.loose) H.counit rfl (Category.comp_id (𝟙 a)) =
      vcomp H.counit (unitCell (𝟙 a)) (by simp) (Category.id_comp (𝟙 a)) := by
    apply (Cell.cast_inj (Category.id_comp h) rfl).mp
    simp only [PseudoDoubleCategory.cast_vcomp, PseudoDoubleCategory.unitCell_id,
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]
  refine (slideConjointEquiv_eq_commSqComparison_of_counit _ _ _ _ _ (cellId H.loose) hα).symm.trans
    ?_
  refine (slideConjointEquiv_id_globular (cellId H.loose)).trans ?_
  rw [← Globular.id_def, Globular.id_comp]

/-- On a square whose vertical sides are identities, `commSqComparison` reduces to the unitor
comparison `rightUnitor F'.loose` followed by `leftUnitorInv F'.loose`. -/
theorem commSqComparison_id_horiz (F' : Conjoint f) :
    commSqComparison F' (Companion.id a') (Companion.id x') F' ⟨by simp⟩ =
      Globular.comp (rightUnitor F'.loose) (leftUnitorInv F'.loose) := by
  have hα : vcomp (unitCell f) (Companion.id x').counit rfl (Category.comp_id f) =
      vcomp (Companion.id a').counit (unitCell f) (by simp) (Category.id_comp f) := by
    dsimp only [Companion.id]
    apply (Cell.cast_inj (Category.comp_id f) rfl).mp
    rw [PseudoDoubleCategory.cast_vcomp, PseudoDoubleCategory.vcomp_id,
      PseudoDoubleCategory.cast_vcomp, PseudoDoubleCategory.id_vcomp]
  refine (slideConjointEquiv_eq_commSqComparison_of_counit F'
      (Companion.id a') (Companion.id x') F' _ (unitCell f) hα).symm.trans ?_
  exact (slideConjointEquiv_unitCell F' F').trans (by
    rw [Conjoint.uniqueUpToIso_self, CellIso.refl_hom, ← Globular.id_def, Globular.id_comp])

end CommSqComparison

/-! ### Five-factor restriction and extension pasting -/

section FiveFactorPasting

/-- Pulling `(fiveFactorReassoc ...).inv` before a two-sided restriction cell on
`(P'.loose ⊙ m) ⊙ Q.loose` splits it into the three-fold loose composite of the left companion
restriction, `cellId m`, and the right conjoint restriction. -/
theorem fiveFactorReassoc_inv_vcomp_ofCompanionConjoint_cell
    {a b c d x' y' : D} {u : x' ⟶ c} {p : a ⟶ c} {q : b ⟶ d} {v : y' ⟶ d}
    (U : Companion u) (P' : Conjoint p) (m : Loose a b) (Q : Companion q) (V' : Conjoint v) :
    vcomp (fiveFactorReassoc U.loose P'.loose m Q.loose V'.loose).inv
        (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V').cell
        (Category.id_comp u) (Category.id_comp v) =
      hcomp (hcomp (Restriction.ofCompanionLeft U P'.loose).cell (cellId m))
        (Restriction.ofConjointRight Q.loose V').cell := by
  let α := ((associatorIso U.loose (P'.loose ⊙ m) Q.loose).symm.hcomp
      (CellIso.refl V'.loose)).trans
    (associatorIso (U.loose ⊙ (P'.loose ⊙ m)) Q.loose V'.loose)
    (Iso.refl_trans _) (Iso.refl_trans _)
  have hα_hom : α.hom =
      vcomp (hcomp (associatorInv U.loose (P'.loose ⊙ m) Q.loose) (cellId V'.loose))
        (associator (U.loose ⊙ (P'.loose ⊙ m)) Q.loose V'.loose)
        (Category.id_comp _) (Category.id_comp _) := by
    simp [α]
  have hα_inv : α.inv =
      vcomp (associatorInv (U.loose ⊙ (P'.loose ⊙ m)) Q.loose V'.loose)
        (hcomp (associator U.loose (P'.loose ⊙ m) Q.loose) (cellId V'.loose))
        (Category.id_comp _) (Category.id_comp _) := by
    simp [α]
  have hsplit :
      vcomp α.inv (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V').cell
          (Category.id_comp u) (Category.id_comp v) =
        hcomp (Restriction.ofCompanionLeft U (P'.loose ⊙ m)).cell
          (Restriction.ofConjointRight Q.loose V').cell := by
    refine (α.inv_vcomp_eq_iff _ _ (hf := Category.id_comp u) (hg := Category.id_comp v)
      (hf' := Category.id_comp u) (hg' := Category.id_comp v)).mpr ?_
    rw [hα_hom]
    exact (Restriction.hcomp_ofCompanionLeft_ofConjointRight_cell U (P'.loose ⊙ m) Q.loose V').symm
  rw [fiveFactorReassoc_inv, ← hα_inv]
  refine (PseudoDoubleCategory.vcomp_assoc (hcomp (associator U.loose P'.loose m)
      (cellId (Q.loose ⊙ V'.loose))) α.inv
      (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V').cell
      (f₁₂ := 𝟙 x') (g₁₂ := 𝟙 y') (f₂₃ := u) (g₂₃ := v)).trans ?_
  rw [hsplit]
  exact (PseudoDoubleCategory.interchange (associator U.loose P'.loose m)
      (Restriction.ofCompanionLeft U (P'.loose ⊙ m)).cell
      (cellId (Q.loose ⊙ V'.loose)) (Restriction.ofConjointRight Q.loose V').cell
      (Category.id_comp u) (Category.id_comp (𝟙 b)) (Category.id_comp v)).symm.trans
    (congrArg₂ hcomp
      (Restriction.associator_vcomp_ofCompanionLeft U P'.loose m)
      (PseudoDoubleCategory.id_vcomp (Restriction.ofConjointRight Q.loose V').cell))

/-- Pulling `(fiveFactorReassoc ...).hom` after a two-sided extension cell on
`(H.loose ⊙ m) ⊙ K'.loose` splits it into the three-fold loose composite of the left conjoint
extension, `cellId m`, and the right companion extension. -/
theorem ofConjointCompanion_cell_vcomp_fiveFactorReassoc_hom
    {a' b' a b x' y' : D} {f : a' ⟶ x'} {h : a' ⟶ a} {k : b' ⟶ b} {g : b' ⟶ y'}
    (F' : Conjoint f) (H : Companion h) (m : Loose a b) (K' : Conjoint k) (G : Companion g) :
    vcomp (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G).cell
        (fiveFactorReassoc F'.loose H.loose m K'.loose G.loose).hom
        (Category.comp_id f) (Category.comp_id g) =
      hcomp (hcomp (Extension.ofConjointLeft F' H.loose).cell (cellId m))
        (Extension.ofCompanionRight K'.loose G).cell := by
  have h0 := congrArg TightOp.Cell.unop
    (fiveFactorReassoc_inv_vcomp_ofCompanionConjoint_cell
      ((Companion.tightOpEquivConjoint f).symm F')
      ((Conjoint.tightOpEquivCompanion h).symm H)
      (TightOp.opLoose m)
      ((Companion.tightOpEquivConjoint k).symm K')
      ((Conjoint.tightOpEquivCompanion g).symm G))
  rw [fiveFactorReassoc_inv] at h0
  simp only [TightOp.unop_hcomp, TightOp.unop_cellId] at h0
  rw [fiveFactorReassoc_hom]
  exact h0

end FiveFactorPasting

/-! ### Beck–Chevalley comparison as a loose composite -/

section BeckChevalleyLooseComposite

variable {a' b' a b x' y' x y : D}
  {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
  {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}

private theorem restrictCell_vcomp_extendCell_eq
    (H : Companion h) (K' : Conjoint k) (P' : Conjoint p) (Q : Companion q) (m : Loose a b) :
    vcomp (Restriction.ofCompanionConjoint H m K').cell
        (Extension.ofConjointCompanion P' m Q).cell rfl rfl =
      vcomp (hcomp (hcomp H.counit (cellId m)) K'.counit)
        (hcomp (hcomp P'.unit (cellId m)) Q.unit) rfl rfl := by
  rw [Restriction.ofCompanionConjoint_cell_eq, Extension.ofConjointCompanion_cell_eq]
  have h1 := PseudoDoubleCategory.vcomp_assoc
    (vcomp (hcomp (hcomp H.counit (cellId m)) K'.counit) (rightUnitor (looseId a ⊙ m))
      (Category.comp_id h) (Category.comp_id k))
    (leftUnitor m)
    (vcomp (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (hcomp (hcomp P'.unit (cellId m)) Q.unit) (Category.id_comp p) (Category.id_comp q))
    (f₁₂ := h) (g₁₂ := k) (f₂₃ := p) (g₂₃ := q)
  refine h1.trans ?_
  rw [← PseudoDoubleCategory.vcomp_assoc (leftUnitor m)
      (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b))) _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitor m) (leftUnitorInv m)
      (rightUnitorInv (looseId a ⊙ m)) (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.leftUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp H.counit (cellId m)) K'.counit)
      (rightUnitor (looseId a ⊙ m)) _ (f₁₂ := h) (g₁₂ := k) (f₂₃ := p) (g₂₃ := q),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitor (looseId a ⊙ m))
      (rightUnitorInv (looseId a ⊙ m)) _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.rightUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp]

private theorem vcomp_fiveFactor_reassoc_aux
    {m₀ : Loose a' b'} {m₁ m₂ m₃ n₀ : Loose x' y'} {n₁ : Loose x y}
    (E' : Cell m₀ m₁ f g) (ρ₁ : Globular m₁ m₂) (M : Globular m₂ m₃)
    (ρ₂ : Globular m₃ n₀) (R' : Cell n₀ n₁ u v)
    (hf : f ≫ u = h ≫ p) (hg : g ≫ v = k ≫ q) :
    vcomp E' (vcomp (vcomp ρ₁ (vcomp M ρ₂ (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _)) R'
        (Category.id_comp u) (Category.id_comp v)) hf hg =
    vcomp (vcomp E' ρ₁ (Category.comp_id f) (Category.comp_id g))
      (vcomp M (vcomp ρ₂ R' (Category.id_comp u) (Category.id_comp v))
        (Category.id_comp u) (Category.id_comp v)) hf hg :=
  (congrArg (vcomp E' · hf hg)
    ((PseudoDoubleCategory.vcomp_assoc ρ₁ (vcomp M ρ₂ (Category.comp_id _) (Category.comp_id _))
        R' (f₁₂ := 𝟙 x') (g₁₂ := 𝟙 y') (f₂₃ := u) (g₂₃ := v)
        (f₁₂₃ := u) (g₁₂₃ := v)).trans
      (congrArg (vcomp ρ₁ · (Category.id_comp u) (Category.id_comp v))
        (PseudoDoubleCategory.vcomp_assoc M ρ₂ R'
          (f₁₂ := 𝟙 x') (g₁₂ := 𝟙 y') (f₂₃ := u) (g₂₃ := v)
          (f₁₂₃ := u) (g₁₂₃ := v))))).trans
    (PseudoDoubleCategory.vcomp_assoc E' ρ₁
      (vcomp M (vcomp ρ₂ R' (Category.id_comp u) (Category.id_comp v))
        (Category.id_comp u) (Category.id_comp v))
      (f₁₂ := f) (g₁₂ := g) (f₂₃ := u) (g₂₃ := v)
      (f₁₂₃ := h ≫ p) (g₁₂₃ := k ≫ q) (hf := hf) (hg := hg) (hf' := hf) (hg' := hg)).symm

private theorem hcomp_counit_unit_vcomp_eq
    (H : Companion h) (K' : Conjoint k) (P' : Conjoint p) (Q : Companion q) (m : Loose a b) :
    hcomp (hcomp (vcomp H.counit P'.unit rfl (Category.comp_id (𝟙 a))) (cellId m))
        (vcomp K'.counit Q.unit (Category.comp_id (𝟙 b)) rfl) =
      vcomp (hcomp (hcomp H.counit (cellId m)) K'.counit)
        (hcomp (hcomp P'.unit (cellId m)) Q.unit) rfl rfl :=
  (congrArg₂ hcomp
    (congrArg (hcomp _) (PseudoDoubleCategory.id_vcomp (cellId m)).symm) rfl).trans
    ((congrArg (hcomp · _)
      (PseudoDoubleCategory.interchange H.counit P'.unit (cellId m) (cellId m)
        rfl (Category.comp_id (𝟙 a)) (Category.id_comp (𝟙 b)))).trans
    (PseudoDoubleCategory.interchange (hcomp H.counit (cellId m)) (hcomp P'.unit (cellId m))
      K'.counit Q.unit rfl (Category.comp_id (𝟙 b)) rfl))

private theorem hcomp_commSqComparison_vcomp_ofCompanionLeft_ofConjointRight
    (F' : Conjoint f) (H : Companion h) (K' : Conjoint k) (G : Companion g)
    (U : Companion u) (P' : Conjoint p) (Q : Companion q) (V' : Conjoint v)
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    vcomp (hcomp (hcomp (commSqComparison F' H U P' s) (cellId m))
        (commSqComparison K' G Q V' t.flip))
      (hcomp (hcomp (Restriction.ofCompanionLeft U P'.loose).cell (cellId m))
        (Restriction.ofConjointRight Q.loose V').cell)
      (Category.id_comp u) (Category.id_comp v) =
    hcomp (hcomp (vcomp (commSqComparison F' H U P' s) (Restriction.ofCompanionLeft U P'.loose).cell
        (Category.id_comp u) (Category.id_comp (𝟙 a))) (cellId m))
      (vcomp (commSqComparison K' G Q V' t.flip) (Restriction.ofConjointRight Q.loose V').cell
        (Category.id_comp (𝟙 b)) (Category.id_comp v)) :=
  (PseudoDoubleCategory.interchange (hcomp (commSqComparison F' H U P' s) (cellId m))
      (hcomp (Restriction.ofCompanionLeft U P'.loose).cell (cellId m))
      (commSqComparison K' G Q V' t.flip) (Restriction.ofConjointRight Q.loose V').cell
      (Category.id_comp u) (Category.id_comp (𝟙 b)) (Category.id_comp v)).symm.trans
    (congrArg (hcomp · _)
      ((PseudoDoubleCategory.interchange (commSqComparison F' H U P' s)
          (Restriction.ofCompanionLeft U P'.loose).cell (cellId m) (cellId m)
          (Category.id_comp u) (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b))).symm.trans
        (congrArg (hcomp _) (PseudoDoubleCategory.id_vcomp (cellId m)))))

private theorem ofConjointCompanion_vcomp_hcomp_commSqComparison_vcomp_ofCompanionConjoint
    (F' : Conjoint f) (H : Companion h) (K' : Conjoint k) (G : Companion g)
    (U : Companion u) (P' : Conjoint p) (Q : Companion q) (V' : Conjoint v)
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    vcomp (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G).cell
      (vcomp
        (vcomp (fiveFactorReassoc F'.loose H.loose m K'.loose G.loose).hom
          (vcomp
            (hcomp (hcomp (commSqComparison F' H U P' s) (cellId m))
              (commSqComparison K' G Q V' t.flip))
            (fiveFactorReassoc U.loose P'.loose m Q.loose V'.loose).inv
            (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V').cell
        (Category.id_comp u) (Category.id_comp v))
      s.w.symm t.w.symm =
    vcomp (hcomp (hcomp H.counit (cellId m)) K'.counit)
      (hcomp (hcomp P'.unit (cellId m)) Q.unit) rfl rfl := by
  let C₁ := commSqComparison F' H U P' s
  let C₂ := commSqComparison K' G Q V' t.flip
  let M := hcomp (hcomp C₁ (cellId m)) C₂
  have hassoc := vcomp_fiveFactor_reassoc_aux
    (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G).cell
    (fiveFactorReassoc F'.loose H.loose m K'.loose G.loose).hom M
    (fiveFactorReassoc U.loose P'.loose m Q.loose V'.loose).inv
    (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V').cell s.w.symm t.w.symm
  have hL :
      vcomp (hcomp (Extension.ofConjointLeft F' H.loose).cell (cellId m))
        (hcomp (vcomp C₁ (Restriction.ofCompanionLeft U P'.loose).cell
            (Category.id_comp u) (Category.id_comp (𝟙 a))) (cellId m))
        s.w.symm (Category.id_comp (𝟙 b)) =
      hcomp (vcomp H.counit P'.unit rfl (Category.comp_id (𝟙 a))) (cellId m) :=
    (PseudoDoubleCategory.interchange (Extension.ofConjointLeft F' H.loose).cell
        (vcomp C₁ (Restriction.ofCompanionLeft U P'.loose).cell
          (Category.id_comp u) (Category.id_comp (𝟙 a)))
        (cellId m) (cellId m)
        s.w.symm (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b))).symm.trans
      (congrArg₂ hcomp
        (ofConjointLeft_vcomp_commSqComparison_vcomp_ofCompanionLeft F' H U P' s)
        (PseudoDoubleCategory.id_vcomp (cellId m)))
  refine (hassoc.trans ?_).trans (hcomp_counit_unit_vcomp_eq H K' P' Q m)
  refine (congrArg₂ (fun x y ↦ vcomp x y s.w.symm t.w.symm)
    (ofConjointCompanion_cell_vcomp_fiveFactorReassoc_hom F' H m K' G)
    ((congrArg (vcomp M · (Category.id_comp u) (Category.id_comp v))
      (fiveFactorReassoc_inv_vcomp_ofCompanionConjoint_cell U P' m Q V')).trans
      (hcomp_commSqComparison_vcomp_ofCompanionLeft_ofConjointRight
        F' H K' G U P' Q V' s t m))).trans ?_
  exact (PseudoDoubleCategory.interchange
      (hcomp (Extension.ofConjointLeft F' H.loose).cell (cellId m))
      (hcomp (vcomp C₁ (Restriction.ofCompanionLeft U P'.loose).cell
          (Category.id_comp u) (Category.id_comp (𝟙 a))) (cellId m))
      (Extension.ofCompanionRight K'.loose G).cell
      (vcomp C₂ (Restriction.ofConjointRight Q.loose V').cell
          (Category.id_comp (𝟙 b)) (Category.id_comp v))
      s.w.symm (Category.id_comp (𝟙 b)) t.w.symm).symm.trans
    (congrArg₂ hcomp hL
      (ofCompanionRight_vcomp_commSqComparison_vcomp_ofConjointRight K' G Q V' t))

/-- Choice-free loose-composite formula for the Beck–Chevalley comparison of two commuting tight
squares `s : CommSq h f p u` and `t : CommSq k g q v`. -/
theorem Restriction.beckChevalley_ofCompanionConjoint_eq_hcomp
    (F' : Conjoint f) (H : Companion h) (K' : Conjoint k) (G : Companion g)
    (U : Companion u) (P' : Conjoint p) (Q : Companion q) (V' : Conjoint v)
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    (Restriction.ofCompanionConjoint H m K').beckChevalley
        (Extension.ofConjointCompanion P' m Q)
        (Extension.ofConjointCompanion F' (Restriction.ofCompanionConjoint H m K').loose G)
        (Restriction.ofCompanionConjoint U (Extension.ofConjointCompanion P' m Q).loose V') s t =
      Globular.comp (fiveFactorReassoc F'.loose H.loose m K'.loose G.loose).hom
        (Globular.comp
          (hcomp (hcomp (commSqComparison F' H U P' s) (cellId m))
            (commSqComparison K' G Q V' t.flip))
          (fiveFactorReassoc U.loose P'.loose m Q.loose V'.loose).inv) := by
  symm
  refine (Restriction.ofCompanionConjoint H m K').beckChevalley_unique
    (Extension.ofConjointCompanion P' m Q)
    (Extension.ofConjointCompanion F' (Restriction.ofCompanionConjoint H m K').loose G)
    (Restriction.ofCompanionConjoint U (Extension.ofConjointCompanion P' m Q).loose V') s t _ ?_
  have h := (ofConjointCompanion_vcomp_hcomp_commSqComparison_vcomp_ofCompanionConjoint
    F' H K' G U P' Q V' s t m).trans (restrictCell_vcomp_extendCell_eq H K' P' Q m).symm
  exact (congrArg (fun z ↦
    vcomp (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G).cell
      (vcomp z (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V').cell
        (Category.id_comp u) (Category.id_comp v))
      s.w.symm t.w.symm)
    ((Globular.comp_def _ _).trans (congrArg (vcomp _ · _ _) (Globular.comp_def _ _)))).trans h

/-- If both square comparison cells are invertible, then the choice-free Beck–Chevalley
comparison is invertible. -/
theorem Restriction.isIsoCell_beckChevalley_ofCompanionConjoint
    (F' : Conjoint f) (H : Companion h) (K' : Conjoint k) (G : Companion g)
    (U : Companion u) (P' : Conjoint p) (Q : Companion q) (V' : Conjoint v)
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b)
    [IsIsoCell (commSqComparison F' H U P' s)]
    [IsIsoCell (commSqComparison K' G Q V' t.flip)] :
    IsIsoCell ((Restriction.ofCompanionConjoint H m K').beckChevalley
      (Extension.ofConjointCompanion P' m Q)
      (Extension.ofConjointCompanion F' (Restriction.ofCompanionConjoint H m K').loose G)
      (Restriction.ofCompanionConjoint U (Extension.ofConjointCompanion P' m Q).loose V') s t) := by
  rw [Restriction.beckChevalley_ofCompanionConjoint_eq_hcomp]
  have h1 := (fiveFactorReassoc F'.loose H.loose m K'.loose G.loose).isIsoCell
  have h2 := (fiveFactorReassoc U.loose P'.loose m Q.loose V'.loose).isIsoCell_inv
  have hmid : IsIsoCell (hcomp (hcomp (commSqComparison F' H U P' s) (cellId m))
      (commSqComparison K' G Q V' t.flip)) := inferInstance
  have h2' := Globular.isIsoCell_comp
    (hcomp (hcomp (commSqComparison F' H U P' s) (cellId m)) (commSqComparison K' G Q V' t.flip))
    (fiveFactorReassoc U.loose P'.loose m Q.loose V'.loose).inv
  exact Globular.isIsoCell_comp
    (fiveFactorReassoc F'.loose H.loose m K'.loose G.loose).hom
    (Globular.comp (hcomp (hcomp (commSqComparison F' H U P' s) (cellId m))
      (commSqComparison K' G Q V' t.flip))
      (fiveFactorReassoc U.loose P'.loose m Q.loose V'.loose).inv)

end BeckChevalleyLooseComposite

/-! ### Chosen equipment specialization -/

namespace IsEquipment

variable [IsEquipment D]
  {a' b' a b x' y' x y : D}
  {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
  {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}

/-- The canonical square comparison cell for the chosen companions and conjoints in an
equipment. -/
noncomputable def commSqComparison (s : CommSq h f p u) :
    Globular ((Conjoint.choose f).loose ⊙ (Companion.choose h).loose)
      ((Companion.choose u).loose ⊙ (Conjoint.choose p).loose) :=
  TauCeti.commSqComparison (Conjoint.choose f) (Companion.choose h)
    (Companion.choose u) (Conjoint.choose p) s

theorem commSqComparison_def (s : CommSq h f p u) :
    commSqComparison s =
      TauCeti.commSqComparison (Conjoint.choose f) (Companion.choose h)
        (Companion.choose u) (Conjoint.choose p) s :=
  (rfl)

/-- In an equipment, the chosen Beck–Chevalley comparison is the loose composite of the two
square comparison cells and `cellId m`, conjugated by `fiveFactorReassoc`. -/
theorem beckChevalley_eq_hcomp_commSqComparison
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    beckChevalley s t m =
      Globular.comp
        (fiveFactorReassoc (Conjoint.choose f).loose (Companion.choose h).loose m
          (Conjoint.choose k).loose (Companion.choose g).loose).hom
        (Globular.comp
          (hcomp (hcomp (commSqComparison s) (cellId m)) (commSqComparison t.flip))
          (fiveFactorReassoc (Companion.choose u).loose (Conjoint.choose p).loose m
            (Companion.choose q).loose (Conjoint.choose v).loose).inv) := by
  symm
  refine beckChevalley_unique s t m _ ?_
  rw [commSqComparison_def, commSqComparison_def,
    ← Restriction.beckChevalley_ofCompanionConjoint_eq_hcomp,
    restrictCell_eq_ofCompanionConjoint, restrictCell_eq_ofCompanionConjoint,
    extendCell_eq_ofConjointCompanion, extendCell_eq_ofConjointCompanion]
  exact Restriction.cell_vcomp_beckChevalley_vcomp_cell
    (Restriction.ofCompanionConjoint (Companion.choose h) m (Conjoint.choose k))
    (Extension.ofConjointCompanion (Conjoint.choose p) m (Companion.choose q))
    (Extension.ofConjointCompanion (Conjoint.choose f) (restrict h m k) (Companion.choose g))
    (Restriction.ofCompanionConjoint (Companion.choose u) (extend p m q) (Conjoint.choose v))
    s t

/-- In an equipment, the chosen Beck–Chevalley comparison is invertible whenever the two square
comparison cells are invertible. -/
theorem isIsoCell_beckChevalley (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b)
    [IsIsoCell (commSqComparison s)] [IsIsoCell (commSqComparison t.flip)] :
    IsIsoCell (beckChevalley s t m) := by
  have : IsIsoCell (TauCeti.commSqComparison (Conjoint.choose f) (Companion.choose h)
      (Companion.choose u) (Conjoint.choose p) s) := by rwa [← commSqComparison_def]
  have : IsIsoCell (TauCeti.commSqComparison (Conjoint.choose k) (Companion.choose g)
      (Companion.choose q) (Conjoint.choose v) t.flip) := by rwa [← commSqComparison_def]
  rw [beckChevalley_eq_hcomp_commSqComparison, commSqComparison_def, commSqComparison_def,
    ← Restriction.beckChevalley_ofCompanionConjoint_eq_hcomp]
  exact Restriction.isIsoCell_beckChevalley_ofCompanionConjoint
    (Conjoint.choose f) (Companion.choose h) (Conjoint.choose k) (Companion.choose g)
    (Companion.choose u) (Conjoint.choose p) (Companion.choose q) (Conjoint.choose v) s t m

end IsEquipment

end TauCeti
