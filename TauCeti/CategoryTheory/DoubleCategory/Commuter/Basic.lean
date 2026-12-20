/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Basic

/-!
# Commuter and cocommuter cells

Let `α : Cell m n f g` be a cell of a pseudo double category, with `m : Loose a b`,
`n : Loose c d`, `f : a ⟶ c` and `g : b ⟶ d`. When `f` and `g` have companions `F` and `G`,
sliding them along `α` (`TauCeti.slideCompanionEquiv`) gives the globular cell
`α_! : m ⊙ g_! ⟶ f_! ⊙ n`; when they have conjoints `F'` and `G'`, sliding them along `α`
(`TauCeti.slideConjointEquiv`) gives the globular cell `α^* : f^* ⊙ m ⟶ n ⊙ g^*`. The cell `α`
is a *commuter* (`TauCeti.IsCommuter`) when its frames have companions and `α_!` is invertible,
and a *cocommuter* (`TauCeti.IsCocommuter`) when its frames have conjoints and `α^*` is
invertible. Neither property depends on the choice of companions or conjoints
(`TauCeti.isCommuter_iff`, `TauCeti.isCocommuter_iff`).

The slide `α_!` determines `α` as the tight composite of the opcartesian cell
`Cell m (m ⊙ g_!) (𝟙 a) g`, the slide itself, and the cartesian cell `Cell (f_! ⊙ n) n f (𝟙 d)`.
Cancelling the outer cells, whichever of them lies over isomorphisms, shows:

* if `g` is an isomorphism, `α` is a commuter iff it is cartesian
  (`TauCeti.isCommuter_iff_isCartesianCell`);
* if `f` is an isomorphism, `α` is a commuter iff it is opcartesian
  (`TauCeti.isCommuter_iff_isOpcartesianCell`);
* if both are isomorphisms, `α` is a commuter iff it is invertible
  (`TauCeti.isCommuter_iff_isIsoCell`),

and dually for cocommuters, with the roles of `f` and `g` exchanged. In particular a cartesian
cell of a restriction along `(f, 𝟙)` is a commuter, a cartesian cell of a restriction along
`(𝟙, g)` is a cocommuter, and every invertible cell whose frames have companions (resp.
conjoints) is a commuter (resp. a cocommuter). The unit cell of a tight arrow is a commuter and a
cocommuter (`TauCeti.isCommuter_unitCell`, `TauCeti.isCocommuter_unitCell`).

## Main declarations

* `TauCeti.IsCommuter`, `TauCeti.IsCocommuter`, with `TauCeti.isCommuter_iff` and
  `TauCeti.isCocommuter_iff`.
* `TauCeti.isIsoCell_slideCompanionEquiv_iff_isCartesianCell`,
  `TauCeti.isIsoCell_slideCompanionEquiv_iff_isOpcartesianCell` and their conjoint versions.
* `TauCeti.isCommuter_iff_isIsoCell`, `TauCeti.isCocommuter_iff_isIsoCell`.

## References

* E. Patterson, *Transposing cartesian and other structure in double categories*, Journal of Pure
  and Applied Algebra **230** (2026), no. 4, 108233
  ([arXiv:2404.08835v3](https://arxiv.org/abs/2404.08835v3)), Lemmas A.3 and A.4, Remark A.5,
  Definition A.6 and Lemma A.7 (arXiv version 3 numbering).
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
variable {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}

/-! ### Commuters -/

section Commuter

/-- A cell `α : Cell m n f g` is a *commuter* when its frames `f` and `g` have companions and the
globular cell `α_! : m ⊙ g_! ⟶ f_! ⊙ n` obtained by sliding them along `α` is invertible. The
choice of companions does not matter (`TauCeti.isCommuter_iff`). -/
def IsCommuter (α : Cell m n f g) : Prop :=
  ∃ (F : Companion f) (G : Companion g), IsIsoCell (slideCompanionEquiv F G α)

private theorem isIsoCell_slideCompanionEquiv_of_isIsoCell (F₁ F₂ : Companion f)
    (G₁ G₂ : Companion g) (α : Cell m n f g) [IsIsoCell (slideCompanionEquiv F₁ G₁ α)] :
    IsIsoCell (slideCompanionEquiv F₂ G₂ α) := by
  rw [slideCompanionEquiv_congr F₁ F₂ G₁ G₂ α]
  infer_instance

/-- Whether the slide of a cell along companions of its frames is invertible does not depend on
the choice of companions. -/
theorem isIsoCell_slideCompanionEquiv_iff (F₁ F₂ : Companion f) (G₁ G₂ : Companion g)
    (α : Cell m n f g) :
    IsIsoCell (slideCompanionEquiv F₁ G₁ α) ↔ IsIsoCell (slideCompanionEquiv F₂ G₂ α) :=
  ⟨fun _ => isIsoCell_slideCompanionEquiv_of_isIsoCell F₁ F₂ G₁ G₂ α,
    fun _ => isIsoCell_slideCompanionEquiv_of_isIsoCell F₂ F₁ G₂ G₁ α⟩

/-- A cell is a commuter iff its slide along any given companions of its frames is invertible. -/
theorem isCommuter_iff (F : Companion f) (G : Companion g) (α : Cell m n f g) :
    IsCommuter α ↔ IsIsoCell (slideCompanionEquiv F G α) :=
  ⟨fun ⟨F', G', _⟩ => (isIsoCell_slideCompanionEquiv_iff F' F G' G α).mp ‹_›,
    fun h => ⟨F, G, h⟩⟩

/-- When `g` is an isomorphism, the slide `α_!` of a cell `α : Cell m n f g` along companions is
invertible iff `α` is cartesian. -/
theorem isIsoCell_slideCompanionEquiv_iff_isCartesianCell [IsIso g] (F : Companion f)
    (G : Companion g) (α : Cell m n f g) :
    IsIsoCell (slideCompanionEquiv F G α) ↔ IsCartesianCell α := by
  have : IsIsoCell (Extension.ofCompanionRight m G).cell :=
    IsOpcartesianCell.isIsoCell_of_isIso _
  -- Write `α` as the tight composite of the opcartesian cell, its slide `s`, and the cartesian
  -- cell; the opcartesian cell lies over `(𝟙 a, g)`, so it is invertible, and both outer cells
  -- can be cancelled.
  obtain ⟨s, rfl⟩ := (slideCompanionEquiv F G).symm.surjective α
  rw [Equiv.apply_symm_apply, slideCompanionEquiv_symm_apply, isIsoCell_iff_isCartesianCell]
  exact ((IsCartesianCell.vcomp_iff_of_isCartesianCell
      (vcomp (Extension.ofCompanionRight m G).cell s (Category.id_comp (𝟙 a)) (Category.comp_id g))
      (Restriction.ofCompanionLeft F n).cell (Category.id_comp f) (Category.comp_id g)
      (hβ := Restriction.isCartesianCell _)).trans
    (IsCartesianCell.iso_vcomp_iff (Extension.ofCompanionRight m G).cell s
      (Category.id_comp (𝟙 a)) (Category.comp_id g))).symm

/-- When `f` is an isomorphism, the slide `α_!` of a cell `α : Cell m n f g` along companions is
invertible iff `α` is opcartesian. -/
theorem isIsoCell_slideCompanionEquiv_iff_isOpcartesianCell [IsIso f] (F : Companion f)
    (G : Companion g) (α : Cell m n f g) :
    IsIsoCell (slideCompanionEquiv F G α) ↔ IsOpcartesianCell α := by
  have : IsIsoCell (m := F.loose ⊙ n) (Restriction.ofCompanionLeft F n).cell :=
    (isIsoCell_iff_isCartesianCell _).mpr (Restriction.isCartesianCell _)
  -- As above; now the cartesian cell lies over `(f, 𝟙 d)`, so it is the invertible one.
  obtain ⟨s, rfl⟩ := (slideCompanionEquiv F G).symm.surjective α
  rw [Equiv.apply_symm_apply, slideCompanionEquiv_symm_apply, isIsoCell_iff_isOpcartesianCell]
  exact ((IsOpcartesianCell.vcomp_iso_iff
      (vcomp (Extension.ofCompanionRight m G).cell s (Category.id_comp (𝟙 a)) (Category.comp_id g))
      (Restriction.ofCompanionLeft F n).cell (Category.id_comp f) (Category.comp_id g)).trans
    (IsOpcartesianCell.vcomp_iff_of_isOpcartesianCell (Extension.ofCompanionRight m G).cell s
      (Category.id_comp (𝟙 a)) (Category.comp_id g) (hα := Extension.isOpcartesianCell _))).symm

/-- When `g` is an isomorphism and `f`, `g` have companions, a cell `α : Cell m n f g` is a
commuter iff it is cartesian. For instance, the cartesian cell of a restriction along `(f, 𝟙)` is
a commuter. -/
theorem isCommuter_iff_isCartesianCell [IsIso g] (F : Companion f) (G : Companion g)
    (α : Cell m n f g) : IsCommuter α ↔ IsCartesianCell α :=
  (isCommuter_iff F G α).trans (isIsoCell_slideCompanionEquiv_iff_isCartesianCell F G α)

/-- When `f` is an isomorphism and `f`, `g` have companions, a cell `α : Cell m n f g` is a
commuter iff it is opcartesian. -/
theorem isCommuter_iff_isOpcartesianCell [IsIso f] (F : Companion f) (G : Companion g)
    (α : Cell m n f g) : IsCommuter α ↔ IsOpcartesianCell α :=
  (isCommuter_iff F G α).trans (isIsoCell_slideCompanionEquiv_iff_isOpcartesianCell F G α)

/-- A cell whose frames are isomorphisms with companions is a commuter iff it is invertible. In
particular every invertible cell whose frames have companions is a commuter. -/
theorem isCommuter_iff_isIsoCell [IsIso f] [IsIso g] (F : Companion f) (G : Companion g)
    (α : Cell m n f g) : IsCommuter α ↔ IsIsoCell α :=
  (isCommuter_iff_isCartesianCell F G α).trans (isIsoCell_iff_isCartesianCell α).symm

/-- The unit cell of a tight arrow with a companion is a commuter: its slide is the canonical
comparison of companions framed by unitors. -/
theorem isCommuter_unitCell (F : Companion f) : IsCommuter (unitCell f) := by
  refine (isCommuter_iff F F (unitCell f)).mpr ?_
  rw [slideCompanionEquiv_unitCell]
  infer_instance

end Commuter

/-! ### Cocommuters -/

section Cocommuter

/-- A cell `α : Cell m n f g` is a *cocommuter* when its frames `f` and `g` have conjoints and the
globular cell `α^* : f^* ⊙ m ⟶ n ⊙ g^*` obtained by sliding them along `α` is invertible. The
choice of conjoints does not matter (`TauCeti.isCocommuter_iff`). -/
def IsCocommuter (α : Cell m n f g) : Prop :=
  ∃ (F' : Conjoint f) (G' : Conjoint g), IsIsoCell (slideConjointEquiv F' G' α)

private theorem isIsoCell_slideConjointEquiv_of_isIsoCell (F₁' F₂' : Conjoint f)
    (G₁' G₂' : Conjoint g) (α : Cell m n f g) [IsIsoCell (slideConjointEquiv F₁' G₁' α)] :
    IsIsoCell (slideConjointEquiv F₂' G₂' α) := by
  rw [slideConjointEquiv_congr F₁' F₂' G₁' G₂' α]
  infer_instance

/-- Whether the slide of a cell along conjoints of its frames is invertible does not depend on
the choice of conjoints. -/
theorem isIsoCell_slideConjointEquiv_iff (F₁' F₂' : Conjoint f) (G₁' G₂' : Conjoint g)
    (α : Cell m n f g) :
    IsIsoCell (slideConjointEquiv F₁' G₁' α) ↔ IsIsoCell (slideConjointEquiv F₂' G₂' α) :=
  ⟨fun _ => isIsoCell_slideConjointEquiv_of_isIsoCell F₁' F₂' G₁' G₂' α,
    fun _ => isIsoCell_slideConjointEquiv_of_isIsoCell F₂' F₁' G₂' G₁' α⟩

/-- A cell is a cocommuter iff its slide along any given conjoints of its frames is
invertible. -/
theorem isCocommuter_iff (F' : Conjoint f) (G' : Conjoint g) (α : Cell m n f g) :
    IsCocommuter α ↔ IsIsoCell (slideConjointEquiv F' G' α) :=
  ⟨fun ⟨F'', G'', _⟩ => (isIsoCell_slideConjointEquiv_iff F'' F' G'' G' α).mp ‹_›,
    fun h => ⟨F', G', h⟩⟩

/-- When `f` is an isomorphism, the slide `α^*` of a cell `α : Cell m n f g` along conjoints is
invertible iff `α` is cartesian. -/
theorem isIsoCell_slideConjointEquiv_iff_isCartesianCell [IsIso f] (F' : Conjoint f)
    (G' : Conjoint g) (α : Cell m n f g) :
    IsIsoCell (slideConjointEquiv F' G' α) ↔ IsCartesianCell α := by
  have : IsIsoCell (Extension.ofConjointLeft F' m).cell :=
    IsOpcartesianCell.isIsoCell_of_isIso _
  -- Write `α` as the tight composite of the opcartesian cell, its slide `s`, and the cartesian
  -- cell; the opcartesian cell lies over `(f, 𝟙 b)`, so it is invertible, and both outer cells
  -- can be cancelled.
  obtain ⟨s, rfl⟩ := (slideConjointEquiv F' G').symm.surjective α
  rw [Equiv.apply_symm_apply, slideConjointEquiv_symm_apply, isIsoCell_iff_isCartesianCell]
  exact ((IsCartesianCell.vcomp_iff_of_isCartesianCell
      (vcomp (Extension.ofConjointLeft F' m).cell s (Category.comp_id f) (Category.id_comp (𝟙 b)))
      (Restriction.ofConjointRight n G').cell (Category.comp_id f) (Category.id_comp g)
      (hβ := Restriction.isCartesianCell _)).trans
    (IsCartesianCell.iso_vcomp_iff (Extension.ofConjointLeft F' m).cell s
      (Category.comp_id f) (Category.id_comp (𝟙 b)))).symm

/-- When `g` is an isomorphism, the slide `α^*` of a cell `α : Cell m n f g` along conjoints is
invertible iff `α` is opcartesian. -/
theorem isIsoCell_slideConjointEquiv_iff_isOpcartesianCell [IsIso g] (F' : Conjoint f)
    (G' : Conjoint g) (α : Cell m n f g) :
    IsIsoCell (slideConjointEquiv F' G' α) ↔ IsOpcartesianCell α := by
  have : IsIsoCell (m := n ⊙ G'.loose) (Restriction.ofConjointRight n G').cell :=
    (isIsoCell_iff_isCartesianCell _).mpr (Restriction.isCartesianCell _)
  -- As above; now the cartesian cell lies over `(𝟙 c, g)`, so it is the invertible one.
  obtain ⟨s, rfl⟩ := (slideConjointEquiv F' G').symm.surjective α
  rw [Equiv.apply_symm_apply, slideConjointEquiv_symm_apply, isIsoCell_iff_isOpcartesianCell]
  exact ((IsOpcartesianCell.vcomp_iso_iff
      (vcomp (Extension.ofConjointLeft F' m).cell s (Category.comp_id f) (Category.id_comp (𝟙 b)))
      (Restriction.ofConjointRight n G').cell (Category.comp_id f) (Category.id_comp g)).trans
    (IsOpcartesianCell.vcomp_iff_of_isOpcartesianCell (Extension.ofConjointLeft F' m).cell s
      (Category.comp_id f) (Category.id_comp (𝟙 b)) (hα := Extension.isOpcartesianCell _))).symm

/-- When `f` is an isomorphism and `f`, `g` have conjoints, a cell `α : Cell m n f g` is a
cocommuter iff it is cartesian. For instance, the cartesian cell of a restriction along `(𝟙, g)`
is a cocommuter. -/
theorem isCocommuter_iff_isCartesianCell [IsIso f] (F' : Conjoint f) (G' : Conjoint g)
    (α : Cell m n f g) : IsCocommuter α ↔ IsCartesianCell α :=
  (isCocommuter_iff F' G' α).trans (isIsoCell_slideConjointEquiv_iff_isCartesianCell F' G' α)

/-- When `g` is an isomorphism and `f`, `g` have conjoints, a cell `α : Cell m n f g` is a
cocommuter iff it is opcartesian. -/
theorem isCocommuter_iff_isOpcartesianCell [IsIso g] (F' : Conjoint f) (G' : Conjoint g)
    (α : Cell m n f g) : IsCocommuter α ↔ IsOpcartesianCell α :=
  (isCocommuter_iff F' G' α).trans (isIsoCell_slideConjointEquiv_iff_isOpcartesianCell F' G' α)

/-- A cell whose frames are isomorphisms with conjoints is a cocommuter iff it is invertible. In
particular every invertible cell whose frames have conjoints is a cocommuter. -/
theorem isCocommuter_iff_isIsoCell [IsIso f] [IsIso g] (F' : Conjoint f) (G' : Conjoint g)
    (α : Cell m n f g) : IsCocommuter α ↔ IsIsoCell α :=
  (isCocommuter_iff_isCartesianCell F' G' α).trans (isIsoCell_iff_isCartesianCell α).symm

/-- The unit cell of a tight arrow with a conjoint is a cocommuter: its slide is the canonical
comparison of conjoints framed by unitors. -/
theorem isCocommuter_unitCell (F' : Conjoint f) : IsCocommuter (unitCell f) := by
  refine (isCocommuter_iff F' F' (unitCell f)).mpr ?_
  rw [slideConjointEquiv_unitCell]
  infer_instance

end Cocommuter

end TauCeti
