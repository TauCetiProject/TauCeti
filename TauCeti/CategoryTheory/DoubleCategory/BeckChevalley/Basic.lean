/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Inclusion
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Basic

/-!
# The internal Beck–Chevalley condition

Let `D` be a pseudo double category and let
```text
        q
   a ────→ c
   │       │
 p │       │ g
   ↓       ↓
   b ────→ d
        f
```
be a commutative square of tight arrows, `p ≫ f = q ≫ g`. Given a conjoint `p^* : Loose b a`
of `p`, a companion `q_! : Loose a c` of `q`, a companion `f_! : Loose b d` of `f` and a conjoint
`g^* : Loose d c` of `g`, its *Beck–Chevalley comparison* is the globular cell
```text
bc : p^* ⊙ q_!  ⟶  f_! ⊙ g^*
```
(`TauCeti.beckChevalleyCell`), the loose composite of the cell `Cell p^* f_! (𝟙 b) (p ≫ f)`,
which is the counit of `p^*` followed by the unit of `f_!`, with the cell
`Cell q_! g^* (q ≫ g) (𝟙 c)`, which is the counit of `q_!` followed by the unit of `g^*`.

Changing the companions and conjoints conjugates `bc` by the canonical globular isomorphisms
between them (`TauCeti.beckChevalleyCell_congr`), so whether `bc` is invertible does not depend
on these choices. The square is *Beck–Chevalley* (`TauCeti.IsBeckChevalley`) when the four
companions and conjoints exist and `bc` is invertible, and `D` satisfies the *internal
Beck–Chevalley condition* (`TauCeti.HasBeckChevalley`) when the comparison of every pullback
square of tight arrows is invertible, for every choice of companions and conjoints of its sides.
The condition says nothing about pullback squares whose sides lack companions or conjoints.

For the square with `p = q = 𝟙 a` and `f = g`, the comparison is the unit `U_a ⟶ f_! ⊙ f^*` of
the companion–conjoint adjunction up to a unitor, so this square is Beck–Chevalley exactly when
`f` is an inclusion (`TauCeti.isBeckChevalley_id_id_iff_isInclusion`). Since a tight arrow `f` is a
monomorphism exactly when this square is a pullback, under the internal Beck–Chevalley condition
every monomorphism with a companion and a conjoint is an inclusion
(`TauCeti.HasBeckChevalley.isInclusion_of_mono`).

## Main declarations

* `TauCeti.beckChevalleyCell`: the comparison cell `p^* ⊙ q_! ⟶ f_! ⊙ g^*` of a commutative
  square, with its pasting identities `TauCeti.hcomp_unit_unit_vcomp_beckChevalleyCell` and
  `TauCeti.beckChevalleyCell_vcomp_hcomp_counit_counit`; the first determines it
  (`TauCeti.beckChevalleyCell_unique`).
* `TauCeti.beckChevalleyCell_congr`, `TauCeti.isIsoCell_beckChevalleyCell_iff`: independence of
  the choice of companions and conjoints.
* `TauCeti.IsBeckChevalley`, `TauCeti.isBeckChevalley_iff`: Beck–Chevalley squares.
* `TauCeti.HasBeckChevalley`: the internal Beck–Chevalley condition.
* `TauCeti.isBeckChevalley_id_id_iff_isInclusion`: the square `(𝟙, 𝟙, f, f)` is Beck–Chevalley
  iff `f` is an inclusion.
* `TauCeti.HasBeckChevalley.isInclusion_of_mono`: under the internal Beck–Chevalley condition
  every monomorphism with a companion and a conjoint is an inclusion.

## References

* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*, PhD
  thesis, Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)),
  Definition 5.2.1. Aleiferi composes loose arrows in applicative order.
* M. Lambert, *Double categories of relations*, Theory and Applications of Categories **38**
  (2022), no. 33, 1249–1283 ([arXiv:2107.07621](https://arxiv.org/abs/2107.07621)),
  Definition 7.1.
* K. Hoshino and H. Nasu, *Double categories of relations relative to factorisation systems*,
  Applied Categorical Structures **33** (2025), no. 2
  ([arXiv:2310.19428v3](https://arxiv.org/abs/2310.19428v3)), Definitions 3.1.1 and 3.1.2 and
  Lemma 3.1.6 (arXiv numbering).
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
variable {a b c d : D} {p : a ⟶ b} {q : a ⟶ c} {f : b ⟶ d} {g : c ⟶ d}

/-! ### The comparison cell -/

/-- The *Beck–Chevalley comparison* `p^* ⊙ q_! ⟶ f_! ⊙ g^*` of a commutative square
`p ≫ f = q ≫ g` of tight arrows, for a conjoint `P` of `p`, a companion `Q` of `q`, a companion
`F` of `f` and a conjoint `G` of `g`. It is the loose composite of the counit of `P` followed by
the unit of `F`, a cell `Cell p^* f_! (𝟙 b) (p ≫ f)`, with the counit of `Q` followed by the unit
of `G`, a cell `Cell q_! g^* (q ≫ g) (𝟙 c)` (Aleiferi, Definition 5.2.1; Lambert,
Definition 7.1). -/
def beckChevalleyCell (w : p ≫ f = q ≫ g) (P : Conjoint p) (Q : Companion q) (F : Companion f)
    (G : Conjoint g) : Globular (P.loose ⊙ Q.loose) (F.loose ⊙ G.loose) :=
  hcomp (vcomp P.counit F.unit (Category.id_comp _) rfl)
    (vcomp Q.counit G.unit w.symm (Category.id_comp _))

/-- Defining formula for `TauCeti.beckChevalleyCell`. -/
theorem beckChevalleyCell_def (w : p ≫ f = q ≫ g) (P : Conjoint p) (Q : Companion q)
    (F : Companion f) (G : Conjoint g) :
    beckChevalleyCell w P Q F G =
      hcomp (vcomp P.counit F.unit (Category.id_comp _) rfl)
        (vcomp Q.counit G.unit w.symm (Category.id_comp _)) := (rfl)

/-- Pasting the units of `p^*` and `q_!` above the Beck–Chevalley comparison gives the unit cells
of `p` and `q` followed by the units of `f_!` and `g^*`. -/
@[simp]
theorem hcomp_unit_unit_vcomp_beckChevalleyCell (w : p ≫ f = q ≫ g) (P : Conjoint p)
    (Q : Companion q) (F : Companion f) (G : Conjoint g) :
    vcomp (hcomp P.unit Q.unit) (beckChevalleyCell w P Q F G) (Category.comp_id p)
        (Category.comp_id q) =
      hcomp (vcomp (unitCell p) F.unit (Category.comp_id p) rfl)
        (vcomp (unitCell q) G.unit w.symm (Category.comp_id q)) := by
  rw [beckChevalleyCell_def, ← PseudoDoubleCategory.interchange (hg := Category.id_comp _),
    Conjoint.unit_vcomp_counit_assoc, Companion.unit_vcomp_counit_assoc]

/-- Pasting the counits of `f_!` and `g^*` below the Beck–Chevalley comparison gives the counits
of `p^*` and `q_!` followed by the unit cells of `f` and `g`. -/
@[simp]
theorem beckChevalleyCell_vcomp_hcomp_counit_counit (w : p ≫ f = q ≫ g) (P : Conjoint p)
    (Q : Companion q) (F : Companion f) (G : Conjoint g) :
    vcomp (beckChevalleyCell w P Q F G) (hcomp F.counit G.counit) (Category.id_comp f)
        (Category.id_comp g) =
      hcomp (vcomp P.counit (unitCell f) (Category.id_comp f) rfl)
        (vcomp Q.counit (unitCell g) w.symm (Category.id_comp g)) := by
  rw [beckChevalleyCell_def, ← PseudoDoubleCategory.interchange (hg := Category.comp_id _),
    PseudoDoubleCategory.vcomp_assoc P.counit F.unit F.counit (hf₂₃ := Category.id_comp f)
      (hg₂₃ := Category.comp_id f),
    F.unit_vcomp_counit,
    PseudoDoubleCategory.vcomp_assoc Q.counit G.unit G.counit (hf₂₃ := Category.comp_id g)
      (hg₂₃ := Category.id_comp g) (hf' := w.symm),
    G.unit_vcomp_counit]

/-- The Beck–Chevalley comparison is the only globular cell `p^* ⊙ q_! ⟶ f_! ⊙ g^*` satisfying
the unit pasting identity `TauCeti.hcomp_unit_unit_vcomp_beckChevalleyCell`: the loose composite
of the units of `p^*` and `q_!` is opcartesian. -/
theorem beckChevalleyCell_unique (w : p ≫ f = q ≫ g) (P : Conjoint p) (Q : Companion q)
    (F : Companion f) (G : Conjoint g) (α : Globular (P.loose ⊙ Q.loose) (F.loose ⊙ G.loose))
    (hα : vcomp (hcomp P.unit Q.unit) α (Category.comp_id p) (Category.comp_id q) =
      hcomp (vcomp (unitCell p) F.unit (Category.comp_id p) rfl)
        (vcomp (unitCell q) G.unit w.symm (Category.comp_id q))) :
    α = beckChevalleyCell w P Q F G := by
  obtain ⟨_, -, h⟩ := (isOpcartesianCell_hcomp_of_extension P Q (Extension.ofConjoint P)
    (Extension.ofCompanion Q)).universal_property _ (Category.comp_id p) (Category.comp_id q)
  exact (h α hα).trans (h _ (hcomp_unit_unit_vcomp_beckChevalleyCell w P Q F G)).symm

/-- Changing the conjoints and companions of the four sides of the square conjugates the
Beck–Chevalley comparison by the canonical globular isomorphisms between them. -/
theorem beckChevalleyCell_congr (w : p ≫ f = q ≫ g) (P₁ P₂ : Conjoint p) (Q₁ Q₂ : Companion q)
    (F₁ F₂ : Companion f) (G₁ G₂ : Conjoint g) :
    beckChevalleyCell w P₂ Q₂ F₂ G₂ =
      Globular.comp (hcomp (P₂.uniqueUpToIso P₁).hom (Q₂.uniqueUpToIso Q₁).hom)
        (Globular.comp (beckChevalleyCell w P₁ Q₁ F₁ G₁)
          (hcomp (F₁.uniqueUpToIso F₂).hom (G₁.uniqueUpToIso G₂).hom)) := by
  rw [beckChevalleyCell_def, beckChevalleyCell_def, Globular.comp_def, Globular.comp_def,
    ← PseudoDoubleCategory.interchange (hg := Category.comp_id _),
    ← PseudoDoubleCategory.interchange (hg := Category.id_comp _)]
  congr 1
  · rw [PseudoDoubleCategory.vcomp_vcomp_globular, Companion.unit_vcomp_uniqueUpToIso_hom,
      ← PseudoDoubleCategory.globular_vcomp_vcomp, Conjoint.uniqueUpToIso_hom_vcomp_counit]
  · rw [PseudoDoubleCategory.vcomp_vcomp_globular, Conjoint.unit_vcomp_uniqueUpToIso_hom,
      ← PseudoDoubleCategory.globular_vcomp_vcomp, Companion.uniqueUpToIso_hom_vcomp_counit]

private theorem isIsoCell_beckChevalleyCell_of_isIsoCell (w : p ≫ f = q ≫ g)
    (P₁ P₂ : Conjoint p) (Q₁ Q₂ : Companion q) (F₁ F₂ : Companion f) (G₁ G₂ : Conjoint g)
    [IsIsoCell (beckChevalleyCell w P₁ Q₁ F₁ G₁)] :
    IsIsoCell (beckChevalleyCell w P₂ Q₂ F₂ G₂) := by
  rw [beckChevalleyCell_congr w P₁ P₂ Q₁ Q₂ F₁ F₂ G₁ G₂]
  infer_instance

/-- Whether the Beck–Chevalley comparison of a commutative square is invertible does not depend
on the choice of conjoints and companions of its sides. -/
theorem isIsoCell_beckChevalleyCell_iff (w : p ≫ f = q ≫ g) (P₁ P₂ : Conjoint p)
    (Q₁ Q₂ : Companion q) (F₁ F₂ : Companion f) (G₁ G₂ : Conjoint g) :
    IsIsoCell (beckChevalleyCell w P₁ Q₁ F₁ G₁) ↔ IsIsoCell (beckChevalleyCell w P₂ Q₂ F₂ G₂) :=
  ⟨fun _ => isIsoCell_beckChevalleyCell_of_isIsoCell w P₁ P₂ Q₁ Q₂ F₁ F₂ G₁ G₂,
    fun _ => isIsoCell_beckChevalleyCell_of_isIsoCell w P₂ P₁ Q₂ Q₁ F₂ F₁ G₂ G₁⟩

/-! ### Beck–Chevalley squares -/

/-- A commutative square `p ≫ f = q ≫ g` of tight arrows is *Beck–Chevalley* when `p` and `g`
have conjoints, `q` and `f` have companions, and the Beck–Chevalley comparison
`p^* ⊙ q_! ⟶ f_! ⊙ g^*` is invertible. By `TauCeti.isBeckChevalley_iff` the comparison is then
invertible for every choice of conjoints and companions. -/
structure IsBeckChevalley (p : a ⟶ b) (q : a ⟶ c) (f : b ⟶ d) (g : c ⟶ d) : Prop
    extends CommSq p q f g where
  /-- For some choice of conjoints and companions the comparison is invertible. -/
  exists_isIsoCell :
    ∃ (P : Conjoint p) (Q : Companion q) (F : Companion f) (G : Conjoint g),
      IsIsoCell (beckChevalleyCell w P Q F G)

/-- A commutative square is Beck–Chevalley iff its comparison, formed with any given conjoints
and companions of its sides, is invertible. -/
theorem isBeckChevalley_iff (w : p ≫ f = q ≫ g) (P : Conjoint p) (Q : Companion q)
    (F : Companion f) (G : Conjoint g) :
    IsBeckChevalley p q f g ↔ IsIsoCell (beckChevalleyCell w P Q F G) :=
  ⟨fun ⟨_, P', Q', F', G', h⟩ =>
      (isIsoCell_beckChevalleyCell_iff w P' P Q' Q F' F G' G).mp h,
    fun h => ⟨⟨w⟩, P, Q, F, G, h⟩⟩

/-- The Beck–Chevalley comparison of a Beck–Chevalley square is invertible, for every choice of
conjoints and companions of its sides. -/
theorem IsBeckChevalley.isIsoCell (h : IsBeckChevalley p q f g) (P : Conjoint p)
    (Q : Companion q) (F : Companion f) (G : Conjoint g) :
    IsIsoCell (beckChevalleyCell h.w P Q F G) :=
  (isBeckChevalley_iff h.w P Q F G).mp h

/-! ### The internal Beck–Chevalley condition -/

variable (D) in
/-- A pseudo double category satisfies the *internal Beck–Chevalley condition* when the
Beck–Chevalley comparison of every pullback square of tight arrows is invertible, for every choice
of conjoints and companions of its sides (Aleiferi, Definition 5.2.1; Lambert, Definition 7.1).
The condition says nothing about pullback squares whose sides lack conjoints or companions; in an
equipment it says that every pullback square is Beck–Chevalley. -/
class HasBeckChevalley : Prop where
  /-- The comparison of every pullback square of tight arrows is invertible. -/
  isIsoCell_beckChevalleyCell {a b c d : D} {p : a ⟶ b} {q : a ⟶ c} {f : b ⟶ d}
    {g : c ⟶ d} (sq : IsPullback p q f g) (P : Conjoint p) (Q : Companion q) (F : Companion f)
    (G : Conjoint g) : IsIsoCell (beckChevalleyCell sq.w P Q F G)

/-- Under the internal Beck–Chevalley condition every pullback square of tight arrows whose sides
have conjoints and companions is Beck–Chevalley. -/
theorem _root_.CategoryTheory.IsPullback.isBeckChevalley [HasBeckChevalley D]
    (h : IsPullback p q f g) (P : Conjoint p) (Q : Companion q) (F : Companion f)
    (G : Conjoint g) : IsBeckChevalley p q f g :=
  (isBeckChevalley_iff h.w P Q F G).mpr (HasBeckChevalley.isIsoCell_beckChevalleyCell h P Q F G)

/-! ### Inclusions -/

/-- For the square with `p = q = 𝟙 a` and `f = g`, the Beck–Chevalley comparison formed with the
identity conjoint and companion of `𝟙 a` is the loose composite `U_a ⊙ U_a ⟶ f_! ⊙ f^*` of the
units of `f_!` and `f^*`. -/
@[simp]
theorem beckChevalleyCell_id_id {f : a ⟶ d} (F : Companion f) (G : Conjoint f) :
    beckChevalleyCell (p := 𝟙 a) (q := 𝟙 a) rfl (Conjoint.id a) (Companion.id a) F G =
      hcomp F.unit G.unit := by
  have hF : vcomp (Conjoint.id a).counit F.unit (Category.id_comp _) rfl =
      F.unit.cast rfl (Category.id_comp f).symm := by
    rw [Conjoint.id_counit]
    conv_rhs => rw [← PseudoDoubleCategory.id_vcomp F.unit]
    rw [PseudoDoubleCategory.cast_vcomp]
    -- The two sides differ only in `(Conjoint.id a).loose`, which is `looseId a` by definition.
    rfl
  have hG : vcomp (Companion.id a).counit G.unit rfl (Category.id_comp _) =
      G.unit.cast (Category.id_comp f).symm rfl := by
    rw [Companion.id_counit]
    conv_rhs => rw [← PseudoDoubleCategory.id_vcomp G.unit]
    rw [PseudoDoubleCategory.cast_vcomp]
    -- The two sides differ only in `(Companion.id a).loose`, which is `looseId a` by definition.
    rfl
  have hc : hcomp (F.unit.cast rfl (Category.id_comp f).symm)
      (G.unit.cast (Category.id_comp f).symm rfl) = hcomp F.unit G.unit := by
    rw [PseudoDoubleCategory.hcomp_cast, Cell.cast_rfl]
  rw [beckChevalleyCell_def, hF, hG]
  -- `(Conjoint.id a).loose` and `(Companion.id a).loose` are `looseId a` by definition, so `hc`
  -- applies to the goal only up to this unfolding.
  exact hc

/-- For the square with `p = q = 𝟙 a` and `f = g`, the Beck–Chevalley comparison formed with the
identity conjoint and companion of `𝟙 a` is the unit `U_a ⟶ f_! ⊙ f^*` of the
companion–conjoint adjunction, up to the unitor `U_a ⊙ U_a ≅ U_a`. -/
theorem rightUnitorInv_comp_beckChevalleyCell_id_id {f : a ⟶ d} (F : Companion f)
    (G : Conjoint f) :
    Globular.comp (rightUnitorInv (looseId a))
        (beckChevalleyCell (p := 𝟙 a) (q := 𝟙 a) rfl (Conjoint.id a) (Companion.id a) F G) =
      (F.adjunction G).unit := by
  rw [beckChevalleyCell_id_id, Companion.adjunction_unit, Globular.comp_def]

/-- The square with `p = q = 𝟙 a` and `f = g` is Beck–Chevalley iff `f` is an inclusion, provided
`f` has a companion and a conjoint. -/
theorem isBeckChevalley_id_id_iff_isInclusion {f : a ⟶ d} (F : Companion f) (G : Conjoint f) :
    IsBeckChevalley (𝟙 a) (𝟙 a) f f ↔ IsInclusion f := by
  rw [isBeckChevalley_iff rfl (Conjoint.id a) (Companion.id a) F G,
    isInclusion_iff_isIso_adjunction_unit F G, ← rightUnitorInv_comp_beckChevalleyCell_id_id F G,
    Globular.isIsoCell_iff_isIso]
  -- Composition in the hom-categories of `LooseBicat D` is `Globular.comp` by definition.
  exact (isIso_comp_left_iff (C := LooseHom a a) (rightUnitorInv (looseId a)) _).symm

/-- If the square with `p = q = 𝟙 a` and `f = g` is Beck–Chevalley, then `f` is an
inclusion. -/
theorem IsBeckChevalley.isInclusion {f : a ⟶ d}
    (h : IsBeckChevalley (𝟙 a) (𝟙 a) f f) : IsInclusion f := by
  have ⟨_, _, _, F, G, _⟩ := h
  exact (isBeckChevalley_id_id_iff_isInclusion F G).mp h

/-- Under the internal Beck–Chevalley condition every monomorphism of the tight category with a
companion and a conjoint is an inclusion: the square `(𝟙, 𝟙, f, f)` of a monomorphism `f` is a
pullback. -/
theorem HasBeckChevalley.isInclusion_of_mono [HasBeckChevalley D] {f : b ⟶ d} [Mono f]
    (F : Companion f) (G : Conjoint f) : IsInclusion f :=
  ((IsKernelPair.id_of_mono f).isBeckChevalley (Conjoint.id b) (Companion.id b) F G).isInclusion

end TauCeti
