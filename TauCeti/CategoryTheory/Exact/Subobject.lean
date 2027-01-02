/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.Lattice
public import TauCeti.CategoryTheory.Exact.Split

/-!
# Admissible subobjects in exact categories

A subobject of an object `X` of an exact category is *admissible* if its inclusion is an inflation.
Equivalently, it is represented by an inflation to `X`. The admissible subobjects of `X` form a
partially ordered set, in which the zero subobject is the least element and `X` is the greatest.

For an abelian category with all short exact sequences as conflations, every subobject is
admissible. For a finitely generated projective module, in the exact category of such modules, the
admissible subobjects are the direct summands.

## Main definitions

* `TauCeti.ExactStructure.AdmissibleSubobject E X`: the partial order of admissible subobjects
  of `X`, a bounded order.
* `TauCeti.ExactStructure.AdmissibleSubobject.mk`: the admissible subobject represented by an
  inflation.

## Main results

* `TauCeti.ExactStructure.AdmissibleSubobject.mk_le_mk_iff`: one represented admissible subobject
  is contained in another exactly when the representing inflation factors.
* `TauCeti.ExactStructure.AdmissibleSubobject.isInflation_ofLE`: if inflations can be cancelled, an
  inclusion of admissible subobjects is an inflation.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1--69,
  <https://arxiv.org/abs/0811.1480>.
* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §2.
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti.ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C)

/-- The subobject represented by a monomorphism `i` is admissible exactly when `i` is an
inflation. -/
theorem isInflation_arrow_mk_iff {X Y : C} (i : X ⟶ Y) [Mono i] :
    E.IsInflation (Subobject.mk i).arrow ↔ E.IsInflation i := by
  rw [← Subobject.underlyingIso_hom_comp_eq_mk]
  exact E.inflations.cancel_left_of_respectsIso _ _

/-- The admissible subobjects of `X`: the subobjects whose inclusion is an inflation, ordered by
inclusion. -/
abbrev AdmissibleSubobject (X : C) : Type max u v :=
  {P : Subobject X // E.IsInflation P.arrow}

namespace AdmissibleSubobject

variable {E} {X Y Z : C}

/-- The admissible subobject represented by an inflation. -/
noncomputable def mk (i : X ⟶ Y) (hi : E.IsInflation i) : E.AdmissibleSubobject Y :=
  have := hi.mono
  ⟨Subobject.mk i, (E.isInflation_arrow_mk_iff i).2 hi⟩

@[simp]
theorem coe_mk (i : X ⟶ Y) (hi : E.IsInflation i) [Mono i] :
    (mk i hi : Subobject Y) = Subobject.mk i :=
  (rfl)

/-- An admissible subobject is represented by its inclusion. -/
@[simp]
theorem mk_arrow (P : E.AdmissibleSubobject X) : mk P.val.arrow P.property = P :=
  Subtype.ext (Subobject.mk_arrow P.val)

/-- Every admissible subobject is represented by an inflation. -/
theorem exists_eq_mk (P : E.AdmissibleSubobject X) :
    ∃ (Y : C) (i : Y ⟶ X) (hi : E.IsInflation i), mk i hi = P :=
  ⟨_, _, P.property, mk_arrow P⟩

/-- The admissible subobject represented by `i` is contained in the one represented by `j` exactly
when `i` factors through `j`. -/
theorem mk_le_mk_iff {i : X ⟶ Z} {hi : E.IsInflation i} {j : Y ⟶ Z} {hj : E.IsInflation j} :
    mk i hi ≤ mk j hj ↔ ∃ f : X ⟶ Y, f ≫ j = i := by
  have := hi.mono
  have := hj.mono
  rw [← Subtype.coe_le_coe, coe_mk, coe_mk]
  exact ⟨fun h ↦ ⟨_, Subobject.ofMkLEMk_comp h⟩, fun ⟨f, hf⟩ ↦ Subobject.mk_le_mk_of_comm f hf⟩

/-- Two inflations represent the same admissible subobject exactly when they differ by an
isomorphism of their sources. -/
theorem mk_eq_mk_iff {i : X ⟶ Z} {hi : E.IsInflation i} {j : Y ⟶ Z} {hj : E.IsInflation j} :
    mk i hi = mk j hj ↔ ∃ e : X ≅ Y, e.hom ≫ j = i := by
  have := hi.mono
  have := hj.mono
  rw [← Subtype.coe_inj, coe_mk, coe_mk]
  exact ⟨fun h ↦ ⟨Subobject.isoOfMkEqMk _ _ h, by simp⟩,
    fun ⟨e, he⟩ ↦ Subobject.mk_eq_mk_of_comm _ _ e he⟩

noncomputable instance : BoundedOrder (E.AdmissibleSubobject X) :=
  Subtype.boundedOrder
    (by
      rw [Subobject.bot_eq_zero, isInflation_arrow_mk_iff]
      exact E.isInflation_zero X)
    ((E.isInflation_arrow_mk_iff _).2 (E.isInflation_id X))

@[simp]
theorem coe_bot : ((⊥ : E.AdmissibleSubobject X) : Subobject X) = ⊥ :=
  (rfl)

@[simp]
theorem coe_top : ((⊤ : E.AdmissibleSubobject X) : Subobject X) = ⊤ :=
  (rfl)

/-- The admissible subobject represented by an inflation `i` is the zero subobject exactly when
`i = 0`. -/
theorem mk_eq_bot_iff {i : X ⟶ Y} {hi : E.IsInflation i} : mk i hi = ⊥ ↔ i = 0 := by
  have := hi.mono
  rw [← Subtype.coe_inj, coe_mk, coe_bot, Subobject.mk_eq_bot_iff_zero]

/-- The admissible subobject represented by an inflation `i` is the whole object exactly when `i` is
an isomorphism. -/
theorem mk_eq_top_iff {i : X ⟶ Y} {hi : E.IsInflation i} : mk i hi = ⊤ ↔ IsIso i := by
  have := hi.mono
  rw [← Subtype.coe_inj, coe_mk, coe_top, Subobject.isIso_iff_mk_eq_top]

/-- If inflations can be cancelled, the inclusion of an admissible subobject in a larger one is an
inflation. -/
theorem isInflation_ofLE [E.inflations.HasOfPostcompProperty E.inflations]
    {P Q : E.AdmissibleSubobject X} (h : P ≤ Q) :
    E.IsInflation (Subobject.ofLE P.val Q.val h) :=
  E.inflations.of_postcomp (W' := E.inflations) _ Q.val.arrow Q.property
    (by simpa using P.property)

end AdmissibleSubobject

end TauCeti.ExactStructure
