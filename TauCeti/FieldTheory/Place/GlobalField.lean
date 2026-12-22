/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Ostrowski
public import TauCeti.Analysis.AbsoluteValue.Discrete
public import TauCeti.FieldTheory.Place.ProductFormula

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.Normed.Field.Ultra
import TauCeti.Analysis.AbsoluteValue.Equivalence
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.FieldTheory.Place.Rat
import TauCeti.NumberTheory.Padics.AbsoluteValue

/-!
# Global fields

A *global field* in the sense of Artin and Whaples is a field `K` with a product formula family
(`TauCeti.IsProductFormulaFamily`, their Axiom 1) one of whose members satisfies their Axiom 2
(`AbsoluteValue.SatisfiesAxiomTwo`): it is archimedean, or it is nonarchimedean, discrete
(`AbsoluteValue.IsDiscrete`) and has finite residue field (`AbsoluteValue.HasFiniteResidueField`).
The number fields and the function fields in one variable over a finite field are global fields,
and Artin and Whaples prove that there are no others.

The class `TauCeti.IsGlobalField K` takes values in `Prop` and carries no data: the family in the
axioms is not part of the structure. The places and completions of a global field are functions
of the field alone, defined for every field (`TauCeti.Field.Place`), so a field that is global in
two ways, for instance a number field regarded as a finite extension of two different subfields,
has nothing to compare. This is also how Mathlib encodes `NumberField`.

This file proves the consequences of the axioms that need no classification of global fields:

* a global field is infinite (`TauCeti.IsGlobalField.infinite`);
* it has characteristic zero exactly when it has an archimedean place
  (`TauCeti.IsGlobalField.charZero_iff_exists_isArchimedean`), and for a family as in the axioms,
  exactly when some member of the family is archimedean
  (`TauCeti.IsProductFormulaFamily.charZero_iff_exists_not_isNonarchimedean`); there are finitely
  many archimedean members (`TauCeti.IsProductFormulaFamily.finite_setOf_not_isNonarchimedean`);
* in positive characteristic, the elements algebraic over the prime field, or over any finite
  subfield `F`, form a finite field (`TauCeti.IsGlobalField.finite_algebraicClosure`) which is
  not all of `K` (`TauCeti.IsGlobalField.algebraicClosure_ne_top`): it is the field of constants
  of the family (`TauCeti.IsProductFormulaFamily.constants_eq_algebraicClosure`); more
  generally, the elements integral over a finite ring form a finite set
  (`TauCeti.IsGlobalField.finite_setOf_isIntegral`).

In characteristic zero, a family with no archimedean member would have every member at most `1` on
the integers, so the integers would lie in its field of constants, which embeds into the finite
residue field of the member satisfying Axiom 2.

The real and the `p`-adic absolute values of `ℚ` satisfy Axiom 2
(`Rat.AbsoluteValue.satisfiesAxiomTwo_real`, `Rat.AbsoluteValue.satisfiesAxiomTwo_padic`).

## Main definitions

* `AbsoluteValue.SatisfiesAxiomTwo`: Axiom 2 of Artin and Whaples for one absolute value.
* `TauCeti.IsGlobalField K`: `K` carries a product formula family with a member satisfying
  Axiom 2.

## References

* E. Artin and G. Whaples, *Axiomatic characterization of fields by the product formula for
  valuations*, Bull. Amer. Math. Soc. 51 (1945), 469–492, §§1–2.
* E. Artin, *Algebraic Numbers and Algebraic Functions*, Gordon and Breach, 1967, Chapter 12.
-/

public section

namespace AbsoluteValue

section Ring

variable {R : Type*} [Ring R] {v : AbsoluteValue R ℝ}

/-- **Axiom 2** of Artin and Whaples for one absolute value: it is archimedean, or it is
nonarchimedean, discrete (`AbsoluteValue.IsDiscrete`) and has finite residue field
(`AbsoluteValue.HasFiniteResidueField`). -/
def SatisfiesAxiomTwo (v : AbsoluteValue R ℝ) : Prop :=
  ¬ IsNonarchimedean v ∨ IsNonarchimedean v ∧ v.IsDiscrete ∧ v.HasFiniteResidueField

/-- The defining property of Axiom 2. -/
theorem satisfiesAxiomTwo_iff : v.SatisfiesAxiomTwo ↔
    ¬ IsNonarchimedean v ∨ IsNonarchimedean v ∧ v.IsDiscrete ∧ v.HasFiniteResidueField :=
  Iff.rfl

/-- An archimedean absolute value satisfies Axiom 2. -/
theorem satisfiesAxiomTwo_of_not_isNonarchimedean (hv : ¬ IsNonarchimedean v) :
    v.SatisfiesAxiomTwo :=
  .inl hv

/-- A nonarchimedean absolute value satisfies Axiom 2 if and only if it is discrete and has finite
residue field. -/
theorem satisfiesAxiomTwo_iff_of_isNonarchimedean (hv : IsNonarchimedean v) :
    v.SatisfiesAxiomTwo ↔ v.IsDiscrete ∧ v.HasFiniteResidueField := by
  simp [satisfiesAxiomTwo_iff, hv]

/-- A nonarchimedean absolute value satisfying Axiom 2 is discrete. -/
theorem SatisfiesAxiomTwo.isDiscrete (h : v.SatisfiesAxiomTwo) (hv : IsNonarchimedean v) :
    v.IsDiscrete :=
  ((satisfiesAxiomTwo_iff_of_isNonarchimedean hv).1 h).1

/-- A nonarchimedean absolute value satisfying Axiom 2 has finite residue field. -/
theorem SatisfiesAxiomTwo.hasFiniteResidueField (h : v.SatisfiesAxiomTwo)
    (hv : IsNonarchimedean v) : v.HasFiniteResidueField :=
  ((satisfiesAxiomTwo_iff_of_isNonarchimedean hv).1 h).2

end Ring

/-- Equivalent absolute values satisfy Axiom 2 simultaneously. -/
theorem IsEquiv.satisfiesAxiomTwo_iff {K : Type*} [Field K] {v w : AbsoluteValue K ℝ}
    (h : v.IsEquiv w) : v.SatisfiesAxiomTwo ↔ w.SatisfiesAxiomTwo := by
  simp only [AbsoluteValue.satisfiesAxiomTwo_iff, h.isNonarchimedean_iff, h.isDiscrete_iff,
    h.hasFiniteResidueField_iff]

end AbsoluteValue

/-! ### The standard absolute values of `ℚ` -/

namespace Rat.AbsoluteValue

/-- The real absolute value of `ℚ` satisfies Axiom 2: it is archimedean. -/
theorem satisfiesAxiomTwo_real : real.SatisfiesAxiomTwo :=
  AbsoluteValue.satisfiesAxiomTwo_of_not_isNonarchimedean not_isNonarchimedean_real

variable (p : ℕ) [Fact p.Prime]

/-- The `p`-adic absolute value of `ℚ` satisfies Axiom 2: it is nonarchimedean, discrete and has
finite residue field. -/
theorem satisfiesAxiomTwo_padic : (padic p).SatisfiesAxiomTwo :=
  (AbsoluteValue.satisfiesAxiomTwo_iff_of_isNonarchimedean (isNonarchimedean_padic p)).2
    ⟨isDiscrete_padic p, hasFiniteResidueField_padic p⟩

end Rat.AbsoluteValue

namespace TauCeti

universe u

/-- A **global field** in the sense of Artin and Whaples: a field with a product formula family
(Axiom 1, `TauCeti.IsProductFormulaFamily`) one of whose members satisfies Axiom 2
(`AbsoluteValue.SatisfiesAxiomTwo`). The family is indexed by a type in the universe of `K`; a
family indexed by any type gives one so indexed
(`TauCeti.IsGlobalField.of_isProductFormulaFamily`). -/
class IsGlobalField (K : Type u) [Field K] : Prop where
  /-- `K` has a product formula family with a member satisfying Axiom 2. -/
  exists_isProductFormulaFamily : ∃ (ι : Type u) (v : ι → AbsoluteValue K ℝ) (e : ι → ℝ),
    IsProductFormulaFamily v e ∧ ∃ i, (v i).SatisfiesAxiomTwo

variable {K : Type u} [Field K]

namespace IsProductFormulaFamily

variable {ι : Type*} {v : ι → AbsoluteValue K ℝ} {e : ι → ℝ}

/-- A field with a product formula family one of whose members satisfies Axiom 2 has
characteristic zero exactly when some member of the family is archimedean. -/
theorem charZero_iff_exists_not_isNonarchimedean (h : IsProductFormulaFamily v e) {i : ι}
    (hi : (v i).SatisfiesAxiomTwo) : CharZero K ↔ ∃ j, ¬ IsNonarchimedean (v j) := by
  refine ⟨fun _ ↦ ?_, fun ⟨j, hj⟩ ↦ AbsoluteValue.charZero_of_not_isNonarchimedean hj⟩
  rcases AbsoluteValue.satisfiesAxiomTwo_iff.1 hi with hi | ⟨-, -, hfin⟩
  exacts [⟨i, hi⟩, h.exists_not_isNonarchimedean hfin]

end IsProductFormulaFamily

namespace IsGlobalField

/-- A field with a product formula family, indexed by a type in any universe, one of whose members
satisfies Axiom 2, is a global field. The members of a product formula family are pairwise
distinct, so the family can be reindexed by the set of its members. -/
theorem of_isProductFormulaFamily {ι : Type*} {v : ι → AbsoluteValue K ℝ} {e : ι → ℝ}
    (h : IsProductFormulaFamily v e) {i : ι} (hi : (v i).SatisfiesAxiomTwo) : IsGlobalField K := by
  have hinj : Function.Injective v := fun a b hab ↦ by
    by_contra hne
    exact h.not_isEquiv hne (hab ▸ .refl _)
  let σ := Equiv.ofInjective v hinj
  refine ⟨⟨Set.range v, v ∘ σ.symm, e ∘ σ.symm, h.comp_equiv σ.symm, σ i, ?_⟩⟩
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hi

variable [IsGlobalField K]

/-- A global field is infinite. -/
instance (priority := 100) infinite : Infinite K := by
  obtain ⟨ι, v, e, h, i, -⟩ := exists_isProductFormulaFamily (K := K)
  have : Nonempty ι := ⟨i⟩
  exact h.infinite

/-- A global field has characteristic zero exactly when it has an archimedean place. -/
theorem charZero_iff_exists_isArchimedean :
    CharZero K ↔ ∃ w : Field.Place K, w.IsArchimedean := by
  refine ⟨fun hK ↦ ?_, fun ⟨w, hw⟩ ↦ Field.Place.charZero_of_isArchimedean hw⟩
  obtain ⟨ι, v, e, h, i, hi⟩ := exists_isProductFormulaFamily (K := K)
  obtain ⟨j, hj⟩ := (h.charZero_iff_exists_not_isNonarchimedean hi).1 hK
  exact ⟨Field.Place.mk (v j) (h.isNontrivial j), Field.Place.isArchimedean_mk_iff.2 hj⟩

variable (F : Type*) [Field F] [Finite F] [Algebra F K]

/-- A global field `K` with a finite subfield `F` has a product formula family, indexed by a
nonempty type, of nonarchimedean members whose field of constants is finite and equal to the
algebraic closure of `F` in `K`. -/
private theorem exists_constants_eq_algebraicClosure :
    ∃ (ι : Type u) (v : ι → AbsoluteValue K ℝ) (e : ι → ℝ) (h : IsProductFormulaFamily v e)
      (hv : ∀ i, IsNonarchimedean (v i)) (_ : Nonempty ι),
      Finite (h.constants hv) ∧ h.constants hv = (algebraicClosure F K).toSubfield := by
  obtain ⟨ι, v, e, h, i, hi⟩ := exists_isProductFormulaFamily (K := K)
  -- `K` has the positive characteristic of `F`, so every absolute value on it is nonarchimedean.
  have : CharP K (ringChar F) := charP_of_injective_algebraMap (algebraMap F K).injective _
  have : NeZero (ringChar F) := ⟨CharP.char_ne_zero_of_finite F (ringChar F)⟩
  have hv (j : ι) : IsNonarchimedean (v j) :=
    AbsoluteValue.isNonarchimedean_of_charP (ringChar F) (v j)
  have hfin := ((AbsoluteValue.satisfiesAxiomTwo_iff_of_isNonarchimedean (hv i)).1 hi).2
  exact ⟨ι, v, e, h, hv, ⟨i⟩, h.finite_constants hv hfin,
    h.constants_eq_algebraicClosure hv F hfin⟩

/-- In a global field, the elements algebraic over a finite subfield `F` form a finite field. Such
an `F` exists exactly in positive characteristic, for instance the prime field `ZMod p`. -/
theorem finite_algebraicClosure : Finite (algebraicClosure F K) := by
  obtain ⟨ι, v, e, h, hv, -, hfin, heq⟩ := exists_constants_eq_algebraicClosure (K := K) F
  have hmem (x : K) : x ∈ h.constants hv ↔ x ∈ algebraicClosure F K := by
    rw [heq, IntermediateField.mem_toSubfield]
  exact Finite.of_equiv _ (Equiv.subtypeEquivRight hmem)

/-- A global field is not algebraic over a finite subfield. -/
theorem algebraicClosure_ne_top : algebraicClosure F K ≠ ⊤ := fun htop ↦ by
  obtain ⟨ι, v, e, h, hv, hι, -, heq⟩ := exists_constants_eq_algebraicClosure (K := K) F
  rw [htop, IntermediateField.top_toSubfield, h.constants_eq_top_iff hv] at heq
  exact not_isEmpty_of_nonempty ι heq

/-- **The elements of a global field integral over a finite ring form a finite set**, for a finite
commutative ring `R` such as `ZMod p`: they are constants of a family as in the axioms, whose field
of constants is finite (`TauCeti.IsProductFormulaFamily.mem_constants_iff_isIntegral_of_finite`). -/
theorem finite_setOf_isIntegral (R : Type*) [CommRing R] [Finite R] [Algebra R K] :
    {x : K | IsIntegral R x}.Finite := by
  obtain ⟨ι, v, e, h, i, hi⟩ := exists_isProductFormulaFamily (K := K)
  -- `K` has positive characteristic, since the finite ring `R` does.
  have hK : ¬ CharZero K := fun _ ↦
    have := CharZero.of_module (R := R) K
    not_finite R
  have hv : ∀ j, IsNonarchimedean (v j) := fun j ↦ by
    by_contra hj
    exact hK ((h.charZero_iff_exists_not_isNonarchimedean hi).2 ⟨j, hj⟩)
  have := h.finite_constants hv (hi.hasFiniteResidueField (hv i))
  refine (Set.toFinite (h.constants hv : Set K)).subset fun x hx ↦ ?_
  exact (h.mem_constants_iff_isIntegral_of_finite hv R).2 hx

end IsGlobalField

end TauCeti
