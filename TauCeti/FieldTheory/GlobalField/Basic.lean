/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.Discrete
public import TauCeti.FieldTheory.Place.ProductFormula

/-!
# Global fields

A **global field** in the sense of Artin and Whaples is a field `K` carrying a product formula
family (`TauCeti.IsProductFormulaFamily`, Axiom 1) one of whose members satisfies **Axiom 2**: it is
archimedean, or it is discrete with finite residue field. This is the class `TauCeti.IsGlobalField`.
It is a `Prop`: the places, completions and adeles of a global field are functions of the field
alone, and a number field is global through an instance
(`TauCeti.isGlobalField_of_numberField`).

This file states Axiom 2 for one absolute value and proves, uniformly from the axioms, the first
consequences used in the characterization of global fields as the number fields and the function
fields in one variable over finite fields. A product formula family with a member satisfying
Axiom 2 has an archimedean member exactly in characteristic zero: otherwise its field of constants
(`TauCeti.IsProductFormulaFamily.constants`) is defined, and it is finite because the member of
Axiom 2 then has finite residue field (`TauCeti.IsProductFormulaFamily.finite_constants`). In
positive characteristic this field of constants is the algebraic closure of the prime field
(`TauCeti.IsProductFormulaFamily.mem_constants_iff_isIntegral_of_finite`).

## Main definitions

* `AbsoluteValue.SatisfiesAxiomTwo`: an absolute value is archimedean, or discrete with finite
  residue field.
* `TauCeti.IsGlobalField`: a field with a product formula family, indexed by a type in the universe
  of the field, one of whose members satisfies Axiom 2.

## Main results

* `AbsoluteValue.IsEquiv.satisfiesAxiomTwo_iff`: Axiom 2 depends only on the place.
* `TauCeti.IsProductFormulaFamily.charZero_iff_exists_not_isNonarchimedean`: a product formula
  family with a member satisfying Axiom 2 has an archimedean member exactly in characteristic zero.
  The archimedean members are then the members restricting to `ℚ` as the real absolute value
  (`Rat.AbsoluteValue.under_isEquiv_real_iff`), and there are finitely many of them
  (`TauCeti.IsProductFormulaFamily.finite_setOf_not_isNonarchimedean`).
* `TauCeti.IsGlobalField.of_isProductFormulaFamily`: a product formula family indexed by any type,
  with a member satisfying Axiom 2, makes `K` a global field.
* `TauCeti.IsGlobalField.infinite`, `TauCeti.IsGlobalField.charZero_iff_exists_isArchimedean` and
  `TauCeti.IsGlobalField.finite_setOf_isIntegral`: a global field is infinite, has characteristic
  zero exactly when it has an archimedean place, and its elements integral over a finite ring, such
  as `ZMod p`, form a finite set.

## References

* E. Artin and G. Whaples, *Axiomatic characterization of fields by the product formula for
  valuations*, Bull. Amer. Math. Soc. 51 (1945), 469–492, §§1–2.
* E. Artin, *Algebraic Numbers and Algebraic Functions*, Gordon and Breach, 1967, Chapter 12.
-/

public section

universe u

namespace AbsoluteValue

/-- **Axiom 2** of Artin and Whaples for one absolute value: it is archimedean, or it is discrete
(`AbsoluteValue.IsDiscrete`) with finite residue field (`AbsoluteValue.HasFiniteResidueField`). -/
def SatisfiesAxiomTwo {R : Type*} [Ring R] (v : AbsoluteValue R ℝ) : Prop :=
  ¬ IsNonarchimedean v ∨ v.IsDiscrete ∧ v.HasFiniteResidueField

/-- The defining condition of `AbsoluteValue.SatisfiesAxiomTwo`. -/
theorem satisfiesAxiomTwo_iff {R : Type*} [Ring R] {v : AbsoluteValue R ℝ} :
    v.SatisfiesAxiomTwo ↔ ¬ IsNonarchimedean v ∨ v.IsDiscrete ∧ v.HasFiniteResidueField :=
  Iff.rfl

variable {K : Type*} [Field K] {v w : AbsoluteValue K ℝ}

/-- Equivalent absolute values satisfy Axiom 2 simultaneously, so Axiom 2 is a property of a
place. -/
theorem IsEquiv.satisfiesAxiomTwo_iff (h : v.IsEquiv w) :
    v.SatisfiesAxiomTwo ↔ w.SatisfiesAxiomTwo := by
  simp only [SatisfiesAxiomTwo, h.isNonarchimedean_iff, h.isDiscrete_iff,
    h.hasFiniteResidueField_iff]

/-- A nonarchimedean absolute value satisfying Axiom 2 is discrete. -/
theorem SatisfiesAxiomTwo.isDiscrete (h : v.SatisfiesAxiomTwo) (hv : IsNonarchimedean v) :
    v.IsDiscrete :=
  (h.resolve_left (not_not_intro hv)).1

/-- A nonarchimedean absolute value satisfying Axiom 2 has finite residue field. -/
theorem SatisfiesAxiomTwo.hasFiniteResidueField (h : v.SatisfiesAxiomTwo)
    (hv : IsNonarchimedean v) : v.HasFiniteResidueField :=
  (h.resolve_left (not_not_intro hv)).2

end AbsoluteValue

namespace TauCeti

variable {K : Type*} [Field K] {ι : Type*} {v : ι → AbsoluteValue K ℝ} {e : ι → ℝ}

namespace IsProductFormulaFamily

variable (h : IsProductFormulaFamily v e)
include h

/-- **The characteristic is detected by the archimedean members.** A product formula family with a
member satisfying Axiom 2 has an archimedean member exactly when `K` has characteristic zero.
Otherwise every member is nonarchimedean, so the field of constants is a finite subfield, which is
impossible in characteristic zero. -/
theorem charZero_iff_exists_not_isNonarchimedean {i : ι} (hi : (v i).SatisfiesAxiomTwo) :
    CharZero K ↔ ∃ j, ¬ IsNonarchimedean (v j) := by
  refine ⟨fun _ ↦ ?_, fun ⟨j, hj⟩ ↦ AbsoluteValue.charZero_of_not_isNonarchimedean hj⟩
  by_contra! hv
  have := h.finite_constants hv (hi.hasFiniteResidueField (hv i))
  exact not_finite_iff_infinite.2 (Infinite.of_injective
    (fun n : ℕ ↦ (⟨n, natCast_mem _ n⟩ : h.constants hv))
    fun m n hmn ↦ Nat.cast_injective (congrArg Subtype.val hmn)) this

end IsProductFormulaFamily

/-- A **global field** in the sense of Artin and Whaples: a field with a product formula family
(Axiom 1) one of whose members is archimedean, or discrete with finite residue field (Axiom 2).
The index type lies in the universe of `K`, which loses nothing: the members of a product formula
family are distinct absolute values, so it can be indexed by a set of them
(`TauCeti.IsGlobalField.of_isProductFormulaFamily`). -/
class IsGlobalField (K : Type u) [Field K] : Prop where
  /-- A global field has a product formula family with a member satisfying Axiom 2. -/
  exists_isProductFormulaFamily : ∃ (ι : Type u) (v : ι → AbsoluteValue K ℝ) (e : ι → ℝ),
    IsProductFormulaFamily v e ∧ ∃ i, (v i).SatisfiesAxiomTwo

namespace IsGlobalField

/-- A product formula family indexed by a type in any universe, with a member satisfying Axiom 2,
makes `K` a global field. -/
theorem of_isProductFormulaFamily {K : Type u} [Field K] {ι : Type*}
    {v : ι → AbsoluteValue K ℝ} {e : ι → ℝ} (h : IsProductFormulaFamily v e) (i : ι)
    (hi : (v i).SatisfiesAxiomTwo) : IsGlobalField K := by
  have hinj : Function.Injective v := fun j k hjk ↦ by
    by_contra hne
    exact h.not_isEquiv hne (hjk ▸ .rfl)
  let σ := Equiv.ofInjective v hinj
  refine ⟨⟨Set.range v, v ∘ σ.symm, e ∘ σ.symm, h.comp_equiv σ.symm, σ i, ?_⟩⟩
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hi

variable {K : Type u} [Field K] [IsGlobalField K]

/-- A global field is infinite. -/
instance (priority := 100) infinite : Infinite K := by
  obtain ⟨ι, v, e, h, i, -⟩ := exists_isProductFormulaFamily (K := K)
  have : Nonempty ι := ⟨i⟩
  exact h.infinite

/-- A global field has characteristic zero exactly when it has an archimedean place. -/
theorem charZero_iff_exists_isArchimedean : CharZero K ↔ ∃ w : Field.Place K, w.IsArchimedean := by
  refine ⟨fun hK ↦ ?_, fun ⟨w, hw⟩ ↦ Field.Place.charZero_of_isArchimedean hw⟩
  obtain ⟨ι, v, e, h, i, hi⟩ := exists_isProductFormulaFamily (K := K)
  obtain ⟨j, hj⟩ := (h.charZero_iff_exists_not_isNonarchimedean hi).1 hK
  exact ⟨Field.Place.mk (v j) (h.isNontrivial j), Field.Place.isArchimedean_mk_iff.2 hj⟩

/-- **The algebraic closure of a finite field in a global field is finite**: for a finite ring `R`,
for instance `ZMod p`, the elements of a global field integral over `R` form a finite set. -/
theorem finite_setOf_isIntegral (R : Type*) [CommRing R] [Finite R] [Algebra R K] :
    {x : K | IsIntegral R x}.Finite := by
  obtain ⟨ι, v, e, h, i, hi⟩ := exists_isProductFormulaFamily (K := K)
  -- `K` has positive characteristic, since `ℕ → R → K` is not injective.
  have hK : ¬ CharZero K := fun _ ↦ by
    obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ ↦ (n : R)
    exact hmn (Nat.cast_injective (R := K) (by simpa using congrArg (algebraMap R K) h))
  have hv : ∀ j, IsNonarchimedean (v j) := fun j ↦ by
    by_contra hj
    exact hK ((h.charZero_iff_exists_not_isNonarchimedean hi).2 ⟨j, hj⟩)
  have := h.finite_constants hv (hi.hasFiniteResidueField (hv i))
  refine (Set.toFinite (h.constants hv : Set K)).subset fun x hx ↦ ?_
  exact (h.mem_constants_iff_isIntegral_of_finite hv R (hi.hasFiniteResidueField (hv i))).2 hx

end IsGlobalField

end TauCeti
