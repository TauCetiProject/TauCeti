/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ArithmeticEquivalence.Perlis
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.NormalClosure
import TauCeti.NumberTheory.NumberField.SplittingField

/-!
# Conjugate elements for arithmetically equivalent fields

Given two embeddings into a Galois extension of the rationals, every automorphism fixing the
first image has a conjugate fixing the second if the source fields are arithmetically equivalent.
This supplies the single conjugating element used in Uchida's argument. The conjugator may
depend on the automorphism.

* `AlgHom.dedekindZeta_eq_iff_almostConjugate` expresses Perlis' criterion in terms of the
  chosen embeddings into a Galois number field.
* `TauCeti.finrank_eq_of_dedekindZeta_eq` compares absolute degrees without a chosen
  common overfield.
* `IntermediateField.exists_conj_mem_fixingSubgroup_of_dedekindZeta_eq` allows even an
  infinite Galois ambient extension.
* `IntermediateField.eq_of_dedekindZeta_eq_of_normal` identifies the two subfields
  in an arbitrary common overfield when the first is normal.

## References

* R. Perlis, *On the equation ζ_K(s) = ζ_K′(s)*, J. Number Theory 9 (1977), §1.
* A. Corato and M. Saïdi, *The m-step solvable Hom-form of birational anabelian geometry
  for number fields*, arXiv:2307.07834v1, §4, Propositions 4.8–4.9 and Theorem 4.10.
-/

public section

open IntermediateField NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-- Perlis' criterion for arbitrary embeddings of two number fields into a Galois number
field. The zeta functions are those of the source fields. -/
theorem AlgHom.dedekindZeta_eq_iff_almostConjugate {N : Type*} [Field N] [NumberField N]
    [IsGalois ℚ N] (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N) :
    dedekindZeta K = dedekindZeta L ↔
      i.fieldRange.fixingSubgroup.AlmostConjugate j.fieldRange.fixingSubgroup := by
  rw [← Subgroup.dedekindZeta_eq_iff_almostConjugate,
    InfiniteGalois.fixedField_fixingSubgroup, InfiniteGalois.fixedField_fixingSubgroup,
    i.equivFieldRange.toRingEquiv.dedekindZeta_eq, j.equivFieldRange.toRingEquiv.dedekindZeta_eq]

/-- Arithmetically equivalent number fields have the same absolute degree. -/
theorem TauCeti.finrank_eq_of_dedekindZeta_eq (h : dedekindZeta K = dedekindZeta L) :
    Module.finrank ℚ K = Module.finrank ℚ L := by
  obtain ⟨N, _, _, _, ⟨i⟩, ⟨j⟩⟩ := exists_isGalois_nonempty_algHom K L
  have ha := (i.dedekindZeta_eq_iff_almostConjugate j).mp h
  calc
    Module.finrank ℚ K = Module.finrank ℚ i.fieldRange := i.equivFieldRange.toLinearEquiv.finrank_eq
    _ = Module.finrank ℚ j.fieldRange := by
      simpa only [finrank_eq_fixingSubgroup_index N] using ha.index_eq
    _ = Module.finrank ℚ L := j.equivFieldRange.toLinearEquiv.finrank_eq.symm

namespace IntermediateField

variable {Ω : Type*} [Field Ω] [CharZero Ω] (E F : IntermediateField ℚ Ω)
  [NumberField E] [NumberField F]

/-- In a Galois extension of the rationals, an automorphism fixing one of two arithmetically
equivalent number fields has a conjugate fixing the other. -/
theorem exists_conj_mem_fixingSubgroup_of_dedekindZeta_eq [IsGalois ℚ Ω]
    (h : dedekindZeta E = dedekindZeta F)
    {σ : Gal(Ω/ℚ)} (hσ : σ ∈ E.fixingSubgroup) :
    ∃ τ : Gal(Ω/ℚ), τ * σ * τ⁻¹ ∈ F.fixingSubgroup := by
  -- Apply Perlis inside the finite Galois closure of the compositum.
  let N := normalClosure ℚ ↥(E ⊔ F) Ω
  have : NumberField N := .of_module_finite ℚ N
  have hE : E ≤ N := le_sup_left.trans (le_normalClosure _)
  have hF : F ≤ N := le_sup_right.trans (le_normalClosure _)
  -- The range of each inclusion is the corresponding restricted intermediate field.
  have ha := ((inclusion hE).dedekindZeta_eq_iff_almostConjugate (inclusion hF)).mp h
  -- Lift the conjugator, retaining the original automorphism upstairs.
  rw [← lift_restrict hE, fixingSubgroup_lift, Subgroup.mem_comap] at hσ
  obtain ⟨a, ha⟩ := ha.exists_conj_mem hσ
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω a
  refine ⟨τ, ?_⟩
  rw [← lift_restrict hF, fixingSubgroup_lift, Subgroup.mem_comap, map_mul, map_mul, map_inv]
  exact ha

/-- A normal number field is the only subfield in its arithmetic equivalence class
inside any common overfield of the rationals. -/
theorem eq_of_dedekindZeta_eq_of_normal [Normal ℚ E] (h : dedekindZeta E = dedekindZeta F) :
    E = F := by
  refine eq_of_le_of_finrank_eq ?_ (TauCeti.finrank_eq_of_dedekindZeta_eq h)
  obtain ⟨N, _, _, A, B, ⟨i⟩, ⟨j⟩, hle⟩ := E.exists_common_galois_model F
  have : Normal ℚ A := Normal.of_algEquiv i
  have hBA : dedekindZeta B = dedekindZeta A := by
    rw [← j.toRingEquiv.dedekindZeta_eq, ← i.toRingEquiv.dedekindZeta_eq, h]
  apply hle.mpr
  rw [← InfiniteGalois.fixedField_fixingSubgroup B, le_fixedField_iff_le_fixingSubgroup]
  intro σ hσ
  obtain ⟨τ, hτ⟩ := B.exists_conj_mem_fixingSubgroup_of_dedekindZeta_eq A hBA hσ
  -- Normality makes membership independent of the conjugating element.
  simpa only [inv_mul_cancel_left] using Subgroup.Normal.mem_comm
    (inferInstance : A.fixingSubgroup.Normal) hτ

end IntermediateField
