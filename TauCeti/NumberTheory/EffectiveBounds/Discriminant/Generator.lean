/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import TauCeti.Analysis.Polynomial.DiscriminantBound
import TauCeti.NumberTheory.EffectiveBounds.Discriminant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Discriminant bounds from an integral generator of a number field

Let `α` be an algebraic integer that generates the number field `K` over `ℚ`. The powers of `α`
form a `ℚ`-basis of `K` that consists of algebraic integers, so the field discriminant is bounded
by the discriminant of the minimal polynomial of `α`, and hence by the absolute values of the
conjugates of `α`.

## Main results

* `NumberField.abs_discr_le_abs_discr_minpoly`: `|d_K| ≤ |disc (minpoly ℤ α)|`.
* `NumberField.abs_discr_le_two_mul_pow_of_forall_norm_le`: if `‖φ α‖ ≤ r` for every complex
  embedding `φ`, then `|d_K| ≤ (2 * r) ^ (d * (d - 1))`, where `d = [K : ℚ]`.
-/

public section

open Module Polynomial

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {α : K}

/-- If `α` is an algebraic integer with `ℚ[α] = K`, then the absolute value of the discriminant of
`K` is at most that of the discriminant of the minimal polynomial of `α` over `ℤ`. -/
theorem abs_discr_le_abs_discr_minpoly (hα : IsIntegral ℤ α)
    (htop : Algebra.adjoin ℚ {α} = ⊤) : |discr K| ≤ |(minpoly ℤ α).discr| := by
  let pb : PowerBasis ℚ K := PowerBasis.ofAdjoinEqTop' (hα.tower_top (A := ℚ)) htop
  have hgen : pb.gen = α := PowerBasis.ofAdjoinEqTop'_gen _ _
  have h := abs_discr_le_of_basis_isIntegral pb.basis fun i ↦ by
    rw [pb.basis_eq_pow, hgen]
    exact hα.pow _
  rw [Algebra.discr_powerBasis_eq_minpoly_discr, hgen,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα,
    (minpoly.monic hα).discr_map, eq_intCast] at h
  exact_mod_cast h

/-- If `α` is an algebraic integer with `ℚ[α] = K` and `‖φ α‖ ≤ r` for every complex embedding
`φ` of `K`, then `|d_K| ≤ (2 * r) ^ (d * (d - 1))`, where `d = [K : ℚ]`. -/
theorem abs_discr_le_two_mul_pow_of_forall_norm_le (hα : IsIntegral ℤ α)
    (htop : Algebra.adjoin ℚ {α} = ⊤) {r : ℝ} (hr : ∀ φ : K →+* ℂ, ‖φ α‖ ≤ r) :
    |(discr K : ℝ)| ≤ (2 * r) ^ (finrank ℚ K * (finrank ℚ K - 1)) := by
  have hmon := (minpoly.monic hα).map (algebraMap ℤ ℂ)
  have hmapQ : (minpoly ℚ α).map (algebraMap ℚ ℂ) = (minpoly ℤ α).map (algebraMap ℤ ℂ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq]
  have hdeg : ((minpoly ℤ α).map (algebraMap ℤ ℂ)).natDegree = finrank ℚ K := by
    let pb : PowerBasis ℚ K := PowerBasis.ofAdjoinEqTop' (hα.tower_top (A := ℚ)) htop
    have hgen : pb.gen = α := PowerBasis.ofAdjoinEqTop'_gen _ _
    rw [← hmapQ, natDegree_map, pb.finrank, ← pb.natDegree_minpoly, hgen]
  have hroots : ∀ x ∈ ((minpoly ℤ α).map (algebraMap ℤ ℂ)).roots, ‖x‖ ≤ r := fun x hx ↦ by
    have hx' : x ∈ (minpoly ℚ α).rootSet ℂ := by
      rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, aroots_def, hmapQ]
      exact hx
    rw [← Embeddings.range_eval_eq_rootSet_minpoly K ℂ α] at hx'
    obtain ⟨φ, rfl⟩ := hx'
    exact hr φ
  have hbound := (IsAlgClosed.splits ((minpoly ℤ α).map (algebraMap ℤ ℂ))).norm_discr_le hroots
  have hdiscr : ‖((minpoly ℤ α).map (algebraMap ℤ ℂ)).discr‖ = |((minpoly ℤ α).discr : ℝ)| := by
    rw [(minpoly.monic hα).discr_map, eq_intCast, Complex.norm_intCast]
  rw [hmon.leadingCoeff, norm_one, one_pow, one_mul, hdeg, hdiscr] at hbound
  refine le_trans ?_ hbound
  exact_mod_cast abs_discr_le_abs_discr_minpoly hα htop

end NumberField
