/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Pointwise
public import TauCeti.NumberTheory.HilbertSymbol.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
import TauCeti.Algebra.Field.Basic
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.NumberTheory.LocalField.QuadraticForm.Ramification.Basic
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.NormalizedValuation
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Squares

/-!
# Hilbert symbols of unramified square classes and of deep units

Let `v` be a finite place of a number field `L`, possibly above `2`. This file computes two kinds of
Hilbert symbols `(u, b)_v` that do not see whether `v` lies above `2`.

* If `u ∈ Lˣ` has a square root `r` in a Galois extension `F` of `L`, and the inertia group of a
  place of `F` above `v` fixes `r`, then `√u` generates an unramified extension of `L_v`. Hence
  `(u, b)_v = 1` exactly when `u` is a square in `L_v` or `b` has even valuation. At a place not
  above `2`, the condition on `u` is that it has even valuation, and this is
  `TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_even`.
* If `(a - 1) (b - 1)` is smaller than `4` at `v`, then `(a, b)_v = 1`.

## Main results

* `TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_forall_mem_inertia`: the first computation.
* `TauCeti.even_log_valuation_of_forall_mem_inertia`: such a `u` has even valuation at `v`.
* `TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one_of_valuation_lt`: the second computation.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §63A–63B.
-/

public section

open IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField WithZero
open scoped AdicCompletionExtension Pointwise

namespace TauCeti

/-! ### Unramified square classes -/

section Unramified

variable {L F : Type*} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
  [IsGalois L F] (v : HeightOneSpectrum (𝓞 L)) (w : HeightOneSpectrum (𝓞 F))
  [w.asIdeal.LiesOver v.asIdeal] {u : Lˣ} {r : F}

/-- **The Hilbert symbol of an unramified square class.** Let `F/L` be a Galois extension of number
fields, `w ∣ v` places of `F` and `L`, and `r ∈ F` a square root of `u ∈ Lˣ` that is fixed by the
inertia group of `w` over `L`. Then `(u, b)_v = 1` exactly when `u` is a square in `L_v` or `b` has
even valuation at `v`. The place `v` may lie above `2`. -/
theorem hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_forall_mem_inertia
    (hr : r ^ 2 = algebraMap L F u) (hI : ∀ σ ∈ w.asIdeal.inertia (F ≃ₐ[L] F), σ r = r) (b : Lˣ) :
    hilbertSymbol (v.unitAtFinitePlace u) (v.unitAtFinitePlace b) = 1 ↔
      IsSquare (v.unitAtFinitePlace u) ∨ Even (log (v.valuation L (b : L))) := by
  by_cases hu : IsSquare (v.unitAtFinitePlace u)
  · simp [hu, hilbertSymbol_eq_one_of_isSquare_left]
  -- `r` lies in the fixed field `M` of its stabilizer, and `M/L` is unramified at `v`.
  let H : Subgroup (F ≃ₐ[L] F) := MulAction.stabilizer (F ≃ₐ[L] F) r
  let M := fixedField H
  have hrM : r ∈ M := (mem_fixedField_iff H r).mpr fun σ hσ ↦ hσ
  let q : HeightOneSpectrum (𝓞 M) := w.under (𝓞 M)
  have : w.asIdeal.LiesOver q.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp rfl
  have : q.asIdeal.LiesOver v.asIdeal := .tower_bot w.asIdeal q.asIdeal v.asIdeal
  let : Finite (𝓞 L ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let : Finite (𝓞 M ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  have : TauCeti.IsUnramified (v.adicCompletion L) (q.adicCompletion M) :=
    (isUnramified_adicCompletion_iff v q).mpr
      ((Ideal.ramificationIdx_under_fixedField_eq_one_iff w.asIdeal H).mpr hI)
  -- `M_q` is generated over `L_v` by `r`, so it is a quadratic extension.
  have hx2 : algebraMap M (q.adicCompletion M) ⟨r, hrM⟩ ^ 2 =
      algebraMap (v.adicCompletion L) (q.adicCompletion M) (v.unitAtFinitePlace u) := by
    rw [v.unitAtFinitePlace_apply, ← IsScalarTower.algebraMap_apply, ← map_pow,
      IsScalarTower.algebraMap_apply L M]
    exact congrArg _ (Subtype.ext hr)
  have hx := TauCeti.notMem_range_algebraMap_of_sq_eq_of_not_isSquare
    (Units.isSquare_coe_iff.not.mpr hu) hx2
  have : Algebra.IsQuadraticExtension (v.adicCompletion L) (q.adicCompletion M) := by
    refine ⟨?_⟩
    have hle := (Subgroup.relIndex_le_of_le_right (H := H)
      (le_top (a := MulAction.stabilizer (F ≃ₐ[L] F) w.asIdeal))
      (H.relIndex_top_right.trans_ne Subgroup.index_ne_zero_of_finite)).trans
        (H.relIndex_top_right.trans_le
          (Nat.le_of_dvd two_pos (index_stabilizer_dvd_two_of_sq_eq hr)))
    rw [← finrank_adicCompletion_fixedField v w H q] at hle
    refine hle.antisymm (Nat.succ_le_of_lt (lt_of_le_of_ne Module.finrank_pos fun h1 ↦ hx ?_))
    exact (Module.Free.bijective_algebraMap_of_finrank_eq_one h1.symm).2 _
  rw [hilbertSymbol_eq_one_iff_even_of_isUnramified hx hx2,
    even_normalizedValuation_unitAtFinitePlace_iff, or_iff_right hu]

/-- Let `F/L` be a Galois extension of number fields, `w ∣ v` places of `F` and `L`, and `r ∈ F` a
square root of `u ∈ Lˣ` that is fixed by the inertia group of `w` over `L`. Then `u` has even
valuation at `v`. -/
theorem even_log_valuation_of_forall_mem_inertia (hr : r ^ 2 = algebraMap L F u)
    (hI : ∀ σ ∈ w.asIdeal.inertia (F ≃ₐ[L] F), σ r = r) : Even (log (v.valuation L (u : L))) := by
  have h := (hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_forall_mem_inertia v w hr hI (-u)).mp
    (by rw [show v.unitAtFinitePlace (-u) = -v.unitAtFinitePlace u from Units.ext (by simp)]
        exact hilbertSymbol_neg_self _)
  rw [Units.val_neg, Valuation.map_neg] at h
  refine h.elim (fun ⟨c, hc⟩ ↦ ?_) id
  let : Finite (𝓞 L ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  rw [← even_normalizedValuation_unitAtFinitePlace_iff, hc, map_mul, toAdd_mul]
  exact ⟨_, rfl⟩

end Unramified

/-! ### Deep units -/

section Deep

variable {L : Type*} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))

/-- **The Hilbert symbol of deep units.** If `(a - 1) (b - 1)` has smaller absolute value than `4`
at the finite place `v` of a number field, then `(a, b)_v = 1`. -/
theorem hilbertSymbol_unitAtFinitePlace_eq_one_of_valuation_lt {a b : Lˣ}
    (h : v.valuation L (((a : L) - 1) * (b - 1)) < v.valuation L 4) :
    hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) = 1 := by
  have : Invertible (2 : v.adicCompletion L) := invertibleOfNonzero two_ne_zero
  refine hilbertSymbol_eq_one_of_isSquare_one_sub_mul ?_
  have hsq := v.isSquare_algebraMap_adicCompletion_of_valuation_sub_one_lt
    (a := 1 - ((a : L) - 1) * (b - 1)) (by rwa [sub_sub_cancel_left, Valuation.map_neg])
  simpa using hsq

end Deep

end TauCeti
