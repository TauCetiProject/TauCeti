/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HilbertSymbol.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
import TauCeti.Algebra.Field.Basic
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.NumberTheory.LocalField.QuadraticForm.Ramification.Basic
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Dyadic
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Ramification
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
* If `(a - 1) (b - 1)` is smaller than `4` at `v`, then `(a, b)_v = 1`. It follows that the symbols
  of elements of `1 + 2ℤ[√a]` are trivial above `2` if `a ≡ 3 mod 4`.

## Main results

The following are in the namespace `IsDedekindDomain.HeightOneSpectrum`.

* `hilbertSymbol_unitAtFinitePlace_eq_one_iff_of_forall_mem_inertia`: the first computation.
* `even_log_valuation_of_forall_mem_inertia`: such a `u` has even valuation at `v`.
* `hilbertSymbol_eq_one_of_valued_lt`, `hilbertSymbol_unitAtFinitePlace_eq_one_of_valuation_lt`: the
  second computation, for elements of `L_v` and of `L`.
* `hilbertSymbol_unitAtFinitePlace_eq_one_of_eq_one_add_two_mul`: the symbols of elements of
  `1 + 2ℤ[√a]` for `a ≡ 3 mod 4`.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §63A–63B.
-/

public section

open IntermediateField NumberField TauCeti WithZero
open scoped AdicCompletionExtension Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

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
  have hrM : r ∈ M := mem_fixedField_stabilizer r
  let q : HeightOneSpectrum (𝓞 M) := w.under (𝓞 M)
  have : w.asIdeal.LiesOver q.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp rfl
  have : q.asIdeal.LiesOver v.asIdeal := .tower_bot w.asIdeal q.asIdeal v.asIdeal
  let : Finite (𝓞 L ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let : Finite (𝓞 M ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  have : TauCeti.IsUnramified (v.adicCompletion L) (q.adicCompletion M) :=
    (isUnramified_adicCompletion_iff v q).mpr
      ((Ideal.ramificationIdx_under_fixedField_eq_one_iff w.asIdeal H).mpr fun σ hσ ↦ by
        rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, hI σ hσ])
  -- `M_q` is generated over `L_v` by `r`, so it is a quadratic extension.
  have hx2 : algebraMap M (q.adicCompletion M) ⟨r, hrM⟩ ^ 2 =
      algebraMap (v.adicCompletion L) (q.adicCompletion M) (v.unitAtFinitePlace u) := by
    rw [v.unitAtFinitePlace_apply, ← IsScalarTower.algebraMap_apply, ← map_pow,
      IsScalarTower.algebraMap_apply L M]
    refine congrArg _ (Subtype.ext ?_)
    rw [IntermediateField.coe_pow, IntermediateField.coe_algebraMap_apply, hr]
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
  refine h.elim (fun hsq ↦ ?_) id
  let : Finite (𝓞 L ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  rw [← even_normalizedValuation_unitAtFinitePlace_iff]
  exact even_toAdd_normalizedValuation_of_isSquare hsq

end Unramified

/-! ### Deep units -/

section Deep

/-- **The Hilbert symbol of deep units.** Let `v` be a nonzero prime of a Dedekind domain with
fraction field `K`. If `(a - 1) (b - 1)` has smaller absolute value than `4` in the completion
`K_v`, then `(a, b)_v = 1`. -/
theorem hilbertSymbol_eq_one_of_valued_lt {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) {a b : (v.adicCompletion K)ˣ}
    (h : Valued.v (((a : v.adicCompletion K) - 1) * (b - 1)) <
      Valued.v (4 : v.adicCompletion K)) : hilbertSymbol a b = 1 := by
  have h2 : (2 : v.adicCompletion K) ≠ 0 := fun h2 ↦ by
    have h4 : (4 : v.adicCompletion K) = 0 := by linear_combination 2 * h2
    simp [h4] at h
  have : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero h2
  refine hilbertSymbol_eq_one_of_isSquare_one_sub_mul (v.isSquare_of_valued_sub_one_lt ?_)
  rwa [sub_sub_cancel_left, Valuation.map_neg]

variable {L : Type*} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))

/-- **The Hilbert symbol of deep units of `L`.** If `(a - 1) (b - 1)`, for `a, b ∈ Lˣ`, has smaller
absolute value than `4` at the finite place `v` of the number field `L`, then `(a, b)_v = 1`. -/
theorem hilbertSymbol_unitAtFinitePlace_eq_one_of_valuation_lt {a b : Lˣ}
    (h : v.valuation L (((a : L) - 1) * (b - 1)) < v.valuation L 4) :
    hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) = 1 := by
  refine v.hilbertSymbol_eq_one_of_valued_lt ?_
  rw [← valuedAdicCompletion_algebraMap, ← valuedAdicCompletion_algebraMap] at h
  simpa only [unitAtFinitePlace_apply, map_mul, map_sub, map_one, map_ofNat] using h

section SquareRoot

variable [v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})] {a : ℤ} {α : L} {A B : Lˣ} {m n k l : ℤ}

/-- For odd `a`, the elements `A = 1 + 2 (m + n √a)` with `m + n` even and `B` of `1 + 2ℤ[√a]` have
trivial symbol above `2`, since `m + n √a` lies in the maximal ideal. -/
private theorem hilbertSymbol_eq_one_of_even_add (ha : Odd a) (hα : α ^ 2 = a)
    (hA : (A : L) = 2 * m + 1 + 2 * n * α) (hB : (B : L) = 2 * k + 1 + 2 * l * α)
    (hmn : Even (m + n)) :
    hilbertSymbol (v.unitAtFinitePlace A) (v.unitAtFinitePlace B) = 1 := by
  have : v.asIdeal.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := by simpa
  refine v.hilbertSymbol_unitAtFinitePlace_eq_one_of_valuation_lt ?_
  obtain ⟨j, hj⟩ := hmn
  have hm : (m : L) + n * α = 2 * j + n * (α - 1) := by
    have : (m : L) + n = j + j := by exact_mod_cast hj
    linear_combination this
  have hα1 := v.valuation_sub_one_lt_one_of_sq_eq_intCast ha hα
  have h2 : v.valuation L 2 < 1 := v.valuation_natCast_lt_one (p := 2)
  have hint := (v.valuation L).map_intCast_le_one
  have h4 : 0 < v.valuation L 4 := pos_iff_ne_zero.mpr
    ((Valuation.ne_zero_iff _).mpr (by norm_num))
  rw [show ((A : L) - 1) * (B - 1) = 4 * ((m + n * α) * (k + l * α)) by rw [hA, hB]; ring,
    map_mul, map_mul]
  refine mul_lt_of_lt_one_right h4 (mul_lt_one_of_lt_of_le ?_ ?_)
  · rw [hm]
    refine (v.valuation L).map_add_lt ?_ ?_ <;> rw [map_mul]
    exacts [mul_lt_one_of_lt_of_le h2 (hint j),
      (mul_comm _ _).trans_lt (mul_lt_one_of_lt_of_le hα1 (hint n))]
  · refine (v.valuation L).map_add_le (hint k) ?_
    rw [map_mul, (v.valuation L).map_eq_one_of_sub_one_lt_one hα1, mul_one]
    exact hint l

/-- **Symbols on `1 + 2ℤ[√a]`.** If `a ≡ 3 mod 4`, the Hilbert symbols of elements of `1 + 2ℤ[√a]`
at a place above `2` are trivial. -/
theorem hilbertSymbol_unitAtFinitePlace_eq_one_of_eq_one_add_two_mul (ha : a % 4 = 3)
    (hα : α ^ 2 = a) (hA : (A : L) = 2 * m + 1 + 2 * n * α)
    (hB : (B : L) = 2 * k + 1 + 2 * l * α) :
    hilbertSymbol (v.unitAtFinitePlace A) (v.unitAtFinitePlace B) = 1 := by
  have hodd : Odd a := Int.odd_iff.mpr (by omega)
  rcases Int.even_or_odd (m + n) with hmn | hmn
  · exact v.hilbertSymbol_eq_one_of_even_add hodd hα hA hB hmn
  -- Otherwise multiply `A = 1 + 2 (m + n √a)` by the square `a = (√a)²` to make `m + n` even.
  have hα0 : α ≠ 0 := by
    rintro rfl
    have : a = 0 := by simpa [eq_comm] using hα
    omega
  obtain ⟨j, hj⟩ : ∃ j, a = 4 * j + 3 := ⟨a / 4, by omega⟩
  rw [← hilbertSymbol_mul_sq_left _ _ (v.unitAtFinitePlace (Units.mk0 α hα0)), ← map_pow, ← map_mul]
  refine v.hilbertSymbol_eq_one_of_even_add hodd hα (m := a * m + 2 * j + 1) (n := a * n)
    ?_ hB ?_
  · have : (a : L) = 4 * j + 3 := by exact_mod_cast hj
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, hα, hA]
    push_cast
    linear_combination this
  · rw [show a * m + 2 * j + 1 + a * n = a * (m + n) + 1 + 2 * j by ring]
    exact (hodd.mul hmn).add_one.add (even_two_mul j)

end SquareRoot

end Deep

end IsDedekindDomain.HeightOneSpectrum
