/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The language of valued fields

`valLang` extends the ring language by a binary divisibility symbol
`valDvd`, as in van den Dries, *Lectures on the model theory of valued
fields*, Definition 3.26. A `ValuationSubring` of a field gives a `ValuationSubring.valStructure`
on the field, with the usual ring operations and divisibility by a multiplier in the subring.
-/

public section

namespace TauCeti

open FirstOrder FirstOrder.Language

/-- The extra relation symbols for `valLang`: a single binary divisibility symbol `dvd`. -/
inductive ValDvdRel : ℕ → Type
  | dvd : ValDvdRel 2

/-- The language `L_val` of valued fields: `Language.ring` with a binary divisibility symbol. -/
abbrev valLang : Language := Language.ring.sum ⟨fun _ => Empty, ValDvdRel⟩

/-- The valuation divisibility symbol of `valLang`, with the divisor in the first argument. -/
abbrev valDvd : valLang.Relations 2 := .inr .dvd

end TauCeti

namespace ValuationSubring

open TauCeti FirstOrder FirstOrder.Language

/-- The `valLang`-structure of a field with valuation subring `V` interprets `valDvd` on
`x, y` as the existence of an element `a ∈ V` with `a * x = y`. -/
@[instance_reducible]
def valStructure {K : Type*} [Field K] (V : ValuationSubring K) : valLang.Structure K :=
  @sumStructure Language.ring ⟨fun _ => Empty, ValDvdRel⟩ K
    (FirstOrder.Ring.compatibleRingOfRing K).toStructure
    { RelMap := fun {n} r x => match n, r with | _, .dvd => ∃ a ∈ V, a * x 0 = x 1 }

/-- Along `LHom.sumInl`, `V.valStructure` expands the usual ring structure on `K`. -/
theorem valStructure_isExpansionOn {K : Type*} [Field K] (V : ValuationSubring K) :
    @LHom.IsExpansionOn Language.ring valLang LHom.sumInl K
      (FirstOrder.Ring.compatibleRingOfRing K).toStructure V.valStructure := by
  infer_instance

/-- The ring operations in `V.valStructure` are those of `Ring.compatibleRingOfRing`. -/
@[simp]
theorem valStructure_funMap {K : Type*} [Field K] (V : ValuationSubring K) {n : ℕ}
    (f : Language.ring.Functions n) :
    @Structure.funMap valLang K V.valStructure n (.inl f) =
      @Structure.funMap Language.ring K
        (FirstOrder.Ring.compatibleRingOfRing K).toStructure n f := by
  exact Eq.refl _

/-- In `V.valStructure`, the relation `valDvd` holds exactly when a multiplier in `V`
sends the first argument to the second. -/
theorem valStructure_relMap_valDvd_iff_exists {K : Type*} [Field K] (V : ValuationSubring K)
    (x : Fin 2 → K) :
    @Structure.RelMap valLang K V.valStructure 2 valDvd x ↔ ∃ a ∈ V, a * x 0 = x 1 := Iff.rfl

/-- In `V.valStructure`, `x` divides `y` exactly when `|y| ≤ |x|`. -/
theorem valStructure_relMap_valDvd_iff_valuation_le {K : Type*} [Field K] (V : ValuationSubring K)
    (x : Fin 2 → K) :
    @Structure.RelMap valLang K V.valStructure 2 valDvd x ↔
      V.valuation (x 1) ≤ V.valuation (x 0) := by
  simp [valStructure_relMap_valDvd_iff_exists, valuation_le_iff]

/-- In `V.valStructure`, one divides `x` exactly when `x` belongs to `V`. -/
@[simp high] -- Apply before `valStructure_relMap_valDvd_iff`.
theorem valStructure_relMap_valDvd_one_iff {K : Type*} [Field K] (V : ValuationSubring K)
    (x : K) :
    @Structure.RelMap valLang K V.valStructure 2 valDvd ![1, x] ↔ x ∈ V := by
  rw [valStructure_relMap_valDvd_iff_exists]
  simp

/-- In `V.valStructure`, an element `u` of `V` divides one exactly when `u` is a unit of `V`, that
is, when it is not in the maximal ideal. -/
@[simp high] -- Apply before `valStructure_relMap_valDvd_iff`.
theorem valStructure_relMap_valDvd_coe_one_iff {K : Type*} [Field K] (V : ValuationSubring K)
    (u : V) :
    @Structure.RelMap valLang K V.valStructure 2 valDvd ![(u : K), 1] ↔
      u ∉ IsLocalRing.maximalIdeal V := by
  rw [valStructure_relMap_valDvd_iff_exists]
  exact V.exists_mem_mul_eq_one_iff u

/-- In `V.valStructure`, valuation divisibility is membership of the quotient in `V`,
with the extra condition that zero divides only zero. -/
@[simp]
theorem valStructure_relMap_valDvd_iff {K : Type*} [Field K] (V : ValuationSubring K)
    (x : Fin 2 → K) :
    @Structure.RelMap valLang K V.valStructure 2 valDvd x ↔
      (x 0 = 0 → x 1 = 0) ∧ x 1 / x 0 ∈ V := by
  rw [valStructure_relMap_valDvd_iff_exists]
  constructor
  · rintro ⟨a, ha, he⟩
    have hzero : x 0 = 0 → x 1 = 0 := by
      intro hx
      simpa only [hx, mul_zero] using he.symm
    have hmem : x 1 / x 0 ∈ V := by
      by_cases hx : x 0 = 0
      · simpa only [hx, div_zero] using V.zero_mem
      · have hdiv : x 1 / x 0 = a := (div_eq_iff hx).2 he.symm
        exact hdiv ▸ ha
    exact ⟨hzero, hmem⟩
  · rintro ⟨hzero, hmem⟩
    exact ⟨x 1 / x 0, hmem, div_mul_cancel_of_imp hzero⟩

end ValuationSubring
