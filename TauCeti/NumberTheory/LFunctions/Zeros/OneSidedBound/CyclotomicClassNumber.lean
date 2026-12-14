/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
public import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ClassNumber
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootDiscr
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Class-number bounds for cyclotomic subfields

The positive level of a rational cyclotomic field bounds both the number of infinite places
and the root discriminant of any subfield. For the host, the embedding at level
`q₁(s) * d` thus bounds the logarithmic class number used to budget denominators of lifts.

The bound is that of `New.Data.log_classNumber_le` in `New/Reduction/Data/Sizes.lean`
of lsernau/grh-lean (`72fead1`). Here both size estimates come from the same cyclotomic
embedding.
-/

public section

open Complex IntermediateField NumberField NumberField.InfinitePlace

namespace TauCeti.OneSidedBound

/-- A number field that embeds into a rational cyclotomic field of level `n ≤ x ^ 12`
has logarithmic class number at most `x ^ 30`. At level zero the ambient field is rational. -/
theorem log_classNumber_le_of_embeds_cyclotomic (E : Type*) [Field E] [NumberField E]
    {F : Type*} [Field F] [CharZero F] {n x : ℕ} [IsCyclotomicExtension {n} ℚ F]
    (e : E →ₐ[ℚ] F) (hsize : n ≤ x ^ 12) :
    Real.log (classNumber E) ≤ (x : ℝ) ^ 30 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hsurj := IsCyclotomicExtension.isCyclotomicExtension_zero_iff.mp
      (inferInstance : IsCyclotomicExtension {0} ℚ F)
    let a := Algebra.ofId ℚ E
    have ha : Function.Surjective a := by
      intro y
      obtain ⟨q, hq⟩ := hsurj (e y)
      exact ⟨q, e.injective ((e.commutes q).trans hq)⟩
    rw [← (AlgEquiv.ofBijective a ⟨a.injective, ha⟩).toRingEquiv.classNumber_eq,
      Rat.classNumber_eq, Nat.cast_one, Real.log_one]
    positivity
  let : NeZero n := ⟨hn⟩
  let : NumberField F := IsCyclotomicExtension.numberField {n} ℚ F
  have hdegree : Module.finrank ℚ E ≤ x ^ 12 := calc
    _ ≤ Module.finrank ℚ F := e.toLinearMap.finrank_le_finrank_of_injective e.injective
    _ = n.totient := IsCyclotomicExtension.Rat.finrank n F
    _ ≤ n := Nat.totient_le n
    _ ≤ x ^ 12 := hsize
  have hplaces : Fintype.card (InfinitePlace E) ≤ x ^ 12 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces]
    have := card_add_two_mul_card_eq_rank E
    omega
  let : Algebra E F := e.toRingHom.toAlgebra
  exact log_classNumber_le E hplaces <| calc
    rootDiscr E ≤ rootDiscr F := TauCeti.NumberField.rootDiscr_le_of_extension E F
    _ ≤ (n : ℝ) := IsCyclotomicExtension.Rat.rootDiscr_le n F
    _ ≤ (x : ℝ) ^ 12 := by exact_mod_cast hsize

namespace Parameters

/-- At a scale `x` bounding the ambient cyclotomic level by `x ^ 12`, the logarithmic class
number of the cyclotomic host over the imaginary quadratic base is at most `x ^ 30`. -/
theorem log_classNumber_hostField_le (P : Parameters) {s x : ℕ}
    (hsize : P.q₁ s * P.d ≤ x ^ 12) :
    Real.log (classNumber (P.hostField s)) ≤ (x : ℝ) ^ 30 := by
  let n := P.q₁ s * P.d
  have hn : n ≠ 0 := (Nat.mul_pos (P.q₁_pos s) P.prime_d.pos).ne'
  let ζ := exp (2 * Real.pi * I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := isPrimitiveRoot_exp n hn
  let : IsCyclotomicExtension {n} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  exact log_classNumber_le_of_embeds_cyclotomic (P.hostField s)
    (inclusion (P.hostField_le_cyclotomic s hζ)) hsize

end Parameters

end TauCeti.OneSidedBound
