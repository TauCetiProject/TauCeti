/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
public import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ClassNumber
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootDiscr
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Class number of the cyclotomic host

The embedding in the rational cyclotomic field of level `q₁(s) * d` controls both the
number of infinite places and the root discriminant of the host. This gives a bound
for the logarithmic class number used in estimates for clearing denominators of lifts.

The bound is that of `New.Data.log_classNumber_le` in `New/Reduction/Data/Sizes.lean`
of lsernau/grh-lean (`72fead1`). Here both size estimates come from the same cyclotomic
embedding.
-/

public section

open Complex IntermediateField NumberField NumberField.InfinitePlace

namespace TauCeti.OneSidedBound.Parameters

/-- At a scale `x` bounding the ambient cyclotomic level by `x ^ 12`, the logarithmic class
number of the imaginary quadratic cyclotomic host is at most `x ^ 30`. -/
theorem log_classNumber_hostField_le (P : Parameters) {s x : ℕ}
    (hsize : P.q₁ s * P.d ≤ x ^ 12) :
    Real.log (classNumber (P.hostField s)) ≤ (x : ℝ) ^ 30 := by
  let n := P.q₁ s * P.d
  have hn : n ≠ 0 := (Nat.mul_pos (P.q₁_pos s) P.prime_d.pos).ne'
  let : NeZero n := ⟨hn⟩
  let ζ := exp (2 * Real.pi * I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := isPrimitiveRoot_exp n hn
  let F := ℚ⟮ζ⟯
  let E := P.hostField s
  let : IsCyclotomicExtension {n} ℚ F := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : NumberField F := IsCyclotomicExtension.numberField {n} ℚ F
  let e : E →ₐ[ℚ] F := inclusion (P.hostField_le_cyclotomic s hζ)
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

end TauCeti.OneSidedBound.Parameters
