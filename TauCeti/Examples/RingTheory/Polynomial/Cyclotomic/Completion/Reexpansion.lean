/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Series
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Reexpansion

import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.Huber.Padic.Basic
import TauCeti.RingTheory.PowerSeries.Adic.Complete
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RootsOfUnity.Closeness

/-!
# Taylor translation over the two-adic integers

Translation by `-2` sends the geometric series to the inverse of `3 - X`.
The same shift takes the Taylor series of the integral Kontsevich element at
`q = 1` to its Taylor series at `q = -1`. Its constant coefficient is three,
as computed by the finite factorial projection.
-/

public section

open scoped Polynomial PowerSeries PowerSeries.WithPiTopology

namespace TauCeti.Examples

open CycloCompletion

/-- The coefficientwise two-adic topology is the `(2, X)`-adic topology. -/
example : IsAdic (Ideal.span {PowerSeries.C ((2 : ℕ) : ℤ_[2]), PowerSeries.X}) := by
  rw [← PowerSeries.maximalIdeal_eq_span_C_X (PadicInt.irreducible_p (p := 2)),
    PowerSeries.maximalIdeal_eq_comap_constantCoeff]
  exact _root_.PowerSeries.WithPiTopology.isAdic_comap_constantCoeff _
    (Huber.PadicInt.isAdic_maximalIdeal (p := 2))

private theorem hasEval_neg_two : PowerSeries.HasEval (-(2 : ℤ_[2])) := by
  have h₂ : ((2 : ℕ) : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] :=
    PadicInt.p_nonunit
  have hI := Huber.PadicInt.isAdic_maximalIdeal (p := 2)
  have h := hI.isTopologicallyNilpotent_sub_of_pow_prime_pow_eq (e := 1)
    h₂ Nat.prime_two (a := (-1 : ℤ_[2])) (b := 1) (by simp [pow_two])
  have he : (-1 : ℤ_[2]) - 1 = -2 := by ring
  exact he ▸ h

open _root_.PowerSeries in
/-- The nonzero shift `X ↦ X - 2` sends `1/(1-X)` to `1/(3-X)`. -/
example : taylorAlgHom hasEval_neg_two (mk 1) * (C 3 - X) = 1 := by
  have h := congrArg (taylorAlgHom hasEval_neg_two) (mk_one_mul_one_sub_eq_one ℤ_[2])
  have hshift : (1 - (X + C (-(2 : ℤ_[2]))) : ℤ_[2]⟦X⟧) = C 3 - X := by
    rw [sub_add_eq_sub_sub_swap, ← map_one C, ← map_sub]
    congr 1
    norm_num
  simpa only [map_mul, map_one, map_sub, taylorAlgHom_X, hshift] using h

/-- The shift by one is excluded in the same topology. -/
example : ¬PowerSeries.HasEval (1 : ℤ_[2]) := by
  intro h
  have hdvd := Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mp h
  exact (PadicInt.prime_p (p := 2)).not_isUnit (isUnit_of_dvd_one hdvd)

/-- Summing the integral Kontsevich element's order-one Taylor series at `-2` in
`ℤ_[2]` recovers the order-two value. -/
theorem hasSum_kontsevich_order_one_at_neg_two :
    HasSum (fun i : ℕ ↦ PowerSeries.coeff i
      (taylorAt (n := 1) (by simp) (1 : ℤ_[2]) (by simp) (kontsevich ℤ)) * (-(2 : ℤ_[2])) ^ i)
      3 := by
  have hζ : Polynomial.aeval (1 : ℤ_[2]) (Polynomial.cyclotomic 1 ℤ) = 0 := by simp
  have hζ' : Polynomial.aeval (-1 : ℤ_[2]) (Polynomial.cyclotomic 2 ℤ) = 0 := by simp
  have hp := proj_factorialIndex_factorialSeries (fun _ ↦ (1 : ℤ[X])) 2
  rw [← kontsevich_def] at hp
  have hdvd : Polynomial.cyclotomic 2 ℤ ∣ (factorialIndex ℤ 2 : ℤ[X]) := by
    rw [coe_factorialIndex]
    exact dvd_mul_of_dvd_right ((cyclotomic_dvd_factorialPoly_iff (R := ℤ)).mpr le_rfl) _
  have hev : evalRoot (S := {n | 0 < n}) (by simp) (-1) hζ' (kontsevich ℤ) = 3 := by
    rw [evalRoot_eq_aeval_of_proj_eq_mk (by simp) (-1) hζ' hdvd hp]
    norm_num [Finset.sum_range_succ]
  have hclose : PowerSeries.HasEval ((-1 : ℤ_[2]) - 1) := by
    simpa only [sub_eq_add_neg, ← neg_add, one_add_one_eq_two] using hasEval_neg_two
  simpa only [sub_eq_add_neg, ← neg_add, one_add_one_eq_two, hev] using
    hasSum_evalRoot_reexpansion (S := {n | 0 < n}) (by simp) (by simp)
      hζ hζ' hclose (kontsevich ℤ)

end TauCeti.Examples
