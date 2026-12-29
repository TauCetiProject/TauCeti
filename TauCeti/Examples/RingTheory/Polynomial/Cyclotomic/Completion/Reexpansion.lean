/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Series
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Reexpansion

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.Huber.Padic.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Taylor
import TauCeti.RingTheory.PowerSeries.Adic.Complete
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RootsOfUnity.Closeness

/-!
# Taylor translation over the two-adic integers

Translation by `-2` sends the geometric series to the inverse of `3 - X`.
The same shift takes the Taylor series of the integral Kontsevich element at
`q = 1` to its Taylor series at `q = -1`. Its constant coefficient is three,
as computed by the finite factorial projection.

The element `(3 - 2q)⁻¹` of the order-one completion has the expansion `∑ 2 ^ n X ^ n` at one. The
shift sends it to a series with constant coefficient `1/5`. An element of the integral completion at
the orders one and two has an integral value at `-1`, so `(3 - 2q)⁻¹` does not come from there.

Completeness of the coefficients is essential: no ring homomorphism `ℤ⟦X⟧ →+* ℤ` sends `X` to `-2`.

Let `B` be a domain, complete and Hausdorff for an adic topology whose ideal of definition contains
the prime `p`, and suppose that `B` has a primitive `n`-th root of unity. If `m` and `n` have the
same prime-to-`p` part, then re-expansion relates each primitive `m`-th root of unity in `B` to some
primitive `n`-th root.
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

open _root_.PowerSeries in
/-- The expansion at one of `3 - 2q` is `1 - 2 X`, with inverse `∑ 2 ^ n X ^ n`. -/
example : taylorAt (Set.mem_singleton 1) (1 : ℤ_[2]) (by simp)
    (fromPoly ℤ {1} (3 - 2 * Polynomial.X)) * mk (fun n ↦ 2 ^ n) = 1 := by
  have hp : (3 - 2 * Polynomial.X : ℤ[X]).map (algebraMap ℤ ℤ_[2]) =
      1 - .C 2 * (.X - .C 1) := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X,
      map_one, map_ofNat]
    ring
  rw [mul_comm, taylorAt_fromPoly, hp, map_sub, Polynomial.taylor_mul,
    Polynomial.taylor_X_sub_C, Polynomial.taylor_one, Polynomial.taylor_C]
  simpa using powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (2 : ℤ_[2])

open _root_.PowerSeries in
/-- The shift `X ↦ X - 2` sends the expansion `∑ 2 ^ n X ^ n` of `(3 - 2q)⁻¹` at one to a series
with constant coefficient `1/5`. -/
example : 5 * constantCoeff (taylorAlgHom hasEval_neg_two (mk fun n ↦ 2 ^ n)) = 1 := by
  have h := congrArg (fun f ↦ constantCoeff (taylorAlgHom hasEval_neg_two f))
    (powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (2 : ℤ_[2]))
  simp only [map_mul, map_sub, map_one, taylorAlgHom_C, taylorAlgHom_X, map_add,
    constantCoeff_C, constantCoeff_X] at h
  linear_combination h

/-- The shift by one is excluded in the same topology. -/
example : ¬PowerSeries.HasEval (1 : ℤ_[2]) := by
  intro h
  have hdvd := Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mp h
  exact (PadicInt.prime_p (p := 2)).not_isUnit (isUnit_of_dvd_one hdvd)

open _root_.PowerSeries in
/-- Over `ℤ` with no completion there is no shift by `-2`: no ring homomorphism `ℤ⟦X⟧ →+* ℤ` sends
`X` to `-2`, since it would send the unit `1 - X` to `3`. -/
example (f : ℤ⟦X⟧ →+* ℤ) : f X ≠ -2 := fun hf ↦ by
  have h : IsUnit (1 - X : ℤ⟦X⟧) := .of_mul_eq_one_right _ (mk_one_mul_one_sub_eq_one ℤ)
  have := h.map f
  rw [map_sub, map_one, hf, Int.isUnit_iff] at this
  omega

/-- Let `B` be a complete Hausdorff adic domain whose ideal of definition contains `p`, with a
primitive `n`-th root of unity. If `m` and `n` have the same prime-to-`p` part, the expansion of a
completed element at a primitive `m`-th root of unity in `B` determines its expansion at a suitable
primitive `n`-th root. -/
example {R B : Type*} [CommRing R] [CommRing B] [IsDomain B] [Algebra R B]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsLinearTopology B B]
    [CompleteSpace B] [T2Space B]
    {I : Ideal B} (hI : IsAdic I) {p : ℕ} (hpI : (p : B) ∈ I) (hp : p.Prime) {S : Set ℕ} {m n : ℕ}
    (hm : m ∈ S) (hn : n ∈ S) (hm₀ : 0 < m) (hn₀ : 0 < n) (hmn : ordCompl[p] m = ordCompl[p] n)
    {ζ ξ : B} (hζ : IsPrimitiveRoot ζ m) (hξ : IsPrimitiveRoot ξ n)
    (hζ₀ : Polynomial.aeval ζ (Polynomial.cyclotomic m R) = 0) :
    ∃ (ζ' : B) (_ : IsPrimitiveRoot ζ' n)
      (hζ' : Polynomial.aeval ζ' (Polynomial.cyclotomic n R) = 0)
      (hclose : PowerSeries.HasEval (ζ' - ζ)), ∀ x : CycloCompletion R S,
        taylorAt hn ζ' hζ' x = PowerSeries.taylorAlgHom hclose (taylorAt hm ζ hζ₀ x) := by
  obtain ⟨ζ', hζ', h⟩ :=
    (hI.exists_isTopologicallyNilpotent_sub_iff_ordCompl_eq hpI hp hζ hξ hm₀.ne' hn₀.ne').mpr hmn
  have h₀ : Polynomial.aeval ζ' (Polynomial.cyclotomic n R) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact (hζ'.isRoot_cyclotomic hn₀).eq_zero
  have hclose : PowerSeries.HasEval (ζ' - ζ) := by simpa using h.neg
  exact ⟨ζ', hζ', h₀, hclose, taylorAt_reexpansion hm hn hζ₀ h₀ hclose⟩

/-- Summing the integral Kontsevich element's order-one Taylor series at `-2` in
`ℤ_[2]` recovers the order-two value. -/
theorem hasSum_kontsevich_order_one_at_neg_two :
    HasSum (fun i : ℕ ↦ PowerSeries.coeff i
      (taylorAt (n := 1) (by simp) (1 : ℤ_[2]) (by simp) (kontsevich ℤ)) * (-(2 : ℤ_[2])) ^ i)
      3 := by
  have hζ : Polynomial.aeval (1 : ℤ_[2]) (Polynomial.cyclotomic 1 ℤ) = 0 := by simp
  have hζ' : Polynomial.aeval (-1 : ℤ_[2]) (Polynomial.cyclotomic 2 ℤ) = 0 := by simp
  have hclose : PowerSeries.HasEval ((-1 : ℤ_[2]) - 1) := by
    simpa only [sub_eq_add_neg, ← neg_add, one_add_one_eq_two] using hasEval_neg_two
  simpa only [sub_eq_add_neg, ← neg_add, one_add_one_eq_two, evalRoot_neg_one_kontsevich] using
    hasSum_evalRoot_reexpansion (S := {n | 0 < n}) (by simp) (by simp)
      hζ hζ' hclose (kontsevich ℤ)

end TauCeti.Examples
