/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootDiscr
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr
import TauCeti.NumberTheory.NumberField.Discriminant.Compositum

/-!
# Root discriminant bound for cyclic hosts

A cyclic host lies in the compositum of the cyclotomic field of even level `N` carrying its
base and dyadic parts and the two quadratic fields of discriminants `-q` and `-d`. The root
discriminant is bounded above by `(N / 2) * √(q * d)`: the two coprime quadratic fields
contribute only their square roots, and the factor at `2` in the cyclotomic discriminant
saves a factor of `2`.

The bound is the root discriminant condition in Levent Alpöge's `SizeQD` for the
cyclotomic hosts in his formal proof of the Riemann hypothesis for Dirichlet L-functions.
Here it follows by enlarging the base part to the full cyclotomic field and using
multiplicativity for coprime discriminants.
-/

public section

open NumberField

namespace TauCeti.FrobeniusRiesz

/-- The root discriminant bound for a cyclic host, or any subfield of the same enclosing
compositum. Here `F` is the full cyclotomic field of even level `N` containing the base and
real dyadic layer, and `Q` and `D` are the two auxiliary fields. -/
theorem rootDiscr_le_half_mul_sqrt_of_le_compositum {L : Type*} [Field L] [NumberField L]
    {E F Q D : IntermediateField ℚ L} {N q d : ℕ} [NeZero N]
    [IsCyclotomicExtension {N} ℚ F] [IsGalois ℚ Q] (hN : Even N)
    (hQ : (discr Q).natAbs = q) (hD : (discr D).natAbs = d)
    (hqd : q.Coprime d) (hcop : N.Coprime (q * d)) (hE : E ≤ F ⊔ (Q ⊔ D)) :
    rootDiscr E ≤ (N : ℝ) / 2 * √((q : ℝ) * d) := by
  have hQD : IsCoprime (discr Q) (discr D) := by
    rwa [Int.isCoprime_iff_nat_coprime, hQ, hD]
  have hNQD : IsCoprime (discr F) (discr (Q ⊔ D : IntermediateField ℚ L)) := by
    rw [Int.isCoprime_iff_nat_coprime, NumberField.natAbs_discr_sup_of_isCoprime_discr hQD, hQ, hD]
    rw [IsCyclotomicExtension.Rat.natAbs_discr (n := N) (K := ↥F)]
    apply Nat.Coprime.coprime_div_left _ (Nat.prod_primeFactors_pow_totient_ediv_dvd N)
    obtain ⟨hq, hd⟩ := Nat.coprime_mul_iff_right.mp hcop
    exact ((hq.pow_right _).mul_right (hd.pow_right _)).pow_left _
  let : Algebra E (F ⊔ (Q ⊔ D) : IntermediateField ℚ L) :=
    (IntermediateField.inclusion hE).toAlgebra
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {N} ℚ F
  have hupper : rootDiscr (Q ⊔ D : IntermediateField ℚ L) ≤ √((q : ℝ) * d) := by
    rw [NumberField.rootDiscr_sup_eq_mul_of_isCoprime_discr hQD, Real.sqrt_mul (by positivity)]
    have hq := NumberField.rootDiscr_le_sqrt_abs_discr (↥Q)
    have hd := NumberField.rootDiscr_le_sqrt_abs_discr (↥D)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, hQ] at hq
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, hD] at hd
    exact mul_le_mul hq hd (by positivity [NumberField.one_le_rootDiscr D]) (by positivity)
  calc
    _ ≤ rootDiscr (F ⊔ (Q ⊔ D) : IntermediateField ℚ L) :=
      NumberField.rootDiscr_le_of_extension E _
    _ = rootDiscr F * rootDiscr (Q ⊔ D : IntermediateField ℚ L) :=
      NumberField.rootDiscr_sup_eq_mul_of_isCoprime_discr hNQD
    _ ≤ _ := mul_le_mul (IsCyclotomicExtension.Rat.rootDiscr_le_half_of_even N F hN)
      hupper (by positivity [NumberField.one_le_rootDiscr (↥(Q ⊔ D))]) (by positivity)

end TauCeti.FrobeniusRiesz
