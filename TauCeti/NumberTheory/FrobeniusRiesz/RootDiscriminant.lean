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
# Root discriminant bound inside a cyclotomic-times-auxiliary compositum

Let `F`, `Q`, `D` be finite subextensions of any extension `L / ℚ`, where `F` is the cyclotomic
field of even level `N`, `Q` is Galois over `ℚ`, `|disc Q| = q`, `|disc D| = d`, `q` is coprime
to `d` and `N` is coprime to `q * d`. Then every intermediate field `E ≤ F ⊔ (Q ⊔ D)` has root
discriminant at most `(N / 2) * √(q * d)`.

The proof bounds `rd_E` by the root discriminant of `F ⊔ (Q ⊔ D)`, which is multiplicative over
the two coprime pieces. The cyclotomic factor is at most `N / 2` because `N` is even, and the
root discriminants of `Q` and `D` are at most `√q` and `√d`.

The motivating use is the root discriminant condition in Levent Alpöge's `SizeQD` for the cyclic
hosts of his formal proof of the Riemann hypothesis for Dirichlet L-functions, where `Q` and `D`
are the two auxiliary quadratic fields of discriminants `-q` and `-d`.
-/

public section

open NumberField

namespace TauCeti.FrobeniusRiesz

/-- Let `F` be the cyclotomic field of even level `N` and `Q`, `D` intermediate fields of `L / ℚ`
with `Q` Galois, `|disc Q| = q`, `|disc D| = d`, `q` coprime to `d` and `N` coprime to `q * d`.
Then every `E ≤ F ⊔ (Q ⊔ D)` has root discriminant at most `(N / 2) * √(q * d)`.
The ambient field `L` need not be a number field. -/
theorem rootDiscr_le_half_mul_sqrt_of_le_sup {L : Type*} [Field L] [CharZero L]
    {E F Q D : IntermediateField ℚ L} [NumberField Q] [NumberField D]
    {N q d : ℕ} [NeZero N] [IsCyclotomicExtension {N} ℚ F] [IsGalois ℚ Q] (hN : Even N)
    (hQ : (discr Q).natAbs = q) (hD : (discr D).natAbs = d)
    (hqd : q.Coprime d) (hcop : N.Coprime (q * d)) (hE : E ≤ F ⊔ (Q ⊔ D)) :
    haveI : NumberField F := IsCyclotomicExtension.numberField {N} ℚ F
    haveI : NumberField E :=
      { to_finiteDimensional := Module.Finite.of_injective
          (IntermediateField.inclusion hE).toLinearMap (IntermediateField.inclusion hE).injective }
    rootDiscr E ≤ (N : ℝ) / 2 * √((q : ℝ) * d) := by
  have : NumberField F := IsCyclotomicExtension.numberField {N} ℚ F
  have : NumberField (Q ⊔ D : IntermediateField ℚ L) := NumberField.of_module_finite ℚ _
  have : NumberField (F ⊔ (Q ⊔ D) : IntermediateField ℚ L) := NumberField.of_module_finite ℚ _
  have : NumberField E :=
    { to_finiteDimensional := Module.Finite.of_injective
        (IntermediateField.inclusion hE).toLinearMap (IntermediateField.inclusion hE).injective }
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
    exact mul_le_mul (hQ ▸ NumberField.rootDiscr_le_sqrt_natAbs_discr Q)
      (hD ▸ NumberField.rootDiscr_le_sqrt_natAbs_discr D)
      (by positivity [NumberField.one_le_rootDiscr D]) (by positivity)
  calc
    _ ≤ rootDiscr (F ⊔ (Q ⊔ D) : IntermediateField ℚ L) :=
      NumberField.rootDiscr_le_of_extension E _
    _ = rootDiscr F * rootDiscr (Q ⊔ D : IntermediateField ℚ L) :=
      NumberField.rootDiscr_sup_eq_mul_of_isCoprime_discr hNQD
    _ ≤ _ := mul_le_mul (IsCyclotomicExtension.Rat.rootDiscr_le_half_of_even N F hN)
      hupper (by positivity [NumberField.one_le_rootDiscr (↥(Q ⊔ D))]) (by positivity)

end TauCeti.FrobeniusRiesz
