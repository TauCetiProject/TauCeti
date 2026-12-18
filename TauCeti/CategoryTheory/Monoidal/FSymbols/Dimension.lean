/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Pre

/-!
# Multiplicative dimension weight contractions

For finite fusion rules, multiplicative scalar weights with dual invariance and Frobenius
reciprocity satisfy the transposed weighted fusion equation. Contracting both labels gives the
sum of squared weights. An explicit unit representing that sum normalizes this contraction on
the right; it also forces the weight of the fusion unit to be one.

These identities supply scalar dimension calculations for pointed spherical characters. A
categorical application must separately identify the weights and their squared sum with its
trace dimensions. No categorical global-dimension or nonvanishing result is asserted here.
-/

public section

namespace TauCeti.FusionRules

universe u v

variable {ι : Type u} [Fintype ι] {R : Type v} (N : FusionRules ι)
  (dual : ι → ι) (d : ι → R)

section Semiring

variable [Semiring R]
  (hmul : ∀ a b, ∑ c, (N.N a b c : R) * d c = d a * d b)
  (hdual : ∀ a, d (dual a) = d a)
  (hrec : ∀ a b c, N.N a b c = N.N (dual a) c b)

include hmul hdual hrec

/-- Frobenius reciprocity changes the dimension character equation into the weighted
contraction of the transposed fusion matrix. No dual involution or field hypothesis is needed. -/
theorem sum_mul_dimension (a c : ι) :
    ∑ b, (N.N a b c : R) * d b = d a * d c := by
  simp_rw [hrec a]
  rw [hmul, hdual]

/-- Contracting both labels contributes the sum of squared weights. -/
theorem sum_mul_dimension_mul_dimension (a : ι) :
    ∑ b, ∑ c, (N.N a b c : R) * d b * d c =
      d a * ∑ c, d c * d c := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_mul_dimension N dual d hmul hdual hrec,
    mul_assoc]
  rw [Finset.mul_sum]

end Semiring

section UnitNormalization

variable [Semiring R]
  (hmul : ∀ a b, ∑ c, (N.N a b c : R) * d c = d a * d b)

include hmul

/-- Multiplicative weights are unital once their squared sum is invertible. Thus a separate
unit-weight axiom is unnecessary for an invertible normalization datum, even in a zero semiring. -/
theorem dimension_unit_eq_one (D : Rˣ) (hD : (D : R) = ∑ c, d c * d c) :
    d N.unit = 1 := by
  have hu (b : ι) : d N.unit * d b = d b := by
    classical
    simpa [N.N_unit_left] using (hmul N.unit b).symm
  have h : d N.unit * (D : R) = D := by
    rw [hD, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [← mul_assoc, hu]
  have h' := congrArg (fun x : R => x * (↑D⁻¹ : R)) h
  simpa only [mul_assoc, D.mul_inv, mul_one] using h'

end UnitNormalization

section Normalization

variable [Semiring R]
  (hmul : ∀ a b, ∑ c, (N.N a b c : R) * d c = d a * d b)
  (hdual : ∀ a, d (dual a) = d a)
  (hrec : ∀ a b c, N.N a b c = N.N (dual a) c b)

include hmul hdual hrec

/-- Multiplying the contraction on the right by the inverse of its squared-weight sum restores
the original label weight. The unit is supplied explicitly, so this includes
arbitrary characteristic and does not require commutative multiplication. -/
theorem contraction_mul_inv_sum_sq (D : Rˣ)
    (hD : (D : R) = ∑ c, d c * d c) (a : ι) :
    (∑ b, ∑ c, (N.N a b c : R) * d b * d c) * (↑D⁻¹ : R) = d a := by
  rw [sum_mul_dimension_mul_dimension N dual d hmul hdual hrec, ← hD]
  rw [mul_assoc, D.mul_inv, mul_one]

end Normalization

end TauCeti.FusionRules
