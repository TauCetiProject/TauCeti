/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.LinearAlgebra.Projectivization.Reduction

/-!
# Coprime representatives of points of the projective line

Let `R` be a commutative ring with fraction field `K`. A *coprime representative* of a point of
the projective line `ℙ¹(K) = ℙ(K²)` is a pair `(a, b)` of coprime elements of `R` whose image in
`K²` represents the point. Two coprime representatives of the same point differ by a unit of `R`:
if `λ • (a', b') = (a, b)` with `λ ∈ K` and `1 = p a' + q b'`, then `λ = p a + q b` lies in `R`,
and symmetrically for its inverse. When `R` is a Bézout domain, for instance a principal ideal
domain, every point has a coprime representative: clear the denominators of any representative
and divide by the gcd of its coordinates.

Over `ℤ` these are the reduced fractions `a / b`, and they are how the cusps of congruence
subgroups of `GL₂(R)` are parametrised.

## Main results

* `IsCoprime.algebraMap_comp_ne_zero`: a coprime pair stays nonzero in `K²`.
* `Projectivization.mk_algebraMap_comp_eq_mk_iff_of_isCoprime`: two coprime representatives
  define the same point exactly when they differ by a unit of `R`.
* `Projectivization.exists_isCoprime_mk_algebraMap_comp_eq`: over a Bézout domain every point of
  `ℙ¹(K)` has a coprime representative.
-/

public section

open scoped LinearAlgebra.Projectivization

/-- A coprime pair stays nonzero under an algebra map to a nontrivial semiring: if both images
vanish, so does the image of `1 = p y₀ + q y₁`. -/
theorem IsCoprime.algebraMap_comp_ne_zero {R K : Type*} [CommSemiring R] [Semiring K]
    [Nontrivial K] [Algebra R K] {y : Fin 2 → R} (hy : IsCoprime (y 0) (y 1)) :
    algebraMap R K ∘ y ≠ 0 := fun h ↦ by
  obtain ⟨p, q, hpq⟩ := hy
  have h0 : algebraMap R K (y 0) = 0 := congrFun h 0
  have h1 : algebraMap R K (y 1) = 0 := congrFun h 1
  have := congrArg (algebraMap R K) hpq
  rw [map_add, map_mul, map_mul, h0, h1, map_one, mul_zero, mul_zero, add_zero] at this
  exact zero_ne_one this

namespace Projectivization

/-- **Coprime representatives are unique up to a unit.** Two coprime pairs over `R` define the
same point of `ℙ¹(K)` exactly when they differ by a unit of `R`. -/
theorem mk_algebraMap_comp_eq_mk_iff_of_isCoprime {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] [FaithfulSMul R K] {y y' : Fin 2 → R} (hy : IsCoprime (y 0) (y 1))
    (hy' : IsCoprime (y' 0) (y' 1)) :
    mk K (algebraMap R K ∘ y) hy.algebraMap_comp_ne_zero =
        mk K (algebraMap R K ∘ y') hy'.algebraMap_comp_ne_zero ↔
      ∃ u : Rˣ, u • y' = y := by
  rw [mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨p, q, hpq⟩ := hy'
    obtain ⟨p', q', hpq'⟩ := hy
    have hi (i : Fin 2) : a * algebraMap R K (y' i) = algebraMap R K (y i) := by
      simpa using congrFun ha i
    -- Writing `1 = p y'₀ + q y'₁` shows that `a` is the image of `b = p y₀ + q y₁`.
    set b := p * y 0 + q * y 1
    have hab : a = algebraMap R K b := calc
      a = a * algebraMap R K (p * y' 0 + q * y' 1) := by rw [hpq, map_one, mul_one]
      _ = algebraMap R K b := by simp only [b, map_add, map_mul, ← hi]; ring
    have hyb : y = b • y' := funext fun i ↦ FaithfulSMul.algebraMap_injective R K (by
      simp [← hi, hab])
    have hbc : b * (p' * y' 0 + q' * y' 1) = 1 := by
      rw [← hpq', hyb]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    exact ⟨⟨b, _, hbc, by rw [mul_comm, hbc]⟩, hyb.symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨algebraMap R K u, funext fun i ↦ ?_⟩
    simp [Units.smul_def]

/-- **Coprime representatives over a Bézout domain.** Every point of `ℙ¹(K)` is represented by the
image of a coprime pair over `R`: clear the denominators of a representative and divide by the gcd
of its coordinates. -/
theorem exists_isCoprime_mk_algebraMap_comp_eq (R : Type*) {K : Type*} [CommRing R] [IsBezout R]
    [Field K] [Algebra R K] [IsFractionRing R K] (P : ℙ K (Fin 2 → K)) :
    ∃ (y : Fin 2 → R) (hy : IsCoprime (y 0) (y 1)),
      mk K (algebraMap R K ∘ y) hy.algebraMap_comp_ne_zero = P := by
  have := IsDomain.of_faithfulSMul R K
  obtain ⟨z, hz, rfl⟩ := exists_mk_algebraMap_comp_eq R P
  obtain ⟨a, ha⟩ := IsBezout.gcd_dvd_left (z 0) (z 1)
  obtain ⟨b, hb⟩ := IsBezout.gcd_dvd_right (z 0) (z 1)
  obtain ⟨r, s, hrs⟩ := IsBezout.gcd_eq_sum (z 0) (z 1)
  generalize IsBezout.gcd (z 0) (z 1) = g at ha hb hrs
  have hzg : z = g • ![a, b] := funext fun i ↦ by fin_cases i <;> simp [ha, hb]
  have hg : g ≠ 0 := fun hg ↦ hz (by simp [hzg, hg])
  have hab : IsCoprime (![a, b] 0) (![a, b] 1) := ⟨r, s, mul_left_cancel₀ hg (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    linear_combination hrs - r * ha - s * hb)⟩
  refine ⟨![a, b], hab, ((mk_eq_mk_iff' ..).2 ⟨algebraMap R K g, funext fun i ↦ ?_⟩).symm⟩
  fin_cases i <;> simp [hzg]

end Projectivization
