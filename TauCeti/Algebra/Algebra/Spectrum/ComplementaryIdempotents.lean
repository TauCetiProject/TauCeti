/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Tactic.Abel

/-!
# Products of two idempotents and of their complements

For idempotents `p` and `q` of an algebra over a field, the products `p * q` and
`(1 - p) * (1 - q)` have the same spectrum away from `0` and `1`. This holds without any
commutation or self-adjointness, and rests on the identity
`((1 - p) * (1 - q) - μ) * (q - μ) = -((p - (1 - μ)) * (p * q - μ))`, whose factors `q - μ` and
`p - (1 - μ)` are units as soon as `μ` and `1 - μ` are.

If `q` is the adjoint of a projection `p` of a Hilbert space, this compares the spectra of
`p p*` and of `(1 - p) (1 - p)*`, that is, the squared singular values of two complementary
oblique projections.

## Main results

* `IsIdempotentElem.isUnit_sub_algebraMap`: `p - μ` is a unit if `μ` and `1 - μ` are.
* `IsIdempotentElem.isUnit_one_sub_mul_one_sub_sub_algebraMap_iff`: if `μ` and `1 - μ` are
  units, then `(1 - p) * (1 - q) - μ` is a unit exactly when `p * q - μ` is.
* `IsIdempotentElem.spectrum_one_sub_mul_one_sub_sdiff_zero_one`: the two products have the same
  spectrum away from `0` and `1`.
-/

public section

namespace IsIdempotentElem

section CommRing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {p q : A} {μ : R}

/-- The identity relating `p * q - μ` to `(1 - p) * (1 - q) - μ` for idempotents `p` and `q`. -/
theorem one_sub_mul_one_sub_sub_algebraMap_mul (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (μ : R) :
    ((1 - p) * (1 - q) - algebraMap R A μ) * (q - algebraMap R A μ) =
      -((p - algebraMap R A (1 - μ)) * (p * q - algebraMap R A μ)) := by
  have hμp := Algebra.commutes μ p
  have hμq := Algebra.commutes μ q
  have hpq : p * (p * q) = p * q := by rw [← mul_assoc, hp.eq]
  have hqq : p * q * q = p * q := by rw [mul_assoc, hq.eq]
  rw [map_sub, map_one]
  generalize algebraMap R A μ = m at *
  have hμpq : m * (p * q) = p * q * m := by rw [← mul_assoc, hμp, mul_assoc, hμq, mul_assoc]
  simp only [mul_sub, sub_mul, one_mul, mul_one, hq.eq, hpq, hqq, hμpq, hμq]
  abel

/-- For an idempotent `p` and a scalar `μ` such that `μ` and `1 - μ` are units, `p - μ` is a
unit. -/
theorem isUnit_sub_algebraMap (hp : IsIdempotentElem p) (h₀ : IsUnit μ) (h₁ : IsUnit (1 - μ)) :
    IsUnit (p - algebraMap R A μ) := by
  have hμ := Algebra.commutes μ p
  -- `p - μ` and `p - (1 - μ)` commute, and their product is the unit `μ * (1 - μ)`.
  have h : (p - algebraMap R A μ) * (p - algebraMap R A (1 - μ)) =
      algebraMap R A (μ * (1 - μ)) := by
    simp only [map_mul, map_sub, map_one, mul_sub, sub_mul, mul_one, hp.eq, hμ]
    abel
  have hcomm : Commute (p - algebraMap R A μ) (p - algebraMap R A (1 - μ)) :=
    ((Commute.refl p).sub_left (Algebra.commutes μ p)).sub_right
      (Algebra.commutes (1 - μ) _).symm
  exact (hcomm.isUnit_mul_iff.1 (h ▸ (h₀.mul h₁).map (algebraMap R A))).1

/-- For idempotents `p` and `q` and a scalar `μ` such that `μ` and `1 - μ` are units, the element
`(1 - p) * (1 - q) - μ` is a unit exactly when `p * q - μ` is. -/
theorem isUnit_one_sub_mul_one_sub_sub_algebraMap_iff (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (h₀ : IsUnit μ) (h₁ : IsUnit (1 - μ)) :
    IsUnit ((1 - p) * (1 - q) - algebraMap R A μ) ↔ IsUnit (p * q - algebraMap R A μ) := by
  rw [← (hq.isUnit_sub_algebraMap h₀ h₁).mul_right_iff,
    hp.one_sub_mul_one_sub_sub_algebraMap_mul hq, IsUnit.neg_iff,
    (hp.isUnit_sub_algebraMap h₁ (by simpa using h₀)).mul_left_iff]

end CommRing

section Field

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {p q : A}

/-- **Complementary idempotents.** For idempotents `p` and `q`, the products `(1 - p) * (1 - q)`
and `p * q` have the same spectrum away from `0` and `1`. -/
theorem spectrum_one_sub_mul_one_sub_sdiff_zero_one (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) :
    spectrum 𝕜 ((1 - p) * (1 - q)) \ {0, 1} = spectrum 𝕜 (p * q) \ {0, 1} := by
  ext μ
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine and_congr_left fun ⟨h₀, h₁⟩ ↦ ?_
  rw [spectrum.mem_iff, spectrum.mem_iff, IsUnit.sub_iff, IsUnit.sub_iff (x := algebraMap 𝕜 A μ),
    hp.isUnit_one_sub_mul_one_sub_sub_algebraMap_iff hq (.mk0 μ h₀)
      (.mk0 _ (sub_ne_zero.2 (Ne.symm h₁)))]

end Field

end IsIdempotentElem
