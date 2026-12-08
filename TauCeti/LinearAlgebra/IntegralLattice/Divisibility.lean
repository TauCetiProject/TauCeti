/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

import Mathlib.RingTheory.Int.Basic

/-!
# The divisibility of a lattice vector

The values `B (v, w)` of the form of an integral lattice `L` at a lattice vector `v`, as `w` runs
over `L`, form an ideal of `ℤ`. Its nonnegative generator is the **divisibility** `div_L (v)`
(`TauCeti.IntegralLattice.divisibility`): the largest natural number dividing every `B (v, w)`, or
`0` when `v` is orthogonal to the whole lattice.

Divisibility separates orbits of the integral orthogonal group that the square of a vector does
not, and it is preserved by lattice isometries
(`TauCeti.IntegralLattice.Isometry.divisibility_carrierEquiv`). For instance, with `e`, `f` the
standard basis of the hyperbolic plane `U`, the vector `e - 2 f` has square `-4` and divisibility
`1`, while in the rescaled plane `U(2)` the vector `e - f` has square `-4` and divisibility `2`,
so in `U ⊕ U(2)` these two vectors lie in different orbits of the orthogonal group. In a
unimodular lattice every primitive vector has divisibility one
(`TauCeti.IntegralLattice.IsUnimodular.divisibility_eq_one`). For the anti-invariant lattice of an
Enriques involution on a K3 surface, the vectors of square `-4` and divisibility `2` cut out the
periods of Enriques surfaces containing a smooth rational curve.

## Main definitions

* `TauCeti.IntegralLattice.divisibility`: the divisibility of a lattice vector.

## Main results

* `TauCeti.IntegralLattice.span_natCast_divisibility`: the divisibility generates the ideal of
  values `B (v, L)`.
* `TauCeti.IntegralLattice.dvd_divisibility_iff`: an integer divides `div_L (v)` exactly when it
  divides every `B (v, w)`.
* `TauCeti.IntegralLattice.divisibility_eq_of_span_eq`: a natural number generating the ideal of
  values is the divisibility.
* `TauCeti.IntegralLattice.Isometry.divisibility_carrierEquiv`: isometries preserve divisibility.
* `TauCeti.IntegralLattice.IsUnimodular.divisibility_eq_one`: primitive vectors of a unimodular
  lattice have divisibility one.

## References

* V. Gritsenko and K. Hulek, *Moduli of polarized Enriques surfaces*, §2 and §3.
-/

public section

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable (L : IntegralLattice V)

/-- **The divisibility** of a lattice vector `v`: the nonnegative generator of the ideal of `ℤ`
formed by the values `B (v, w)` for `w` in the lattice. -/
noncomputable def divisibility (v : L) : ℕ :=
  (Submodule.IsPrincipal.generator (LinearMap.range (L.integralForm v))).natAbs

/-- **The divisibility generates the ideal of values** `B (v, L)`. -/
theorem span_natCast_divisibility (v : L) :
    Ideal.span {(L.divisibility v : ℤ)} = LinearMap.range (L.integralForm v) := by
  rw [divisibility, Int.span_natAbs]
  exact Ideal.span_singleton_generator _

/-- An integer divides the divisibility of `v` exactly when it divides every value `B (v, w)`. -/
theorem dvd_divisibility_iff (v : L) (n : ℤ) :
    n ∣ (L.divisibility v : ℤ) ↔ ∀ w : L, n ∣ L.integralForm v w := by
  rw [← Ideal.span_singleton_le_span_singleton, span_natCast_divisibility]
  constructor
  · rintro h w
    exact Ideal.mem_span_singleton.1 (h ⟨w, rfl⟩)
  · rintro h _ ⟨w, rfl⟩
    exact Ideal.mem_span_singleton.2 (h w)

/-- The divisibility of `v` divides every value `B (v, w)`. -/
theorem divisibility_dvd (v w : L) : (L.divisibility v : ℤ) ∣ L.integralForm v w :=
  (L.dvd_divisibility_iff v _).1 dvd_rfl w

/-- The divisibility of `v` is attained as a value `B (v, w)`. -/
theorem exists_integralForm_eq_divisibility (v : L) :
    ∃ w : L, L.integralForm v w = L.divisibility v := by
  have h : (L.divisibility v : ℤ) ∈ LinearMap.range (L.integralForm v) := by
    rw [← span_natCast_divisibility]
    exact Ideal.mem_span_singleton_self _
  exact LinearMap.mem_range.1 h

/-- **A natural number generating the ideal of values is the divisibility.** -/
theorem divisibility_eq_of_span_eq {v : L} {d : ℕ}
    (h : Ideal.span {(d : ℤ)} = LinearMap.range (L.integralForm v)) : L.divisibility v = d := by
  rw [← span_natCast_divisibility, Ideal.span_singleton_eq_span_singleton,
    Int.associated_iff_natAbs] at h
  simpa using h.symm

/-- The divisibility of a vector depends only on its ideal of values. -/
theorem divisibility_eq_divisibility_of_range_eq {M : IntegralLattice W} {v : L} {w : M}
    (h : LinearMap.range (L.integralForm v) = LinearMap.range (M.integralForm w)) :
    L.divisibility v = M.divisibility w :=
  L.divisibility_eq_of_span_eq (by rw [M.span_natCast_divisibility, h])

/-- The zero vector has divisibility zero. -/
@[simp]
theorem divisibility_zero : L.divisibility 0 = 0 :=
  L.divisibility_eq_of_span_eq (by simp)

/-- `div_L (-v) = div_L (v)`. -/
@[simp]
theorem divisibility_neg (v : L) : L.divisibility (-v) = L.divisibility v := by
  refine L.divisibility_eq_divisibility_of_range_eq ?_
  ext n
  simp only [LinearMap.mem_range, map_neg, LinearMap.neg_apply]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨-w, by simp⟩
  · rintro ⟨w, rfl⟩
    exact ⟨-w, by simp⟩

/-- **Isometries preserve divisibility.** -/
@[simp]
theorem Isometry.divisibility_carrierEquiv {M : IntegralLattice W} (e : Isometry L M) (v : L) :
    M.divisibility (e.carrierEquiv v) = L.divisibility v := by
  have hform (x y : L) :
      M.integralForm (e.carrierEquiv x) (e.carrierEquiv y) = L.integralForm x y := by
    apply Int.cast_injective (α := ℚ)
    rw [integralForm_cast, integralForm_cast, Isometry.coe_carrierEquiv_apply,
      Isometry.coe_carrierEquiv_apply, Isometry.map_app]
  refine (L.divisibility_eq_divisibility_of_range_eq ?_).symm
  ext n
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨e.carrierEquiv w, hform v w⟩
  · rintro ⟨w, rfl⟩
    exact ⟨e.carrierEquiv.symm w, by rw [← hform, LinearEquiv.apply_symm_apply]⟩

/-- **Primitive vectors of a unimodular lattice have divisibility one.** -/
theorem IsUnimodular.divisibility_eq_one {L : IntegralLattice V} (hL : L.IsUnimodular) {v : L}
    (hv : IsPrimitive v) : L.divisibility v = 1 := by
  obtain ⟨w, hw⟩ := hL.exists_integralForm_eq_one hv
  have h := L.divisibility_dvd v w
  rw [hw] at h
  exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg _) h

end TauCeti.IntegralLattice
