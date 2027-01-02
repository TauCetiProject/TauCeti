/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Ker

/-!
# Trivial points of the Berkovich spectrum

For a prime ideal `p` of a commutative seminormed ring `A`, the function that is `0` on `p` and
`1` off `p` is a multiplicative seminorm. It is a point of the Berkovich spectrum `M(A)`, the
*trivial point* `Ideal.trivialSpectrumPoint` at `p`, as soon as every element outside `p` has norm
at least `1`. Its kernel is `p` (`Ideal.ker_toMulRingSeminorm_trivialSpectrumPoint`).

## Main definitions and results

* `Ideal.trivialSpectrumPoint`: the point that is `0` on a prime ideal `p` and `1` off it.
* `Ideal.trivialSpectrumPoint_apply_of_mem`, `Ideal.trivialSpectrumPoint_apply_of_notMem`,
  `Ideal.trivialSpectrumPoint_apply_eq_zero_iff`, `Ideal.trivialSpectrumPoint_apply_eq_one_iff`:
  its values.
* `Ideal.ker_toMulRingSeminorm_trivialSpectrumPoint`: its kernel is `p`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Remark 2.3.9.
-/

public section

open TauCeti

namespace Ideal

variable {A : Type*} [SeminormedCommRing A]

/-- The *trivial point* at a prime ideal `p`: the multiplicative seminorm that is `0` on `p` and
`1` off `p`. It is dominated by the norm, hence a point of the Berkovich spectrum, as soon as every
element outside `p` has norm at least `1`. -/
noncomputable def trivialSpectrumPoint (p : Ideal A) [p.IsPrime] (hp : ∀ a ∉ p, 1 ≤ ‖a‖) :
    Spectrum A where
  toMulRingSeminorm := by
    classical exact (1 : MulRingSeminorm (A ⧸ p)).comp (Ideal.Quotient.mk p)
  apply_le_norm' a := by
    by_cases ha : a ∈ p
    · simp [MulRingSeminorm.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha]
    · have hne : Ideal.Quotient.mk p a ≠ 0 := fun h ↦ ha (Ideal.Quotient.eq_zero_iff_mem.1 h)
      simpa [MulRingSeminorm.comp_apply, hne] using hp a ha

variable {p : Ideal A} [p.IsPrime] {hp : ∀ a ∉ p, 1 ≤ ‖a‖} {a : A}

/-- The trivial point at `p` vanishes on `p`. -/
@[simp]
theorem trivialSpectrumPoint_apply_of_mem (ha : a ∈ p) : p.trivialSpectrumPoint hp a = 0 := by
  rw [← Spectrum.coe_toMulRingSeminorm]
  simp [trivialSpectrumPoint, MulRingSeminorm.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha]

/-- The trivial point at `p` is `1` off `p`. -/
@[simp]
theorem trivialSpectrumPoint_apply_of_notMem (ha : a ∉ p) : p.trivialSpectrumPoint hp a = 1 := by
  rw [← Spectrum.coe_toMulRingSeminorm]
  have hne : Ideal.Quotient.mk p a ≠ 0 := fun h ↦ ha (Ideal.Quotient.eq_zero_iff_mem.1 h)
  simp [trivialSpectrumPoint, MulRingSeminorm.comp_apply, hne]

/-- The trivial point at `p` vanishes exactly on `p`. -/
@[simp]
theorem trivialSpectrumPoint_apply_eq_zero_iff : p.trivialSpectrumPoint hp a = 0 ↔ a ∈ p :=
  ⟨fun h ↦ by_contra fun ha ↦ by simp [ha] at h, trivialSpectrumPoint_apply_of_mem⟩

/-- The trivial point at `p` is `1` exactly off `p`. -/
@[simp]
theorem trivialSpectrumPoint_apply_eq_one_iff : p.trivialSpectrumPoint hp a = 1 ↔ a ∉ p :=
  ⟨fun h ha ↦ by simp [ha] at h, trivialSpectrumPoint_apply_of_notMem⟩

/-- The kernel of the trivial point at `p` is `p`. -/
@[simp]
theorem ker_toMulRingSeminorm_trivialSpectrumPoint :
    (p.trivialSpectrumPoint hp).toMulRingSeminorm.ker = p :=
  Ideal.ext fun _ ↦ by
    rw [MulRingSeminorm.mem_ker, Spectrum.coe_toMulRingSeminorm,
      trivialSpectrumPoint_apply_eq_zero_iff]

end Ideal
