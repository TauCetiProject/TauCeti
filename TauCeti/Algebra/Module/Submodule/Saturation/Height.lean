/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Saturation
public import TauCeti.RingTheory.Ideal.Height

/-!
# Clearing denominators at a prime of height at most one

At a prime `p` of height at most one, any element of `p` can replace a regular denominator
after taking a suitable power. The exponent can be chosen uniformly on the localization of a
finitely generated submodule. For two primes with `p` not contained in the other, choosing the
element outside the other prime gives a multiplier that is a unit there.

Adapted from the GromovWitten contributors' `GromovWitten/Algebra/TameGluing.lean`,
`exists_mem_dvd_of_height_eq_one` and `exists_pow_mul_mem_of_span` (Apache 2.0, revision
`f27f369076556f42df6f09bb02cdd802fc0bfa2f`).
-/

public section

open scoped nonZeroDivisors

namespace Submodule

/-- Suppose every vector in a finitely generated submodule `P` has a regular multiple in `Q`.
At a prime `p` of height at most one, a single power of any `t ∈ p` takes the entire
localization of `P` into that of `Q`, both viewed by saturation in the ambient module. -/
theorem FG.exists_pow_smul_mem_saturation_of_height_le_one
    {R X : Type*} [CommRing R] [AddCommMonoid X] [Module R X]
    {P Q : Submodule R X} (hP : P.FG) (hPQ : P ≤ saturation R⁰ Q)
    {p : Ideal R} [p.IsPrime] (hp : p.height ≤ 1) {t : R} (ht : t ∈ p) :
    ∃ n : ℕ, ∀ x ∈ saturation p.primeCompl P, t ^ n • x ∈ saturation p.primeCompl Q := by
  obtain ⟨d, hd, hdQ⟩ := hP.exists_smul_mem_of_le_saturation hPQ
  obtain ⟨s, hs, n, hsn⟩ := Ideal.exists_mul_pow_mem_of_height_le_one
    (I := Ideal.span {d}) hp (fun _ hq hle ↦
      notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
        (hle (Ideal.mem_span_singleton_self d)) hq hd) ht
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hsn
  refine ⟨n, fun x hx ↦ ?_⟩
  obtain ⟨a, ha, hax⟩ := mem_saturation_iff.mp hx
  refine mem_saturation_iff.mpr ⟨a * s, p.primeCompl.mul_mem ha
    (Ideal.mem_primeCompl_iff.mpr hs), ?_⟩
  have hmul : a * s * t ^ n = b * (d * a) := by
    rw [mul_assoc, hb]
    ac_rfl
  rw [smul_smul, hmul, mul_smul, mul_smul]
  exact Q.smul_mem b (hdQ _ hax)

end Submodule
