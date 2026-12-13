/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring
import TauCeti.Algebra.GCDMonoid.Finset

/-!
# Primitive integer vectors in `ℤ`-spans

A vector `v` proportional to `m`, in the sense of the cross-product equations
`m j * v i = m i * v j`, satisfies `m i • v = v i • m` for every `i`
(`TauCeti.smul_eq_smul_of_forall_mul_eq_mul`).

On a finite index type, integer tuples satisfying these equations for a tuple `m : ι → ℤ` with a
nonzero coordinate form the `ℤ`-span of the primitive vector `i ↦ m i / gcd(m)`
(`TauCeti.forall_mul_eq_iff_mem_span_div_gcd`), and likewise for `m : ι → ℕ`
(`TauCeti.forall_natCast_mul_eq_iff_mem_span_div_gcd`).
-/

public section

namespace TauCeti

/-- A vector `v` proportional to `m`, in the sense that `m j * v i = m i * v j` for all `i` and
`j`, satisfies `m i • v = v i • m` for every `i`. -/
theorem smul_eq_smul_of_forall_mul_eq_mul {ι K : Type*} [CommMagma K] {m v : ι → K}
    (h : ∀ i j, m j * v i = m i * v j) (i : ι) : m i • v = v i • m :=
  funext fun j ↦ (h j i).trans (mul_comm _ _)

/-- For integers `m : ι → ℤ` on a finite index type with at least one nonzero entry, the
cross-product equations `m j * v i = m i * v j` hold for all `i, j` if and only if `v` lies in the
`ℤ`-span of the primitive vector `i ↦ m i / gcd(m)`. -/
theorem forall_mul_eq_iff_mem_span_div_gcd {ι : Type*} [Fintype ι] (m : ι → ℤ)
    (hm : ∃ i, m i ≠ 0) (v : ι → ℤ) :
    (∀ i j, m j * v i = m i * v j) ↔
      v ∈ Submodule.span ℤ {fun i ↦ m i / Finset.univ.gcd m} := by
  set g := Finset.univ.gcd m
  have hdvd (i : ι) : g ∣ m i := Finset.gcd_dvd (Finset.mem_univ i)
  obtain ⟨i₀, hi₀⟩ := hm
  have hg : g ≠ 0 := fun h ↦ hi₀ (Finset.gcd_eq_zero_iff.mp h i₀ (Finset.mem_univ i₀))
  rw [Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ?_, ?_⟩
  · -- Bézout: `g = Σⱼ mⱼ uⱼ`, so `vᵢ = t (mᵢ / g)` with `t = Σⱼ vⱼ uⱼ`.
    obtain ⟨u, hu : g = ∑ j, m j * u j⟩ := Finset.univ.gcd_eq_sum_mul m
    refine ⟨∑ j, v j * u j, funext fun i ↦ mul_left_cancel₀ hg ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    calc g * ((∑ j, v j * u j) * (m i / g)) = g * (m i / g) * ∑ j, v j * u j := by ring
      _ = ∑ j, u j * (m i * v j) := by
          rw [Int.mul_ediv_cancel' (hdvd i), Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j, u j * (m j * v i) := Finset.sum_congr rfl fun j _ ↦ by rw [hv i j]
      _ = g * v i := by
          rw [hu, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  · rintro ⟨t, rfl⟩ i j
    obtain ⟨a, ha⟩ := hdvd i
    obtain ⟨b, hb⟩ := hdvd j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ha, hb, Int.mul_ediv_cancel_left _ hg, Int.mul_ediv_cancel_left _ hg]
    ring

/-- For natural numbers `m : ι → ℕ` on a finite index type with at least one nonzero entry, the
cross-product equations `(m j : ℤ) * v i = (m i : ℤ) * v j` hold for all `i, j` if and only if
`v` lies in the `ℤ`-span of the primitive vector `i ↦ m i / gcd(m)`. -/
theorem forall_natCast_mul_eq_iff_mem_span_div_gcd {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hm : ∃ i, m i ≠ 0) (v : ι → ℤ) :
    (∀ i j, (m j : ℤ) * v i = (m i : ℤ) * v j) ↔
      v ∈ Submodule.span ℤ {fun i ↦ ((m i / Finset.univ.gcd m : ℕ) : ℤ)} := by
  obtain ⟨i₀, hi₀⟩ := hm
  rw [forall_mul_eq_iff_mem_span_div_gcd (fun i ↦ (m i : ℤ)) ⟨i₀, Int.natCast_ne_zero.mpr hi₀⟩,
    ← Finset.natCast_gcd]
  simp only [Int.natCast_div]

end TauCeti
