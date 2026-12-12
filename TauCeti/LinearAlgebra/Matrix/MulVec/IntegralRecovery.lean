/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.GroupWithZero.Regular
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# Simultaneous integrality from scaled matrix tests

`Matrix.exists_smul_mem_of_mulVec_eq_smul` clears a family of vectors with one
scalar, given a common denominator for their scaled matrix tests and an
integer left inverse up to a scalar. In the theta-lift application the matrix
is the dual pairing, the scalar in the left-inverse identity is the hook
number, and each eligible form, embedding and point gives one test. The
subring for that test is the ring of integers for its embedding. The argument
also applies at eligible primes dividing the hook number.

This generalizes the local recovery and normalization argument of
`New.Data.exists_lowerChain_integral_and_weylNormSq_le` in
[lsernau/grh-lean, `New/Determinant/AuxiliaryForms/SpanningForms.lean`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean
-/

public section

namespace Matrix

/-- Let `A` and `B` be integer matrices with `B * A = h • 1`, where `h` is nonzero in `K`.
If `A` sends each `value k` to `β • period k` over `K`, and `N` clears the periods in the
respective subrings when `β ≠ 0`, then one unit `s` clears all the values. When `β ≠ 0`, the
normalization satisfies `s * β = h * N`. The image of `h` need not be a unit in any subring. -/
theorem exists_smul_mem_of_mulVec_eq_smul {κ m n K : Type*} [Field K]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℤ) {B : Matrix n m ℤ}
    {h : ℤ} (hBA : B * A = h • 1) (hh : (h : K) ≠ 0) (S : κ → Subring K)
    (value : κ → n → K) (period : κ → m → K) (β : K) (N : Kˣ)
    (hperiod : ∀ k, A.map (Int.castRingHom K) *ᵥ value k = β • period k)
    (hint : β ≠ 0 → ∀ k j, ((N : K) • period k) j ∈ S k) :
    ∃ s : Kˣ, (β ≠ 0 → (s : K) * β = (h : K) * N) ∧
      ∀ k i, ((s : K) • value k) i ∈ S k := by
  have hBA' : B.map (Int.castRingHom K) * A.map (Int.castRingHom K) = (h : K) • 1 := by
    simpa only [Int.coe_castRingHom] using map_mul_eq_smul_one (Int.castRingHom K) hBA
  obtain ⟨s, hs⟩ : ∃ s : Kˣ, β ≠ 0 → (s : K) * β = (h : K) * N := by
    by_cases hβ : β = 0
    · exact ⟨1, fun hne ↦ (hne hβ).elim⟩
    refine ⟨Units.mk0 ((h : K) * N / β) (div_ne_zero (mul_ne_zero hh N.ne_zero) hβ), fun _ ↦ ?_⟩
    exact div_mul_cancel₀ _ hβ
  refine ⟨s, hs, fun k ↦ ?_⟩
  have recover {y : m → K}
      (hxy : A.map (Int.castRingHom K) *ᵥ ((s : K) • value k) = (h : K) • y)
      (hy : ∀ j, y j ∈ S k) : ∀ i, ((s : K) • value k) i ∈ S k :=
    (B.map (Int.castRingHom K)).forall_mem_of_mulVec_eq_smul hBA' (IsRegular.of_ne_zero hh).left
      (fun _ _ ↦ Commute.all ..) (fun i j ↦ intCast_mem (S k) (B i j)) hxy hy
  by_cases hβ : β = 0
  · refine recover (y := 0) ?_ (fun _ ↦ zero_mem (S k))
    simp only [mulVec_smul, hperiod k, hβ, zero_smul, smul_zero]
  · refine recover (y := (N : K) • period k) ?_ (hint hβ k)
    simp only [mulVec_smul, hperiod k, smul_smul, hs hβ]

end Matrix
