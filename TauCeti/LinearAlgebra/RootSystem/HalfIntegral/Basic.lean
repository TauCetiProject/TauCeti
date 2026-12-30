/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Basis
import TauCeti.LinearAlgebra.RootSystem.Flip

/-!
# Half-integral points of a root system

Let `P` be a finite crystallographic root pairing with base `b`, and let `ν` be an additive
functional on the weight space, with values in a linearly ordered field such as `ℝ`. This file
studies the `ν` that take values in `½ℤ` on the roots and satisfy

* `0 ≤ ν(αᵢ) ≤ 1` for every simple root `αᵢ`, and
* `ν(α) ≠ 1` for every positive root `α`.

Such points occur as the dominant real parts of the Satake parameters of generic unitary unramified
representations of a split adjoint `p`-adic group, `P` being the root system of the dual group, when
the compact part of the parameter is central. There the second condition is genericity, the bound on
the simple roots is a consequence of unitarity, and `ν = 0` says that the representation is
tempered. For a noncentral compact part genericity does not imply the second condition.

These conditions already force every positive root to take one of the values `0` and `1/2`
(`RootPairing.Base.map_root_eq_zero_or_eq_half_of_isPos`): adding a simple root to a positive root
raises the value by `0` or `1/2`, and it never lands on `1`. So `2ν` is minuscule. If `ν` is also
half-integral on all integral weights, then `2ν` is the pairing with an element of the coroot
lattice, and the only minuscule element of the coroot lattice is zero. Hence `ν` vanishes on the
integral weights (`RootPairing.Base.map_eq_zero_of_forall_halfIntegral`).

Half-integrality on all integral weights follows from half-integrality on a few of them.
`TauCeti/LinearAlgebra/RootSystem/HalfIntegral/TestNode.lean` lists the fundamental weights needed
for each Cartan type, when some element of the Weyl group carries `ν` to `-ν`. That condition holds
for the parameter of a representation with an invariant hermitian form, and it makes `ν` take
values in `¼ℤ` on every integral weight
(`RootPairing.Base.exists_two_mul_map_two_nsmul_eq_intCast`).

The integral weights are the elements of `P.flip.coweightLattice`, the coweight lattice of the dual
pairing. The roots need not span the weight space.

## Main results

* `RootPairing.Base.map_root_eq_zero_or_eq_half_of_isPos`: under the conditions above every positive
  root takes the value `0` or `1/2`.
* `RootPairing.Base.map_eq_zero_of_forall_halfIntegral`: if moreover `ν` is half-integral on the
  integral weights, it vanishes on them.
* `RootPairing.Base.exists_two_mul_map_two_nsmul_eq_intCast`: if `ν` is half-integral on the simple
  roots and `ν (w • x) = -ν x` for an integral weight `x` and some Weyl group element `w`, then `ν`
  is half-integral on `2 • x`.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §6. They treat the generic half-integral points type by type; the
  argument through minuscule elements of the coroot lattice given here is uniform.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.9 and §2.3.
-/

public section

open Module

namespace RootPairing.Base

variable {ι R M N 𝕜 : Type*} [AddCommGroup M] [AddCommGroup N]

section CommRing

variable [CommRing R] [Module R M] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- **A functional is half-integral on twice an integral weight at which the Weyl group changes its
sign.** Let `ν` be half-integral on the simple roots and let `x` be an integral weight. If
`ν (w • x) = -ν x` for some element `w` of the Weyl group, then `ν` is half-integral on `2 • x`. -/
theorem exists_two_mul_map_two_nsmul_eq_intCast [Ring 𝕜] {ν : M →+ 𝕜}
    (hhalf : ∀ i ∈ b.support, ∃ n : ℤ, 2 * ν (P.root i) = n) {x : M}
    (hx : x ∈ P.flip.coweightLattice) {w : P.weylGroup} (hw : ν (w • x) = -ν x) :
    ∃ n : ℤ, 2 * ν (2 • x) = n := by
  -- The difference `w x - x` lies in the root lattice, and `ν (w x - x) = -2 ν x`.
  have hspan : P.rootSpan ℤ ≤
      ((Int.castAddHom 𝕜).range.comap (2 • ν)).toIntSubmodule := by
    rw [rootSpan, ← b.span_int_root_support, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨n, hn⟩ := hhalf i hi
    exact ⟨n, by simpa [two_mul, two_nsmul] using hn.symm⟩
  obtain ⟨n, hn⟩ := hspan (weylGroup.smul_sub_mem_rootSpan_int
    (fun i ↦ by simpa using P.flip.mem_coweightLattice.1 hx i) w)
  refine ⟨-n, ?_⟩
  simp only [Int.coe_castAddHom, AddMonoidHom.coe_smul, Pi.smul_apply, map_sub, hw] at hn
  rw [Int.cast_neg, hn, map_nsmul]
  simp only [two_mul, two_nsmul]
  abel

/-- **Positive roots take the values `0` and `1/2`.** Suppose that `ν` takes half-integral values
between `0` and `1` on the simple roots, and never takes the value `1` on a positive root. Then
every positive root takes the value `0` or `1/2`. -/
theorem map_root_eq_zero_or_eq_half_of_isPos [Finite ι] [CharZero R] [IsDomain R]
    [P.IsCrystallographic] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {ν : M →+ 𝕜}
    (hnonneg : ∀ i ∈ b.support, 0 ≤ ν (P.root i)) (hle : ∀ i ∈ b.support, ν (P.root i) ≤ 1)
    (hhalf : ∀ i ∈ b.support, ∃ n : ℤ, 2 * ν (P.root i) = n)
    (hne : ∀ j, b.IsPos j → ν (P.root j) ≠ 1) {j : ι} (hj : b.IsPos j) :
    ν (P.root j) = 0 ∨ ν (P.root j) = 1 / 2 := by
  have hsimple (i : ι) (hi : i ∈ b.support) : ν (P.root i) = 0 ∨ ν (P.root i) = 1 / 2 := by
    obtain ⟨n, hn⟩ := hhalf i hi
    have h0 : 0 ≤ n := by exact_mod_cast hn ▸ mul_nonneg zero_le_two (hnonneg i hi)
    have h2 : (n : 𝕜) < 2 := by
      linarith [(hle i hi).lt_of_ne (hne i (b.isPos_of_mem_support hi))]
    have h2 : n < 2 := by exact_mod_cast h2
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · exact .inl (by simpa using hn)
    · exact .inr (by push_cast at hn; linarith)
  -- Adding a simple root raises the value by `0` or `1/2`, and it cannot land on `1`.
  refine (hj.induction_on_add
    (p := fun j ↦ b.IsPos j ∧ (ν (P.root j) = 0 ∨ ν (P.root j) = 1 / 2))
    (fun i hi ↦ ⟨b.isPos_of_mem_support hi, hsimple i hi⟩) ?_).2
  rintro i l k hk ⟨hi, hi'⟩ hl
  have hkpos := hi.add (b.isPos_of_mem_support hl) hk
  have hk1 := hne k hkpos
  refine ⟨hkpos, ?_⟩
  rw [hk, map_add] at hk1 ⊢
  rcases hi' with h | h <;> rcases hsimple l hl with h' | h'
  · simp [h, h']
  · simp [h, h']
  · simp [h, h']
  · exact absurd (by rw [h, h', add_halves]) hk1

/-- Under the hypotheses of `RootPairing.Base.map_root_eq_zero_or_eq_half_of_isPos`, every root,
positive or negative, takes a value of absolute value at most `1/2`. -/
theorem abs_map_root_le_half [Finite ι] [CharZero R] [IsDomain R]
    [P.IsCrystallographic] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {ν : M →+ 𝕜}
    (hnonneg : ∀ i ∈ b.support, 0 ≤ ν (P.root i)) (hle : ∀ i ∈ b.support, ν (P.root i) ≤ 1)
    (hhalf : ∀ i ∈ b.support, ∃ n : ℤ, 2 * ν (P.root i) = n)
    (hne : ∀ j, b.IsPos j → ν (P.root j) ≠ 1) (j : ι) : |ν (P.root j)| ≤ 1 / 2 := by
  have hpos {i : ι} (hi : b.IsPos i) : |ν (P.root i)| ≤ 1 / 2 := by
    rcases b.map_root_eq_zero_or_eq_half_of_isPos hnonneg hle hhalf hne hi with h | h <;>
      rw [h] <;> norm_num
  by_cases hj : b.IsPos j
  · exact hpos hj
  · let := P.indexNeg
    simpa using hpos ((Base.IsPos.neg_iff_not b j).mpr hj)

end CommRing

section Field

variable [Field R] [CharZero R] [Module R M] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- **A point half-integral on the integral weights vanishes on them.** Suppose that `ν` takes
values between `0` and `1` on the simple roots, never takes the value `1` on a positive root, and
takes half-integral values on all integral weights. Then `ν` is zero on the integral weights. -/
theorem map_eq_zero_of_forall_halfIntegral [Finite ι] [P.IsCrystallographic] [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {ν : M →+ 𝕜}
    (hnonneg : ∀ i ∈ b.support, 0 ≤ ν (P.root i)) (hle : ∀ i ∈ b.support, ν (P.root i) ≤ 1)
    (hne : ∀ j, b.IsPos j → ν (P.root j) ≠ 1)
    (hhalf : ∀ x ∈ P.flip.coweightLattice, ∃ n : ℤ, 2 * ν x = n)
    {x : M} (hx : x ∈ P.flip.coweightLattice) : ν x = 0 := by
  classical
  choose ω hω using fun i : ι ↦ b.flip.exists_forall_root'_eq fun j ↦ if j = i then (1 : R) else 0
  simp only [flip_root', flip_support] at hω
  have hωmem (i : ι) : ω i ∈ P.flip.coweightLattice := b.flip.mem_coweightLattice_iff.2 fun j ↦
    ⟨if (j : ι) = i then 1 else 0, by rw [flip_root', hω i j (by simpa using j.property)]; simp⟩
  choose n hn using fun i ↦ hhalf (ω i) (hωmem i)
  -- `2ν` is the pairing with the point `v = ∑ᵢ 2ν(ϖᵢ) αᵢ^∨` of the coroot lattice.
  let v : N := ∑ i ∈ b.support, n i • P.coroot i
  have hv : v ∈ P.corootSpan ℤ :=
    sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  have key {x : M} (hx : x ∈ P.flip.coweightLattice) :
      ∃ z : ℤ, 2 * ν x = z ∧ P.toLinearMap x v = z := by
    choose m hm using P.flip.mem_coweightLattice.1 hx
    simp only [flip_root'] at hm
    -- `x` and `∑ᵢ ⟨x, αᵢ^∨⟩ ϖᵢ` have the same pairings with the simple coroots, so `2ν` takes the
    -- same value at them.
    have hx0 := b.flip.map_eq_of_forall_root'_eq (ψ := 2 • ν)
      (by simpa [two_mul, two_nsmul] using hhalf) (x := x) (y := ∑ i ∈ b.support, m i • ω i)
      fun j hj ↦ by
        rw [flip_support] at hj
        rw [flip_root', map_sum, hm, Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, hω i j hj]]
        simp [hj]
    refine ⟨∑ i ∈ b.support, m i * n i, ?_, ?_⟩
    · have hx0 : ν x = ∑ i ∈ b.support, m i * ν (ω i) := by
        simpa [← Finset.mul_sum] using hx0
      simp [hx0, ← hn, Finset.mul_sum, mul_left_comm]
    · simp only [v, map_sum, map_zsmul]
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by simp [← hm, mul_comm]
  -- Every root takes one of the values `-1`, `0` and `1` at `v`, so `v` is minuscule.
  have hv0 : v = 0 := by
    refine P.eq_zero_of_mem_corootSpan_of_forall_root'_eq_intCast_of_abs_lt_two hv fun j ↦ ?_
    have hmem (i : ι) : P.root i ∈ P.flip.coweightLattice := P.flip.coroot_mem_coweightLattice i
    obtain ⟨z, hz, hz'⟩ := key (hmem j)
    refine ⟨z, ?_, hz'⟩
    have habs := b.abs_map_root_le_half hnonneg hle (fun i _ ↦ hhalf _ (hmem i)) hne j
    have habs : |2 * ν (P.root j)| < 2 := by
      rw [abs_mul, abs_two]
      linarith
    rw [hz] at habs
    exact_mod_cast habs
  obtain ⟨z, hz, hz'⟩ := key hx
  have : z = 0 := by simpa [hv0] using hz'.symm
  simpa [this] using hz

end Field

end RootPairing.Base
