/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Basic
public import TauCeti.LinearAlgebra.End.JordanChain.Basic

/-!
# The `𝔰𝔩₂` triple of a Jordan-chain basis

Let `N` be an endomorphism of a module `V` over a commutative ring with a Jordan-chain basis
(`Module.End.JordanChainBasis`). On a chain `v, N v, …, N ^ (l - 1) v` of length `l`, let `H` act on
`N ^ j v` as multiplication by `l - 1 - 2 j`, and let `E` kill `v` and send `N ^ (j + 1) v` to
`(j + 1) (l - 1 - j) N ^ j v`. Then `(H, E, N)` satisfies the `𝔰𝔩₂` relations, with `N` as lowering
operator: each chain spans the standard representation of highest weight `l - 1`.

So every nilpotent endomorphism of a finite-dimensional vector space, over a field of any
characteristic, is the lowering operator of a zero-inclusive `𝔰𝔩₂` triple in `End V`
(`TauCeti.IsSl2TripleOrZero`). This is the Jacobson–Morozov theorem for `𝔤𝔩(V)`, including `N = 0`.
The version for Lie algebras with nondegenerate Killing form is in
`TauCeti.Algebra.Lie.Sl2.JacobsonMorozov`; it does not apply to `𝔤𝔩(V)`, which has a centre.

## Main results

* `Module.End.JordanChainBasis.exists_isSl2TripleOrZero`: the triple of a Jordan-chain basis.
* `Module.End.exists_isSl2TripleOrZero`: a nilpotent endomorphism of a finite-dimensional vector
  space is the lowering operator of a triple.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §7.2.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, §3.2 and §3.6.
-/

public section

open Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Module.End

namespace JordanChainBasis

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] {N : End R V}

/-- **A Jordan-chain basis completes `N` to an `𝔰𝔩₂` triple.** On a chain `v, N v, …` of length `l`
the neutral element acts on `N ^ j v` by `l - 1 - 2 j`, and the raising element sends
`N ^ (j + 1) v` to `(j + 1) (l - 1 - j) N ^ j v`. -/
theorem exists_isSl2TripleOrZero (c : N.JordanChainBasis ι) :
    ∃ h e : End R V, TauCeti.IsSl2TripleOrZero h e N := by
  let H : End R V := c.basis.constr R fun p ↦
    ((c.len p.1 : ℤ) - 1 - 2 * (p.2 : ℕ)) • (N ^ (p.2 : ℕ)) (c.head p.1)
  let E : End R V := c.basis.constr R fun p ↦
    ((p.2 : ℕ) * (c.len p.1 - p.2) : ℤ) • (N ^ ((p.2 : ℕ) - 1)) (c.head p.1)
  have hN (i : ι) (j : ℕ) : N ((N ^ j) (c.head i)) = (N ^ (j + 1)) (c.head i) := by
    rw [pow_succ', mul_apply_eq_comp]
  have hzero (i : ι) {j : ℕ} (hj : c.len i ≤ j) : (N ^ j) (c.head i) = 0 :=
    pow_map_zero_of_le hj (c.pow_len_apply_head i)
  -- The formulas for `H` and `E` hold along the whole chain, past its end too.
  have hH (i : ι) (j : ℕ) : H ((N ^ j) (c.head i)) =
      ((c.len i : ℤ) - 1 - 2 * j) • (N ^ j) (c.head i) := by
    rcases lt_or_ge j (c.len i) with hj | hj
    · have := c.basis.constr_basis R
        (fun p ↦ ((c.len p.1 : ℤ) - 1 - 2 * (p.2 : ℕ)) • (N ^ (p.2 : ℕ)) (c.head p.1)) ⟨i, ⟨j, hj⟩⟩
      simpa only [c.basis_apply] using this
    · rw [hzero i hj, map_zero, smul_zero]
  have hE (i : ι) (j : ℕ) : E ((N ^ j) (c.head i)) =
      ((j : ℤ) * (c.len i - j)) • (N ^ (j - 1)) (c.head i) := by
    rcases lt_or_ge j (c.len i) with hj | hj
    · have := c.basis.constr_basis R (fun p ↦
        ((p.2 : ℕ) * (c.len p.1 - p.2) : ℤ) • (N ^ ((p.2 : ℕ) - 1)) (c.head p.1)) ⟨i, ⟨j, hj⟩⟩
      simpa only [c.basis_apply] using this
    · rw [hzero i hj, map_zero]
      rcases hj.eq_or_lt with rfl | hj
      · simp
      · rw [hzero i (by omega), smul_zero]
  refine ⟨H, E, c.basis.ext fun ⟨i, j⟩ ↦ ?_, c.basis.ext fun ⟨i, j⟩ ↦ ?_,
    c.basis.ext fun ⟨i, j⟩ ↦ ?_⟩ <;>
  rw [c.basis_apply, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  · rw [hN, hE, hE, hH, map_zsmul, hN]
    rcases (j : ℕ) with _ | j
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      module
  · rw [LinearMap.smul_apply, hE, hH, map_zsmul, map_zsmul, hH, hE]
    rcases (j : ℕ) with _ | j
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      module
  · rw [LinearMap.neg_apply, LinearMap.smul_apply, hN, hH, hH, map_zsmul, hN]
    push_cast
    module

end JordanChainBasis

/-- **Jacobson–Morozov for `𝔤𝔩(V)`.** A nilpotent endomorphism of a finite-dimensional vector space
over a field of any characteristic is the lowering operator of a zero-inclusive `𝔰𝔩₂` triple. -/
theorem exists_isSl2TripleOrZero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {N : End K V} (hN : IsNilpotent N) :
    ∃ h e : End K V, TauCeti.IsSl2TripleOrZero h e N :=
  have ⟨_, _, ⟨c⟩⟩ := exists_jordanChainBasis hN
  c.exists_isSl2TripleOrZero

end Module.End
