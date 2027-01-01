/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.CoxeterReduction

/-!
# Lengths and finite factors in the extended affine Weyl group of `GL_n`

Let `a` be a decreasing vector in `ℤ ^ (n + 1)`, and let `x` and `y` be permutations such that no
inversion of `y⁻¹` is orthogonal to `a`. Then `x t_a y` is the dominant normal form of an element of
the extended affine Weyl group `ℤ ^ (n + 1) ⋊ S_(n+1)`, and its finite factor is `σ⁻¹(y) x` for an
automorphism `σ` of the based root datum
(`finiteFactor_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr`). This file
expresses the lengths of `x t_a y` and, for `σ = 1`, of its finite factor `y x` by the Coxeter
lengths of permutations.

## Main results

* `iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr_add_length` and
  `ncard_inversions_finiteFactor_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr`: the
  lengths of `x t_a y` and of its finite factor for `σ = 1`. For `y = 1`, and every `σ`, these are
  `iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl` and
  `ncard_inversions_finiteFactor_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl`.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §3.3.
-/

public section

open Equiv RootPairing SemidirectProduct

namespace TauCeti.GeneralLinear

universe u

variable {n : ℕ} [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
  {a : Fin (n + 1) → Multiplicative ℤ} (ha : Antitone a) (x : Perm (Fin (n + 1)))

include ha

section

variable {y : Perm (Fin (n + 1))} (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → a i ≠ a j)

include hy

/-- **The length of `x t_a y`**: `ℓ(x t_a y) + ℓ(y) = ℓ(x) + ℓ(t_a)`, for a decreasing vector `a`
and permutations `x` and `y` such that no inversion of `y⁻¹` is orthogonal to `a`. -/
theorem iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr_add_length :
    (diagonalRootBase.{u} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv _ (.inr x * .inl a * .inr y)) +
      (permCoxeterSystem (n + 1)).length y =
    (permCoxeterSystem (n + 1)).length x + (diagonalRootBase.{u} n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv _ (.inl a)) := by
  have h :=
    isMinimalInFiniteCoset_diagonalExtendedAffineWeylGroupMulEquiv_inl_mul_inr_iff.{u}.2 ⟨ha, hy⟩
  rw [diagonalExtendedAffineWeylGroupMulEquiv_inl_mul_inr] at h
  rw [diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr,
    ← ncard_inversions_diagonalExtendedAffineWeylGroupMulEquiv_inr.{u} x,
    ← ncard_inversions_diagonalExtendedAffineWeylGroupMulEquiv_inr.{u} y,
    diagonalExtendedAffineWeylGroupMulEquiv_inl]
  exact h.iwahoriWeylLength_mul_add_ncard_inversions _

omit [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component] in
/-- **The length of the finite factor of `x t_a y`** for `σ = 1` is `ℓ(y x)`, for a decreasing
vector `a` and permutations `x` and `y` such that no inversion of `y⁻¹` is orthogonal to `a`. -/
theorem ncard_inversions_finiteFactor_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr :
    (inversions _ (diagonalRootBase.{u} n) ((diagonalRootBase n).finiteFactor 1
      (diagonalExtendedAffineWeylGroupMulEquiv _ (.inr x * .inl a * .inr y)))).ncard =
      (permCoxeterSystem (n + 1)).length (y * x) := by
  rw [finiteFactor_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr 1 ha hy, inv_one,
    map_one, MulAut.one_apply, ← map_mul, ← map_mul, ← map_mul,
    ncard_inversions_diagonalExtendedAffineWeylGroupMulEquiv_inr]

end

/-- **The length of `x t_a`** is `ℓ(x) + ℓ(t_a)`, for a decreasing vector `a` and a permutation
`x`. -/
theorem iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl :
    (diagonalRootBase.{u} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv _ (.inr x * .inl a)) =
      (permCoxeterSystem (n + 1)).length x + (diagonalRootBase.{u} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv _ (.inl a)) := by
  simpa only [map_one, mul_one, CoxeterSystem.length_one, add_zero] using
    iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr_add_length.{u}
      ha x (y := 1) fun i j hij h ↦ absurd h hij.asymm

omit [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component] in
/-- **The length of the finite factor of `x t_a`** is `ℓ(x)`, for a decreasing vector `a`, a
permutation `x` and every automorphism `σ` of the based root datum. -/
theorem ncard_inversions_finiteFactor_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl
    (σ : (diagonalRootBase.{u} n).basedAut) :
    (inversions _ (diagonalRootBase.{u} n) ((diagonalRootBase n).finiteFactor σ
      (diagonalExtendedAffineWeylGroupMulEquiv _ (.inr x * .inl a)))).ncard =
      (permCoxeterSystem (n + 1)).length x := by
  have h := finiteFactor_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr σ ha (y := 1)
    (fun i j hij h ↦ absurd h hij.asymm) x
  simp only [map_one, mul_one, one_mul] at h
  rw [h, ncard_inversions_diagonalExtendedAffineWeylGroupMulEquiv_inr]

end TauCeti.GeneralLinear
