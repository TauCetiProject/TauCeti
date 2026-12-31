/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.GroupTheory.Coxeter.DemazureProduct
public import TauCeti.GroupTheory.Perm.Coxeter
import TauCeti.GroupTheory.Perm.WeakOrder

/-!
# Factorizations of shrunken elements of the Iwahori–Weyl group of `GL_n`

Let `x t_λ y` be an element of the Iwahori–Weyl group `ℤ ^ (n + 1) ⋊ S_(n+1)` in dominant normal
form, that is, `λ` is nonincreasing and not constant on the inversions of `y⁻¹`. It is shrunken when
for all `i < j` with `x i < x j` the difference `λ i - λ j` is at least `1`, and at least `2` if
`(i, j)` is an inversion of `y⁻¹`
(`TauCeti.GeneralLinear.forall_alcoveShift_inr_mul_inl_mul_inr_ne_zero_iff`). This file proves that
the translation part of such an element can be split between two factors of additive length, and
that the product of the factors in the opposite order is `u t_γ` for a permutation `u` and a
nonincreasing vector `γ`. This is the combinatorial part of He's comparison of the affine
Deligne–Lusztig varieties of `x t_λ y` with those of elements `c t_γ`.

## Main definitions

* `TauCeti.GeneralLinear.descentVector`: the vector `r` in the decomposition `λ = m + r`. It only
  depends on `y`.
* `TauCeti.GeneralLinear.shrunkenSort`: the permutation `τ` in the factorization
  `x t_λ y = (x t_m τ) (τ⁻¹ t_r y)`.
* `TauCeti.GeneralLinear.shrunkenCocharacter` and `TauCeti.GeneralLinear.shrunkenFiniteFactor`: the
  vector `γ` with `t_r y x t_m τ = y x τ t_γ`, and the Demazure product `c` of `τ⁻¹` and `y x τ`.

## Main results

* `TauCeti.GeneralLinear.antitone_sub_descentVector` and
  `TauCeti.GeneralLinear.sub_descentVector_ne`: `m = λ - r` is nonincreasing, and for a shrunken
  element it is not constant on the pairs whose order `x` preserves.
* `TauCeti.GeneralLinear.antitone_shrunkenCocharacter` and
  `TauCeti.GeneralLinear.sum_shrunkenCocharacter`: `γ` is nonincreasing and has the sum of `λ`.
* `TauCeti.GeneralLinear.mul_mem_parabolic_of_shrunkenFiniteFactor_mem`: every standard parabolic
  subgroup that contains `c` contains `y x`.
* `TauCeti.GeneralLinear.length_mul_shrunkenSort_add_length`: `ℓ(y x τ) + ℓ(τ) = ℓ(y x)`.

* `iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr_mul`: the lengths
  add up in `x t_(m + r) y = (x t_m τ) (τ⁻¹ t_r y)`.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §5.4.
-/

public section

open Equiv

namespace TauCeti.GeneralLinear

universe u

variable {n : ℕ} {x y : Perm (Fin (n + 1))} {lam : Fin (n + 1) → ℤ}

/-! ### The two parts of `λ` -/

variable (y) in
/-- **The descent vector of `y⁻¹`**: the nonincreasing vector that starts with `0` and drops by `1`
from `k` to `k + 1` exactly when `y⁻¹ (k + 1) < y⁻¹ k`. -/
def descentVector : Fin (n + 1) → ℤ :=
  Fin.partialSum fun k : Fin n ↦ if y⁻¹ k.succ < y⁻¹ k.castSucc then -1 else 0

variable (y) in
/-- The descent vector starts with `0`. -/
@[simp]
theorem descentVector_zero : descentVector y 0 = 0 :=
  Fin.partialSum_zero _

variable (y) in
/-- The descent vector drops by `1` at the descents of `y⁻¹`. -/
theorem descentVector_succ (k : Fin n) : descentVector y k.succ =
    descentVector y k.castSucc + if y⁻¹ k.succ < y⁻¹ k.castSucc then -1 else 0 :=
  Fin.partialSum_succ _ _

variable (y) in
private theorem strictMono_descentVector :
    StrictMono fun j ↦ toLex (-descentVector y j, y⁻¹ j) := by
  refine Fin.strictMono_iff_lt_succ.2 fun k ↦ ?_
  have hne := y⁻¹.injective.ne k.castSucc_lt_succ.ne
  rw [Prod.Lex.toLex_lt_toLex, descentVector_succ]
  split_ifs with h
  · exact .inl (by simp)
  · exact .inr ⟨by simp, (not_lt.1 h).lt_of_ne hne⟩

variable (y) in
/-- The descent vector is nonincreasing. -/
theorem antitone_descentVector : Antitone (descentVector y) :=
  antitone_iff_forall_lt.2 fun i j hij ↦ by
    have := Prod.Lex.toLex_lt_toLex.1 (strictMono_descentVector y hij)
    omega

/-- The descent vector is not constant on the inversions of `y⁻¹`. -/
theorem descentVector_ne {i j : Fin (n + 1)} (hij : i < j) (h : y⁻¹ j < y⁻¹ i) :
    descentVector y i ≠ descentVector y j := fun h' ↦ by
  have := Prod.Lex.toLex_lt_toLex.1 (strictMono_descentVector y hij)
  dsimp only at this
  omega

/-- If `λ` is nonincreasing and not constant on the inversions of `y⁻¹`, then the difference of `λ`
and the descent vector of `y⁻¹` is nonincreasing. -/
theorem antitone_sub_descentVector (hlam : Antitone lam)
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j) : Antitone (lam - descentVector y) :=
  Fin.antitone_iff_succ_le.2 fun k ↦ by
    have hle := hlam k.castSucc_lt_succ.le
    have hy := hy _ _ k.castSucc_lt_succ
    rw [Pi.sub_apply, Pi.sub_apply, descentVector_succ]
    split_ifs with h
    · have := hy h
      omega
    · omega

section Sub

variable (hlam : Antitone lam) (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j)
  (hx : ∀ i j, i < j → x i < x j → (if y⁻¹ j < y⁻¹ i then 2 else 1) ≤ lam i - lam j)

include hlam hy hx

private theorem strictMono_descentVector_sub :
    StrictMono fun j ↦ toLex (descentVector y j - lam j, OrderDual.toDual (x j)) := by
  refine Fin.strictMono_iff_lt_succ.2 fun k ↦ ?_
  have hk := k.castSucc_lt_succ
  have hne := x.injective.ne hk.ne
  have hle := hlam hk.le
  have hy := hy _ _ hk
  have hx := hx _ _ hk
  simp only [Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual, descentVector_succ]
  split_ifs at hx ⊢ with h
  · have := hy h
    omega
  · omega

/-- If `x t_λ y` is shrunken in dominant normal form, then the difference of `λ` and the descent
vector of `y⁻¹` is not constant on the pairs whose order `x` preserves. -/
theorem sub_descentVector_ne {i j : Fin (n + 1)} (hij : i < j) (h : x i < x j) :
    (lam - descentVector y) i ≠ (lam - descentVector y) j := fun h' ↦ by
  have := Prod.Lex.toLex_lt_toLex.1 (strictMono_descentVector_sub hlam hy hx hij)
  simp only [OrderDual.toDual_lt_toDual, Pi.sub_apply] at this h'
  omega

end Sub

/-! ### The dominant element `c t_γ` -/

section Dominant

variable (x y lam)

/-- The permutation `τ` of the factorization `x t_λ y = (x t_m τ) (τ⁻¹ t_r y)`, for the descent
vector `r` of `y⁻¹` and `m = λ - r`. It is the stable permutation that sorts the vector
`i ↦ r (y (x i)) + m i` into nonincreasing order. -/
def shrunkenSort : Perm (Fin (n + 1)) :=
  Tuple.sortDesc fun i ↦ descentVector y ((y * x) i) + (lam - descentVector y) i

/-- **The cocharacter `γ` of the dominant element `c t_γ`** that is compared with `x t_λ y`. For the
descent vector `r` of `y⁻¹`, `m = λ - r` and `τ = shrunkenSort x y λ` it satisfies
`t_r y x t_m τ = y x τ t_γ`. -/
def shrunkenCocharacter (i : Fin (n + 1)) : ℤ :=
  descentVector y ((y * x) (shrunkenSort x y lam i)) +
    (lam - descentVector y) (shrunkenSort x y lam i)

/-- **The finite part `c` of the dominant element `c t_γ`** that is compared with `x t_λ y`: the
Demazure product of `τ⁻¹` and `y x τ`, for `τ = shrunkenSort x y λ`. -/
noncomputable def shrunkenFiniteFactor : Perm (Fin (n + 1)) :=
  (permCoxeterSystem (n + 1)).demazureMul (shrunkenSort x y lam)⁻¹ (y * x * shrunkenSort x y lam)

/-- The permutation `τ` as a stable sort. -/
theorem shrunkenSort_def : shrunkenSort x y lam =
    Tuple.sortDesc fun i ↦ descentVector y ((y * x) i) + (lam - descentVector y) i :=
  (rfl)

/-- The entries of `γ`. -/
theorem shrunkenCocharacter_apply (i : Fin (n + 1)) : shrunkenCocharacter x y lam i =
    descentVector y (y (x (shrunkenSort x y lam i))) +
      (lam - descentVector y) (shrunkenSort x y lam i) :=
  (rfl)

/-- The permutation `c` as a Demazure product. -/
theorem shrunkenFiniteFactor_def : shrunkenFiniteFactor x y lam =
    (permCoxeterSystem (n + 1)).demazureMul (shrunkenSort x y lam)⁻¹
      (y * x * shrunkenSort x y lam) :=
  (rfl)

/-- The vector `γ` is nonincreasing. -/
theorem antitone_shrunkenCocharacter : Antitone (shrunkenCocharacter x y lam) :=
  fun i j hij ↦ by
    have h := Tuple.antitone_sortDesc
      (fun i ↦ descentVector y ((y * x) i) + (lam - descentVector y) i) hij
    rwa [← shrunkenSort_def] at h

/-- The sums of `γ` and `λ` agree. -/
@[simp]
theorem sum_shrunkenCocharacter : ∑ i, shrunkenCocharacter x y lam i = ∑ i, lam i := by
  simp only [shrunkenCocharacter, Finset.sum_add_distrib]
  rw [Equiv.sum_comp (shrunkenSort x y lam) (lam - descentVector y),
    Equiv.sum_comp (shrunkenSort x y lam) fun i ↦ descentVector y ((y * x) i),
    Equiv.sum_comp (y * x) (descentVector y)]
  simp

variable {x y lam}

/-- Every standard parabolic subgroup that contains `c` contains `y x`. -/
theorem mul_mem_parabolic_of_shrunkenFiniteFactor_mem {J : Set (Fin n)}
    (h : shrunkenFiniteFactor x y lam ∈ (permCoxeterSystem (n + 1)).parabolic J) :
    y * x ∈ (permCoxeterSystem (n + 1)).parabolic J := by
  rw [shrunkenFiniteFactor, CoxeterSystem.demazureMul_mem_parabolic_iff] at h
  simpa using mul_mem h.2 h.1

/-- If `λ` is nonincreasing and not constant on the inversions of `y⁻¹`, then right multiplication
of `y x` by `τ = shrunkenSort x y λ` cancels exactly the length of `τ`. -/
theorem length_mul_shrunkenSort_add_length (hlam : Antitone lam)
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j) :
    (permCoxeterSystem (n + 1)).length (y * x * shrunkenSort x y lam) +
        (permCoxeterSystem (n + 1)).length (shrunkenSort x y lam) =
      (permCoxeterSystem (n + 1)).length (y * x) := by
  rw [shrunkenSort_def]
  exact Perm.permCoxeterSystem_length_mul_sortDesc_add_length (antitone_sub_descentVector hlam hy)
    (antitone_descentVector y) (y * x)

end Dominant

/-! ### Lengths -/

/-- **Splitting a translation between two factors of additive length.** Let `m` be a nonincreasing
vector with `m i ≠ m j` for all `i < j` with `x i < x j`, and let `t_r y` have minimal length in its
coset for the finite Weyl group. Then for every permutation `τ` the lengths add up in the
factorization `x t_(m + r) y = (x t_m τ) (τ⁻¹ t_r y)`. In coordinates the condition on `t_r y` is
`TauCeti.GeneralLinear.isMinimalInFiniteCoset_diagonalExtendedAffineWeylGroupMulEquiv_iff`. -/
theorem iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr_mul
    [DecidableEq (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component]
    {m r : Fin (n + 1) → Multiplicative ℤ} (hm : Antitone m)
    (hx : ∀ i j, i < j → x i < x j → m i ≠ m j)
    (h : (diagonalRootBase.{u} n).IsMinimalInFiniteCoset
      (diagonalExtendedAffineWeylGroupMulEquiv _ (.inl r * .inr y))) (τ : Perm (Fin (n + 1))) :
    (diagonalRootBase n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv.{u} _
        (.inr x * .inl m * .inr τ * (.inr τ⁻¹ * (.inl r * .inr y)))) =
      (diagonalRootBase n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (.inr x * .inl m * .inr τ)) +
        (diagonalRootBase n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv.{u} _ (.inr τ⁻¹ * (.inl r * .inr y))) := by
  let P := diagonalRootDatum.{u} (n + 1)
  let e := diagonalExtendedAffineWeylGroupMulEquiv.{u} (n + 1)
  have hfin (z : Perm (Fin (n + 1))) : e (.inr z) =
      P.weylGroupToExtendedAffine (P.extendedAffineWeylGroupToWeylGroup (e (.inr z))) := by
    simp [e, P]
  have hτ : e (.inr τ⁻¹) =
      P.weylGroupToExtendedAffine (P.extendedAffineWeylGroupToWeylGroup (e (.inr τ)))⁻¹ := by
    rw [map_inv, map_inv, map_inv, ← hfin]
  have hx' (p : DiagonalRootIndex.{u} (n + 1)) (hp : (diagonalRootBase n).IsPos p)
      (h : P.root' p (fun i ↦ (m i.down).toAdd) = 0) : ¬ (diagonalRootBase n).IsPos
        (P.weylGroupToPerm (P.extendedAffineWeylGroupToWeylGroup (e (.inr x))) p) := fun hxp ↦ by
    rw [weylGroupToPerm_diagonalExtendedAffineWeylGroupMulEquiv_apply] at hxp
    rw [diagonalRootBase_isPos_iff] at hp hxp
    rw [diagonalRootDatum_root'_apply, sub_eq_zero] at h
    exact hx _ _ hp (by simpa [SplitTorus.coordinatePermRootIndex_coe, Equiv.permCongr_apply]
      using hxp) (Multiplicative.toAdd.injective h)
  rw [map_mul, hfin y, diagonalExtendedAffineWeylGroupMulEquiv_inl] at h
  simp only [map_mul]
  rw [hfin x, hfin y, hfin τ, hτ, diagonalExtendedAffineWeylGroupMulEquiv_inl,
    diagonalExtendedAffineWeylGroupMulEquiv_inl]
  exact h.iwahoriWeylLength_mul_eq_add_of_mem_dominantChamber
    (toAdd_comp_down_mem_dominantChamber hm) hx' _

end TauCeti.GeneralLinear
