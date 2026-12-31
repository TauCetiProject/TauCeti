/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Shrunken
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.Recurrence
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.CoxeterReduction

/-!
# Dimensions in the shrunken Weyl chambers, for `GL_n`

Let `X_w(b)` be the affine Deligne–Lusztig loci of `GL_(n+1)` in the Witt vector affine flag variety
over a field `k`, for `w` in the Iwahori–Weyl group `ℤ ^ (n + 1) ⋊ S_(n+1)` with length `ℓ`. Let
`w = x t_λ y` be shrunken in dominant normal form: `λ` is nonincreasing, `λ i ≠ λ j` for every
inversion `(i, j)` of `y⁻¹`, and for all `i < j` with `x i < x j` the difference `λ i - λ j` is at
least `1`, and at least `2` if `(i, j)` is an inversion of `y⁻¹`. This file compares `X_w(b)` with
`X_{c t_γ}(b)` for the nonincreasing vector `γ = TauCeti.GeneralLinear.shrunkenCocharacter x y λ`
and the permutation `c = TauCeti.GeneralLinear.shrunkenFiniteFactor x y λ`. For all `b` it proves
the inequality

`dim X_w(b) ≥ dim X_{c t_γ}(b) + (ℓ(w) + ℓ(y x)) / 2 - (ℓ(c t_γ) + ℓ(c)) / 2`.

The finite factors of `w = x t_λ y` and of `c t_γ` are `y x` and `c`. So the last two terms are the
difference of the virtual dimensions of `X_w(b)` and `X_{c t_γ}(b)`, in which the terms that depend
on `b` cancel. In particular, if the dimension of `X_{c t_γ}(b)` is at least its virtual dimension,
then so is the dimension of `X_w(b)`. For more general fields and the same `c` and `γ`,
`TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_of_shrunken` says that `X_w(b)` is nonempty if
`X_{c t_γ}(b)` is nonempty.

## The proof

Let `r = TauCeti.GeneralLinear.descentVector y`, `m = λ - r` and
`τ = TauCeti.GeneralLinear.shrunkenSort x y λ`. The lengths add up in `w = (x t_m τ) (τ⁻¹ t_r y)`
and in `τ⁻¹ (t_r y)`, and `t_r y x t_m τ = y x τ t_γ`. The permutation `c` is the Demazure product
of `τ⁻¹` and `y x τ`.

He compares the dimensions with spaces of chains of alcoves, and bounds the dimensions of the fibres
of the maps between them. Here the inequality is deduced from the dimension recurrence instead. For
fixed `b` the dimensions satisfy the recurrence of Deligne and Lusztig, and
`RootPairing.Base.IsDeligneLusztigRecurrence.exists_demazureMul_add_le` is the inequality for every
function with this property. The two numbers

`(ℓ(t_r y) + ℓ(x t_m τ) - ℓ(y x τ t_γ)) / 2` and `ℓ(τ⁻¹) + ℓ(y x τ) - ℓ(c)`

which arise in the proof are He's lower bounds for the dimensions of the fibres.

## Main results

* `TauCeti.ADLV.exists_dimension_add_le_dimension_wittIwahoriLocus_inr_mul_inl_mul_inr`: the
  inequality for given `m`, `r`, `γ` and `τ`.
* `TauCeti.ADLV.exists_forall_dimension_add_le_dimension_wittIwahoriLocus_of_shrunken`: the
  inequality for shrunken elements.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, Theorem 5.5 and §5.4.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, §10 for the virtual dimension.
-/

public section

open Equiv SemidirectProduct TauCeti.FunctorOfPoints.Perfect TauCeti.GeneralLinear
open _root_.Matrix

namespace TauCeti.ADLV

universe v w u

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type u} [Field k]
  [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
  {x y : Perm (Fin (n + 1))} {lam : Fin (n + 1) → ℤ}

/-- **Exchanging the two factors of `x t_(m + r) y`.** Let `m`, `r` and `γ` be nonincreasing vectors
and `τ` a permutation, such that `m i ≠ m j` for all `i < j` with `x i < x j`, `r i ≠ r j` for every
inversion `(i, j)` of `y⁻¹`, and `γ i = r (y (x (τ i))) + m (τ i)` for all `i`. Then
`x t_(m + r) y = (x t_m τ) (τ⁻¹ t_r y)` and `t_r y x t_m τ = y x τ t_γ`. Let `c` be the Demazure
product of `τ⁻¹` and `y x τ`. Then `dim X_{c t_γ}(b) + N ≤ dim X_{x t_(m + r) y}(b)` for the natural
number `N` with `2 N = ℓ(x t_(m + r) y) + ℓ(τ) + ℓ(y x τ) - ℓ(c t_γ) - ℓ(c)`. The vectors are
written multiplicatively. -/
theorem exists_dimension_add_le_dimension_wittIwahoriLocus_inr_mul_inl_mul_inr
    {m r γ : Fin (n + 1) → Multiplicative ℤ} {τ : Perm (Fin (n + 1))} (hm : Antitone m)
    (hx : ∀ i j, i < j → x i < x j → m i ≠ m j) (hr : Antitone r)
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → r i ≠ r j) (hγ : Antitone γ)
    (h : ∀ i, γ i = r (y (x (τ i))) * m (τ i)) (q : ℕ)
    (b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))) :
    ∃ N : ℕ, (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (inr x * inl (m * r) * inr y)) +
          (permCoxeterSystem (n + 1)).length τ + (permCoxeterSystem (n + 1)).length (y * x * τ) =
        2 * N + (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1)
            (inr ((permCoxeterSystem (n + 1)).demazureMul τ⁻¹ (y * x * τ)) * inl γ)) +
          (permCoxeterSystem (n + 1)).length
            ((permCoxeterSystem (n + 1)).demazureMul τ⁻¹ (y * x * τ)) ∧
      dimension (wittIwahoriLocus.{w} q b
          (inr ((permCoxeterSystem (n + 1)).demazureMul τ⁻¹ (y * x * τ)) * inl γ)).toFunctor + N ≤
        dimension (wittIwahoriLocus.{w} q b (inr x * inl (m * r) * inr y)).toFunctor := by
  let e := diagonalExtendedAffineWeylGroupMulEquiv.{v} (n + 1)
  -- the two factors of `x t_(m + r) y`, and their product in the opposite order
  have hw : inr x * inl m * inr τ * (inr τ⁻¹ * (inl r * inr y)) =
      (inr x * inl (m * r) * inr y : PermutationWreathProduct _ _ _) := by
    simp [mul_assoc]
  have huv : inl r * inr y * (inr x * inl m * inr τ) =
      (inr (y * x * τ) * inl γ : PermutationWreathProduct _ _ _) := by
    ext i <;> simp [h]
  have hmin : (diagonalRootBase n).IsMinimalInFiniteCoset (e (inl r * inr y)) :=
    isMinimalInFiniteCoset_diagonalExtendedAffineWeylGroupMulEquiv_iff.2
      ⟨by simpa using hr, by simpa using hy⟩
  have hminγ : (diagonalRootBase n).IsMinimalInFiniteCoset (e (inl γ)) :=
    isMinimalInFiniteCoset_diagonalExtendedAffineWeylGroupMulEquiv_iff.2
      ⟨by simpa using hγ, fun i j hij h ↦ absurd hij (by simpa using h.not_gt)⟩
  have ht (z) : (diagonalRootBase n).iwahoriWeylLength (e (inr z) * e (inl γ)) =
      (permCoxeterSystem (n + 1)).length z +
        (diagonalRootBase n).iwahoriWeylLength (e (inl γ)) := by
    rw [← map_mul, iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul hminγ]
  have hadd := iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr_mul
    hm hx hmin τ
  rw [iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul hmin] at hadd
  have key := (isDeligneLusztigRecurrence_dimension_wittIwahoriLocus.{v, w} q b
    ).exists_demazureMul_add_le (permCoxeterSystem (n + 1)) (j := e.toMonoidHom.comp inr)
      exists_inclusion_simple_eq_permCoxeterSystem_simple ht τ⁻¹
      (y * x * τ) (u := e (inl r * inr y)) (v := e (inr x * inl m * inr τ))
  simp only [OneMemClass.coe_one, map_one, MulAut.one_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, ← map_mul, huv, hw, e, MulEquiv.symm_apply_apply,
    CoxeterSystem.length_inv, forall_const] at key
  exact key (by simpa only [hw, CoxeterSystem.length_inv] using hadd)

/-- **The dimension inequality for shrunken elements.** Let `w = x t_λ y` be shrunken in dominant
normal form: `λ` is nonincreasing, not constant on the inversions of `y⁻¹`, and for all `i < j` with
`x i < x j` the difference `λ i - λ j` is at least `1`, and at least `2` if `(i, j)` is an inversion
of `y⁻¹`. Let `c` be the permutation `TauCeti.GeneralLinear.shrunkenFiniteFactor x y λ` and let `γ`
be the nonincreasing vector `TauCeti.GeneralLinear.shrunkenCocharacter x y λ`. Then there is a
natural number `N` with `2 N = ℓ(w) + ℓ(y x) - ℓ(c t_γ) - ℓ(c)`, such that
`dim X_{c t_γ}(b) + N ≤ dim X_w(b)` for every `b` and every power `σ ^ q` of the Frobenius. The
number `N` is the difference of the virtual dimensions. The empty locus has dimension `⊥`. -/
theorem exists_forall_dimension_add_le_dimension_wittIwahoriLocus_of_shrunken (hlam : Antitone lam)
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j)
    (hx : ∀ i j, i < j → x i < x j → (if y⁻¹ j < y⁻¹ i then 2 else 1) ≤ lam i - lam j) :
    ∃ N : ℕ, (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1)
            (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y)) +
          (permCoxeterSystem (n + 1)).length (y * x) =
        2 * N + (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (inr (shrunkenFiniteFactor x y lam) *
            inl fun i ↦ .ofAdd (shrunkenCocharacter x y lam i))) +
          (permCoxeterSystem (n + 1)).length (shrunkenFiniteFactor x y lam) ∧
      ∀ (q : ℕ) (b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))),
        dimension (wittIwahoriLocus.{w} q b (inr (shrunkenFiniteFactor x y lam) *
          inl fun i ↦ .ofAdd (shrunkenCocharacter x y lam i))).toFunctor + N ≤
        dimension (wittIwahoriLocus.{w} q b
          (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y)).toFunctor := by
  let R (i : Fin (n + 1)) : Multiplicative ℤ := .ofAdd (descentVector y i)
  let M (i : Fin (n + 1)) : Multiplicative ℤ := .ofAdd ((lam - descentVector y) i)
  have hMR : M * R = fun i ↦ .ofAdd (lam i) := by
    ext i
    simp [M, R]
  have key := exists_dimension_add_le_dimension_wittIwahoriLocus_inr_mul_inl_mul_inr.{v, w} (p := p)
    (k := k) (x := x) (y := y) (m := M) (r := R) (τ := shrunkenSort x y lam)
    (γ := fun i ↦ .ofAdd (shrunkenCocharacter x y lam i))
    (fun _ _ hij ↦ Multiplicative.ofAdd_le.2 (antitone_sub_descentVector hlam hy hij))
    (fun i j hij h ↦ Multiplicative.ofAdd.injective.ne (sub_descentVector_ne hlam hy hx hij h))
    (fun _ _ hij ↦ Multiplicative.ofAdd_le.2 (antitone_descentVector y hij))
    (fun i j hij h ↦ Multiplicative.ofAdd.injective.ne (descentVector_ne hij h))
    (fun _ _ hij ↦ Multiplicative.ofAdd_le.2 (antitone_shrunkenCocharacter x y lam hij))
    (fun i ↦ by rw [shrunkenCocharacter_apply, ofAdd_add])
  have hlen := length_mul_shrunkenSort_add_length (x := x) hlam hy
  simp only [hMR, ← shrunkenFiniteFactor_def] at key
  -- the number `N` is determined by the lengths, so it does not depend on `b`
  obtain ⟨N, hN, -⟩ := key 0 1
  refine ⟨N, by omega, fun q b ↦ ?_⟩
  obtain ⟨N', hN', h⟩ := key q b
  obtain rfl : N = N' := by omega
  exact h

end TauCeti.ADLV
