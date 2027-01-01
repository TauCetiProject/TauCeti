/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Shrunken
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.Advantage

/-!
# Dimensions in the shrunken Weyl chambers, for `GL_n`

Let `X_w(b)` be the affine Deligne–Lusztig loci of `GL_(n+1)` in the Witt vector affine flag variety
over a field `k`, for `w` in the Iwahori–Weyl group `ℤ ^ (n + 1) ⋊ S_(n+1)` with length `ℓ`. Let
`w = x t_λ y` be shrunken in dominant normal form: `λ` is nonincreasing, `λ i ≠ λ j` for every
inversion `(i, j)` of `y⁻¹`, and for all `i < j` with `x i < x j` the difference `λ i - λ j` is at
least `1`, and at least `2` if `(i, j)` is an inversion of `y⁻¹`. This file compares `X_w(b)` with
`X_{c t_γ}(b)` for the nonincreasing vector
`γ = TauCeti.GeneralLinear.shrunkenComparisonCocharacter x y λ` and the permutation
`c = TauCeti.GeneralLinear.shrunkenComparisonFinitePart x y λ`. For all `b` it proves the inequality

`dim X_w(b) ≥ dim X_{c t_γ}(b) + (ℓ(w) + ℓ(y x)) / 2 - (ℓ(c t_γ) + ℓ(c)) / 2`.

The finite factors of `w = x t_λ y` and of `c t_γ` are `y x` and `c`, so the last two terms are
He's difference of the virtual dimensions of `X_w(b)` and `X_{c t_γ}(b)`, in which the terms that
depend on `b` cancel (`RootPairing.Base.virtualDimension_sub_virtualDimension`). So the inequality
says that `w` has dimension advantage over `c t_γ` (`TauCeti.ADLV.HasDimensionAdvantage`). The
inequalities below are stated with the lengths and not with `RootPairing.Base.virtualDimension`. The
vector `γ` dominates the double-flat vector of `w`
(`TauCeti.GeneralLinear.dominates_doubleFlatVector_shrunkenComparisonCocharacter`). If `k` is
algebraically closed and the power of the Frobenius is nontrivial, then `c t_γ` is cordial
(`TauCeti.ADLV.isCordial_inr_mul_inl`). For more general fields and the same `c` and `γ`,
`TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_of_shrunken_of_nonempty` says that `X_w(b)` is
nonempty if `X_{c t_γ}(b)` is nonempty.

## The proof

Let `r` be the descent vector of `y⁻¹` (`Equiv.Perm.descentVector`), `m = λ - r` and
`τ = TauCeti.GeneralLinear.shrunkenFactorizationPerm x y λ`. The lengths add up in
`w = (x t_m τ) (τ⁻¹ t_r y)` and in `τ⁻¹ (t_r y)`, and `t_r y x t_m τ = y x τ t_γ`. The permutation
`c` is the Demazure product of `τ⁻¹` and `y x τ`.

He compares the dimensions with spaces of chains of alcoves, and bounds the dimensions of the fibres
of the maps between them. Here the inequality is deduced from the dimension recurrence instead. For
fixed `b` the dimensions satisfy the recurrence of Deligne and Lusztig, and for every based root
datum `RootPairing.Base.IsDeligneLusztigRecurrence.exists_demazureMul_add_le_of_mem_dominantChamber`
is the inequality for every function with this property. The two numbers

`(ℓ(t_r y) + ℓ(x t_m τ) - ℓ(y x τ t_γ)) / 2` and `ℓ(τ⁻¹) + ℓ(y x τ) - ℓ(c)`

which arise in the proof are He's lower bounds for the dimensions of the fibres.

## Main results

* `TauCeti.ADLV.exists_forall_dimension_add_le_dimension_wittIwahoriLocus_inr_mul_inl_mul_inr`: the
  inequality for given `m`, `r`, `γ` and `τ`.
* `TauCeti.ADLV.exists_forall_dimension_add_le_dimension_wittIwahoriLocus_of_shrunken`: the
  inequality for shrunken elements.
* `TauCeti.ADLV.hasDimensionAdvantage_of_shrunken`: **`x t_λ y ⇒ c t_γ`**, for shrunken elements.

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
inversion `(i, j)` of `y⁻¹`, and `t_r y x t_m τ = y x τ t_γ`. Let `c` be the Demazure product of
`τ⁻¹` and `y x τ`. Then there is a natural number `N` with
`2 N = ℓ(x t_(m + r) y) + ℓ(τ) + ℓ(y x τ) - ℓ(c t_γ) - ℓ(c)`, such that
`dim X_{c t_γ}(b) + N ≤ dim X_{x t_(m + r) y}(b)` for every `b` and every power `σ ^ q` of the
Frobenius. The vectors are written multiplicatively. In coordinates the condition on `γ` is
`γ i = r (y (x (τ i))) + m (τ i)`
(`TauCeti.GeneralLinear.inl_mul_inr_mul_inr_mul_inl_mul_inr`). -/
theorem exists_forall_dimension_add_le_dimension_wittIwahoriLocus_inr_mul_inl_mul_inr
    {m r γ : Fin (n + 1) → Multiplicative ℤ} {τ : Perm (Fin (n + 1))} (hm : Antitone m)
    (hx : ∀ i j, i < j → x i < x j → m i ≠ m j) (hr : Antitone r)
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → r i ≠ r j) (hγ : Antitone γ)
    (h : (inl r * inr y * (inr x * inl m * inr τ) :
      PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) =
        inr (y * x * τ) * inl γ) :
    ∃ N : ℕ, (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (inr x * inl (m * r) * inr y)) +
          (permCoxeterSystem (n + 1)).length τ + (permCoxeterSystem (n + 1)).length (y * x * τ) =
        2 * N + (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1)
            (inr ((permCoxeterSystem (n + 1)).demazureMul τ⁻¹ (y * x * τ)) * inl γ)) +
          (permCoxeterSystem (n + 1)).length
            ((permCoxeterSystem (n + 1)).demazureMul τ⁻¹ (y * x * τ)) ∧
      ∀ (q : ℕ) (b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))),
        dimension (wittIwahoriLocus.{w} q b
          (inr ((permCoxeterSystem (n + 1)).demazureMul τ⁻¹ (y * x * τ)) * inl γ)).toFunctor + N ≤
        dimension (wittIwahoriLocus.{w} q b (inr x * inl (m * r) * inr y)).toFunctor := by
  -- translate the general inequality for root data into coordinates
  let φ := (diagonalRootDatum.{v} (n + 1)).typeAWeylGroupEquiv (diagonalRootBase n)
    (diagonalSupportEquiv n) (cartanMatrix_diagonalRootBase n)
  have hφ (z) : (diagonalRootDatum (n + 1)).weylGroupToExtendedAffine z =
      diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (inr (φ z)) :=
    (diagonalExtendedAffineWeylGroupMulEquiv_inr_typeAWeylGroupEquiv z).symm
  have hℓ (z) : (weylCoxeterSystem _ (diagonalRootBase n)).length z =
      (permCoxeterSystem (n + 1)).length (φ z) :=
    (RootPairing.length_typeAWeylGroupEquiv ..).symm
  have hφd (z z') : φ ((weylCoxeterSystem _ (diagonalRootBase n)).demazureMul z z') =
      (permCoxeterSystem (n + 1)).demazureMul (φ z) (φ z') :=
    RootPairing.typeAWeylGroupEquiv_demazureMul ..
  have hmr : (fun i ↦ (m i.down).toAdd) + (fun i ↦ (r i.down).toAdd) =
      fun i : ULift.{v} (Fin (n + 1)) ↦ ((m * r) i.down).toAdd := by
    ext i
    simp
  obtain ⟨x, rfl⟩ := φ.surjective x
  obtain ⟨y, rfl⟩ := φ.surjective y
  obtain ⟨z, rfl⟩ := φ.surjective τ
  have hx' (i) (hi : (diagonalRootBase n).IsPos i)
      (h0 : (diagonalRootDatum (n + 1)).root' i (fun j ↦ (m j.down).toAdd) = 0) :
      ¬ (diagonalRootBase n).IsPos ((diagonalRootDatum (n + 1)).weylGroupToPerm x i) := fun hxi ↦ by
    rw [← RootPairing.extendedAffineWeylGroupToWeylGroup_weylGroupToExtendedAffine _ x, hφ,
      weylGroupToPerm_diagonalExtendedAffineWeylGroupMulEquiv_apply] at hxi
    rw [diagonalRootBase_isPos_iff] at hi hxi
    rw [diagonalRootDatum_root'_apply, sub_eq_zero] at h0
    exact hx _ _ hi (by simpa [SplitTorus.coordinatePermRootIndex_coe, Equiv.permCongr_apply]
      using hxi) (Multiplicative.toAdd.injective h0)
  have hmin : (diagonalRootBase n).IsMinimalInFiniteCoset
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (inl r * inr (φ y))) :=
    isMinimalInFiniteCoset_diagonalExtendedAffineWeylGroupMulEquiv_inl_mul_inr_iff.2 ⟨hr, hy⟩
  rw [map_mul, ← hφ, diagonalExtendedAffineWeylGroupMulEquiv_inl] at hmin
  have key (q : ℕ) (b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))) :=
    (isDeligneLusztigRecurrence_dimension_wittIwahoriLocus.{v, w} q b
    ).exists_demazureMul_add_le_of_mem_dominantChamber (x := x) (a := z⁻¹) (c := y * x * z)
    (toAdd_comp_down_mem_dominantChamber hm) hx' hmin (toAdd_comp_down_mem_dominantChamber hγ) (by
      simp only [OneMemClass.coe_one, inv_one, map_one, MulAut.one_apply, inv_inv, hφ,
        ← diagonalExtendedAffineWeylGroupMulEquiv_inl, ← map_mul, h])
  simp only [hmr, hφ, hℓ, hφd, ← diagonalExtendedAffineWeylGroupMulEquiv_inl, ← map_mul,
    MulEquiv.symm_apply_apply, map_inv, CoxeterSystem.length_inv] at key ⊢
  -- the number `N` is determined by the lengths, so it does not depend on `b`
  obtain ⟨N, hN, -⟩ := key 0 1
  refine ⟨N, hN, fun q b ↦ ?_⟩
  obtain ⟨N', hN', h⟩ := key q b
  obtain rfl : N = N' := by omega
  exact h

/-- **The dimension inequality for shrunken elements.** Let `w = x t_λ y` be shrunken in dominant
normal form: `λ` is nonincreasing, not constant on the inversions of `y⁻¹`, and for all `i < j` with
`x i < x j` the difference `λ i - λ j` is at least `1`, and at least `2` if `(i, j)` is an inversion
of `y⁻¹`. Let `c` be the permutation `TauCeti.GeneralLinear.shrunkenComparisonFinitePart x y λ` and
let `γ` be the nonincreasing vector `TauCeti.GeneralLinear.shrunkenComparisonCocharacter x y λ`.
Then there is a natural number `N` with `2 N = ℓ(w) + ℓ(y x) - ℓ(c t_γ) - ℓ(c)`, such that
`dim X_{c t_γ}(b) + N ≤ dim X_w(b)` for every `b` and every power `σ ^ q` of the Frobenius. The
empty locus has dimension `⊥`. -/
theorem exists_forall_dimension_add_le_dimension_wittIwahoriLocus_of_shrunken (hlam : Antitone lam)
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j)
    (hx : ∀ i j, i < j → x i < x j → (if y⁻¹ j < y⁻¹ i then 2 else 1) ≤ lam i - lam j) :
    ∃ N : ℕ, (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1)
            (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y)) +
          (permCoxeterSystem (n + 1)).length (y * x) =
        2 * N + (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1)
            (inr (shrunkenComparisonFinitePart x y lam) *
              inl fun i ↦ .ofAdd (shrunkenComparisonCocharacter x y lam i))) +
          (permCoxeterSystem (n + 1)).length (shrunkenComparisonFinitePart x y lam) ∧
      ∀ (q : ℕ) (b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))),
        dimension (wittIwahoriLocus.{w} q b (inr (shrunkenComparisonFinitePart x y lam) *
          inl fun i ↦ .ofAdd (shrunkenComparisonCocharacter x y lam i))).toFunctor + N ≤
        dimension (wittIwahoriLocus.{w} q b
          (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y)).toFunctor := by
  let R (i : Fin (n + 1)) : Multiplicative ℤ := .ofAdd (y⁻¹.descentVector i)
  let M (i : Fin (n + 1)) : Multiplicative ℤ := .ofAdd ((lam - y⁻¹.descentVector) i)
  have hMR : M * R = fun i ↦ .ofAdd (lam i) := by
    ext i
    simp [M, R]
  obtain ⟨N, hN, h⟩ :=
    exists_forall_dimension_add_le_dimension_wittIwahoriLocus_inr_mul_inl_mul_inr.{v, w} (p := p)
    (k := k) (x := x) (y := y) (m := M) (r := R) (τ := shrunkenFactorizationPerm x y lam)
    (γ := fun i ↦ .ofAdd (shrunkenComparisonCocharacter x y lam i))
    (fun _ _ hij ↦ Multiplicative.ofAdd_le.2 (Perm.antitone_sub_descentVector hlam hy hij))
    (fun i j hij h ↦ Multiplicative.ofAdd.injective.ne (Perm.sub_descentVector_ne hlam hy hx hij h))
    (fun _ _ hij ↦ Multiplicative.ofAdd_le.2 (y⁻¹.antitone_descentVector hij))
    (fun i j hij h ↦ Multiplicative.ofAdd.injective.ne (Perm.descentVector_ne hij h))
    (fun _ _ hij ↦ Multiplicative.ofAdd_le.2 (antitone_shrunkenComparisonCocharacter x y lam hij))
    (inl_mul_inr_mul_inr_mul_inl_mul_inr_shrunkenFactorizationPerm x y lam)
  have hlen := length_mul_shrunkenFactorizationPerm_add_length (x := x) hlam hy
  simp only [hMR, ← shrunkenComparisonFinitePart_def] at hN h
  exact ⟨N, by omega, h⟩

omit [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component] in
/-- **Reduction of a shrunken element to a dominant one.** Let `w = x t_λ y` be shrunken in dominant
normal form: `λ` is nonincreasing, not constant on the inversions of `y⁻¹`, and for all `i < j` with
`x i < x j` the difference `λ i - λ j` is at least `1`, and at least `2` if `(i, j)` is an inversion
of `y⁻¹`. Let `c` be the permutation `TauCeti.GeneralLinear.shrunkenComparisonFinitePart x y λ` and
let `γ` be the nonincreasing vector `TauCeti.GeneralLinear.shrunkenComparisonCocharacter x y λ`.
Then `w` has dimension advantage over `c t_γ`. -/
theorem hasDimensionAdvantage_of_shrunken
    [DecidableEq (diagonalRootDatum.{0} (n + 1)).rationalRootSystem.Component] {q : ℕ}
    (hlam : Antitone lam) (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j)
    (hx : ∀ i j, i < j → x i < x j → (if y⁻¹ j < y⁻¹ i then 2 else 1) ≤ lam i - lam j) :
    HasDimensionAdvantage.{w} p q k (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y)
      (inr (shrunkenComparisonFinitePart x y lam) *
        inl fun i ↦ .ofAdd (shrunkenComparisonCocharacter x y lam i)) := by
  obtain ⟨N, hN, h⟩ :=
    exists_forall_dimension_add_le_dimension_wittIwahoriLocus_of_shrunken.{0, w} (p := p) (k := k)
      hlam hy hx
  have h₁ :=
    ncard_inversions_finiteFactor_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr.{0}
      (a := fun i ↦ .ofAdd (lam i)) (fun _ _ hij ↦ Multiplicative.ofAdd_le.2 (hlam hij)) x
      fun i j hij h ↦ Multiplicative.ofAdd.injective.ne (hy i j hij h)
  have h₂ :=
    ncard_inversions_finiteFactor_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl.{0}
      (a := fun i ↦ .ofAdd (shrunkenComparisonCocharacter x y lam i))
      (fun _ _ hij ↦ Multiplicative.ofAdd_le.2 (antitone_shrunkenComparisonCocharacter x y lam hij))
      (shrunkenComparisonFinitePart x y lam) 1
  refine hasDimensionAdvantage_iff_forall_exists_natCast_le.2 fun b d hd ↦
    ⟨d + N, ?_, by omega⟩
  push_cast
  exact (add_le_add_left hd _).trans (h q b)

end TauCeti.ADLV
