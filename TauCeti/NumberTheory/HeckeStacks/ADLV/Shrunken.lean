/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.FullSupport
import TauCeti.GroupTheory.Perm.LongestElement
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.DoubleCoset.Demazure
import TauCeti.NumberTheory.HeckeStacks.ADLV.KottwitzObstruction
import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.FiniteSupport
import TauCeti.NumberTheory.HeckeStacks.ADLV.ReductionPath
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.LocalRing.DifferenceEquation
import TauCeti.RingTheory.LocalRing.Frobenius.Lift
import TauCeti.RingTheory.Valuation.StrictlyHenselian
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# Nonemptiness for basic classes in the shrunken Weyl chambers, for `GL_n`

Let `L` be a complete discretely valued field with algebraically closed residue field of
characteristic `p`, let `σ` be an endomorphism of `L` that lifts a power of the Frobenius and fixes
a uniformizer `π`, and let `I` be the Iwahori subgroup of `GL_(n+1)(L)`, the matrices with integral
entries and integral inverse that are upper triangular modulo `π`. For `w` in the Iwahori–Weyl group
`ℤ ^ (n + 1) ⋊ S_(n+1)` let `X_w(b) = {g I | g⁻¹ b σ(g) ∈ I m_w I}`, where `m_w` is the monomial
lift of `w` for `π` (`TauCeti.GeneralLinear.iwahoriWeylLift`), so that `t_λ` lifts to the diagonal
matrix with entries `π ^ (-λ i)`.

Write `w = x t_λ y` in dominant normal form: `λ` is nonincreasing, and `λ i ≠ λ j` for every
inversion `(i, j)` of `y⁻¹`. The element `w` lies in a shrunken Weyl chamber exactly when, for all
`i < j` with `x i < x j`, the difference `λ i - λ j` is at least `1`, and at least `2` if `(i, j)`
is an inversion of `y⁻¹`
(`TauCeti.GeneralLinear.forall_alcoveShift_inr_mul_inl_mul_inr_ne_zero_iff`). This file proves that
for basic `b` and such `w`

`X_w(b) ≠ ∅` if and only if the Kottwitz invariant of `b` is `-∑ λ i` and `y x` has full support,

where a permutation has full support if it lies in no proper standard parabolic subgroup of
`S_(n+1)`. For non-constant `λ` the second condition is necessary for all `w`, shrunken or not
(`TauCeti.ADLV.eq_univ_of_affineDeligneLusztigPoints_nonempty_of_isBasic`).

Here the base alcove is the set `A` of the points at which every positive root takes a value in
`(0, 1)`, and `t_λ` acts as the translation by `λ`. The critical strip of a positive root `α` is
`0 < α < 1`, and `w` is shrunken if `w(A)` meets no critical strip, that is, if the shift of `A`
along every root (`RootPairing.Base.alcoveShift`) is nonzero. The predicate `RootPairing.IsShrunken`
has the opposite signs: its base alcove is `-A` and its critical strips are `-1 < α < 0`. Negation
of the apartment carries one convention to the other, and the inequalities above are those of
`RootPairing.isShrunken_coweightAffineHom_mul_constVAdd_neg_mul_iff`, in which `t^λ` acts as the
translation by `-λ`.

## The proof

Suppose that `X_w(b)` is nonempty. This determines the Kottwitz invariant of `b`
(`TauCeti.ADLV.kottwitzInvariant_eq_of_affineDeligneLusztigPoints_nonempty`). If `λ` is not
constant, then the partial sums of `λ` are strictly greater than those of the constant vector with
the same sum, and `y x` has full support by the emptiness criterion
`TauCeti.ADLV.affineDeligneLusztigPoints_eq_empty_of_mem_parabolic`. If `λ` is constant, then `x`
reverses the order and `y` is the identity, so `y x` is the longest element.

For the converse, `w` is reduced to an element `c t_γ` with `γ` nonincreasing and `c` of full
support, where nonemptiness is known
(`TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_kottwitzInvariant_eq_of_isBasic`). Because
`w` is shrunken, there is a decomposition `λ = m + r` into nonincreasing vectors such that `m` is
not constant on the pairs whose order `x` preserves, and `r` is not constant on the inversions of
`y⁻¹`. For every permutation `τ` the double cosets of `x t_m τ` and `τ⁻¹ t_r y` then multiply to
that of `w`. Exchanging the two factors replaces `w` by any element whose double coset meets the
product of the double cosets of `τ⁻¹ t_r y` and `x t_m τ`. We have `t_r y x t_m τ = y x τ t_γ`, and
`γ` is nonincreasing for a suitable `τ`. The product of the double cosets then meets that of `c t_γ`
for the Demazure product `c` of `τ⁻¹` and `y x τ`. A standard parabolic subgroup that contains `c`
contains `τ⁻¹` and `y x τ`, hence `y x`, so `c` has full support if `y x` does. This exchange takes
the place of the reduction along chains of alcoves in He's proof.

## Main results

* `TauCeti.ADLV.exists_forall_affineDeligneLusztigPoints_nonempty_of_shrunken`: the reduction from
  `x t_λ y` to `c t_γ`, for all `b`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_of_shrunken_of_isBasic`: nonemptiness for basic
  `b`, over a local ring with a surjective endomorphism.
* `TauCeti.ADLV.eq_univ_of_affineDeligneLusztigPoints_nonempty_of_isBasic`: nonemptiness for basic
  `b` forces full support, for every `w` with non-constant `λ`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_of_shrunken_of_isBasic`: the criterion for
  basic `b`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_wittVector_of_shrunken_of_isBasic` and
  `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_breve_of_shrunken_of_isBasic`: the criterion
  over the fraction field of the Witt vectors, and over the completion `Breve E` of the maximal
  unramified extension of a nonarchimedean local field `E` of any characteristic.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, Theorem 12.1 for the criterion, and §11 for the elements `c t_γ` with `c` of
  full support.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §5.4 and §6, for the reduction of shrunken elements to dominant ones.
* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028.
* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Affine Deligne–Lusztig varieties in
  affine flag varieties*, Compositio Math. 146 (2010), 1339–1382.
-/

public section

open Equiv hiding swap_mul_self
open DoubleCoset IsLocalRing _root_.Matrix MonoidHom SemidirectProduct TauCeti.GeneralLinear
open scoped Isocrystal MatrixGroups WithZero

namespace TauCeti.ADLV

section Reduction

variable {n : ℕ} {O : Type*} [CommRing O] [IsLocalRing O] {L : Type*} [CommRing L] [Algebra O L]
  {π : O} {u : Lˣ} {x y : Perm (Fin n)}

/-- The Iwahori subgroup of `GL_n(L)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin n) O)

/-- The lift of an element of the Iwahori–Weyl group. -/
local notation "m_" w:max => (iwahoriWeylLift u w : GL (Fin n) L)

/-- The Iwahori double coset of an element of `GL_n(L)`. -/
local notation "𝒞" g:max => doubleCoset g (I : Set (GL (Fin n) L)) (I : Set (GL (Fin n) L))

/-- The factorization `x t_(m r) y = (x t_m τ) (τ⁻¹ t_r y)` is compatible with double cosets, for
every permutation `τ`, if `m` and `r` are decreasing, `m` is not constant on the pairs whose order
`x` preserves, and `r` is not constant on the inversions of `y⁻¹`. -/
private theorem mul_mul_mem_doubleCoset_inr_mul_inl_mul_inr (hπ : π ∈ maximalIdeal O)
    (hu : u = algebraMap O L π) {m r : Fin n → Multiplicative ℤ} (τ : Perm (Fin n))
    (hm : Antitone m) (hx : ∀ i j, i < j → x i < x j → m i ≠ m j) (hr : Antitone r)
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → r i ≠ r j) {g : GL (Fin n) L} (hg : g ∈ I) :
    m_(inr x * inl m * inr τ) * g * m_(inr τ⁻¹ * inl r * inr y) ∈
      𝒞 (m_(inr x * inl (m * r) * inr y)) := by
  have hw : (inr x * inl m * inr τ * (inr τ⁻¹ * inl r * inr y) :
      PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) =
        inr x * inl (m * r) * inr y := by
    simp [mul_assoc]
  rw [← hw]
  refine iwahoriWeylLift_mul_mul_iwahoriWeylLift_mem_doubleCoset hπ hu τ (fun i j hij ↦ ?_)
    (fun i j hij ↦ ?_) hg
  · refine ⟨by simpa using hm hij.le, fun _ h ↦ ?_⟩
    simpa using (hm hij.le).lt_of_ne' (hx _ _ hij (by simpa using h))
  · refine ⟨by simpa using hr hij, fun _ h ↦ ?_⟩
    have h : y⁻¹ (τ j) < y⁻¹ (τ i) := by simpa using h
    simpa using (hr hij).lt_of_ne' (hy _ _ (hij.lt_of_ne (by rintro h'; simp [h'] at h)) h)

/-- The product of the double cosets of `τ⁻¹ t_r y` and `x t_m τ` meets the double coset of
`c t_γ`, for the Demazure product `c = τ⁻¹ ⋆ (y x τ)` and the vector `γ` with
`t_r y x t_m τ = y x τ t_γ`, if `γ` and `r` are decreasing and `r` is not constant on the inversions
of `y⁻¹`. -/
private theorem exists_mul_mul_mem_doubleCoset_demazureMul (hπ : π ∈ maximalIdeal O)
    (hu : u = algebraMap O L π) {m r γ : Fin n → Multiplicative ℤ} {τ : Perm (Fin n)}
    (hr : Antitone r) (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → r i ≠ r j) (hγ : Antitone γ)
    (h : ∀ i, γ i = r (y (x (τ i))) * m (τ i)) :
    ∃ g ∈ I, m_(inr τ⁻¹ * inl r * inr y) * g * m_(inr x * inl m * inr τ) ∈
      𝒞 (m_(inr ((permCoxeterSystem n).demazureMul τ⁻¹ (y * x * τ)) * inl γ)) := by
  obtain ⟨g, hg, hc⟩ :=
    exists_permutationGL_mul_mul_permutationGL_mem_doubleCoset_demazureMul (O := O) (L := L)
      τ⁻¹ (y * x * τ)
  simp only [← iwahoriWeylLift_inr u] at hc
  obtain ⟨p, hp, q, hq, hpq⟩ := mem_doubleCoset.1
    (iwahoriWeylLift_inr_mul_mul_iwahoriWeylLift_mem_doubleCoset hπ hu τ⁻¹ (w := inl r * inr y)
      (by simpa using hr) (by simpa using hy) hg)
  obtain ⟨p', hp', q', hq', hc⟩ := mem_doubleCoset.1 hc
  refine ⟨q, hq, ?_⟩
  have hw : (inl r * inr y * (inr x * inl m * inr τ) :
      PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) =
        inr (y * x * τ) * inl γ := by
    ext i <;> simp [h]
  have hmem := iwahoriWeylLift_inr_mul_mul_iwahoriWeylLift_mem_doubleCoset hπ hu
    ((permCoxeterSystem n).demazureMul τ⁻¹ (y * x * τ)) (w := inl γ) (by simpa using hγ)
    (fun i j hij h ↦ absurd hij (by simpa using h.not_gt)) hq'
  convert mul_mul_mem_doubleCoset (mul_mem (inv_mem hp) hp') hmem (one_mem I) using 1
  rw [mul_one, mul_assoc (inr τ⁻¹)]
  calc _ = p⁻¹ * (p * m_(inr τ⁻¹ * (inl r * inr y)) * q) * m_(inr x * inl m * inr τ) := by group
    _ = p⁻¹ * (m_(inr τ⁻¹) * g * m_(inl r * inr y * (inr x * inl m * inr τ))) := by
      rw [← hpq, map_mul _ (inl r * inr y)]
      group
    _ = p⁻¹ * (m_(inr τ⁻¹) * g * m_(inr (y * x * τ))) * m_(inl γ) := by
      rw [hw, map_mul]
      group
    _ = _ := by rw [hc]; group

end Reduction

variable {n : ℕ} {x y : Perm (Fin (n + 1))} {lam : Fin (n + 1) → ℤ}

/-- For a shrunken element `x t_λ y` in normal form, the vector `λ` is the sum of a decreasing
vector `λ - r` which is not constant on the pairs whose order `x` preserves, and a decreasing
vector `r` which is not constant on the inversions of `y⁻¹`. -/
private theorem exists_antitone_sub (hlam : Antitone lam)
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j)
    (hx : ∀ i j, i < j → x i < x j → (if y⁻¹ j < y⁻¹ i then 2 else 1) ≤ lam i - lam j) :
    ∃ r : Fin (n + 1) → ℤ, Antitone r ∧ (∀ i j, i < j → y⁻¹ j < y⁻¹ i → r i ≠ r j) ∧
      Antitone (lam - r) ∧ ∀ i j, i < j → x i < x j → lam i - r i ≠ lam j - r j := by
  -- `r` drops by `1` at the descents of `y⁻¹`
  let r : Fin (n + 1) → ℤ := Fin.partialSum fun k : Fin n ↦
    if y⁻¹ k.succ < y⁻¹ k.castSucc then -1 else 0
  have hr (k : Fin n) : r k.succ = r k.castSucc +
      if y⁻¹ k.succ < y⁻¹ k.castSucc then -1 else 0 := Fin.partialSum_succ _ _
  have h₁ : StrictMono fun j ↦ toLex (-r j, y⁻¹ j) := Fin.strictMono_iff_lt_succ.2 fun k ↦ by
    have hne := y⁻¹.injective.ne k.castSucc_lt_succ.ne
    rw [Prod.Lex.toLex_lt_toLex, hr]
    split_ifs with h
    · exact .inl (by simp)
    · exact .inr ⟨by simp, (not_lt.1 h).lt_of_ne hne⟩
  have h₂ : StrictMono fun j ↦ toLex (r j - lam j, OrderDual.toDual (x j)) :=
    Fin.strictMono_iff_lt_succ.2 fun k ↦ by
      have hk := k.castSucc_lt_succ
      have hne := x.injective.ne hk.ne
      have hle := hlam hk.le
      have hy := hy _ _ hk
      have hx := hx _ _ hk
      simp only [Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual, hr]
      split_ifs at hx ⊢ with h
      · have := hy h
        omega
      · omega
  have h₁' {i j} (hij : i < j) := Prod.Lex.toLex_lt_toLex.1 (h₁ hij)
  have h₂' {i j} (hij : i < j) := Prod.Lex.toLex_lt_toLex.1 (h₂ hij)
  refine ⟨r, antitone_iff_forall_lt.2 fun i j hij ↦ ?_, fun i j hij h h' ↦ ?_,
    antitone_iff_forall_lt.2 fun i j hij ↦ ?_, fun i j hij h h' ↦ ?_⟩
  · have := h₁' hij
    omega
  · have := h₁' hij
    dsimp only at this
    omega
  · have := h₂' hij
    simp only [Pi.sub_apply]
    omega
  · have := h₂' hij
    simp only [OrderDual.toDual_lt_toDual] at this
    omega

section Reduction

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {L : Type*} [CommRing L]
  [Algebra O L] {σ : L →+* L} {u : Lˣ}

/-- The Iwahori subgroup of `GL_(n+1)(L)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin (n + 1)) O)

/-- **Reduction of shrunken elements to dominant ones.** Let `σ` be an endomorphism of `L` with
`I ≤ σ(I)` that fixes the unit `u` of `L`, the image of an element of the maximal ideal of `O`. Let
`w = x t_λ y` be shrunken in dominant normal form: `λ` is nonincreasing, not constant on the
inversions of `y⁻¹`, and for all `i < j` with `x i < x j` the difference `λ i - λ j` is at least
`1`, and at least `2` if `(i, j)` is an inversion of `y⁻¹`. Then there are a permutation `c` and a
nonincreasing vector `γ` with the same sum as `λ`, such that every standard parabolic subgroup that
contains `c` contains `y x`, and such that for every `b`, if `X_{c t_γ}(b)` is nonempty, then so is
`X_w(b)`. -/
theorem exists_forall_affineDeligneLusztigPoints_nonempty_of_shrunken
    (hσ : I ≤ (I).map (GeneralLinearGroup.map σ)) (hπ : π ∈ maximalIdeal O)
    (hu : u = algebraMap O L π) (hσu : σ u = u) (hlam : Antitone lam)
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j)
    (hx : ∀ i j, i < j → x i < x j → (if y⁻¹ j < y⁻¹ i then 2 else 1) ≤ lam i - lam j) :
    ∃ (c : Perm (Fin (n + 1))) (γ : Fin (n + 1) → ℤ), Antitone γ ∧ ∑ i, γ i = ∑ i, lam i ∧
      (∀ J, c ∈ (permCoxeterSystem (n + 1)).parabolic J →
        y * x ∈ (permCoxeterSystem (n + 1)).parabolic J) ∧
      ∀ b, (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b
          (iwahoriWeylLift u (inr c * inl fun i ↦ .ofAdd (γ i)))).Nonempty →
        (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b
          (iwahoriWeylLift u (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y))).Nonempty := by
  obtain ⟨r, hr, hry, hm, hmx⟩ := exists_antitone_sub hlam hy hx
  -- `t_r y x t_(λ - r) = y x t_β`, and `τ` sorts `β`
  let β (i : Fin (n + 1)) : ℤ := r (y (x i)) + (lam i - r i)
  let τ := Tuple.sort (OrderDual.toDual ∘ β)
  have hγ : Antitone (β ∘ τ) := fun _ _ hij ↦
    OrderDual.toDual_le_toDual.1 (Tuple.monotone_sort (OrderDual.toDual ∘ β) hij)
  refine ⟨(permCoxeterSystem (n + 1)).demazureMul τ⁻¹ (y * x * τ), β ∘ τ, hγ, ?_, fun J hJ ↦ ?_,
    fun b hne ↦ ?_⟩
  · have h : ∑ i, r (y (x i)) = ∑ i, r i := by
      simpa only [Perm.mul_apply] using Equiv.sum_comp (y * x) r
    simp only [Function.comp_apply, Equiv.sum_comp τ β, β, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, h]
    ring
  · rw [CoxeterSystem.demazureMul_mem_parabolic_iff] at hJ
    simpa using mul_mem hJ.2 hJ.1
  · have hr' : Antitone fun i ↦ Multiplicative.ofAdd (r i) := fun _ _ hij ↦
      Multiplicative.ofAdd_le.2 (hr hij)
    have hry' (i j) (hij : i < j) (h : y⁻¹ j < y⁻¹ i) :
        Multiplicative.ofAdd (r i) ≠ Multiplicative.ofAdd (r j) :=
      Multiplicative.ofAdd.injective.ne (hry i j hij h)
    obtain ⟨g, hg, h⟩ := exists_mul_mul_mem_doubleCoset_demazureMul hπ hu (x := x) (τ := τ)
      (m := fun i ↦ .ofAdd (lam i - r i)) (γ := fun i ↦ .ofAdd ((β ∘ τ) i)) hr' hry'
      (fun _ _ hij ↦ Multiplicative.ofAdd_le.2 (hγ hij)) (fun _ ↦ ofAdd_add _ _)
    refine affineDeligneLusztigPoints_nonempty_of_mul_mul_map hσ (fun j hj ↦ ?_) hg
      (x := iwahoriWeylLift u (inr τ⁻¹ * inl (fun i ↦ .ofAdd (r i)) * inr y))
      (s := iwahoriWeylLift u (inr x * inl (fun i ↦ .ofAdd (lam i - r i)) * inr τ)) ?_
    · have h := mul_mul_mem_doubleCoset_inr_mul_inl_mul_inr hπ hu τ
        (m := fun i ↦ .ofAdd (lam i - r i)) (fun _ _ hij ↦ Multiplicative.ofAdd_le.2 (hm hij))
        (fun i j hij h ↦ Multiplicative.ofAdd.injective.ne (hmx i j hij h)) hr' hry' hj
      have hmr : (fun i ↦ Multiplicative.ofAdd (lam i - r i)) * (fun i ↦ .ofAdd (r i)) =
          fun i ↦ Multiplicative.ofAdd (lam i) := by
        ext i
        simp
      rwa [hmr] at h
    · rwa [map_iwahoriWeylLift_of_apply_eq hσu,
        affineDeligneLusztigPoints_congr _ b (doubleCoset_eq_of_mem h)]

end Reduction

section Basic

variable {O : Type*} [CommRing O] [IsLocalRing O] {φ : O →+* O} {π : O} {L : Type*} [Field L]
  [Algebra O L] {σ : L →+* L} {v : Valuation L ℤᵐ⁰} {u : Lˣ} {b : GL (Fin (n + 1)) L}

/-- **Nonemptiness for basic `b` and shrunken elements.** Let `O` be a local ring with a surjective
endomorphism `φ` that fixes `π`, let `σ` be an endomorphism of a field `L` over `O` that extends `φ`
and has elements of every nonzero minimal period, and let `v` be a `σ`-invariant valuation of `L`
which is at most `1` on `O` and equal to `exp (-1)` at `π`. Let `w = x t_λ y` be shrunken in
dominant normal form: `λ` is nonincreasing, not constant on the inversions of `y⁻¹`, and for all
`i < j` with `x i < x j` the difference `λ i - λ j` is at least `1`, and at least `2` if `(i, j)` is
an inversion of `y⁻¹`. If `y x` lies in no proper standard parabolic subgroup, and `b` is basic with
Kottwitz invariant `-∑ λ i`, then the affine Deligne–Lusztig set of `b` and `w` at Iwahori level is
nonempty. -/
theorem affineDeligneLusztigPoints_nonempty_of_shrunken_of_isBasic
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hφ : Function.Surjective φ)
    (hφπ : φ π = π) (hv : ∀ x, v (σ x) = v x) (hvO : ∀ x, v (algebraMap O L x) ≤ 1)
    (hvπ : v (algebraMap O L π) = WithZero.exp (-1))
    (hper : ∀ m ≠ 0, ∃ x, Function.minimalPeriod σ x = m) (hu : (u : L) = algebraMap O L π)
    (hlam : Antitone lam) (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j)
    (hx : ∀ i j, i < j → x i < x j → (if y⁻¹ j < y⁻¹ i then 2 else 1) ≤ lam i - lam j)
    (hfull : ∀ J, y * x ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map σ) b).IsBasic (algebraMap O L π))
    (hκ : TwistedConjClasses.kottwitzInvariant hv (.mk _ b) = -∑ i, lam i) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ)
      ((iwahori (Fin (n + 1)) O).map (GeneralLinearGroup.map (algebraMap O L))) b
      (iwahoriWeylLift u (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y))).Nonempty := by
  -- `v π < 1`, so `π` is not a unit of `O`
  have hπ : π ∈ maximalIdeal O := (mem_maximalIdeal _).2 fun h ↦
    (WithZero.exp_lt_one_iff.2 (by simp)).ne
      (hvπ.symm.trans (Valuation.Integers.one_of_isUnit' h hvO))
  obtain ⟨c, γ, hγ, hsum, hc, h⟩ := exists_forall_affineDeligneLusztigPoints_nonempty_of_shrunken
    (map_map_algebraMap_iwahori_of_surjective hσ hφ).ge hπ hu (by rw [hu, hσ, hφπ]) hlam hy hx
  exact h b <| (affineDeligneLusztigPoints_nonempty_iff_kottwitzInvariant_eq_of_isBasic hσ hφ hφπ hv
    hvO hvπ hper hu hγ (fun J hJ ↦ hfull J (hc J hJ)) hb).2 (hsum ▸ hκ)

end Basic

/-- If `X_w(b)` is nonempty for `w = x t_λ y`, then the Kottwitz invariant of `b` is `-∑ λ i`. -/
private theorem kottwitzInvariant_eq_neg_sum_of_nonempty {O : Type*} [CommRing O] [IsLocalRing O]
    {π : O} {L : Type*} [Field L] [Algebra O L] {σ : L →+* L} {v : Valuation L ℤᵐ⁰}
    (hv : ∀ x, v (σ x) = v x) (hvO : ∀ x, v (algebraMap O L x) ≤ 1)
    (hvπ : v (algebraMap O L π) = WithZero.exp (-1)) {u : Lˣ} (hu : (u : L) = algebraMap O L π)
    {b : GL (Fin (n + 1)) L}
    (hX : (affineDeligneLusztigPoints (GeneralLinearGroup.map σ)
      ((iwahori (Fin (n + 1)) O).map (GeneralLinearGroup.map (algebraMap O L))) b
      (iwahoriWeylLift u (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y))).Nonempty) :
    TwistedConjClasses.kottwitzInvariant hv (.mk _ b) = -∑ i, lam i := by
  rw [kottwitzInvariant_eq_of_affineDeligneLusztigPoints_nonempty hv hvO (hu ▸ hvπ)
    ((iwahori _ O).map_le_range _) hX]
  simpa using Equiv.sum_comp x⁻¹ lam

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L}
  (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
  (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hφπ : φ π = π)
  {b : GL (Fin (n + 1)) L} {u : Lˣ} (hu : (u : L) = algebraMap O L π)

/-- The Iwahori subgroup of `GL_(n+1)(L)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin (n + 1)) O)

include hσ hf hφ hφπ hu

/-- **Nonemptiness for basic `b` forces full support, without shrunkenness.** Let `O` be a complete
discrete valuation ring with algebraically closed residue field of characteristic `p` and fraction
field `L`, let `φ` be an endomorphism of `O` that lifts the `p ^ f`-power map for some `f ≠ 0` and
fixes a uniformizer `π`, and let `σ` be its extension to `L`. Let `w = x t_λ y` be in dominant
normal form: `λ` is nonincreasing and not constant on the inversions of `y⁻¹`. Suppose that `λ` is
not constant. If the affine Deligne–Lusztig set of a basic `b` and `w` at Iwahori level is nonempty,
then `y x` lies in no proper standard parabolic subgroup. The element `w` need not be shrunken. -/
theorem eq_univ_of_affineDeligneLusztigPoints_nonempty_of_isBasic (hπ : Irreducible π)
    (hlam : Antitone lam)
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j) (hne : ∃ i j, lam i ≠ lam j)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map σ) b).IsBasic (algebraMap O L π))
    (hX : (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b
      (iwahoriWeylLift u (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y))).Nonempty)
    {J : Set (Fin n)} (hJ : y * x ∈ (permCoxeterSystem (n + 1)).parabolic J) :
    J = Set.univ := by
  by_contra hJu
  have hvπ := TauCeti.IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ
  have hv := TauCeti.IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ (hφπ.symm ▸ hπ)
  have hκ := kottwitzInvariant_eq_neg_sum_of_nonempty hv
    (IsDiscreteValuationRing.maximalIdeal O).valuation_le_one hvπ hu hX
  -- rewrite `w` for the opposite dominant vector `μ`, by conjugation with the order reversal
  let μ (i : Fin (n + 1)) : ℤ := -lam i.rev
  have hμ : Antitone μ := fun i j hij ↦ neg_le_neg (hlam (Fin.rev_le_rev.2 hij))
  have hw : (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y :
      PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) =
        SemidirectProduct.inr (x * Fin.revPerm) * inl (fun i ↦ Multiplicative.ofAdd (-μ i)) *
          SemidirectProduct.inr (Fin.revPerm * y) := by
    ext i <;> simp [μ]
  have hsum : (n + 1) • (((-∑ i, lam i : ℤ) : ℚ) / ((n + 1 : ℕ) : ℚ)) = ∑ i, (μ i : ℚ) := by
    have h : ∑ i, μ i = -∑ i, lam i := by
      simpa [μ] using Equiv.sum_comp Fin.revPerm lam
    rw [← h, nsmul_eq_mul]
    push_cast
    field_simp
  have hslope := hb.hasNewtonSlopes hv hvπ
  rw [hκ, Fintype.card_fin, ← hu] at hslope
  rw [hw, affineDeligneLusztigPoints_eq_empty_of_mem_parabolic hσ hf hφ hπ hφπ hu hslope
    antitone_const hμ (J := Fin.rev ⁻¹' J) ?_ ?_ ?_ ?_] at hX
  · exact Set.not_nonempty_empty hX
  · intro i j hij h
    have hinv (k) : (Fin.revPerm * y).symm k = y⁻¹ k.rev := by
      rw [Equiv.symm_apply_eq]
      simp
    have hne : y⁻¹ j.rev ≠ y⁻¹ i.rev := by simpa using hij.ne'
    rw [hinv, hinv]
    exact hne.lt_of_le (not_lt.1 fun h' ↦
      hy j.rev i.rev (Fin.rev_lt_rev.2 hij) h' (neg_injective h).symm)
  · exact fun h ↦ hJu <| Set.preimage_injective.2 Fin.rev_surjective <|
      h.trans Set.preimage_univ.symm
  · rw [show Fin.revPerm * y * (x * Fin.revPerm) = Fin.revPerm * (y * x) * Fin.revPerm by group]
    exact revPerm_mul_mul_revPerm_mem_parabolic_iff.2 hJ
  · intro i _
    rw [Int.cast_prefixSum]
    obtain ⟨i, j, hij⟩ := hne
    exact Antitone.prefixSum_const_lt_prefixSum (fun i j hij ↦ Int.cast_le.2 (hμ hij)) hsum
      ⟨i.rev, j.rev, by simpa [μ] using hij⟩ (Nat.succ_pos _) (by omega)

variable {v : Valuation L ℤᵐ⁰} (hv : ∀ x, v (σ x) = v x)
  (hvπ : v (algebraMap O L π) = WithZero.exp (-1))

include hvπ

/-- **The nonemptiness criterion for basic `b` in the shrunken Weyl chambers.** Let `O` be a
complete discrete valuation ring with algebraically closed residue field of characteristic `p` and
fraction field `L`, let `φ` be an endomorphism of `O` that lifts the `p ^ f`-power map for some
`f ≠ 0` and fixes `π`, let `σ` be its extension to `L`, and let `v` be a `σ`-invariant valuation of
`L` which is equal to `exp (-1)` at `π`; so `π` is a uniformizer. Let `w = x t_λ y` be shrunken
in dominant normal form: `λ` is nonincreasing, not constant on the inversions of `y⁻¹`, and for all
`i < j` with `x i < x j` the difference `λ i - λ j` is at least `1`, and at least `2` if `(i, j)` is
an inversion of `y⁻¹`. For basic `b`, the affine Deligne–Lusztig set of `b` and `w` at Iwahori level
is nonempty if and only if the Kottwitz invariant of `b` is `-∑ λ i` and `y x` lies in no proper
standard parabolic subgroup. -/
theorem affineDeligneLusztigPoints_nonempty_iff_of_shrunken_of_isBasic
    (hlam : Antitone lam) (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j)
    (hx : ∀ i j, i < j → x i < x j → (if y⁻¹ j < y⁻¹ i then 2 else 1) ≤ lam i - lam j)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map σ) b).IsBasic (algebraMap O L π)) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b
      (iwahoriWeylLift u (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y))).Nonempty ↔
      TwistedConjClasses.kottwitzInvariant hv (.mk _ b) = -∑ i, lam i ∧
        ∀ J, y * x ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ := by
  have hvO := Valuation.map_algebraMap_le_one (R := O) v
  have hπ := Valuation.irreducible_of_map_algebraMap_eq_exp_neg_one hvπ
  refine ⟨fun hX ↦ ?_, fun ⟨hκ, hfull⟩ ↦ ?_⟩
  · refine ⟨kottwitzInvariant_eq_neg_sum_of_nonempty hv hvO hvπ hu hX, fun J hJ ↦ ?_⟩
    by_cases hne : ∃ i j, lam i ≠ lam j
    · exact eq_univ_of_affineDeligneLusztigPoints_nonempty_of_isBasic hσ hf hφ hφπ hu hπ hlam hy hne
        hb hX hJ
    · -- if `λ` is constant, then `x` reverses the order and `y` preserves it
      push Not at hne
      refine Set.eq_univ_of_forall fun k ↦
        (permCoxeterSystem (n + 1)).mem_of_isLeftDescent_of_mem_parabolic (inv_mem hJ) ?_
      rw [CoxeterSystem.isLeftDescent_inv_iff, isRightDescent_permCoxeterSystem_succ_iff]
      have hymono : StrictMono ⇑y⁻¹ := fun i j hij ↦
        ((y⁻¹).injective.ne hij.ne).lt_of_le (not_lt.1 fun h ↦ hy i j hij h (hne i j))
      have hxk : x k.succ < x k.castSucc := by
        refine (x.injective.ne k.castSucc_lt_succ.ne').lt_of_le (not_lt.1 fun h ↦ ?_)
        have := hx _ _ k.castSucc_lt_succ h
        rw [hne k.castSucc k.succ] at this
        split_ifs at this <;> omega
      exact hymono.lt_iff_lt.1 (by simpa using hxk)
  · exact affineDeligneLusztigPoints_nonempty_of_shrunken_of_isBasic hσ
      (TauCeti.IsLocalRing.surjective_of_residue_eq_pow hφ hπ.maximalIdeal_eq hφπ) hφπ hv hvO hvπ
      (fun _ ↦ TauCeti.IsLocalRing.exists_minimalPeriod_eq_of_injective
        (IsFractionRing.injective O L) hσ hf hφ) hu hlam hy hx hfull hb hκ

end DiscreteValuationRing

section WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [IsAlgClosed k] [CharP k p]

/-- **The nonemptiness criterion for basic `b` in the shrunken Weyl chambers, over the Witt
vectors** of an algebraically closed field of characteristic `p`. Let `w = x t_λ y` be shrunken in
dominant normal form, lifted for the uniformizer `p`: `λ` is nonincreasing, not constant on the
inversions of `y⁻¹`, and for all `i < j` with `x i < x j` the difference `λ i - λ j` is at least
`1`, and at least `2` if `(i, j)` is an inversion of `y⁻¹`. For basic `b ∈ GL_(n+1)(K(p, k))`, the
affine Deligne–Lusztig set of `b` and `w` at Iwahori level is nonempty if and only if the Kottwitz
invariant of `b` is `-∑ λ i` and `y x` lies in no proper standard parabolic subgroup. -/
theorem affineDeligneLusztigPoints_nonempty_iff_wittVector_of_shrunken_of_isBasic
    {b : GL (Fin (n + 1)) K(p, k)} {u : K(p, k)ˣ} (hu : (u : K(p, k)) = p)
    (hlam : Antitone lam) (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j)
    (hx : ∀ i j, i < j → x i < x j → (if y⁻¹ j < y⁻¹ i then 2 else 1) ≤ lam i - lam j)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map φ(p, k)) b).IsBasic (p : K(p, k))) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map φ(p, k))
      ((iwahori (Fin (n + 1)) (_root_.WittVector p k)).map
        (GeneralLinearGroup.map (algebraMap (_root_.WittVector p k) K(p, k)))) b
      (iwahoriWeylLift u (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y))).Nonempty ↔
      TwistedConjClasses.kottwitzInvariant (_root_.WittVector.FractionRing.valuation_frobenius p k)
        (.mk _ b) = -∑ i, lam i ∧
        ∀ J, y * x ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ := by
  rw [← map_natCast (algebraMap (_root_.WittVector p k) K(p, k))] at hu hb
  refine affineDeligneLusztigPoints_nonempty_iff_of_shrunken_of_isBasic
    (φ := _root_.WittVector.frobenius) (f := 1)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x ↦ by rw [_root_.WittVector.residue_frobenius, pow_one])
    (map_natCast _ p) hu _ ?_ hlam hy hx hb
  rw [map_natCast, _root_.WittVector.FractionRing.valuation_natCast_p]

end WittVector

section LocalField

open MaxUnramifiedCompletion _root_.ValuativeRel

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- **The nonemptiness criterion for basic `b` in the shrunken Weyl chambers, over `Breve E`**, for
the arithmetic Frobenius and a uniformizer `π` of a nonarchimedean local field `E` of any
characteristic. Let `w = x t_λ y` be shrunken in dominant normal form, lifted for `π`: `λ` is
nonincreasing, not constant on the inversions of `y⁻¹`, and for all `i < j` with `x i < x j` the
difference `λ i - λ j` is at least `1`, and at least `2` if `(i, j)` is an inversion of `y⁻¹`. For
basic `b ∈ GL_(n+1)(Breve E)`, the affine Deligne–Lusztig set of `b` and `w` at Iwahori level is
nonempty if and only if the Kottwitz invariant of `b` is `-∑ λ i` and `y x` lies in no proper
standard parabolic subgroup. -/
theorem affineDeligneLusztigPoints_nonempty_iff_breve_of_shrunken_of_isBasic
    {π : 𝒪[E]} (hπ : Irreducible π) {b : GL (Fin (n + 1)) (Breve E)} {u : (Breve E)ˣ}
    (hu : (u : Breve E) = algebraMap E (Breve E) π)
    (hlam : Antitone lam) (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j)
    (hx : ∀ i j, i < j → x i < x j → (if y⁻¹ j < y⁻¹ i then 2 else 1) ≤ lam i - lam j)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E))
      b).IsBasic (algebraMap E (Breve E) π)) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E))
      ((iwahori (Fin (n + 1)) 𝒪[Breve E]).map
        (GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E)))) b
      (iwahoriWeylLift u (inr x * inl (fun i ↦ .ofAdd (lam i)) * inr y))).Nonempty ↔
      MaxUnramifiedCompletion.kottwitzInvariant E (Fin (n + 1)) (.mk _ b) = -∑ i, lam i ∧
        ∀ J, y * x ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ := by
  refine of_integer_breve (E := E) fun hσ hf hφ h ↦ ?_
  obtain ⟨ϖ, -, hφϖ, hϖπ⟩ := h hπ
  exact affineDeligneLusztigPoints_nonempty_iff_of_shrunken_of_isBasic hσ hf hφ hφϖ
    (hu.trans hϖπ.symm) (discreteNormalization_frobenius E)
    (hϖπ ▸ discreteNormalization_algebraMap_of_irreducible hπ) hlam hy hx (hϖπ ▸ hb)

end LocalField

end TauCeti.ADLV
