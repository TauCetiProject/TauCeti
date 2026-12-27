/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Parabolic.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Weyl
import TauCeti.Algebra.LinearRecurrence.Alternating
import TauCeti.GroupTheory.Coxeter.Dihedral
import TauCeti.GroupTheory.Coxeter.Length
import TauCeti.LinearAlgebra.Reflection
import TauCeti.QuantumGroups.QuantumInteger.TwoColored

/-!
# The sign criterion for the Weyl group of a realization

Let `A` be a generalized Cartan matrix: an integral matrix with diagonal entries `2`, nonpositive
entries off the diagonal, and `A i j = 0` exactly when `A j i = 0`. Let `R` be a realization of `A`
over a field `K`, with simple roots `αᵢ` in the dual `H*`, and let `W` be the Coxeter group of the
matrix `mᵢⱼ = 2, 3, 4, 6, ∞` for `A i j * A j i = 0, 1, 2, 3, ≥ 4`
(`TauCeti.coxeterMatrixOfGeneralizedCartanMatrix A`). The simple reflections satisfy the Coxeter
relations, so `W` acts on `H*` through `TauCeti.CartanRealization.coxeterHom`, with image the Weyl
group.

This file proves the **sign criterion**: for `w ∈ W` the root `w αᵢ` lies in the positive root cone
`Q₊ = ⊕ᵢ ℕ αᵢ` when `ℓ(w sᵢ) > ℓ(w)`, and in `-Q₊` when `ℓ(w sᵢ) < ℓ(w)`. Over a field of
characteristic zero `Q₊` is pointed, so the two cases are exclusive and the criterion becomes an
equivalence. Its consequence is that, over a field of characteristic zero, `W` acts faithfully on
the root lattice: an element `w ≠ 1` has a right descent `i`, so `w αᵢ ∈ -Q₊` is not `αᵢ`. Hence,
still over a field of characteristic zero, `coxeterHom` is injective. The resulting Coxeter system
on the Weyl group, with its descent criteria, is
`TauCeti.CartanRealization.weylCoxeterSystem` in
`TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Weyl.Coxeter`. Nothing here needs the matrix to
be symmetrizable, nonsingular or of finite type, and the Weyl group may be infinite, as in affine
type `A₁⁽¹⁾`.

The proof is Tits' argument for the geometric representation of a Coxeter group, transported to
the action on `H*`, which is not the geometric representation when `A` is not symmetric or has a
Cartan product larger than `4`. One inducts on the length of `w`
(`CoxeterSystem.parabolic_pair_induction`): a right descent `j` of `w`
factors `w = u v` with `u` a minimal coset representative for the standard parabolic subgroup on
`{i, j}` and `v` in it, the lengths adding, and the induction hypothesis applies to `u` at `i` and
at `j`. The rank-two input is that an alternating word `⋯ sᵢ sⱼ` shorter than `mᵢⱼ` sends `αᵢ` to
an integral combination `c αᵢ + c' αⱼ` with `c, c' ≥ 0`. By
`Module.preReflection_mul_preReflection_pow_apply_self` the coefficients are two-colored quantum
numbers at `A i j` and `A j i`, up to sign. With the signs they satisfy `cₙ₊₂ = bₙ cₙ₊₁ - cₙ` with
multipliers `bₙ` alternating between `-A j i` and `-A i j`, so they are the sequence
`TauCeti.rankTwoDenom` starting from `0` and `1`. They are checked directly for the four finite
Cartan products, and for a Cartan product at least `4` the two-step recurrence
`cₙ₊₄ = (A i j A j i - 2) cₙ₊₂ - cₙ` keeps the coefficients of each parity nondecreasing
(`cₙ ≤ cₙ₊₂`), hence nonnegative (`TauCeti.rankTwoDenom_second_nonneg`).

## Main results

* `TauCeti.CartanRealization.exists_coxeterHom_apply_root_eq_of_mem_parabolic_pair`: the rank-two
  case of the sign criterion.
* `TauCeti.CartanRealization.coxeterHom_apply_root_mem_posRootCone` and
  `TauCeti.CartanRealization.neg_coxeterHom_apply_root_mem_posRootCone`: **the sign criterion**,
  and over a field of characteristic zero its equivalence forms
  `TauCeti.CartanRealization.coxeterHom_apply_root_mem_posRootCone_iff` and
  `TauCeti.CartanRealization.neg_coxeterHom_apply_root_mem_posRootCone_iff`.
* `TauCeti.CartanRealization.eq_one_of_forall_coxeterHom_apply_root_eq`: an element of the Coxeter
  group fixing every simple root is trivial.
* `TauCeti.CartanRealization.coxeterHom_injective`: **the Coxeter group acts faithfully**.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, Lemma 3.11 (the sign criterion)
  and Proposition 3.13 (the Weyl group is a Coxeter group).
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Section 5.4 (Tits'
  argument for the geometric representation).
-/

public section

open Module

namespace TauCeti

namespace CartanRealization

/-! ### The rank-two coefficients -/

/-- For a Cartan product `0`, `1`, `2` or `3` of nonnegative multipliers vanishing together, the
coefficients are nonnegative up to the Coxeter order. -/
private theorem rankTwoDenom_nonneg_of_lt_four {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a = 0 ↔ b = 0) (h4 : a * b < 4) {n : ℕ} (hn : n ≤ coxeterOrder (a * b)) :
    0 ≤ rankTwoDenom b a 0 1 n := by
  -- both multipliers vanish, or both are at least `1` and hence at most `3`
  have hpos : a = 0 ∧ b = 0 ∨ 1 ≤ a ∧ 1 ≤ b := by
    by_cases ha0 : a = 0
    · exact .inl ⟨ha0, hab.mp ha0⟩
    · exact .inr ⟨by omega, by have := mt hab.mpr ha0; omega⟩
  have ha3 : a ≤ 3 := by rcases hpos with h | h <;> nlinarith
  have hb3 : b ≤ 3 := by rcases hpos with h | h <;> nlinarith
  clear hpos
  interval_cases a <;> interval_cases b <;> simp at hab h4 <;>
    simp at hn <;> interval_cases n <;> simp [Nat.even_add_one]

variable {I : Type*} [DecidableEq I] {A : Matrix I I ℤ}

/-- The rank-two coefficients are nonnegative up to the Coxeter-matrix entry, or at every index
when that entry is infinite. -/
private theorem rankTwoDenom_nonneg (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hneg : ∀ i j, i ≠ j → A i j ≤ 0) (i j : I) {n : ℕ}
    (hn : n ≤ coxeterMatrixOfGeneralizedCartanMatrix A i j ∨
      coxeterMatrixOfGeneralizedCartanMatrix A i j = 0) :
    0 ≤ rankTwoDenom (-A j i) (-A i j) 0 1 n := by
  rcases eq_or_ne i j with rfl | hij
  · -- on the diagonal the entry is `1`, so only `c 0 = 0` and `c 1 = 1` occur
    have hn : n ≤ 1 := by simpa using hn
    interval_cases n <;> simp
  have ha : 0 ≤ -A i j := neg_nonneg.mpr (hneg i j hij)
  have hb : 0 ≤ -A j i := neg_nonneg.mpr (hneg j i hij.symm)
  have hprod : -A i j * -A j i = A i j * A j i := neg_mul_neg _ _
  rcases lt_or_ge (A i j * A j i) 4 with h4 | h4
  · rw [coxeterMatrixOfGeneralizedCartanMatrix_apply_of_lt_four A hij h4] at hn
    refine rankTwoDenom_nonneg_of_lt_four ha hb (by rw [neg_eq_zero, neg_eq_zero]; exact hzero i j)
      (by rwa [hprod]) ?_
    rw [hprod]
    refine hn.resolve_right (ne_of_gt (lt_of_lt_of_le two_pos (two_le_coxeterOrder ?_)))
    have : 0 ≤ A i j * A j i := hprod ▸ mul_nonneg ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · have hb1 : 1 ≤ -A j i := Int.add_one_le_of_lt <| hb.lt_of_ne' fun h ↦ by
      rw [neg_eq_zero.mp h, mul_zero] at h4
      omega
    exact rankTwoDenom_second_nonneg hb1 (by rwa [mul_comm, hprod]) n

/-! ### The rank-two case -/

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
  (R : CartanRealization (A.map (Int.cast : ℤ → K)) H) (hA : ∀ i, A.map (Int.cast : ℤ → K) i i = 2)
  (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) (hneg : ∀ i j, i ≠ j → A i j ≤ 0)

/-- For integers `a` and `b`, the terms of `rankTwoDenom (-b) (-a) 0 1` are the two-colored quantum
numbers at `a` and `b` in odd degree, and the negatives of those at `b` and `a` in even degree. -/
private theorem intCast_rankTwoDenom_neg_neg (a b : ℤ) (n : ℕ) :
    ((rankTwoDenom (-b) (-a) 0 1 n : ℤ) : K) =
      if Even n then -twoColoredQInt (b : K) (a : K) n else twoColoredQInt (a : K) (b : K) n := by
  rw [← twoColoredQInt_eq_rankTwoDenom,
    ← eq_intCast (Int.castRingHom K) (twoColoredQInt (-b) (-a) n), RingHom.map_twoColoredQInt]
  simp only [eq_intCast, Int.cast_neg, twoColoredQInt_neg_neg]
  split_ifs with hn
  · rw [hn.add_one.neg_one_pow, neg_one_mul]
  · have hn := Nat.not_even_iff_odd.mp hn
    rw [hn.add_one.neg_one_pow, one_mul]
    exact twoColoredQInt_comm_of_odd _ _ hn

/-- The alternating word of length `k` ending in `j` sends `αᵢ` to an explicit integral combination
of `αᵢ` and `αⱼ`, whose two coefficients are consecutive terms of the alternating sequence
`TauCeti.rankTwoDenom` starting from `0` and `1`, and exchange places at each step. -/
private theorem coxeterHom_wordProd_alternatingWord_root (i j : I) (k : ℕ) :
    R.coxeterHom hA hzero
        ((coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem.wordProd
          (CoxeterSystem.alternatingWord i j k)) (R.root i) =
      if Even k then
        rankTwoDenom (-A j i) (-A i j) 0 1 (k + 1) • R.root i +
          rankTwoDenom (-A j i) (-A i j) 0 1 k • R.root j
      else
        rankTwoDenom (-A j i) (-A i j) 0 1 k • R.root i +
          rankTwoDenom (-A j i) (-A i j) 0 1 (k + 1) • R.root j := by
  -- In the endomorphism ring of `H*` the simple reflections act as pre-reflections.
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (coxeterMatrixOfGeneralizedCartanMatrix A).Group →*
      Module.End K (Dual K H), ∀ w v, R.coxeterHom hA hzero w v = ψ w v :=
    ⟨LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (R.coxeterHom hA hzero),
      fun _ _ ↦ rfl⟩
  have hs (i : I) : ψ ((coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem.simple i) =
      preReflection (R.root i) (Dual.eval K H (R.coroot i)) := LinearMap.ext fun v ↦ by
    rw [← hψ, CoxeterMatrix.toCoxeterSystem_simple, coxeterHom_simple, simpleReflection_apply,
      preReflection_apply, Dual.eval_apply]
  have hval (i j : I) : Dual.eval K H (R.coroot i) (R.root j) = (A i j : K) := by
    rw [Dual.eval_apply, R.root_coroot, Matrix.map_apply]
  have htwo (i : I) : Dual.eval K H (R.coroot i) (R.root i) = 2 := by
    rw [Dual.eval_apply, R.root_coroot_two hA]
  rw [CoxeterSystem.prod_alternatingWord_eq_mul_pow, hψ]
  obtain ⟨n, rfl | rfl⟩ := k.even_or_odd'
  · have hodd : ¬Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
    have hdiv : 2 * n / 2 = n := by omega
    simp only [even_two_mul, ↓reduceIte, one_mul, hdiv, map_pow, map_mul, hs]
    rw [preReflection_mul_preReflection_pow_apply_self (htwo i) (htwo j), hval, hval]
    simp only [← Int.cast_smul_eq_zsmul K, intCast_rankTwoDenom_neg_neg, even_two_mul, hodd,
      ↓reduceIte, neg_smul, sub_eq_add_neg]
  · have hodd : ¬Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
    have heven : Even (2 * n + 2) := (even_two_mul n).add even_two
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [show 2 * n + 1 + 1 = 2 * n + 2 from rfl]
    simp only [hodd, ↓reduceIte, hdiv, map_pow, map_mul, hs]
    rw [mul_apply_eq_comp,
      preReflection_preReflection_mul_preReflection_pow_apply_self (htwo i) (htwo j), hval, hval]
    simp only [← Int.cast_smul_eq_zsmul K, intCast_rankTwoDenom_neg_neg, heven, hodd,
      ↓reduceIte, neg_smul, sub_eq_add_neg]

include hneg in
/-- **The rank-two case of the sign criterion.** An element `v` of the standard parabolic subgroup
on `{i, j}` without right descent at `i` sends `αᵢ` to a combination of `αᵢ` and `αⱼ` with natural
coefficients. -/
theorem exists_coxeterHom_apply_root_eq_of_mem_parabolic_pair {i j : I}
    {v : (coxeterMatrixOfGeneralizedCartanMatrix A).Group}
    (hv : v ∈ (coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem.parabolic {i, j})
    (hvi : ¬(coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem.IsRightDescent v i) :
    ∃ a b : ℕ, R.coxeterHom hA hzero v (R.root i) = a • R.root i + b • R.root j := by
  set cs := (coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem
  have hk := or_iff_not_imp_right.mpr fun hM ↦
    cs.length_lt_of_mem_parabolic_pair_of_not_isRightDescent hM hv hvi
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (rankTwoDenom_nonneg hzero hneg i j
    (n := cs.length v) (by omega))
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (rankTwoDenom_nonneg hzero hneg i j
    (n := cs.length v + 1) (by omega))
  rw [← cs.wordProd_alternatingWord_eq_of_mem_parabolic_pair_of_not_isRightDescent hv hvi,
    R.coxeterHom_wordProd_alternatingWord_root, hp, hq]
  split_ifs
  · exact ⟨q, p, by simp only [natCast_zsmul]⟩
  · exact ⟨p, q, by simp only [natCast_zsmul]⟩

/-! ### The sign criterion -/

/-- The simple reflection `sᵢ` negates `αᵢ`, so `w sᵢ` sends `αᵢ` to `-w αᵢ`. -/
theorem coxeterHom_mul_simple_apply_root (w : (coxeterMatrixOfGeneralizedCartanMatrix A).Group)
    (i : I) :
    R.coxeterHom hA hzero (w * (coxeterMatrixOfGeneralizedCartanMatrix A).simple i) (R.root i) =
      -R.coxeterHom hA hzero w (R.root i) := by
  rw [map_mul, mul_apply_eq_comp, coxeterHom_simple, simpleReflection_root_self, map_neg]

include hneg in
/-- **The sign criterion, positive case.** If `i` is not a right descent of `w`, that is
`ℓ(w sᵢ) = ℓ(w) + 1`, then `w αᵢ` lies in the positive root cone `Q₊`. -/
theorem coxeterHom_apply_root_mem_posRootCone
    {w : (coxeterMatrixOfGeneralizedCartanMatrix A).Group} {i : I}
    (h : ¬(coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem.IsRightDescent w i) :
    R.coxeterHom hA hzero w (R.root i) ∈ R.posRootCone := by
  refine (coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem.parabolic_pair_induction
    (P := fun w i ↦ R.coxeterHom hA hzero w (R.root i) ∈ R.posRootCone)
    (fun i ↦ by simpa using R.root_mem_posRootCone i) (fun hv hvi hu hu' ↦ ?_) h
  obtain ⟨a, b, hab⟩ := R.exists_coxeterHom_apply_root_eq_of_mem_parabolic_pair hA hzero hneg hv hvi
  rw [map_mul, mul_apply_eq_comp, hab, map_add, map_nsmul, map_nsmul]
  exact add_mem (Submodule.smul_mem _ a hu) (Submodule.smul_mem _ b hu')

include hneg in
/-- **The sign criterion, negative case.** If `i` is a right descent of `w`, that is
`ℓ(w sᵢ) + 1 = ℓ(w)`, then `w αᵢ` lies in `-Q₊`. -/
theorem neg_coxeterHom_apply_root_mem_posRootCone
    {w : (coxeterMatrixOfGeneralizedCartanMatrix A).Group} {i : I}
    (h : (coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem.IsRightDescent w i) :
    -R.coxeterHom hA hzero w (R.root i) ∈ R.posRootCone := by
  rw [CoxeterSystem.isRightDescent_iff_not_isRightDescent_mul,
    CoxeterMatrix.toCoxeterSystem_simple] at h
  rw [← R.coxeterHom_mul_simple_apply_root hA hzero]
  exact R.coxeterHom_apply_root_mem_posRootCone hA hzero hneg h

section CharZero

variable [CharZero K]

include hneg in
/-- **The sign criterion.** Over a field of characteristic zero, `w αᵢ` lies in the positive root
cone `Q₊` exactly when `i` is not a right descent of `w`. -/
theorem coxeterHom_apply_root_mem_posRootCone_iff
    (w : (coxeterMatrixOfGeneralizedCartanMatrix A).Group) (i : I) :
    R.coxeterHom hA hzero w (R.root i) ∈ R.posRootCone ↔
      ¬(coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem.IsRightDescent w i := by
  refine ⟨fun hpos hd ↦ ?_, R.coxeterHom_apply_root_mem_posRootCone hA hzero hneg⟩
  have h0 := R.isPointed_posRootCone _ hpos
    (R.neg_coxeterHom_apply_root_mem_posRootCone hA hzero hneg hd)
  rw [LinearEquiv.map_eq_zero_iff] at h0
  exact R.root_linearIndependent.ne_zero i h0

include hneg in
/-- **The sign criterion.** Over a field of characteristic zero, `w αᵢ` lies in `-Q₊` exactly when
`i` is a right descent of `w`. -/
theorem neg_coxeterHom_apply_root_mem_posRootCone_iff
    (w : (coxeterMatrixOfGeneralizedCartanMatrix A).Group) (i : I) :
    -R.coxeterHom hA hzero w (R.root i) ∈ R.posRootCone ↔
      (coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem.IsRightDescent w i := by
  rw [← R.coxeterHom_mul_simple_apply_root hA hzero, R.coxeterHom_apply_root_mem_posRootCone_iff hA
    hzero hneg, ← CoxeterMatrix.toCoxeterSystem_simple,
    ← CoxeterSystem.isRightDescent_iff_not_isRightDescent_mul]

include hneg in
/-- **The Coxeter group acts faithfully on the simple roots.** Over a field of characteristic zero,
an element of the Coxeter group fixing every simple root is trivial. -/
theorem eq_one_of_forall_coxeterHom_apply_root_eq
    {w : (coxeterMatrixOfGeneralizedCartanMatrix A).Group}
    (hw : ∀ i, R.coxeterHom hA hzero w (R.root i) = R.root i) : w = 1 := by
  by_contra hw₁
  obtain ⟨i, hi⟩ :=
    (coxeterMatrixOfGeneralizedCartanMatrix A).toCoxeterSystem.exists_rightDescent_of_ne_one hw₁
  have hneg' := R.neg_coxeterHom_apply_root_mem_posRootCone hA hzero hneg hi
  rw [hw] at hneg'
  exact R.root_linearIndependent.ne_zero i
    (R.isPointed_posRootCone _ (R.root_mem_posRootCone i) hneg')

include hneg in
/-- **The homomorphism from the Coxeter group to the Weyl group is injective.** Over a field of
characteristic zero, the Coxeter group of `TauCeti.coxeterMatrixOfGeneralizedCartanMatrix A` acts
faithfully on `H*` through the simple reflections. -/
theorem coxeterHom_injective : Function.Injective (R.coxeterHom hA hzero) :=
  (injective_iff_map_eq_one _).mpr fun _ hw ↦
    R.eq_one_of_forall_coxeterHom_apply_root_eq hA hzero hneg fun i ↦ by rw [hw, one_apply_eq_self]

end CharZero

end CartanRealization

end TauCeti

/-! ### Examples -/

section Examples

open TauCeti CartanRealization

/-- Affine type `A₁⁽¹⁾`: over a field of characteristic zero the Coxeter group of the matrix,
the infinite dihedral group, acts faithfully on the dual of any realization. -/
example {K H : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
    (R : CartanRealization ((!![2, -2; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → K)) H)
    (hA : ∀ i, (!![2, -2; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → K) i i = 2) :
    Function.Injective (R.coxeterHom hA (by simp [Fin.forall_fin_two])) :=
  R.coxeterHom_injective hA _ (by simp [Fin.forall_fin_two])

end Examples
