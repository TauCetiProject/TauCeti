/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.EulerCharacteristic.Semicharacteristic
import TauCeti.Algebra.Homology.ModuleCat.Finrank
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.BigOperators.ModEq
import TauCeti.Algebra.Regular.SMul
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Restrict
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Int
import Mathlib.Tactic.Ring

/-!
# Euler cancellation at a cochain cutoff

In degrees up to a cutoff `m`, each internal differential contributes its rank in two degrees
with opposite signs. The outgoing differential `d` at the cutoff contributes only once.
Thus the truncated Euler characteristic `C.homologyEulerCharLE m` has the same parity as the
unsigned sum of term ranks through degree `m` exactly when `d` has even rank.

Over a field, `d` has even rank, and hence parity agrees, if an alternating form on `C.X m` has
radical `ker d`. In characteristic different from two, it also suffices to have a pairing `P` of
`C.X (m + 1)` with `C.X m` that separates boundaries and makes `(x, y) ↦ P (d x) y`
skew-symmetric.

For a Poincaré complex of dimension `2m + 1`, this truncated Euler characteristic is the
semicharacteristic. The intended application at `m = 0` is to strict symmetric complexes
of dimension one.

See A. Abdurrahman and A. Venkatesh, *Symplectic L-functions and symplectic Reidemeister
torsion (mod squares)*, arXiv:2303.13436v1, Appendix A.6, (A.11)–(A.12).
-/

public section

open CategoryTheory Module

universe u v

namespace CochainComplex

section RankNullity

variable {R : Type u} [Ring R] [StrongRankCondition R] [HasRankNullity.{v} R]
  (C : CochainComplex (ModuleCat.{v} R) ℤ)

/-- The alternating sum of term ranks through degree `m` differs from the truncated cohomology
Euler characteristic by the signed rank of the outgoing differential. Only the terms in the
summation interval need to be finitely generated. -/
theorem sum_Icc_finrank_X_eq_homologyEulerCharLE_add (a m : ℤ) [C.IsStrictlyGE a]
    (hfin : ∀ q ∈ Finset.Icc a m, Module.Finite R (C.X q)) :
    ∑ q ∈ Finset.Icc a m, (q.negOnePow : ℤ) * finrank R (C.X q) =
      C.homologyEulerCharLE m +
        (m.negOnePow : ℤ) * finrank R (LinearMap.range (C.d m (m + 1)).hom) := by
  induction m using Int.inductionOn' (b := a - 1) with
  | zero | pred _ _ _ =>
    rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty,
      C.homologyEulerCharLE_eq_zero_of_isGE a _ (by omega),
      (C.isZero_of_isStrictlyGE a _ (by omega)).eq_of_src (C.d _ _) 0,
      ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot]
    simp
  | succ k hk ih =>
    have h : a ≤ k + 1 := by omega
    have := hfin (k + 1) (Finset.mem_Icc.mpr ⟨h, le_rfl⟩)
    have hdim := C.finrank_X_eq_finrank_range_add_finrank_homology_add
      (i := k) (j := k + 1) (l := k + 1 + 1)
      ((ComplexShape.up ℤ).prev_eq' rfl) ((ComplexShape.up ℤ).next_eq' rfl)
    rw [← Finset.insert_Icc_right_eq_Icc_add_one h, Finset.sum_insert (by simp),
      ih (fun q hq ↦ hfin q (Finset.Icc_subset_Icc_right (by omega) hq)),
      C.homologyEulerCharLE_add_one a, hdim, Int.negOnePow_succ, Units.val_neg]
    push_cast
    ring

/-- The truncated Euler characteristic through degree `m` has the same parity as the unsigned
sum of term ranks through that degree precisely when the outgoing differential has even rank. -/
theorem homologyEulerCharLE_modEq_sum_finrank_iff (a m : ℤ) [C.IsStrictlyGE a]
    (hfin : ∀ q ∈ Finset.Icc a m, Module.Finite R (C.X q)) :
    C.homologyEulerCharLE m ≡ ∑ q ∈ Finset.Icc a m, (finrank R (C.X q) : ℤ) [ZMOD 2] ↔
      Even (finrank R (LinearMap.range (C.d m (m + 1)).hom)) := by
  have hsign (q : ℤ) (n : ℕ) : (q.negOnePow : ℤ) * n ≡ n [ZMOD 2] := by
    simpa only [abs_mul, Int.abs_negOnePow, one_mul, Int.abs_natCast] using
      (Int.abs_modEq_two (a := (q.negOnePow : ℤ) * n)).symm
  have hs := Int.ModEq.sum (s := Finset.Icc a m) fun q _ ↦ hsign q (finrank R (C.X q))
  rw [C.sum_Icc_finrank_X_eq_homologyEulerCharLE_add a m hfin] at hs
  have ht := ((hsign m (finrank R (LinearMap.range (C.d m (m + 1)).hom))).symm.add_left
    (C.homologyEulerCharLE m)).trans hs
  rw [Nat.even_iff]
  unfold Int.ModEq at ht ⊢
  omega

end RankNullity

variable {K : Type u} [Field K] (C : CochainComplex (ModuleCat.{v} K) ℤ)

/-- If some alternating form on `C.X m` has the cycle space `ker d` as its radical, then the
outgoing differential `d` has even rank. This holds in every characteristic, and no finiteness is
needed: a differential of infinite rank has `finrank` zero. -/
theorem even_finrank_range_d_of_isAlt (m : ℤ) (B : LinearMap.BilinForm K (C.X m)) (hB : B.IsAlt)
    (hker : LinearMap.ker B = LinearMap.ker (C.d m (m + 1)).hom) :
    Even (finrank K (LinearMap.range (C.d m (m + 1)).hom)) := by
  by_cases h : Module.Finite K (LinearMap.range (C.d m (m + 1)).hom)
  · -- On a complement `W` of the radical, `B` is nondegenerate and `d` restricts to an
    -- isomorphism onto its range.
    obtain ⟨W, hW⟩ := (LinearMap.ker B).exists_isCompl
    let e := (C.d m (m + 1)).hom.kerComplementEquivRange (hker ▸ hW.symm)
    have := Module.Finite.equiv e.symm
    rw [← e.finrank_eq]
    exact (hB.restrict W).even_finrank (hB.isRefl.nondegenerate_restrict_of_isCompl_ker hW.symm)
  · rw [finrank_of_not_finite h]
    exact Even.zero

variable (a m : ℤ) [C.IsStrictlyGE a] (hfin : ∀ q ∈ Finset.Icc a m, Module.Finite K (C.X q))

include hfin

/-- An alternating form on the cutoff term whose radical equals the cycle space gives parity
agreement even in characteristic two. No pairing on the other degrees is needed. -/
theorem homologyEulerCharLE_modEq_sum_finrank_of_isAlt
    (B : LinearMap.BilinForm K (C.X m)) (hB : B.IsAlt)
    (hker : LinearMap.ker B = LinearMap.ker (C.d m (m + 1)).hom) :
    C.homologyEulerCharLE m ≡ ∑ q ∈ Finset.Icc a m, (finrank K (C.X q) : ℤ) [ZMOD 2] :=
  (C.homologyEulerCharLE_modEq_sum_finrank_iff a m hfin).2
    (C.even_finrank_range_d_of_isAlt m B hB hker)

/-- In characteristic different from two, the truncated Euler characteristic through degree
`m` has the same parity as the unsigned sum of term ranks through that degree if `P` separates
boundaries and `(x, y) ↦ P (d x) y` is skew-symmetric for the outgoing differential `d`. -/
theorem homologyEulerCharLE_modEq_sum_finrank_of_skew [NeZero (2 : K)]
    (P : C.X (m + 1) →ₗ[K] C.X m →ₗ[K] K)
    (hP : Set.InjOn P (LinearMap.range (C.d m (m + 1)).hom))
    (hskew : ∀ x y, P (C.d m (m + 1) x) y = -P (C.d m (m + 1) y) x) :
    C.homologyEulerCharLE m ≡ ∑ q ∈ Finset.Icc a m, (finrank K (C.X q) : ℤ) [ZMOD 2] := by
  refine C.homologyEulerCharLE_modEq_sum_finrank_of_isAlt a m hfin
    (P.comp (C.d m (m + 1)).hom) ?_ ?_
  · exact fun x ↦ ((isUnit_iff_ne_zero.mpr (NeZero.ne (2 : K))).isSMulRegular K).eq_zero_of_eq_neg
      (hskew x x)
  · refine le_antisymm ?_ (LinearMap.ker_le_ker_comp _ _)
    intro x hx
    exact hP (LinearMap.mem_range_self _ x) (Submodule.zero_mem _)
      ((LinearMap.mem_ker.mp hx).trans (map_zero P).symm)

end CochainComplex
