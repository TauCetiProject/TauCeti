/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.LinearAlgebra.RootSystem.Inversions.Basic
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import TauCeti.LinearAlgebra.RootSystem.Height

/-!
# Weyl-group orbits meeting inversion sets

If a finite-order element `w` of the Weyl group fixes no nonzero vector in the integral root span
(for example, a fixed-point-free element of a finite root system), then every Weyl-group orbit on
the root indices meets the inversion set `inversions P b w` within `orderOf w` steps. Indeed, if an
orbit stayed entirely in the positive roots or entirely in the negative roots, the heights over a
period would sum to zero while all terms have the same nonzero sign.

Consequently, for any fixed-point-free element `w` of a finite root system,
`Nat.card ι ≤ orderOf w * (inversions P b w).ncard`.

## Main results

* `TauCeti.exists_lt_orderOf_weylGroupToPerm_pow_mem_inversions_of_isOfFinOrder`: for any
  finite-order Weyl-group element fixing no nonzero vector in the integral root span, every root
  orbit meets `inversions P b w` before `orderOf w` steps.
* `TauCeti.exists_lt_orderOf_weylGroupToPerm_pow_mem_inversions`: specialization to any
  fixed-point-free element of a finite root system.
* `TauCeti.natCard_le_orderOf_mul_ncard_inversions`: root count bound `|Φ| ≤ orderOf w * #inv(w)`.

## References

* R. Steinberg, *Finite reflection groups*, Trans. Amer. Math. Soc. **91** (1959), 493–504.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. V, §6, no. 2; Ch. VI, §1, no. 11.
-/

public section

namespace TauCeti

open RootPairing

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- Along the orbit of a root under a finite-order Weyl-group element fixing no nonzero vector in
the integral root span, the heights over a period add up to zero: the sum of the roots over a
period is a fixed vector in the root span. -/
private theorem sum_range_height_weylGroupToPerm_pow_eq_zero {w : P.weylGroup}
    (hwfin : IsOfFinOrder w)
    (hw : ∀ y ∈ Submodule.span ℤ (Set.range P.root), w • y = y → y = 0) (j : ι) :
    ∑ k ∈ Finset.range (orderOf w), b.height (P.weylGroupToPerm (w ^ k) j) = 0 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero hwfin.orderOf_pos.ne'
  have hmem : ∑ k ∈ Finset.range (orderOf w), (w ^ k) • P.root j ∈
      Submodule.span ℤ (Set.range P.root) :=
    Submodule.sum_mem _ fun k _ ↦ by
      rw [P.weylGroup_apply_root]; exact Submodule.subset_span ⟨_, rfl⟩
  -- The sum of the roots over a period is fixed by `w`, hence zero.
  have hfix : ∑ k ∈ Finset.range (orderOf w), (w ^ k) • P.root j = 0 := by
    refine hw _ hmem ?_
    rw [Finset.smul_sum, hn, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [← mul_smul, ← pow_succ', ← hn, pow_orderOf_eq_one, pow_zero]
  classical
  let a : ℕ → ι := fun k ↦ P.weylGroupToPerm (w ^ k) j
  have hsum_root : ∑ i ∈ (Finset.range (orderOf w)).image a,
      (((Finset.range (orderOf w)).filter (fun k ↦ a k = i)).card : ℤ) • P.root i = 0 := by
    simp_rw [natCast_zsmul]
    rw [← Finset.sum_comp P.root a]
    simpa only [a, P.weylGroup_apply_root] using hfix
  have hsum_ht := sum_mul_height_eq_zero_of_sum_zsmul_root_eq_zero P b hsum_root
  simp_rw [← smul_eq_mul, natCast_zsmul] at hsum_ht
  rwa [Finset.sum_comp b.height a]

/-- **Every orbit of a finite-order Weyl-group element with no nonzero fixed vector in the root
span meets its inversion set.** If `w` has finite order and fixes no nonzero vector in
`Submodule.span ℤ (Set.range P.root)`, then for every root `j` some `w ^ k j` with `k < orderOf w`
is a positive root that `w` sends to a negative root. -/
theorem exists_lt_orderOf_weylGroupToPerm_pow_mem_inversions_of_isOfFinOrder {w : P.weylGroup}
    (hwfin : IsOfFinOrder w)
    (hw : ∀ y ∈ Submodule.span ℤ (Set.range P.root), w • y = y → y = 0) (j : ι) :
    ∃ k < orderOf w, P.weylGroupToPerm (w ^ k) j ∈ inversions P b w := by
  have hpos := hwfin.orderOf_pos
  set a : ℕ → ι := fun k ↦ P.weylGroupToPerm (w ^ k) j with ha
  have hmod (k : ℕ) : a (k % orderOf w) = a k := by simp only [ha, pow_mod_orderOf]
  have hsucc (k : ℕ) : a (k + 1) = P.weylGroupToPerm w (a k) := by
    simp only [ha, pow_succ', map_mul, Equiv.Perm.mul_apply]
  have hper (k : ℕ) : a (k + orderOf w) = a k := by
    simp only [ha, pow_add, pow_orderOf_eq_one, mul_one]
  by_contra! hno
  replace hno : ∀ k < orderOf w, a k ∉ inversions P b w := hno
  -- Positivity propagates along the orbit, since no step goes from positive to negative.
  have hstep (k : ℕ) (hk : b.IsPos (a k)) : b.IsPos (a (k + 1)) := by
    have := hno (k % orderOf w) (Nat.mod_lt _ hpos)
    rw [mem_inversions, hmod] at this
    rw [hsucc]
    by_contra h
    exact this ⟨hk, h⟩
  have hsum := sum_range_height_weylGroupToPerm_pow_eq_zero b hwfin hw j
  by_cases hex : ∃ p, b.IsPos (a p)
  · -- Then every root of the orbit is positive, and the heights add up to a positive number.
    obtain ⟨p, hp⟩ := hex
    have hall (t : ℕ) : b.IsPos (a (p % orderOf w + t)) := by
      induction t with
      | zero => rwa [add_zero, hmod]
      | succ t ih => exact hstep _ ih
    refine (Finset.sum_pos (fun k _ ↦ ?_) (Finset.nonempty_range_iff.mpr hpos.ne')).ne' hsum
    have hidx : p % orderOf w + (k + orderOf w - p % orderOf w) = k + orderOf w := by
      have := Nat.mod_lt p hpos
      omega
    have hk := hall (k + orderOf w - p % orderOf w)
    rw [hidx, hper] at hk
    exact one_le_height_of_mem_posRoots P b ((mem_posRoots P b _).2 hk)
  · -- Otherwise every root of the orbit is negative, and the heights add up to a negative number.
    push Not at hex
    exact (Finset.sum_neg
      (fun k _ ↦ height_neg_of_mem_negRoots P b ((mem_negRoots P b _).2 (hex k)))
      (Finset.nonempty_range_iff.mpr hpos.ne')).ne hsum

variable [Finite ι] [P.IsRootSystem]

/-- **Every orbit of a fixed-point-free Weyl-group element meets its inversion set.** If `w` fixes
no nonzero vector, then for every root `j` some `w ^ k j` with `k < orderOf w` is a positive root
that `w` sends to a negative root. -/
theorem exists_lt_orderOf_weylGroupToPerm_pow_mem_inversions {w : P.weylGroup}
    (hw : ∀ y : M, w • y = y → y = 0) (j : ι) :
    ∃ k < orderOf w, P.weylGroupToPerm (w ^ k) j ∈ inversions P b w :=
  letI := RootPairing.finite_weylGroup P
  exists_lt_orderOf_weylGroupToPerm_pow_mem_inversions_of_isOfFinOrder b
    (isOfFinOrder_of_finite w) (fun y _ hy ↦ hw y hy) j

/-- **A fixed-point-free Weyl-group element has at most `orderOf w` roots per inversion.** If `w`
fixes no nonzero vector, then the number of roots is at most `orderOf w` times the number of
positive roots that `w` sends to negative roots. -/
theorem natCard_le_orderOf_mul_ncard_inversions {w : P.weylGroup}
    (hw : ∀ y : M, w • y = y → y = 0) :
    Nat.card ι ≤ orderOf w * (inversions P b w).ncard := by
  choose k hk hkinv using exists_lt_orderOf_weylGroupToPerm_pow_mem_inversions b hw
  let F : ι → Fin (orderOf w) × inversions P b w := fun j ↦ (⟨k j, hk j⟩, ⟨_, hkinv j⟩)
  have hF : Function.Injective F := fun j j' hjj' ↦ by
    simp only [F, Prod.mk.injEq, Fin.mk.injEq, Subtype.mk.injEq] at hjj'
    rw [← hjj'.1] at hjj'
    exact (P.weylGroupToPerm (w ^ k j)).injective hjj'.2
  rw [← Nat.card_coe_set_eq, ← Nat.card_fin (orderOf w), ← Nat.card_prod]
  exact Nat.card_le_card_of_injective F hF

end TauCeti
