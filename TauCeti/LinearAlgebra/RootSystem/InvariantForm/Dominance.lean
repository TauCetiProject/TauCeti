/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Dominance
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Basic

/-!
# Invariant forms and the dominance order

Let `(·, ·)` be a positive semidefinite invariant form of a root pairing with a base. If `y` is
dominant and `y ≤ x` in the order by the cone of the simple roots, then `(y, y) ≤ (x, x)`. The
weight `x` need not be dominant.

Indeed `(x, x) = (y, y) + 2 (y, x - y) + (x - y, x - y)`, and `(y, x - y) ≥ 0` because
`2 (y, α) = ⟨y, α^∨⟩ (α, α) ≥ 0` for every simple root `α`. If the root pairing is finite, equality
holds only for `x = y`: then `(x - y, x - y) = 0`, so `x - y` is orthogonal to every root, and it
lies in the span of the roots.

## Main results

* `RootPairing.InvariantForm.form_self_le_of_rootConeLE`: the inequality.
* `RootPairing.InvariantForm.eq_of_rootConeLE_of_form_self_eq`: the case of equality.
* `RootPairing.rootForm_self_le_of_rootConeLE`: the case of the canonical form of a finite root
  pairing.
-/

public section

open Set TauCeti

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} {b : P.Base} {x y : M}

/-- If `y` is dominant and `y ≤ x` in the order by the cone of the simple roots, then
`(y, y) + (x - y, x - y) ≤ (x, x)` for every invariant form which is positive semidefinite. -/
private theorem InvariantForm.form_self_add_form_sub_self_le (B : P.InvariantForm)
    (hB : ∀ v, 0 ≤ B.form v v) (hy : y ∈ dominantChamber P b) (h : P.rootConeLE b y x) :
    B.form y y + B.form (x - y) (x - y) ≤ B.form x x := by
  have hroot (i : ι) (hi : i ∈ b.support) : 0 ≤ B.form y (P.root i) := by
    refine nonneg_of_mul_nonneg_right (a := 2) ?_ two_pos
    rw [B.two_mul_apply_root]
    exact mul_nonneg ((mem_dominantChamber P b y).mp hy i hi) (hB _)
  have hsub : 0 ≤ B.form y (x - y) := by
    obtain ⟨c, hc, hxy⟩ := (P.rootConeLE_iff_exists_nonneg b).mp h
    rw [hxy, map_sum]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (hc i hi) (hroot i hi)
  have hsymm : B.form x y = B.form y x := by
    simpa only [RingHom.id_apply] using B.symm.eq x y
  simp only [map_sub, LinearMap.sub_apply] at hsub ⊢
  linarith

/-- If `y` is dominant and `y ≤ x` in the order by the cone of the simple roots, then
`(y, y) ≤ (x, x)` for every positive semidefinite invariant form. -/
theorem InvariantForm.form_self_le_of_rootConeLE (B : P.InvariantForm)
    (hB : ∀ v, 0 ≤ B.form v v) (hy : y ∈ dominantChamber P b) (h : P.rootConeLE b y x) :
    B.form y y ≤ B.form x x :=
  (le_add_of_nonneg_right (hB _)).trans (B.form_self_add_form_sub_self_le hB hy h)

/-- **Equality in the comparison of `(y, y)` and `(x, x)` along the dominance order**: if `y` is
dominant, `y ≤ x` in the order by the cone of the simple roots, and `(y, y) = (x, x)` for a positive
semidefinite invariant form of a finite root pairing, then `y = x`. The form may vanish on weights
outside the span of the roots. -/
theorem InvariantForm.eq_of_rootConeLE_of_form_self_eq [Finite ι] (B : P.InvariantForm)
    (hB : ∀ v, 0 ≤ B.form v v) (hy : y ∈ dominantChamber P b) (h : P.rootConeLE b y x)
    (hxy : B.form y y = B.form x x) : y = x := by
  have := Fintype.ofFinite ι
  have h0 : B.form (x - y) (x - y) = 0 :=
    le_antisymm (by linarith [B.form_self_add_form_sub_self_le hB hy h]) (hB _)
  have hker := (B.form.apply_apply_same_eq_zero_iff hB B.symm).mp h0
  have hcoroot (i : ι) : P.coroot' i (x - y) = 0 := by
    have hi := B.two_mul_apply_root (x - y) i
    rw [LinearMap.mem_ker.mp hker, LinearMap.zero_apply, mul_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_right (B.ne_zero i)
  refine (sub_eq_zero.mp (P.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero
    (P.sub_mem_rootSpan_of_rootConeLE b h) ?_)).symm
  simp [rootForm_apply_apply, hcoroot]

/-- If `y` is dominant and `y ≤ x` in the order by the cone of the simple roots, then
`(y, y) ≤ (x, x)` for the canonical form of a finite root pairing. -/
theorem rootForm_self_le_of_rootConeLE [Fintype ι] (hy : y ∈ dominantChamber P b)
    (h : P.rootConeLE b y x) : P.RootForm y y ≤ P.RootForm x x := by
  rw [← toInvariantForm_form]
  exact P.toInvariantForm.form_self_le_of_rootConeLE
    (by rw [toInvariantForm_form]; exact P.zero_le_rootForm) hy h

end RootPairing
