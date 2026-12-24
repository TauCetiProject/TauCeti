/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.WellFoundedSet
public import TauCeti.LinearAlgebra.RootSystem.Linkage
import Mathlib.Data.Int.Interval
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.ReflectionSegment
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Basic

/-!
# The strict strong linkage order on dominant weights

Let `P` be a root pairing with base `b`, `ρ` a weight and `r_β` a natural number for each root `β`,
and write `y ↑ x` if `y` is strongly linked to `x` (`RootPairing.Base.StronglyLinked`). The proof of
the strong linkage principle is an induction over the weights `x` with `x + ρ` dominant, along the
relation `y ↑ x`, `y ≠ x`. This file proves what the induction needs from this relation.

* It is transitive.
* If the pairing is finite and crystallographic over an Archimedean linearly ordered ring, then only
  finitely many `y` with `y + ρ` dominant are strongly linked to a given `x`. So the relation is
  well-founded on the weights `x` with `x + ρ` dominant. The weights need not be integral, and the
  levels `r_β` are arbitrary.
* The induction step from `x` reflects a conjugate `w (x + ρ)` strictly between two parallel
  hyperplanes. The conjugates of the result, shifted back by `ρ`, are strongly linked to `x` and
  different from `x`.

The abstract form of the induction is `CoxeterSystem.exists_iso_of_subquotient`. Its hypotheses on
the relation are the first two statements, and the third one shows that the weights in the rank-one
step of the principle are smaller.

For the finiteness, let `y ↑ x` with `y + ρ` dominant. The values of the coroots on `y + ρ` are
among the values on `x + ρ` up to integers. They are bounded: the sum of their squares is
`(y + ρ, y + ρ)` for the canonical invariant form, which is at most `(x + ρ, x + ρ)`. They determine
`y`, since `x - y` is in the span of the roots.

## Main results

* `RootPairing.Base.isTrans_stronglyLinked_ne`: the relation is transitive.
* `RootPairing.Base.finite_setOf_stronglyLinked`: the finiteness.
* `RootPairing.Base.wellFoundedOn_stronglyLinked_ne`: the well-foundedness.
* `RootPairing.Base.stronglyLinked_and_ne_of_eq_smul`: the weights in the induction step.

## References

* J. C. Jantzen, *Representations of algebraic groups*, Part II, 6.1–6.16.
* H. H. Andersen, *The strong linkage principle for quantum groups at roots of 1*, J. Algebra 260
  (2003), §3.
-/

public section

open Set TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} {b : P.Base} {r : ι → ℕ} {ρ x y : M}

/-- If `y` is strongly linked to `x`, then the value of every coroot on `y + ρ` differs by an
integer from the value of some coroot on `x + ρ`. -/
theorem StronglyLinked.exists_coroot'_apply_eq_add_intCast [LE R] [CharZero R]
    [P.IsCrystallographic] (h : b.StronglyLinked r ρ y x) (i : ι) :
    ∃ j, ∃ m : ℤ, P.coroot' i (y + ρ) = P.coroot' j (x + ρ) + m := by
  revert i
  refine h.induction_on (fun i ↦ ⟨i, 0, by simp⟩) fun y z _ hyz ih j ↦ ?_
  obtain ⟨i, -, n, -, rfl⟩ := linkageStep_iff.mp hyz
  obtain ⟨k, m, hm⟩ := ih (P.reflectionPerm i j)
  have h := P.flip.root'_affineCoreflection_intCast i j (n * r i) (y + ρ)
  rw [P.flip_affineCoreflection_apply, flip_root', flip_root'] at h
  refine ⟨k, m + P.flip.pairingIn ℤ j i * (n * r i), ?_⟩
  rw [sub_add_eq_add_sub, Int.cast_add, ← add_assoc, ← hm]
  exact_mod_cast h

variable (b r ρ) in
/-- The relation `y ↑ x`, `y ≠ x` is transitive. -/
theorem isTrans_stronglyLinked_ne [PartialOrder R] [IsOrderedRing R] [CharZero R] :
    IsTrans M fun y x ↦ b.StronglyLinked r ρ y x ∧ y ≠ x where
  trans _ _ _ h h' := ⟨h.1.trans h'.1, by rintro rfl; exact h.2 (h.1.antisymm h'.1)⟩

section Finite

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- If `y` is dominant and `y ≤ x` in the order by the cone of the simple roots, then the values of
the coroots on `y` are bounded by a constant that depends only on `x`. -/
private theorem abs_coroot'_le_of_rootConeLE [Fintype ι] (hy : y ∈ dominantChamber P b)
    (h : P.rootConeLE b y x) (i : ι) : |P.coroot' i y| ≤ P.RootForm x x + 1 := by
  have hnonneg (j : ι) (hj : j ∈ b.support) : 0 ≤ P.root' j (P.Polarization y) := by
    have h2 : 2 * P.RootForm y (P.root j) =
        P.coroot' j y * P.RootForm (P.root j) (P.root j) :=
      P.toInvariantForm.two_mul_apply_root y j
    have h0 : 0 ≤ P.RootForm (P.root j) (P.root j) := by
      rw [rootForm_apply_apply]
      exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have := mul_nonneg ((mem_dominantChamber P b y).mp hy j hj) h0
    rw [root', toLinearMap_apply_apply_Polarization]
    linarith
  -- `(y, y) ≤ (y, x)`, so `(y, y) ≤ (x, x)`, where `(u, u)` is the sum of the `⟨u, β^∨⟩ ^ 2`.
  have h1 := P.toLinearMap_apply_le_of_rootConeLE b h hnonneg
  have h2 : 2 * P.RootForm y x ≤ P.RootForm y y + P.RootForm x x := by
    simp only [rootForm_apply_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      linarith [mul_self_nonneg (P.coroot' j y - P.coroot' j x)]
  have h3 : P.coroot' i y * P.coroot' i y ≤ P.RootForm y y := by
    rw [rootForm_apply_apply]
    exact Finset.single_le_sum (f := fun j ↦ P.coroot' j y * P.coroot' j y)
      (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  rw [toLinearMap_apply_apply_Polarization, toLinearMap_apply_apply_Polarization] at h1
  exact abs_le.mpr ⟨by nlinarith [mul_self_nonneg (P.coroot' i y + 1)],
    by nlinarith [mul_self_nonneg (P.coroot' i y - 1)]⟩

variable [Finite ι] [P.IsCrystallographic] [Archimedean R]

variable (b r ρ x) in
/-- **Only finitely many weights `y` with `y + ρ` dominant are strongly linked to a given weight**,
for a finite crystallographic root pairing over an Archimedean linearly ordered ring. Nothing is
assumed on the levels, and the weights need not be integral. -/
theorem finite_setOf_stronglyLinked :
    {y | b.StronglyLinked r ρ y x ∧ y + ρ ∈ dominantChamber P b}.Finite := by
  have := Fintype.ofFinite ι
  let B := P.RootForm (x + ρ) (x + ρ) + 1
  have hfin (a : R) : {m : ℤ | |a + m| ≤ B}.Finite := by
    obtain ⟨n, hn⟩ := exists_nat_ge (B + |a|)
    refine (finite_Icc (-(n : ℤ)) n).subset fun m (hm : |a + m| ≤ B) ↦ ?_
    have h : |(m : R)| ≤ n := by
      calc |(m : R)| = |a + m - a| := by rw [add_sub_cancel_left]
        _ ≤ |a + m| + |a| := abs_sub _ _
        _ ≤ n := by linarith
    exact abs_le.mp (by exact_mod_cast h)
  refine Finite.of_finite_image (f := fun y i ↦ P.coroot' i (y + ρ)) ?_ ?_
  · refine (Finite.pi' fun _ ↦ finite_iUnion fun j ↦
      (hfin (P.coroot' j (x + ρ))).image fun m : ℤ ↦ P.coroot' j (x + ρ) + m).subset ?_
    rintro _ ⟨y, ⟨hyx, hy⟩, rfl⟩ i
    obtain ⟨j, m, hm⟩ := hyx.exists_coroot'_apply_eq_add_intCast i
    refine mem_iUnion.mpr ⟨j, m, ?_, hm.symm⟩
    rw [mem_ofPred_eq, ← hm]
    exact abs_coroot'_le_of_rootConeLE hy
      ((P.rootConeLE_add_right_iff b y x ρ).mpr hyx.rootConeLE) i
  · rintro y ⟨hyx, -⟩ z ⟨hzx, -⟩ h
    -- `y - z` lies in the span of the roots, and every coroot vanishes on it.
    have hspan : y - z ∈ P.rootSpan R := by
      simpa using sub_mem (P.sub_mem_rootSpan_of_rootConeLE b hzx.rootConeLE)
        (P.sub_mem_rootSpan_of_rootConeLE b hyx.rootConeLE)
    have hzero (i : ι) : P.coroot' i (y - z) = 0 := by
      simpa [sub_eq_zero] using congrFun h i
    refine sub_eq_zero.mp (Submodule.disjoint_def.mp P.disjoint_rootSpan_ker_rootForm _ hspan ?_)
    ext u
    rw [rootForm_apply_apply, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hzero, zero_mul]

variable (b r ρ) in
/-- **The relation `y ↑ x`, `y ≠ x` is well-founded on the weights `x` with `x + ρ` dominant**, for
a finite crystallographic root pairing over an Archimedean linearly ordered ring. -/
theorem wellFoundedOn_stronglyLinked_ne :
    {x | x + ρ ∈ dominantChamber P b}.WellFoundedOn
      fun y x ↦ b.StronglyLinked r ρ y x ∧ y ≠ x := by
  have := b.isTrans_stronglyLinked_ne r ρ
  have : IsStrictOrder M fun y x ↦ b.StronglyLinked r ρ y x ∧ y ≠ x :=
    { irrefl := fun _ h ↦ h.2 rfl }
  refine wellFoundedOn_iff_no_descending_seq.mpr fun f hf ↦ ?_
  refine infinite_range_of_injective f.injective
    ((b.finite_setOf_stronglyLinked r ρ (f 0)).subset ?_)
  rintro _ ⟨n, rfl⟩
  refine ⟨?_, hf n⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · exact .refl _
  · exact (f.map_rel_iff.mpr hn).1

end Finite

/-- **The weights in the induction step of the strong linkage principle.** Let the root pairing be
finite, reduced and crystallographic over an Archimedean linearly ordered ring, and let `r` be
constant on the orbits of the Weyl group on the roots. Let `x + ρ` be dominant, let `w` and `w'` be
in the Weyl group, and reflect `w (x + ρ)` in a hyperplane `⟨u, β^∨⟩ = n r_β` strictly between it
and the wall of `β`, that is with `0 < n r_β < ⟨w (x + ρ), β^∨⟩`. If `y + ρ` is the image under `w'`
of the result, then `y` is strongly linked to `x` and different from `x`. -/
theorem stronglyLinked_and_ne_of_eq_smul [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
    [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    (hr : ∀ i j, r (P.reflectionPerm i j) = r j) (hx : x + ρ ∈ dominantChamber P b)
    (w w' : P.weylGroup) {i : ι} {n : ℤ} (hn : 0 < (n : R) * r i)
    (hlt : (n : R) * r i < P.coroot' i (w • (x + ρ)))
    (hy : y + ρ = w' • (w • (x + ρ) -
      (P.coroot' i (w • (x + ρ)) - n * r i) • P.root i)) :
    b.StronglyLinked r ρ y x ∧ y ≠ x := by
  have := Fintype.ofFinite ι
  have hn0 : 0 ≤ n := by
    by_contra! h
    exact hn.not_ge (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h.le) (Nat.cast_nonneg _))
  refine ⟨.of_eq_smul hr hx w w' hn0 hlt.le hy, ?_⟩
  rintro rfl
  refine P.toInvariantForm.smul_sub_smul_root_ne (sub_pos.mpr hlt).ne'
    (sub_lt_self _ hn).ne (w * w') ?_
  rw [mul_smul, ← hy]

end RootPairing.Base
