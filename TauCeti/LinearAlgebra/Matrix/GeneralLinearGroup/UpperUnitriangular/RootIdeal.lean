/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Transvection

/-!
# Root subgroups of the upper unitriangular group attached to ideals of positive roots

The positive roots of `GL_m`, for a finite linear order `m`, are the pairs `(i, j)` with `i < j`. A
set `S` of positive roots is an *ideal* if with `(i, j)` it contains every `(i', j')` with `i' ≤ i`
and `j ≤ j'`. The upper unitriangular matrices whose entries above the diagonal vanish outside an
ideal `S` form a normal subgroup of the upper triangular group. Removing from `S` a minimal element
`p` removes one root subgroup: `U_S = {1 + c E_p} U_{S \ {p}}`. This filtration of the upper
unitriangular group has one-dimensional steps, on each of which the diagonal matrices act through a
single root.

## Main definitions

* `TauCeti.rootIdealGroup`: the subgroup attached to a set of positions, which stands for the ideal
  that it generates.

## Main results

* `TauCeti.upperTriangularGroup_le_normalizer_rootIdealGroup`: it is normalized by the upper
  triangular group.
* `TauCeti.mem_rootIdealGroup_iff_exists_eq_transvectionUnit_mul`: removing a minimal root.
* `TauCeti.exists_transvectionUnit_inv_mul_mul_eq`: conjugating an upper triangular matrix with
  diagonal `t` by `1 + c E_p` multiplies it by `1 + (1 - t₁⁻¹ t₂) c E_p` modulo `U_{S \ {p}}`.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, Graduate Texts in Mathematics 21, Springer (1975),
  §28, for products of root subgroups over closed sets of roots.
-/

public section

open Matrix

namespace TauCeti

variable {m R : Type*} [Fintype m] [LinearOrder m] [CommRing R]

/-- Every nonzero entry of `A` is weakly above and to the right of a position in `S`. -/
private def IsSupportedAbove (S : Set (m × m)) (A : Matrix m m R) : Prop :=
  ∀ i j, A i j ≠ 0 → ∃ p ∈ S, i ≤ p.1 ∧ p.2 ≤ j

omit [Fintype m] in
private theorem IsSupportedAbove.add {S : Set (m × m)} {A B : Matrix m m R}
    (hA : IsSupportedAbove S A) (hB : IsSupportedAbove S B) : IsSupportedAbove S (A + B) := by
  intro i j h
  by_cases hij : A i j = 0
  · exact hB i j fun h' ↦ h (by simp [hij, h'])
  · exact hA i j hij

private theorem IsSupportedAbove.mul_right {S : Set (m × m)} {A B : Matrix m m R}
    (hA : IsSupportedAbove S A) (hB : B.IsUpperTriangular) : IsSupportedAbove S (A * B) := by
  intro i j h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Matrix.mul_apply (M := A) (N := B) ▸ h)
  obtain ⟨p, hp, hi, hj⟩ := hA i k (left_ne_zero_of_mul hk)
  exact ⟨p, hp, hi, hj.trans (not_lt.1 fun hlt ↦ right_ne_zero_of_mul hk (hB hlt))⟩

private theorem IsSupportedAbove.mul_left {S : Set (m × m)} {A B : Matrix m m R}
    (hA : IsSupportedAbove S A) (hB : B.IsUpperTriangular) : IsSupportedAbove S (B * A) := by
  intro i j h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Matrix.mul_apply (M := B) (N := A) ▸ h)
  obtain ⟨p, hp, hi, hj⟩ := hA k j (right_ne_zero_of_mul hk)
  exact ⟨p, hp, (not_lt.1 fun hlt ↦ left_ne_zero_of_mul hk (hB hlt)).trans hi, hj⟩

variable (R) in
/-- The subgroup of the upper unitriangular matrices whose nonzero entries above the diagonal are
weakly above and to the right of a position in `S`. If `S` consists of positions above the diagonal
and is closed under moving up and to the right, these are the upper unitriangular matrices whose
entries above the diagonal vanish outside `S`. -/
def rootIdealGroup (S : Set (m × m)) : Subgroup (GL m R) where
  carrier := {g | g ∈ upperUnitriangularGroup m R ∧
    IsSupportedAbove S ((g : Matrix m m R) - 1)}
  one_mem' := ⟨one_mem _, by simp [IsSupportedAbove]⟩
  mul_mem' {g h} hg hh := by
    refine ⟨mul_mem hg.1 hh.1, ?_⟩
    have : ((g * h : GL m R) : Matrix m m R) - 1 =
        ((g : Matrix m m R) - 1) * (h : Matrix m m R) + ((h : Matrix m m R) - 1) := by
      rw [Units.val_mul]; noncomm_ring
    rw [this]
    exact (hg.2.mul_right (UpperUnitriangularGroup.mem_iff.1 hh.1).isUpperTriangular).add hh.2
  inv_mem' {g} hg := by
    refine ⟨inv_mem hg.1, ?_⟩
    have : ((g⁻¹ : GL m R) : Matrix m m R) - 1 =
        ((g : Matrix m m R) - 1) * (-((g⁻¹ : GL m R) : Matrix m m R)) := by
      rw [mul_neg, sub_mul, Units.mul_inv, one_mul, neg_sub]
    rw [this]
    exact hg.2.mul_right
      (UpperUnitriangularGroup.mem_iff.1 (inv_mem hg.1)).isUpperTriangular.neg

variable {S : Set (m × m)} {g : GL m R}

/-- An upper unitriangular matrix is in `rootIdealGroup R S` if each of its nonzero entries above
the diagonal is weakly above and to the right of a position in `S`. -/
theorem mem_rootIdealGroup_iff :
    g ∈ rootIdealGroup R S ↔ g ∈ upperUnitriangularGroup m R ∧
      ∀ i j, i < j → (g : Matrix m m R) i j ≠ 0 → ∃ p ∈ S, i ≤ p.1 ∧ p.2 ≤ j := by
  refine and_congr_right fun hg ↦ ⟨fun h i j hij hne ↦ h i j ?_, fun h i j hne ↦ ?_⟩
  · rwa [Matrix.sub_apply, one_apply_ne hij.ne, sub_zero]
  · have hg' := UpperUnitriangularGroup.mem_iff.1 hg
    obtain hij | rfl | hij := lt_trichotomy i j
    · exact h i j hij (by rwa [Matrix.sub_apply, one_apply_ne hij.ne, sub_zero] at hne)
    · exact absurd (by simp [hg'.apply_diag]) hne
    · exact absurd (by simp [hg'.isUpperTriangular hij, one_apply_ne hij.ne']) hne

/-- The elements of `rootIdealGroup R S` are upper unitriangular. -/
theorem rootIdealGroup_le_upperUnitriangularGroup :
    rootIdealGroup R S ≤ upperUnitriangularGroup m R := fun _ h ↦ h.1

/-- The empty set of roots gives the trivial group. -/
@[simp]
theorem rootIdealGroup_empty : rootIdealGroup R (∅ : Set (m × m)) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ Units.ext <| Matrix.ext fun i j ↦ ?_
  by_contra hne
  obtain ⟨p, hp, -⟩ := hg.2 i j (sub_ne_zero.2 hne)
  exact hp

/-- The set of all positive roots gives the whole upper unitriangular group. -/
theorem rootIdealGroup_setOf_lt :
    rootIdealGroup R {p : m × m | p.1 < p.2} = upperUnitriangularGroup m R :=
  le_antisymm rootIdealGroup_le_upperUnitriangularGroup fun _ hg ↦
    mem_rootIdealGroup_iff.2 ⟨hg, fun i j hij _ ↦ ⟨(i, j), hij, le_rfl, le_rfl⟩⟩

/-- The upper triangular group normalizes `rootIdealGroup R S`. -/
theorem upperTriangularGroup_le_normalizer_rootIdealGroup :
    upperTriangularGroup m R ≤ Subgroup.normalizer (rootIdealGroup R S : Set (GL m R)) := by
  have key (b g : GL m R) (hb : b ∈ upperTriangularGroup m R) (hg : g ∈ rootIdealGroup R S) :
      b * g * b⁻¹ ∈ rootIdealGroup R S := by
    refine ⟨(Subgroup.mem_normalizer_iff.1
      (UpperTriangularGroup.le_normalizer_upperUnitriangularGroup m R hb) g).1 hg.1, ?_⟩
    have : ((b * g * b⁻¹ : GL m R) : Matrix m m R) - 1 =
        (b : Matrix m m R) * ((g : Matrix m m R) - 1) * ((b⁻¹ : GL m R) : Matrix m m R) := by
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul]
    rw [this]
    exact (hg.2.mul_left (UpperTriangularGroup.mem_iff.1 hb)).mul_right
      (UpperTriangularGroup.mem_iff.1 (inv_mem hb))
  refine fun b hb ↦ Subgroup.mem_normalizer_iff.2 fun g ↦ ⟨key b g hb, fun h ↦ ?_⟩
  simpa [mul_assoc] using key b⁻¹ _ (inv_mem hb) h

section Step

variable {p : m × m}

/-- The root subgroup of a position in `S` is contained in `rootIdealGroup R S`. -/
theorem transvectionUnit_mem_rootIdealGroup (hlt : p.1 < p.2) (hp : p ∈ S) (c : R) :
    transvectionUnit hlt.ne c ∈ rootIdealGroup R S := by
  refine mem_rootIdealGroup_iff.2 ⟨?_, fun i j hij hne ↦ ⟨p, hp, ?_⟩⟩
  · rw [← UpperUnitriangularGroup.coe_transvection hlt c]
    exact (UpperUnitriangularGroup.transvection hlt c).property
  rw [coe_transvectionUnit_apply_of_ne _ hij.ne] at hne
  obtain ⟨rfl, rfl⟩ := of_not_not fun h ↦ hne (ite_eq_right h)
  exact ⟨le_rfl, le_rfl⟩

/-- Removing a minimal root `p` from an ideal `S` imposes the condition that the entry at `p`
vanishes. -/
theorem mem_rootIdealGroup_diff_singleton_iff (hlt : p.1 < p.2)
    (hS : ∀ q ∈ S, ∀ i j, i ≤ q.1 → q.2 ≤ j → (i, j) ∈ S)
    (hp : ∀ q ∈ S, p.1 ≤ q.1 → q.2 ≤ p.2 → q = p) :
    g ∈ rootIdealGroup R (S \ {p}) ↔
      g ∈ rootIdealGroup R S ∧ (g : Matrix m m R) p.1 p.2 = 0 := by
  simp only [mem_rootIdealGroup_iff]
  constructor
  · refine fun h ↦ ⟨⟨h.1, fun i j hij hne ↦ ?_⟩, ?_⟩
    · obtain ⟨q, hq, h1, h2⟩ := h.2 i j hij hne
      exact ⟨q, hq.1, h1, h2⟩
    · by_contra hne
      obtain ⟨q, hq, h1, h2⟩ := h.2 _ _ hlt hne
      exact hq.2 (hp q hq.1 h1 h2)
  · refine fun h ↦ ⟨h.1.1, fun i j hij hne ↦ ?_⟩
    obtain ⟨q, hq, h1, h2⟩ := h.1.2 i j hij hne
    refine ⟨(i, j), ⟨hS q hq i j h1 h2, fun hpij ↦ hne ?_⟩, le_rfl, le_rfl⟩
    rw [Set.mem_singleton_iff] at hpij
    subst hpij
    exact h.2

/-- Clearing the entry of `g` at a minimal root `p` of `S` by a transvection. -/
theorem transvectionUnit_inv_mul_mem_rootIdealGroup (hlt : p.1 < p.2) (hpS : p ∈ S)
    (hS : ∀ q ∈ S, ∀ i j, i ≤ q.1 → q.2 ≤ j → (i, j) ∈ S)
    (hp : ∀ q ∈ S, p.1 ≤ q.1 → q.2 ≤ p.2 → q = p) (hg : g ∈ rootIdealGroup R S) :
    (transvectionUnit hlt.ne ((g : Matrix m m R) p.1 p.2))⁻¹ * g ∈
      rootIdealGroup R (S \ {p}) := by
  obtain ⟨u, -, hu, h⟩ := UpperUnitriangularGroup.exists_eq_transvectionUnit_mul hlt hg.1
  have hu' : (transvectionUnit hlt.ne ((g : Matrix m m R) p.1 p.2))⁻¹ * g = u :=
    inv_mul_eq_iff_eq_mul.2 h
  refine (mem_rootIdealGroup_diff_singleton_iff hlt hS hp).2 ⟨?_, by rw [hu', hu]⟩
  exact mul_mem (inv_mem (transvectionUnit_mem_rootIdealGroup hlt hpS _)) hg

/-- For a minimal root `p` of an ideal `S`, the group `rootIdealGroup R S` is the product of the
root subgroup of `p` and `rootIdealGroup R (S \ {p})`. -/
theorem mem_rootIdealGroup_iff_exists_eq_transvectionUnit_mul (hlt : p.1 < p.2) (hpS : p ∈ S)
    (hS : ∀ q ∈ S, ∀ i j, i ≤ q.1 → q.2 ≤ j → (i, j) ∈ S)
    (hp : ∀ q ∈ S, p.1 ≤ q.1 → q.2 ≤ p.2 → q = p) :
    g ∈ rootIdealGroup R S ↔ ∃ c, ∃ v ∈ rootIdealGroup R (S \ {p}),
      g = transvectionUnit hlt.ne c * v := by
  refine ⟨fun hg ↦ ⟨_, _, transvectionUnit_inv_mul_mem_rootIdealGroup hlt hpS hS hp hg,
    (mul_inv_cancel_left _ _).symm⟩, ?_⟩
  rintro ⟨c, v, hv, rfl⟩
  exact mul_mem (transvectionUnit_mem_rootIdealGroup hlt hpS c)
    ((mem_rootIdealGroup_diff_singleton_iff hlt hS hp).1 hv).1

/-- Let `p` be a minimal root of an ideal `S`, and `b` upper triangular with diagonal `t`.
Conjugating `b` by the transvection `1 + c E_p` multiplies it on the right by
`1 + (1 - t₁⁻¹ t₂) c E_p`, up to an element of `rootIdealGroup R (S \ {p})`; here `t₁` and `t₂` are
the entries of `t` at the row and the column of `p`. -/
theorem exists_transvectionUnit_inv_mul_mul_eq (hlt : p.1 < p.2) (hpS : p ∈ S)
    (hS : ∀ q ∈ S, ∀ i j, i ≤ q.1 → q.2 ≤ j → (i, j) ∈ S)
    (hp : ∀ q ∈ S, p.1 ≤ q.1 → q.2 ≤ p.2 → q = p) (b : upperTriangularGroup m R) (c : R) :
    ∃ v ∈ rootIdealGroup R (S \ {p}),
      (transvectionUnit hlt.ne c)⁻¹ * (b : GL m R) * transvectionUnit hlt.ne c =
        b * transvectionUnit hlt.ne
          ((1 - ((UpperTriangularGroup.diag b p.1)⁻¹ * UpperTriangularGroup.diag b p.2 : Rˣ)) * c) *
          v := by
  set s := transvectionUnit (A := R) hlt.ne c
  set h : GL m R := (b : GL m R)⁻¹ * s⁻¹ * b * s
  have hs : s ∈ rootIdealGroup R S := transvectionUnit_mem_rootIdealGroup hlt hpS c
  have hh : h ∈ rootIdealGroup R S := by
    refine mul_mem ?_ hs
    simpa using (Subgroup.mem_normalizer_iff.1
      (upperTriangularGroup_le_normalizer_rootIdealGroup (S := S) (inv_mem b.property)) s⁻¹).1
        (inv_mem hs)
  have hentry : (h : Matrix m m R) p.1 p.2 =
      (1 - ((UpperTriangularGroup.diag b p.1)⁻¹ * UpperTriangularGroup.diag b p.2 : Rˣ)) * c := by
    have hb : (((b : GL m R)⁻¹ : GL m R) : Matrix m m R) p.1 p.1 =
        ((UpperTriangularGroup.diag b p.1)⁻¹ : Rˣ) := by
      have h := UpperTriangularGroup.diag_apply_val b⁻¹ p.1
      rwa [map_inv, Pi.inv_apply, Subgroup.coe_inv, eq_comm] at h
    have hconj : (((b : GL m R)⁻¹ * s⁻¹ * b : GL m R) : Matrix m m R) =
        1 + (((b : GL m R)⁻¹ : GL m R) : Matrix m m R) * single p.1 p.2 (-c) *
          ((b : GL m R) : Matrix m m R) := by
      simp only [s, transvectionUnit_inv, Units.val_mul, coe_transvectionUnit_eq_one_add_single,
        mul_add, add_mul, mul_one, Units.inv_mul]
    rw [coe_mul_transvectionUnit_apply, ite_eq_left rfl, hconj, Matrix.add_apply, Matrix.add_apply,
      mul_single_mul_apply, mul_single_mul_apply, hb, UpperTriangularGroup.isUpperTriangular b hlt,
      one_apply_ne hlt.ne, one_apply_eq, ← UpperTriangularGroup.diag_apply_val, Units.val_mul]
    ring
  refine ⟨_, transvectionUnit_inv_mul_mem_rootIdealGroup hlt hpS hS hp hh, ?_⟩
  rw [hentry, mul_assoc (b : GL m R), mul_inv_cancel_left]
  simp only [h, mul_assoc, mul_inv_cancel_left]

end Step

end TauCeti
