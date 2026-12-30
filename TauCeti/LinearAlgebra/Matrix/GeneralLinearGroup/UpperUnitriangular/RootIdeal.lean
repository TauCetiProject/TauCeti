/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Transvection

/-!
# Root subgroups of the upper unitriangular group attached to ideals of positive roots

The positive roots of `GL_m`, for a finite linear order `m`, are the pairs `(i, j)` with `i < j`. A
set `S` of positive roots is an *ideal* if with `(i, j)` it contains every `(i', j')` with `i' ≤ i`
and `j ≤ j'`. The upper unitriangular matrices whose entries above the diagonal vanish outside an
ideal `S` form a normal subgroup of the upper triangular group. If `p` is a minimal element of `S`,
removing it removes one root subgroup: `U_S = {1 + c E_p} U_{S \ {p}}`. This filtration of the upper
unitriangular group has one-dimensional steps, on each of which the diagonal matrices act through a
single root.

## Main definitions

* `TauCeti.rootIdealGroup`: the subgroup attached to a set of positions, which stands for the ideal
  that it generates.

## Main results

* `TauCeti.mem_rootIdealGroup_iff_forall_apply_eq_zero`: its elements, for an ideal `S`.
* `TauCeti.upperTriangularGroup_le_normalizer_rootIdealGroup`: it is normalized by the upper
  triangular group.
* `TauCeti.mem_rootIdealGroup_iff_exists_eq_transvectionUnit_mul`: splitting off one root
  subgroup.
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
def rootIdealGroup (S : Set (m × m)) : Subgroup (GL m R) :=
  agreeWithOneOn (fun i j ↦ j ≤ i ∨ ¬ ∃ p ∈ S, i ≤ p.1 ∧ p.2 ≤ j) R fun i k j h ↦ by
    by_contra! hn
    obtain ⟨⟨hik, p, hp, hi, hk⟩, hkj, -⟩ := hn
    exact h.elim (hik.trans hkj).not_ge fun h ↦ h ⟨p, hp, hi, hk.trans hkj.le⟩

variable {S : Set (m × m)} {g : GL m R}

/-- An upper unitriangular matrix is in `rootIdealGroup R S` if each of its nonzero entries above
the diagonal is weakly above and to the right of a position in `S`. -/
@[simp]
theorem mem_rootIdealGroup_iff :
    g ∈ rootIdealGroup R S ↔ g ∈ upperUnitriangularGroup m R ∧
      ∀ i j, i < j → (g : Matrix m m R) i j ≠ 0 → ∃ p ∈ S, i ≤ p.1 ∧ p.2 ≤ j := by
  rw [rootIdealGroup, mem_agreeWithOneOn, UpperUnitriangularGroup.mem_iff, isUpperUnitriangular_iff]
  refine ⟨fun h ↦ ⟨⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩, fun i j hij hne ↦ ?_⟩, ?_⟩
  · rw [h i j (.inl hji.le), one_apply_ne hji.ne']
  · rw [h i i (.inl le_rfl), one_apply_eq]
  · by_contra hn
    exact hne (by rw [h i j (.inr hn), one_apply_ne hij.ne])
  · rintro ⟨⟨hlow, hdiag⟩, h⟩ i j hij
    obtain hlt | rfl | hlt := lt_trichotomy i j
    · rw [one_apply_ne hlt.ne]
      exact by_contra fun hne ↦ hij.elim hlt.not_ge fun hn ↦ hn (h i j hlt hne)
    · rw [hdiag, one_apply_eq]
    · rw [hlow hlt, one_apply_ne hlt.ne']

private theorem mem_rootIdealGroup_iff_isSupportedAbove :
    g ∈ rootIdealGroup R S ↔ g ∈ upperUnitriangularGroup m R ∧
      IsSupportedAbove S ((g : Matrix m m R) - 1) := by
  refine mem_rootIdealGroup_iff.trans <| and_congr_right fun hg ↦
    ⟨fun h i j hne ↦ ?_, fun h i j hij hne ↦ h i j ?_⟩
  · have hg' := UpperUnitriangularGroup.mem_iff.1 hg
    obtain hij | rfl | hij := lt_trichotomy i j
    · exact h i j hij (by rwa [Matrix.sub_apply, one_apply_ne hij.ne, sub_zero] at hne)
    · exact absurd (by simp [hg'.apply_diag]) hne
    · exact absurd (by simp [hg'.isUpperTriangular hij, one_apply_ne hij.ne']) hne
  · rwa [Matrix.sub_apply, one_apply_ne hij.ne, sub_zero]

/-- If `S` is closed under moving up and to the right, the elements of `rootIdealGroup R S` are the
upper unitriangular matrices whose entries above the diagonal vanish outside `S`. -/
theorem mem_rootIdealGroup_iff_forall_apply_eq_zero
    (hS : ∀ q ∈ S, ∀ i j, i ≤ q.1 → q.2 ≤ j → (i, j) ∈ S) :
    g ∈ rootIdealGroup R S ↔ g ∈ upperUnitriangularGroup m R ∧
      ∀ i j, i < j → (i, j) ∉ S → (g : Matrix m m R) i j = 0 := by
  refine mem_rootIdealGroup_iff.trans <| and_congr_right fun _ ↦
    ⟨fun h i j hij hn ↦ by_contra fun hne ↦ ?_, fun h i j hij hne ↦
      ⟨(i, j), by_contra fun hn ↦ hne (h i j hij hn), le_rfl, le_rfl⟩⟩
  obtain ⟨p, hp, hi, hj⟩ := h i j hij hne
  exact hn (hS p hp i j hi hj)

/-- The elements of `rootIdealGroup R S` are upper unitriangular. -/
theorem rootIdealGroup_le_upperUnitriangularGroup :
    rootIdealGroup R S ≤ upperUnitriangularGroup m R := fun _ h ↦
  (mem_rootIdealGroup_iff.1 h).1

/-- A larger set of positions gives a larger group. -/
theorem rootIdealGroup_mono {S T : Set (m × m)} (h : S ⊆ T) :
    rootIdealGroup R S ≤ rootIdealGroup R T := fun _ hg ↦
  have hg := mem_rootIdealGroup_iff.1 hg
  mem_rootIdealGroup_iff.2 ⟨hg.1, fun i j hij hne ↦
    (hg.2 i j hij hne).imp fun _ hq ↦ ⟨h hq.1, hq.2⟩⟩

/-- The empty set of roots gives the trivial group. -/
@[simp]
theorem rootIdealGroup_empty : rootIdealGroup R (∅ : Set (m × m)) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ Units.ext <| Matrix.ext fun i j ↦ ?_
  by_contra hne
  obtain ⟨p, hp, -⟩ := (mem_rootIdealGroup_iff_isSupportedAbove.1 hg).2 i j (sub_ne_zero.2 hne)
  exact hp

/-- The set of all positive roots gives the whole upper unitriangular group. -/
@[simp]
theorem rootIdealGroup_setOf_lt :
    rootIdealGroup R {p : m × m | p.1 < p.2} = upperUnitriangularGroup m R :=
  le_antisymm rootIdealGroup_le_upperUnitriangularGroup fun _ hg ↦
    mem_rootIdealGroup_iff.2 ⟨hg, fun i j hij _ ↦ ⟨(i, j), hij, le_rfl, le_rfl⟩⟩

variable {p : m × m}

/-- The root subgroup of a position in `S` is contained in `rootIdealGroup R S`. -/
theorem transvectionUnit_mem_rootIdealGroup (hlt : p.1 < p.2) (hp : p ∈ S) (c : R) :
    transvectionUnit hlt.ne c ∈ rootIdealGroup R S := by
  refine mem_rootIdealGroup_iff.2
    ⟨transvectionUnit_mem_upperUnitriangularGroup hlt c, fun i j hij hne ↦ ⟨p, hp, ?_⟩⟩
  rw [coe_transvectionUnit_apply_of_ne _ hij.ne] at hne
  obtain ⟨rfl, rfl⟩ := of_not_not fun h ↦ hne (ite_eq_right h)
  exact ⟨le_rfl, le_rfl⟩

/-- An element of `rootIdealGroup R (S \ {p})` has entry zero at `p`, if `p` is minimal in `S`. -/
theorem apply_eq_zero_of_mem_rootIdealGroup_sdiff_singleton (hlt : p.1 < p.2)
    (hp : ∀ q ∈ S, p.1 ≤ q.1 → q.2 ≤ p.2 → q = p) (hg : g ∈ rootIdealGroup R (S \ {p})) :
    (g : Matrix m m R) p.1 p.2 = 0 := by
  by_contra hne
  obtain ⟨q, hq, h1, h2⟩ := (mem_rootIdealGroup_iff.1 hg).2 _ _ hlt hne
  exact hq.2 (hp q hq.1 h1 h2)

/-- If `S` is an ideal, an element of `rootIdealGroup R S` with entry zero at `p` is in
`rootIdealGroup R (S \ {p})`. -/
theorem mem_rootIdealGroup_sdiff_singleton_of_apply_eq_zero
    (hS : ∀ q ∈ S, ∀ i j, i ≤ q.1 → q.2 ≤ j → (i, j) ∈ S) (hg : g ∈ rootIdealGroup R S)
    (h : (g : Matrix m m R) p.1 p.2 = 0) : g ∈ rootIdealGroup R (S \ {p}) := by
  rw [mem_rootIdealGroup_iff] at hg ⊢
  refine ⟨hg.1, fun i j hij hne ↦ ?_⟩
  obtain ⟨q, hq, h1, h2⟩ := hg.2 i j hij hne
  refine ⟨(i, j), ⟨hS q hq i j h1 h2, ?_⟩, le_rfl, le_rfl⟩
  rintro rfl
  exact hne h

/-- Removing a minimal root `p` from an ideal `S` imposes the condition that the entry at `p`
vanishes. -/
theorem mem_rootIdealGroup_sdiff_singleton_iff (hlt : p.1 < p.2)
    (hS : ∀ q ∈ S, ∀ i j, i ≤ q.1 → q.2 ≤ j → (i, j) ∈ S)
    (hp : ∀ q ∈ S, p.1 ≤ q.1 → q.2 ≤ p.2 → q = p) :
    g ∈ rootIdealGroup R (S \ {p}) ↔
      g ∈ rootIdealGroup R S ∧ (g : Matrix m m R) p.1 p.2 = 0 :=
  ⟨fun h ↦ ⟨rootIdealGroup_mono Set.sdiff_subset h,
    apply_eq_zero_of_mem_rootIdealGroup_sdiff_singleton hlt hp h⟩,
    fun h ↦ mem_rootIdealGroup_sdiff_singleton_of_apply_eq_zero hS h.1 h.2⟩

/-- Clearing the entry of `g` at a position `p` above the diagonal by a transvection. -/
theorem transvectionUnit_inv_mul_mem_rootIdealGroup_sdiff_singleton (hlt : p.1 < p.2)
    (hS : ∀ q ∈ S, ∀ i j, i ≤ q.1 → q.2 ≤ j → (i, j) ∈ S) (hg : g ∈ rootIdealGroup R S) :
    (transvectionUnit hlt.ne ((g : Matrix m m R) p.1 p.2))⁻¹ * g ∈
      rootIdealGroup R (S \ {p}) := by
  obtain ⟨u, -, hu, h⟩ := UpperUnitriangularGroup.exists_eq_transvectionUnit_mul hlt
    (rootIdealGroup_le_upperUnitriangularGroup hg)
  have hu' : (transvectionUnit hlt.ne ((g : Matrix m m R) p.1 p.2))⁻¹ * g = u :=
    inv_mul_eq_iff_eq_mul.2 h
  refine mem_rootIdealGroup_sdiff_singleton_of_apply_eq_zero hS (mul_mem (inv_mem ?_) hg)
    (by rw [hu', hu])
  by_cases h0 : (g : Matrix m m R) p.1 p.2 = 0
  · rw [h0, transvectionUnit_zero]
    exact one_mem _
  · obtain ⟨q, hq, h1, h2⟩ := (mem_rootIdealGroup_iff.1 hg).2 _ _ hlt h0
    exact transvectionUnit_mem_rootIdealGroup hlt (hS q hq _ _ h1 h2) _

/-- For a root `p` in an ideal `S`, each element of `rootIdealGroup R S` is the product of an
element of the root subgroup of `p` and one of `rootIdealGroup R (S \ {p})`. -/
theorem mem_rootIdealGroup_iff_exists_eq_transvectionUnit_mul (hlt : p.1 < p.2) (hpS : p ∈ S)
    (hS : ∀ q ∈ S, ∀ i j, i ≤ q.1 → q.2 ≤ j → (i, j) ∈ S) :
    g ∈ rootIdealGroup R S ↔ ∃ c, ∃ v ∈ rootIdealGroup R (S \ {p}),
      g = transvectionUnit hlt.ne c * v := by
  refine ⟨fun hg ↦ ⟨_, _, transvectionUnit_inv_mul_mem_rootIdealGroup_sdiff_singleton hlt hS hg,
    (mul_inv_cancel_left _ _).symm⟩, ?_⟩
  rintro ⟨c, v, hv, rfl⟩
  exact mul_mem (transvectionUnit_mem_rootIdealGroup hlt hpS c)
    (rootIdealGroup_mono Set.sdiff_subset hv)

/-- The upper triangular group normalizes `rootIdealGroup R S`. -/
theorem upperTriangularGroup_le_normalizer_rootIdealGroup :
    upperTriangularGroup m R ≤ Subgroup.normalizer (rootIdealGroup R S : Set (GL m R)) := by
  refine Subgroup.le_normalizer_iff.2 fun b hb g hg ↦ ?_
  replace hg := mem_rootIdealGroup_iff_isSupportedAbove.1 hg
  refine mem_rootIdealGroup_iff_isSupportedAbove.2 ⟨Subgroup.le_normalizer_iff.1
    (UpperTriangularGroup.le_normalizer_upperUnitriangularGroup m R) b hb g hg.1, ?_⟩
  have : ((b * g * b⁻¹ : GL m R) : Matrix m m R) - 1 =
      (b : Matrix m m R) * ((g : Matrix m m R) - 1) * ((b⁻¹ : GL m R) : Matrix m m R) := by
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul]
  rw [this]
  exact (hg.2.mul_left (UpperTriangularGroup.mem_iff.1 hb)).mul_right
    (UpperTriangularGroup.mem_iff.1 (inv_mem hb))

/-- Let `p` be a root in an ideal `S`, and `b` upper triangular with diagonal `t`.
Conjugating `b` by the transvection `1 + c E_p` multiplies it on the right by
`1 + (1 - t₁⁻¹ t₂) c E_p`, up to an element of `rootIdealGroup R (S \ {p})`; here `t₁` and `t₂` are
the entries of `t` at the row and the column of `p`. -/
theorem exists_transvectionUnit_inv_mul_mul_eq (hlt : p.1 < p.2) (hpS : p ∈ S)
    (hS : ∀ q ∈ S, ∀ i j, i ≤ q.1 → q.2 ≤ j → (i, j) ∈ S)
    (b : upperTriangularGroup m R) (c : R) :
    ∃ v ∈ rootIdealGroup R (S \ {p}),
      (transvectionUnit hlt.ne c)⁻¹ * (b : GL m R) * transvectionUnit hlt.ne c =
        b * transvectionUnit hlt.ne
          ((1 - ((UpperTriangularGroup.diag b p.1)⁻¹ * UpperTriangularGroup.diag b p.2 : Rˣ)) * c) *
          v := by
  set s := transvectionUnit (A := R) hlt.ne c
  set h : GL m R := (b : GL m R)⁻¹ * s⁻¹ * b * s
  have hs : s ∈ rootIdealGroup R S := transvectionUnit_mem_rootIdealGroup hlt hpS c
  have hs' : (b : GL m R)⁻¹ * s⁻¹ * b ∈ rootIdealGroup R S := (Subgroup.mem_normalizer_iff''.1
    (upperTriangularGroup_le_normalizer_rootIdealGroup b.property) s⁻¹).1 (inv_mem hs)
  have hentry : (h : Matrix m m R) p.1 p.2 =
      (1 - ((UpperTriangularGroup.diag b p.1)⁻¹ * UpperTriangularGroup.diag b p.2 : Rˣ)) * c := by
    rw [coe_mul_transvectionUnit_apply, ite_eq_left rfl,
      (UpperUnitriangularGroup.mem_iff.1
        (rootIdealGroup_le_upperUnitriangularGroup hs')).apply_diag, transvectionUnit_inv,
      UpperTriangularGroup.coe_inv_mul_transvectionUnit_mul_apply_same, Units.val_mul]
    ring
  refine ⟨_, transvectionUnit_inv_mul_mem_rootIdealGroup_sdiff_singleton hlt hS
    (mul_mem hs' hs), ?_⟩
  rw [hentry, mul_assoc (b : GL m R), mul_inv_cancel_left]
  simp only [mul_assoc, mul_inv_cancel_left]

end TauCeti
