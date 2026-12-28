/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.EuclideanDomain.Field
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootGeneration
public import TauCeti.RingTheory.StableRange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.EntriesAndInv
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.SumRootGeneration

/-!
# Symplectic generation over a Euclidean domain or in stable range one

Over a Euclidean domain, and over a commutative ring of Bass stable range at most `1`, for instance
a local or semilocal ring, a subgroup containing every standard root subgroup is the full symplectic
group. Over a Euclidean domain and for positive genus, it suffices to have
the adjacent differences in both directions and both long-root families at one coordinate.

Paired row additions reduce the columns in any order. The alternating form forces the rows paired
with fixed columns to remain fixed. The only step which depends on the ring is to make a pivot a
unit. Over a Euclidean domain, the pivot of minimal Euclidean size divides every entry outside the
fixed coordinates, hence is a unit. In stable range one, adding a linear combination of the other
free rows to the pivot row makes the pivot a unit.

## References

* Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, §6.1.1, Theorem 6.1,
  for elementary symplectic generation over the integers.
-/

public section

open Matrix

namespace TauCeti.GLSymplecticFin

variable {m : ℕ} {R : Type*}

private abbrev ind (m : ℕ) := Fin (m + m)

section Operations

variable [CommRing R]

private abbrev mat (g : GLSymplecticFin m R) := g.val.val

/-- The set `S` is closed under each row addition with a compensating paired addition.
For paired source and target indices a single long root suffices. -/
private def CanAdd (S : Set (GLSymplecticFin m R)) : Prop :=
  ∀ ⦃i j : ind m⦄, i ≠ j → ∀ c : R, ∃ g : GLSymplecticFin m R,
    Set.MapsTo (g * ·) S S ∧ ∃ d : R,
    (i = finAddFlip j → d = 0) ∧
      mat g = 1 + Matrix.single i j c + Matrix.single (finAddFlip j) (finAddFlip i) d

private theorem mat_sum_root {g : GLSymplecticFin m R} {i j k l : ind m}
    {hij : i ≠ j} {hkl : k ≠ l} {c : R}
    (hg : g.val = transvectionUnit hij c * transvectionUnit hkl c)
    (hk : k = finAddFlip j) (hl : l = finAddFlip i) :
    mat g = 1 + Matrix.single i j c + Matrix.single (finAddFlip j) (finAddFlip i) c := by
  have hjk : j ≠ k := by rw [hk]; exact (finAddFlip_ne_self j).symm
  rw [mat, hg, Units.val_mul, coe_transvectionUnit_eq_one_add_single,
    coe_transvectionUnit_eq_one_add_single, Matrix.one_add_single_mul_one_add_single_of_ne hjk,
    hk, hl]

private theorem canAdd_of_roots (H : Subgroup (GLSymplecticFin m R)) (g : GLSymplecticFin m R)
    (hd : ∀ {i j : Fin m} (h : i ≠ j) (c : R), differenceShortRootUnit h c ∈ H)
    (hu : ∀ (i : Fin m) (c : R), positiveLongRootTransvectionUnit i c ∈ H)
    (hl : ∀ (i : Fin m) (c : R), negativeLongRootTransvectionUnit i c ∈ H) :
    CanAdd (MulAction.orbit H g) := by
  -- The subgroup acts on the ambient group by left multiplication.
  have act {u : GLSymplecticFin m R} (hu : u ∈ H) :
      Set.MapsTo (u * ·) (MulAction.orbit H g) (MulAction.orbit H g) :=
    MulAction.mapsTo_smul_orbit (⟨u, hu⟩ : H) g
  intro i j h c
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
  · have hij : i ≠ j := fun e ↦ h (by rw [e])
    refine ⟨_, act (hd hij c), -c, ?_, ?_⟩
    · rw [finSumFinEquiv_apply_left j, finAddFlip_apply_castAdd]
      exact fun he ↦ (Fin.finSumFinEquiv_inl_ne_inr i j he).elim
    rw [mat, coe_differenceShortRootUnit_eq_one_add_single_sub_single,
      sub_eq_add_neg, Matrix.single_neg]
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finAddFlip_apply_castAdd]
  · by_cases hij : i = j
    · subst j
      refine ⟨_, act (hu i c), 0, fun _ ↦ rfl, ?_⟩
      simp only [mat, coe_positiveLongRootTransvectionUnit,
        coe_transvectionUnit_eq_one_add_single, Matrix.single_zero, add_zero]
    refine ⟨_, act (positiveSumShortRootUnit_mem_of_difference_long H hij c
      (hd hij 1) (hu j c) (hu i c)), c, ?_, ?_⟩
    · rw [finSumFinEquiv_apply_right j, finAddFlip_apply_natAdd]
      exact fun he ↦ (differenceShortRoot_first_indices_ne hij he).elim
    apply mat_sum_root (coe_positiveSumShortRootUnit hij c) <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        finAddFlip_apply_castAdd, finAddFlip_apply_natAdd]
  · by_cases hij : i = j
    · subst j
      refine ⟨_, act (hl i c), 0, fun _ ↦ rfl, ?_⟩
      simp only [mat, coe_negativeLongRootTransvectionUnit,
        coe_transvectionUnit_eq_one_add_single, Matrix.single_zero, add_zero]
    refine ⟨_, act (negativeSumShortRootUnit_mem_of_difference_long H hij c
      (hd hij 1) (hl i (-c)) (hl j (-c))), c, ?_, ?_⟩
    · rw [finSumFinEquiv_apply_left j, finAddFlip_apply_castAdd]
      exact fun he ↦ (differenceShortRoot_second_indices_ne (Ne.symm hij) he).elim
    apply mat_sum_root (coe_negativeSumShortRootUnit hij c) <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        finAddFlip_apply_castAdd, finAddFlip_apply_natAdd]
  · have hji : j ≠ i := fun e ↦ h (by rw [e])
    refine ⟨_, act (hd hji (-c)), -c, ?_, ?_⟩
    · rw [finSumFinEquiv_apply_right j, finAddFlip_apply_natAdd]
      exact fun he ↦ (Fin.finSumFinEquiv_inr_ne_inl i j he).elim
    rw [mat, coe_differenceShortRootUnit_eq_one_add_single_sub_single,
      sub_eq_add_neg, Matrix.single_neg, neg_neg, add_right_comm]
    simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finAddFlip_apply_natAdd]

variable {S : Set (GLSymplecticFin m R)} {s : Set (Fin (m + m))} {A : GLSymplecticFin m R}

/-- At each stage `S` will be a left orbit, but the reduction only needs that
it is nonempty and closed under the allowed operations. -/
private def Reduced (S : Set (GLSymplecticFin m R)) (s : Set (ind m))
    (A : GLSymplecticFin m R) : Prop :=
  A ∈ S ∧ A.val ∈ columnRowFixingSubgroup R s ∅

private theorem fixed_row (hA : A.val ∈ columnRowFixingSubgroup R s ∅)
    {i : ind m} (hi : finAddFlip i ∈ s) (j : ind m) :
    mat A i j = (1 : Matrix (ind m) (ind m) R) i j := by
  have hc := (mem_columnRowFixingSubgroup_iff.mp hA).1 (finAddFlip i) hi
  have h := row_finAddFlip_eq_of_column_eq (g := A) hc j
  rwa [finAddFlip_finAddFlip] at h

private theorem not_mem_of_ne_zero (hA : A.val ∈ columnRowFixingSubgroup R s ∅)
    {p i : ind m} (hi : i ≠ p) (h : mat A i p ≠ 0) : p ∉ s := by
  intro hp
  exact h (((mem_columnRowFixingSubgroup_iff.mp hA).1 p hp i).trans (Matrix.one_apply_ne hi))

private theorem available (hA : A.val ∈ columnRowFixingSubgroup R s ∅) {p i : ind m}
    (hi : i ≠ p) (h : mat A i p ≠ 0) : finAddFlip i ∉ s := by
  intro hm
  exact h ((fixed_row hA hm p).trans (by rw [Matrix.one_apply_ne hi]))

/-- Add a multiple of row `j` to row `i` and compensate in the paired row, by a multiple of the row
paired with `i`. The two excluded coordinates ensure that previously cleared columns stay fixed. -/
private theorem add_row (hops : CanAdd S) (hA : Reduced S s A)
    {i j : ind m} (hij : i ≠ j) (hj : j ∉ s) (hi : finAddFlip i ∉ s) (c : R) :
    ∃ B, Reduced S s B ∧ (∀ p, mat B i p = mat A i p + c * mat A j p) ∧
      (∀ r, r ≠ i → r ≠ finAddFlip j → ∀ p, mat B r p = mat A r p) ∧
      ∀ r, r ≠ i → ∀ p, mat A (finAddFlip i) p ∣ mat B r p - mat A r p := by
  obtain ⟨u, hu, d, hd, hm⟩ := hops hij c
  have he (r q : ind m) : mat (u * A) r q = mat A r q +
      (if r = i then c * mat A j q else 0) +
      (if r = finAddFlip j then d * mat A (finAddFlip i) q else 0) := by
    unfold mat at hm ⊢
    rw [Subgroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, hm]
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.single_mul_apply]
  refine ⟨u * A, ⟨hu hA.1, ?_⟩, ?_, ?_, ?_⟩
  · refine mem_columnRowFixingSubgroup_iff.mpr ⟨?_, by simp⟩
    intro q hq r
    have hjq : j ≠ q := by rintro rfl; exact hj hq
    have hiq : finAddFlip i ≠ q := by rintro rfl; exact hi hq
    -- The fixing subgroup uses GL coercions. Restate both sides in the entry
    -- notation of the row operation, so the update rewrites directly.
    have hq' : ∀ t, mat A t q = (1 : Matrix (ind m) (ind m) R) t q :=
      (mem_columnRowFixingSubgroup_iff.mp hA.2).1 q hq
    change mat (u * A) r q = _
    simp [he, hq', Matrix.one_apply, hjq, hiq]
  · intro p
    rw [he, ite_eq_left rfl]
    by_cases h : i = finAddFlip j
    · rw [hd h, zero_mul, ite_self, add_zero]
    simp [h]
  · intro r hr hr' p
    simp [he, hr, hr']
  · intro r hr p
    rw [he, ite_eq_right hr, add_zero, add_sub_cancel_left]
    split_ifs
    exacts [dvd_mul_left _ _, dvd_zero _]

/-- Adding a multiple of a row to its partner leaves every other row unchanged. -/
private theorem add_paired_row (hops : CanAdd S) (hA : Reduced S s A)
    {p : ind m} (hp : p ∉ s) (c : R) :
    ∃ B, Reduced S s B ∧ (∀ q, mat B (finAddFlip p) q = mat A (finAddFlip p) q + c * mat A p q) ∧
      ∀ r, r ≠ finAddFlip p → ∀ q, mat B r q = mat A r q := by
  have hm : finAddFlip (finAddFlip p) ∉ s := by rwa [finAddFlip_finAddFlip]
  obtain ⟨B, hB, he, hf, _⟩ := add_row hops hA (finAddFlip_ne_self p) hp hm c
  exact ⟨B, hB, he, fun r hr ↦ hf r hr hr⟩

private theorem free_pivot (hA : A.val ∈ columnRowFixingSubgroup R s ∅)
    {p : ind m} (ha : mat A p p ≠ 1) :
    p ∉ s ∧ finAddFlip p ∉ s := by
  constructor
  · intro h
    have hp := (mem_columnRowFixingSubgroup_iff.mp hA).1 p h p
    exact ha (hp.trans (Matrix.one_apply_eq _))
  · intro h
    exact ha ((fixed_row hA h p).trans (Matrix.one_apply_eq _))

private theorem pivot_exists [Nontrivial R] (hops : CanAdd S) (hA : Reduced S s A) (p : ind m) :
    ∃ B, Reduced S s B ∧ mat B p p ≠ 0 := by
  by_cases ha : mat A p p = 0
  · obtain ⟨hp, hm⟩ := free_pivot hA.2 (p := p) (by rw [ha]; exact zero_ne_one)
    have hn : ∃ i ∉ s, mat A i p ≠ 0 := by
      by_contra! h
      have hd := dvd_one_of_dvd_column (a := 0) hA.2 hp
        (fun i hi ↦ zero_dvd_iff.mpr (h i hi))
      exact zero_ne_one (zero_dvd_iff.mp hd).symm
    obtain ⟨i, hi, hn⟩ := hn
    have hip : i ≠ p := by rintro rfl; exact hn ha
    obtain ⟨B, hB, he, _⟩ := add_row hops hA hip.symm hi hm 1
    refine ⟨B, hB, ?_⟩
    rwa [he, ha, zero_add, one_mul]
  exact ⟨A, hA, ha⟩

/-- A pivot which is a unit can be made one, through its paired entry. -/
private theorem exists_pivot_eq_one (hops : CanAdd S) (hA : Reduced S s A) {p : ind m}
    (hu : mat A p p ∣ 1) : ∃ B, Reduced S s B ∧ mat B p p = 1 := by
  by_cases h : mat A p p = 1
  · exact ⟨A, hA, h⟩
  obtain ⟨a, ha⟩ := hu
  obtain ⟨hp, hm⟩ := free_pivot hA.2 h
  -- First make the paired entry one using the inverse of the pivot.
  obtain ⟨C, hC, hc, he⟩ := add_paired_row hops hA hp
    ((1 - mat A (finAddFlip p) p) * a)
  have hone : mat C (finAddFlip p) p = 1 := by
    calc
      _ = mat A (finAddFlip p) p + (1 - mat A (finAddFlip p) p) * (mat A p p * a) := by
        rw [hc]
        ring
      _ = 1 := by rw [← ha]; ring
  obtain ⟨D, hD, hd, _⟩ := add_row hops hC (finAddFlip_ne_self p).symm hm hm (1 - mat A p p)
  refine ⟨D, hD, ?_⟩
  rw [hd, he p (finAddFlip_ne_self p).symm, hone]
  ring

/-- The allowed operations can make every pivot a unit. This is the only step of the reduction
which depends on the ring. -/
private def HasUnitPivots (S : Set (GLSymplecticFin m R)) : Prop :=
  ∀ ⦃s : Set (ind m)⦄ ⦃A : GLSymplecticFin m R⦄, Reduced S s A → ∀ p : ind m,
    ∃ B, Reduced S s B ∧ mat B p p ∣ 1

/-- Clear all specified entries except the pivot and its partner. Compensating
for a row addition can change the partner, so clear that one last. -/
private theorem clear_rows (hops : CanAdd S) (hpiv : HasUnitPivots S)
    (hA : Reduced S s A)
    (p : ind m) (F : Finset (ind m)) :
    ∃ B, Reduced S s B ∧ mat B p p = 1 ∧
      ∀ i ∈ F, i ≠ p → i ≠ finAddFlip p → mat B i p = 0 := by
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨B, hB, hb⟩ := hpiv hA p
    obtain ⟨B, hB, hb⟩ := exists_pivot_eq_one hops hB hb
    exact ⟨B, hB, hb, by simp⟩
  | @insert i F hi ih =>
    obtain ⟨B, hB, hb, hz⟩ := ih
    by_cases h : i ≠ p ∧ i ≠ finAddFlip p ∧ mat B i p ≠ 0
    · obtain ⟨hip, _, hn⟩ := h
      have hp := not_mem_of_ne_zero hB.2 hip hn
      have hmi := available hB.2 hip hn
      obtain ⟨C, hC, hc, he, _⟩ := add_row hops hB hip hp hmi (-(mat B i p))
      refine ⟨C, hC, (he p hip.symm (finAddFlip_ne_self p).symm p).trans hb, ?_⟩
      intro j hj hjp hjm
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hc, hb, mul_one, add_neg_cancel]
      have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
      exact (he j hji hjm p).trans (hz j hj hjp hjm)
    refine ⟨B, hB, hb, ?_⟩
    intro j hj hjp hjm
    rcases Finset.mem_insert.mp hj with rfl | hj
    · by_contra hn
      exact h ⟨hjp, hjm, hn⟩
    exact hz j hj hjp hjm

private theorem clear_column (hops : CanAdd S) (hpiv : HasUnitPivots S)
    (hA : Reduced S s A) (p : ind m) :
    ∃ B, Reduced S (insert p s) B := by
  by_cases hp : p ∈ s
  · rw [Set.insert_eq_of_mem hp]
    exact ⟨A, hA⟩
  obtain ⟨B, hB, hb, hz⟩ := clear_rows hops hpiv hA p Finset.univ
  obtain ⟨C, hC, hc, he⟩ := add_paired_row hops hB hp (-(mat B (finAddFlip p) p))
  refine ⟨C, hC.1, mem_columnRowFixingSubgroup_iff.mpr ⟨?_, by simp⟩⟩
  intro i hi j
  -- Express the GL entry from the subgroup criterion in the notation of the row formulas.
  change mat C j i = _
  rcases Set.mem_insert_iff.mp hi with rfl | hi
  · by_cases hj : j = i
    · rw [hj, he _ (finAddFlip_ne_self _).symm, hb, Matrix.one_apply_eq]
    rw [Matrix.one_apply_ne hj]
    by_cases hm : j = finAddFlip i
    · rw [hm, hc, hb, mul_one, add_neg_cancel]
    rw [he _ hm, hz _ (Finset.mem_univ _) hj hm]
  exact (mem_columnRowFixingSubgroup_iff.mp hC.2).1 i hi j

private theorem one_mem_of_canAdd (hops : CanAdd S) (hpiv : HasUnitPivots S)
    (hS : S.Nonempty) : 1 ∈ S := by
  have reduce (F : Finset (ind m)) : ∃ B, Reduced S (F : Set (ind m)) B := by
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨g, hg⟩ := hS
      exact ⟨g, hg, by simp⟩
    | @insert p F _ ih =>
      obtain ⟨A, hA⟩ := ih
      rw [Finset.coe_insert]
      exact clear_column hops hpiv hA p
  obtain ⟨A, hA, hs⟩ := reduce Finset.univ
  rw [Finset.coe_univ, columnRowFixingSubgroup_univ_left, Subgroup.mem_bot] at hs
  have he : A = 1 := Subtype.ext (hs.trans (Subgroup.coe_one _).symm)
  exact he ▸ hA

private theorem eq_top_of_root_subgroups_of_hasUnitPivots
    (hpiv : ∀ S : Set (GLSymplecticFin m R), CanAdd S → HasUnitPivots S)
    (H : Subgroup (GLSymplecticFin m R))
    (hroot : ∀ (root : RootSubgroupIndex m) (c : Multiplicative R), root.hom c ∈ H) :
    H = ⊤ := by
  apply top_unique
  intro g _
  suffices 1 ∈ MulAction.orbit H g by
    simpa only [orbit_subgroup_eq_rightCoset, mem_rightCoset_iff, SetLike.mem_coe,
      one_mul, H.inv_mem_iff] using this
  have hops : CanAdd (MulAction.orbit H g) := canAdd_of_roots H g ?_ ?_ ?_
  · exact one_mem_of_canAdd hops (hpiv _ hops) (MulAction.nonempty_orbit g)
  · intro i j hij c
    simpa only [RootSubgroupIndex.hom_difference, differenceShortRootHom_apply,
      toAdd_ofAdd] using hroot (.difference i j hij) (Multiplicative.ofAdd c)
  · intro i c
    simpa only [RootSubgroupIndex.hom_positiveLong, positiveLongRootTransvectionHom_apply,
      toAdd_ofAdd] using hroot (.positiveLong i) (Multiplicative.ofAdd c)
  · intro i c
    simpa only [RootSubgroupIndex.hom_negativeLong, negativeLongRootTransvectionHom_apply,
      toAdd_ofAdd] using hroot (.negativeLong i) (Multiplicative.ofAdd c)

end Operations

section Euclidean

variable [EuclideanDomain R]
variable {S : Set (GLSymplecticFin m R)} {s : Set (Fin (m + m))} {A : GLSymplecticFin m R}

private theorem least_pivot (hops : CanAdd S) (hA : Reduced S s A) (p : ind m) :
    ∃ B, Reduced S s B ∧ mat B p p ≠ 0 ∧
      ∀ C, Reduced S s C → mat C p p ≠ 0 → ¬EuclideanDomain.r (mat C p p) (mat B p p) := by
  let candidates := {C | Reduced S s C ∧ mat C p p ≠ 0}
  have hw := InvImage.wf (fun C : GLSymplecticFin m R ↦ mat C p p) EuclideanDomain.r_wellFounded
  obtain ⟨B, hB, hmin⟩ := hw.has_min candidates (pivot_exists hops hA p)
  exact ⟨B, hB.1, hB.2, fun C hC hc ↦ hmin C ⟨hC, hc⟩⟩

/-- A nonzero pivot minimal for the Euclidean relation among the allowed reductions divides one. -/
private theorem pivot_dvd_one_of_minimal (hops : CanAdd S) (hA : Reduced S s A)
    {p : ind m} (ha : mat A p p ≠ 0)
    (hmin : ∀ C, Reduced S s C → mat C p p ≠ 0 → ¬EuclideanDomain.r (mat C p p) (mat A p p)) :
    mat A p p ∣ 1 := by
  by_cases hu : mat A p p = 1
  · rw [hu]
  obtain ⟨hp, hm⟩ := free_pivot hA.2 hu
  apply dvd_one_of_dvd_column hA.2 hp
  intro i hsi
  -- Restate the underlying general-linear entry in the notation for symplectic matrices.
  change mat A p p ∣ mat A i p
  by_contra hd
  have hi : mat A i p ≠ 0 := fun h ↦ hd (h ▸ dvd_zero _)
  have hip : i ≠ p := by rintro rfl; exact hd (dvd_refl _)
  -- Subtract one extra pivot in the division step. Adding this row to the pivot row
  -- then puts the remainder directly in the pivot position.
  obtain ⟨B, hB, hbi, he, _⟩ := add_row hops hA hip hp (available hA.2 hip hi)
    (-(mat A i p / mat A p p + 1))
  obtain ⟨C, hC, hcp, _⟩ := add_row hops hB hip.symm hsi hm 1
  have hr : mat C p p = mat A i p % mat A p p := by
    rw [hcp, he p hip.symm (finAddFlip_ne_self p).symm, hbi, EuclideanDomain.mod_eq_sub_mul_div]
    ring
  have hn : mat C p p ≠ 0 := by
    rw [hr]
    exact mt EuclideanDomain.mod_eq_zero.mp hd
  exact hmin C hC hn (hr.symm ▸ EuclideanDomain.mod_lt _ ha)

private theorem exists_pivot_dvd_one (hops : CanAdd S) (hA : Reduced S s A) (p : ind m) :
    ∃ B, Reduced S s B ∧ mat B p p ∣ 1 := by
  obtain ⟨B, hB, hb, hmin⟩ := least_pivot hops hA p
  exact ⟨B, hB, pivot_dvd_one_of_minimal hops hB hb hmin⟩

end Euclidean

section StableRange

variable [CommRing R]
variable {S : Set (GLSymplecticFin m R)} {s : Set (Fin (m + m))} {A : GLSymplecticFin m R}

/-- Add a linear combination of the other free rows to the pivot row. The compensating terms are
multiples of the entry paired with the pivot, so the paired row is added last to absorb them. -/
private theorem add_rows (hops : CanAdd S) (hA : Reduced S s A) {p : ind m}
    (hm : finAddFlip p ∉ s) {z : ind m → R} (hz : ∀ i ∈ s, z i = 0) :
    ∃ B, Reduced S s B ∧ mat B p p = mat A p p + ∑ i ∈ Finset.univ.erase p, z i * mat A i p := by
  have key (F : Finset (ind m)) (hF : p ∉ F) : ∃ B, Reduced S s B ∧
      mat B (finAddFlip p) p = mat A (finAddFlip p) p ∧
      (∀ i, i ≠ p → mat A (finAddFlip p) p ∣ mat B i p - mat A i p) ∧
      mat A (finAddFlip p) p ∣ mat B p p - (mat A p p + ∑ i ∈ F, z i * mat A i p) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨A, hA, rfl, by simp, by simp⟩
    | @insert i F hi ih =>
      obtain ⟨hpi, hF⟩ := not_or.mp (Finset.mem_insert.not.mp hF)
      obtain ⟨B, hB, hb, hd, hs⟩ := ih hF
      rw [Finset.sum_insert hi]
      by_cases his : i ∈ s
      · exact ⟨B, hB, hb, hd, by rwa [hz i his, zero_mul, zero_add]⟩
      obtain ⟨C, hC, hc, he, hf⟩ := add_row hops hB hpi his hm (z i)
      have hf (j : ind m) (hj : j ≠ p) : mat A (finAddFlip p) p ∣ mat C j p - mat B j p :=
        hb ▸ hf j hj p
      refine ⟨C, hC, ?_, fun j hj ↦ ?_, ?_⟩
      · rw [he _ (finAddFlip_ne_self p) (finAddFlip.injective.ne hpi), hb]
      · simpa only [sub_add_sub_cancel] using dvd_add (hf j hj) (hd j hj)
      · rw [hc]
        convert dvd_add hs ((hd i (Ne.symm hpi)).mul_left (z i)) using 1
        ring
  obtain ⟨B, hB, hb, _, d, hd⟩ := key _ (Finset.notMem_erase p _)
  obtain ⟨C, hC, hc, _⟩ := add_row hops hB (finAddFlip_ne_self p).symm hm hm (-d)
  refine ⟨C, hC, ?_⟩
  rw [hc, hb]
  linear_combination hd

private theorem exists_pivot_dvd_one_of_hasStableRangeLE_one (hR : HasStableRangeLE R 1)
    (hops : CanAdd S) (hA : Reduced S s A) (p : ind m) :
    ∃ B, Reduced S s B ∧ mat B p p ∣ 1 := by
  by_cases h : mat A p p = 1
  · exact ⟨A, hA, h.dvd⟩
  obtain ⟨hp, hm⟩ := free_pivot hA.2 h
  -- Row `p` of the inverse vanishes on `s` and pairs with column `p` to one.
  let y (i : ind m) : R := (A.val⁻¹).val p i
  have hy (i) (hi : i ∈ s) : y i = 0 :=
    ((mem_columnRowFixingSubgroup_iff.mp (inv_mem hA.2)).1 i hi p).trans
      (Matrix.one_apply_ne (ne_of_mem_of_not_mem hi hp).symm)
  have hsum : mat A p p * y p + (∑ i ∈ Finset.univ.erase p, y i * mat A i p) * 1 = 1 := by
    rw [mul_one, mul_comm, Finset.add_sum_erase _ (fun i ↦ y i * mat A i p) (Finset.mem_univ p)]
    simpa only [inv_inv] using
      Matrix.GeneralLinearGroup.sum_mul_inv_apply_self A.val⁻¹ p
  obtain ⟨c, hc⟩ := hasStableRangeLE_one_iff.mp hR _ _ _ _ hsum
  obtain ⟨B, hB, hb⟩ := add_rows hops hA hm (z := fun i ↦ c * y i)
    fun i hi ↦ by rw [hy i hi, mul_zero]
  refine ⟨B, hB, isUnit_iff_dvd_one.mp ?_⟩
  simpa only [hb, mul_assoc, ← Finset.mul_sum, mul_comm _ c] using hc

end StableRange

variable {K : Type*} [EuclideanDomain K]

/-- Over a Euclidean domain, a subgroup containing every standard symplectic root
subgroup is the whole symplectic group. This includes the case of genus zero. -/
theorem eq_top_of_root_subgroups
    (H : Subgroup (GLSymplecticFin m K))
    (hroot : ∀ (root : RootSubgroupIndex m) (c : Multiplicative K), root.hom c ∈ H) :
    H = ⊤ :=
  eq_top_of_root_subgroups_of_hasUnitPivots
    (fun _ hops _ _ hA p ↦ exists_pivot_dvd_one hops hA p) H hroot

/-- Over a commutative ring of Bass stable range at most `1`, for instance a local or semilocal
ring, a subgroup containing every standard symplectic root subgroup is the whole symplectic
group. -/
theorem eq_top_of_root_subgroups_of_hasStableRangeLE_one [CommRing R] (hR : HasStableRangeLE R 1)
    (H : Subgroup (GLSymplecticFin m R))
    (hroot : ∀ (root : RootSubgroupIndex m) (c : Multiplicative R), root.hom c ∈ H) :
    H = ⊤ :=
  eq_top_of_root_subgroups_of_hasUnitPivots
    (fun _ hops _ _ hA p ↦ exists_pivot_dvd_one_of_hasStableRangeLE_one hR hops hA p) H hroot

/-- Over a Euclidean domain it suffices to contain both orientations of the adjacent
difference roots and the two long-root families at any one coordinate. The terminal
coordinate gives the Bourbaki simple roots of type `C`. -/
theorem eq_top_of_adjacent_of_long
    (H : Subgroup (GLSymplecticFin m K)) (r : Fin m)
    (hadjacent : ∀ {i j : Fin m} (hij : i ≠ j) (c : K),
      i.val + 1 = j.val ∨ j.val + 1 = i.val → differenceShortRootUnit hij c ∈ H)
    (hpositive : ∀ c : K, positiveLongRootTransvectionUnit r c ∈ H)
    (hnegative : ∀ c : K, negativeLongRootTransvectionUnit r c ∈ H) : H = ⊤ := by
  apply eq_top_of_root_subgroups H
  exact RootSubgroupIndex.hom_apply_mem_of_adjacent_of_long
    H r hadjacent hpositive hnegative

end TauCeti.GLSymplecticFin
