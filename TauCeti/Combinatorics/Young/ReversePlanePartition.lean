/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Young.SemistandardTableau
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Basic

/-!
# Reverse plane partitions

A reverse plane partition fills a Young diagram with nonnegative integers increasing
weakly in both directions. Its size is the sum of its entries. Finiteness at fixed size
makes these fillings suitable for counting by a formal power series.

* `ReversePlanePartition.shiftEquiv` relates this convention to positive fillings,
  increasing the size by the number of cells. So the generating function by size of the positive
  fillings is `q^|μ|` times that of all fillings
  (`ReversePlanePartition.powerSeriesMk_natCard_isPositive_eq_X_pow_mul`).
* `ReversePlanePartition.transposeEquiv` exchanges rows and columns without changing size.
* `ReversePlanePartition.ssytEquiv` subtracts the row index from a semistandard tableau.
  The size correction is the sum of the row indices over the diagram.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, §7.22.
* A. H. Morales, I. Pak and G. Panova, *Hook formulas for skew shapes I*, §§1.4 and 2.2.
* The representation follows Mathlib's `SemistandardYoungTableau`. For the statements
  about the shift and row subtraction, compare Axiom Math, *EnumerativeCombinatorics*
  (commit `21382f1`), `PlanePartition/ReversePlanePartition.lean`, `WeakRPP.addOne` and
  `ssytEquivWeakRPP`. The proofs of these are independent. The statement on the generating
  function of the positive fillings is that of `rppGenFun_eq_X_pow_mul_weakRPPGenFun` in the same
  Axiom file.
-/

public section

namespace TauCeti

/-- A weakly increasing filling of a Young diagram, extended by zero off the diagram. -/
structure ReversePlanePartition (μ : YoungDiagram) where
  /-- The entry at row `i` and column `j`, both numbered from zero. -/
  entry : ℕ → ℕ → ℕ
  /-- Entries increase weakly to the right. -/
  row_weak' : ∀ {i j k}, j ≤ k → (i, k) ∈ μ → entry i j ≤ entry i k
  /-- Entries increase weakly downwards. -/
  col_weak' : ∀ {i k j}, i ≤ k → (k, j) ∈ μ → entry i j ≤ entry k j
  /-- Entries vanish outside the shape. -/
  zeros' : ∀ {i j}, (i, j) ∉ μ → entry i j = 0

namespace ReversePlanePartition

variable {μ : YoungDiagram} {i j k : ℕ}

instance : FunLike (ReversePlanePartition μ) ℕ (ℕ → ℕ) where
  coe := entry
  coe_injective := by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; congr

@[simp] theorem entry_eq_coe (π : ReversePlanePartition μ) : π.entry = ⇑π := rfl

@[simp] theorem mk_apply (f : ℕ → ℕ → ℕ) (hr hc hz) :
    (mk (μ := μ) f hr hc hz) i j = f i j := rfl

theorem row_weak (π : ReversePlanePartition μ) (h : j ≤ k) (hm : (i, k) ∈ μ) :
    π i j ≤ π i k := π.row_weak' h hm

theorem col_weak (π : ReversePlanePartition μ) (h : i ≤ k) (hm : (k, j) ∈ μ) :
    π i j ≤ π k j := π.col_weak' h hm

@[simp] theorem zeros (π : ReversePlanePartition μ) (h : (i, j) ∉ μ) : π i j = 0 :=
  π.zeros' h

/-- Agreement on the cells suffices for equality. -/
@[ext] theorem ext {π ρ : ReversePlanePartition μ}
    (h : ∀ i j, (i, j) ∈ μ → π i j = ρ i j) : π = ρ := by
  refine DFunLike.ext π ρ fun i => funext fun j => ?_
  by_cases hm : (i, j) ∈ μ
  · exact h i j hm
  · rw [π.zeros hm, ρ.zeros hm]

instance : Zero (ReversePlanePartition μ) :=
  ⟨⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ => rfl⟩⟩

@[simp] theorem zero_apply : (0 : ReversePlanePartition μ) i j = 0 := rfl

/-- The sum of the entries. -/
def size (π : ReversePlanePartition μ) : ℕ := ∑ c ∈ μ.cells, π c.1 c.2

theorem size_eq_sum (π : ReversePlanePartition μ) :
    π.size = ∑ c ∈ μ.cells, π c.1 c.2 := (rfl)

theorem entry_le_size (π : ReversePlanePartition μ) (i j : ℕ) : π i j ≤ π.size := by
  by_cases h : (i, j) ∈ μ
  · exact Finset.single_le_sum (f := fun c : ℕ × ℕ => π c.1 c.2)
      (fun _ _ => Nat.zero_le _) ((YoungDiagram.mem_cells _).mpr h)
  · simp [h]

@[simp] theorem size_zero : (0 : ReversePlanePartition μ).size = 0 := by simp [size]

@[simp] theorem size_eq_zero {π : ReversePlanePartition μ} : π.size = 0 ↔ π = 0 := by
  constructor
  · intro h
    exact ext fun i j _ => Nat.eq_zero_of_le_zero (h ▸ π.entry_le_size i j)
  · rintro rfl
    exact size_zero

/-- There are only finitely many reverse plane partitions of given shape and size. -/
instance finite_size_eq (n : ℕ) : Finite {π : ReversePlanePartition μ // π.size = n} := by
  refine Finite.of_injective (β := μ.cells → Fin (n + 1))
    (fun π c => ⟨π.val c.val.1 c.val.2,
      Nat.lt_succ_of_le ((π.val.entry_le_size _ _).trans_eq π.property)⟩) ?_
  intro π ρ h
  exact Subtype.ext (ext fun i j hm =>
    congrArg Fin.val (congrFun h ⟨(i, j), (YoungDiagram.mem_cells _).mpr hm⟩))

/-- Every entry on the diagram is strictly positive. -/
def IsPositive (π : ReversePlanePartition μ) : Prop := ∀ i j, (i, j) ∈ μ → 0 < π i j

theorem isPositive_iff {π : ReversePlanePartition μ} :
    π.IsPositive ↔ ∀ i j, (i, j) ∈ μ → 0 < π i j := (Iff.rfl)

/-- Adding one on the diagram identifies arbitrary fillings with positive ones. -/
def shiftEquiv : ReversePlanePartition μ ≃ {π : ReversePlanePartition μ // π.IsPositive} where
  toFun π := ⟨{
    entry i j := if (i, j) ∈ μ then π i j + 1 else 0
    row_weak' h hm := by
      simp [hm, μ.up_left_mem le_rfl h hm, π.row_weak h hm]
    col_weak' h hm := by
      simp [hm, μ.up_left_mem h le_rfl hm, π.col_weak h hm]
    zeros' h := ite_eq_right h }, by simp +contextual [isPositive_iff]⟩
  invFun π := {
    entry i j := π.val i j - 1
    row_weak' h hm := Nat.sub_le_sub_right (π.val.row_weak h hm) _
    col_weak' h hm := Nat.sub_le_sub_right (π.val.col_weak h hm) _
    zeros' h := by simp [h] }
  left_inv π := by ext i j hm; simp [hm]
  right_inv π := by
    refine Subtype.ext (ext fun i j hm => ?_)
    simp [hm, Nat.sub_add_cancel (isPositive_iff.mp π.property i j hm)]

@[simp] theorem shiftEquiv_apply (π : ReversePlanePartition μ) (h : (i, j) ∈ μ) :
    (shiftEquiv π).val i j = π i j + 1 := ite_eq_left h

@[simp] theorem shiftEquiv_symm_apply (π : {π : ReversePlanePartition μ // π.IsPositive}) :
    shiftEquiv.symm π i j = π.val i j - 1 := (rfl)

/-- The shift increases size by the number of cells. -/
@[simp] theorem size_shiftEquiv (π : ReversePlanePartition μ) :
    (shiftEquiv π).val.size = π.size + μ.card := by
  calc
    _ = ∑ c ∈ μ.cells, (π c.1 c.2 + 1) :=
      Finset.sum_congr rfl fun c hc => shiftEquiv_apply π ((YoungDiagram.mem_cells _).mp hc)
    _ = _ := by simp [Finset.sum_add_distrib, size, YoungDiagram.card]

/-- There are only finitely many positive reverse plane partitions of given shape and size. -/
instance finite_isPositive_size_eq (n : ℕ) :
    Finite {π : ReversePlanePartition μ // π.IsPositive ∧ π.size = n} :=
  .of_injective _ (Subtype.impEmbedding _ (fun π : ReversePlanePartition μ => π.size = n)
    fun _ => And.right).injective

/-- The generating function by size of the positive reverse plane partitions of shape `μ` is
`q^|μ|` times that of all reverse plane partitions of shape `μ`. -/
theorem powerSeriesMk_natCard_isPositive_eq_X_pow_mul (R : Type*) [Semiring R] :
    PowerSeries.mk (fun n =>
        (Nat.card {π : ReversePlanePartition μ // π.IsPositive ∧ π.size = n} : R)) =
      PowerSeries.X ^ μ.card *
        PowerSeries.mk fun n => (Nat.card {π : ReversePlanePartition μ // π.size = n} : R) := by
  rw [← CombinatorialClass.powerSeriesMk_natCard_eq_X_pow_mul
    (g := fun π : {π : ReversePlanePartition μ // π.IsPositive} => π.val.size)
    shiftEquiv μ.card size_shiftEquiv]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter IsPositive (size · = n))]

/-- Transposition exchanges the two weak inequalities. -/
def transposeEquiv (μ : YoungDiagram) :
    ReversePlanePartition μ ≃ ReversePlanePartition μ.transpose where
  toFun π := {
    entry i j := π j i
    row_weak' h hm := π.col_weak h (YoungDiagram.mem_transpose.mp hm)
    col_weak' h hm := π.row_weak h (YoungDiagram.mem_transpose.mp hm)
    zeros' h := π.zeros (fun hc => h (YoungDiagram.mem_transpose.mpr hc)) }
  invFun π := {
    entry i j := π j i
    row_weak' h hm := π.col_weak h (YoungDiagram.mem_transpose.mpr hm)
    col_weak' h hm := π.row_weak h (YoungDiagram.mem_transpose.mpr hm)
    zeros' h := π.zeros (fun hc => h (YoungDiagram.mem_transpose.mp hc)) }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem transposeEquiv_apply (π : ReversePlanePartition μ) :
    transposeEquiv μ π i j = π j i := (rfl)

@[simp] theorem transposeEquiv_symm_apply (π : ReversePlanePartition μ.transpose) :
    (transposeEquiv μ).symm π i j = π j i := (rfl)

/-- Transposition preserves size. -/
@[simp] theorem size_transposeEquiv (π : ReversePlanePartition μ) :
    (transposeEquiv μ π).size = π.size := by simp [size]

@[simp] theorem size_transposeEquiv_symm (π : ReversePlanePartition μ.transpose) :
    ((transposeEquiv μ).symm π).size = π.size := by
  simpa using (size_transposeEquiv ((transposeEquiv μ).symm π)).symm

/-- Subtracting the row index converts strict increase down columns to weak increase. -/
def ssytEquiv (μ : YoungDiagram) : SemistandardYoungTableau μ ≃ ReversePlanePartition μ where
  toFun T := {
    entry i j := T i j - i
    row_weak' h hm := Nat.sub_le_sub_right (T.row_weak_of_le h hm) _
    col_weak' h hm := by
      have := T.entry_add_sub_le_entry h hm
      omega
    zeros' h := by simp [T.zeros h] }
  invFun π := {
    entry i j := if (i, j) ∈ μ then π i j + i else 0
    row_weak' h hm := by
      simp [hm, μ.up_left_mem le_rfl h.le hm, π.row_weak h.le hm]
    col_strict' h hm := by
      rw [ite_eq_left hm, ite_eq_left (μ.up_left_mem h.le le_rfl hm)]
      exact Nat.add_lt_add_of_le_of_lt (π.col_weak h.le hm) h
    zeros' h := ite_eq_right h }
  left_inv T := by
    ext i j
    by_cases h : (i, j) ∈ μ
    · exact (ite_eq_left h).trans (Nat.sub_add_cancel (T.le_entry h))
    · exact (ite_eq_right h).trans (T.zeros h).symm
  right_inv π := by
    refine ext fun i j hm => ?_
    exact congrArg (· - i) (ite_eq_left hm) |>.trans (Nat.add_sub_cancel _ _)

@[simp] theorem ssytEquiv_apply (T : SemistandardYoungTableau μ) :
    ssytEquiv μ T i j = T i j - i := (rfl)

@[simp] theorem ssytEquiv_symm_apply (π : ReversePlanePartition μ) (h : (i, j) ∈ μ) :
    (ssytEquiv μ).symm π i j = π i j + i := ite_eq_left h

/-- The semistandard entry is the reverse plane partition entry plus its row index. -/
theorem ssytEquiv_apply_add (T : SemistandardYoungTableau μ) (h : (i, j) ∈ μ) :
    ssytEquiv μ T i j + i = T i j := by
  rw [ssytEquiv_apply, Nat.sub_add_cancel (T.le_entry h)]

/-- The two entry sums differ by Stanley's statistic `n(μ)`, the sum of row indices. -/
theorem sum_eq_size_ssytEquiv_add (T : SemistandardYoungTableau μ) :
    ∑ c ∈ μ.cells, T c.1 c.2 = (ssytEquiv μ T).size + ∑ c ∈ μ.cells, c.1 := by
  rw [size_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c hc =>
    (ssytEquiv_apply_add T ((YoungDiagram.mem_cells _).mp hc)).symm

end ReversePlanePartition
end TauCeti

namespace SemistandardYoungTableau

open TauCeti.ReversePlanePartition

/-- Semistandard tableaux of fixed shape and entry sum form a finite type. -/
instance finite_sum_eq {μ : YoungDiagram} (n : ℕ) :
    Finite {T : SemistandardYoungTableau μ // ∑ c ∈ μ.cells, T c.1 c.2 = n} := by
  refine Finite.of_injective (β := {π : TauCeti.ReversePlanePartition μ //
    π.size = n - ∑ c ∈ μ.cells, c.1}) (fun T => ⟨ssytEquiv μ T.val, ?_⟩) ?_
  · have h := (sum_eq_size_ssytEquiv_add T.val).symm.trans T.property
    exact Nat.eq_sub_of_add_eq h
  · exact fun _ _ h => Subtype.ext ((ssytEquiv μ).injective (congrArg Subtype.val h))

end SemistandardYoungTableau
