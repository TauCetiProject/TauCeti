/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
import TauCeti.LinearAlgebra.Matrix.EntryFiltration

/-!
# The radical filtration of an Iwahori subgroup of `GL_n`

Let `J` be an ideal of a commutative ring `R`, and let `𝔄` be the ring of `n × n` matrices over `R`
which are upper triangular modulo `J`. The matrices of `𝔄` with diagonal entries in `J` form an
ideal `𝔓` of `𝔄`. This file studies the subgroups `1 + 𝔓 ^ r` of `GL_n(R)`, which start with the
matrices of `GL_n(R)` that are upper triangular modulo `J`. If `R` is a local ring and `J` is its
maximal ideal, this is the standard filtration of the Iwahori subgroup.

The filtration is defined by its entries: `g` lies in the step `r` if the entry of `g - 1` at
`(i, j)` lies in `J ^ ⌈(r + i - j) / n⌉₊`. In other words an entry has the weight `n` for each
factor in `J`, and the weight `j - i` for its position, and the total weight has to be at least
`r`.

## Main definitions

* `TauCeti.iwahoriRadicalPow n J r`: the power `𝔓 ^ r`, as an additive group of matrices.
* `TauCeti.iwahoriFiltration n J r`: the step `r` of the filtration.

## Main results

* `TauCeti.mem_iwahoriRadicalPow_zero_iff`, `TauCeti.mem_iwahoriRadicalPow_one_iff`,
  `TauCeti.mem_iwahoriRadicalPow_mul_iff`: the matrices in `𝔓 ^ 0`, `𝔓 ^ 1` and `𝔓 ^ (n * k)`.
* `TauCeti.mul_mem_iwahoriRadicalPow`: the product of `𝔓 ^ r` and `𝔓 ^ s` lies in `𝔓 ^ (r + s)`.
* `TauCeti.mem_iwahoriFiltration_iff_sub_one_mem`: `g` lies in the step `r` exactly when `g - 1`
  lies in `𝔓 ^ r`.
* `TauCeti.iwahoriFiltration_zero`: the first step is the subgroup of matrices which are upper
  triangular modulo `J`.
* `TauCeti.iwahoriFiltration_one`: the step `1` is the subgroup of matrices which are upper
  unitriangular modulo `J`.
* `TauCeti.mem_iwahoriFiltration_mul_iff`: the step `n * k` consists of the matrices `g` for which
  the entries of `g - 1` lie in `J ^ k`, and in `J ^ (k + 1)` below the diagonal.
* `TauCeti.conj_mem_iwahoriFiltration`: every step is normal in the first one.
* `TauCeti.commutatorElement_mem_iwahoriFiltration`: commutators with elements of the step `s` raise
  the level by `s`.
* `TauCeti.exists_mem_iwahoriFiltration_coe_eq_one_add`: if `J` lies in the Jacobson radical, every
  matrix in `𝔓 ^ r` with `r ≠ 0` is `g - 1` for some `g` in the step `r`.
* `TauCeti.exists_forall_prod_inv_mul_mem_iwahoriFiltration`: if `R` is `J`-adically complete, the
  filtration is complete.

## References

* C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*, Annals
  of Mathematics Studies 129 (1993), §1.1, for the filtration by the powers of the radical of a
  hereditary order.
-/

public section

open Matrix
open scoped commutatorElement

namespace TauCeti

variable {R : Type*} [CommRing R] {n : ℕ} {J : Ideal R}

/-- The powers of `J`, in the numbering by weights in which `J` has the weight `n`. -/
private noncomputable def weightIdeal (n : ℕ) (J : Ideal R) (s : ℤ) : AddSubgroup R :=
  (J ^ ⌈(s : ℚ) / n⌉₊).toAddSubgroup

private theorem mem_weightIdeal {s : ℤ} {x : R} :
    x ∈ weightIdeal n J s ↔ x ∈ J ^ ⌈(s : ℚ) / n⌉₊ := .rfl

private theorem antitone_weightIdeal : Antitone (weightIdeal n J) := fun s t hst ↦
  Submodule.toAddSubgroup_mono (Ideal.pow_le_pow_right (by gcongr))

private instance : SetLike.GradedMonoid (weightIdeal n J) where
  one_mem := by simp [mem_weightIdeal]
  mul_mem s t x y hx hy := by
    rw [mem_weightIdeal] at hx hy ⊢
    refine Ideal.pow_le_pow_right ?_ (pow_add J _ _ ▸ Ideal.mul_mem_mul hx hy)
    rw [Int.cast_add, add_div]
    exact Nat.ceil_add_le _ _

/-- The additive group `𝔓 ^ r` of matrices whose entry at `(i, j)` lies in `J ^ ⌈(r + i - j) / n⌉₊`.
For `r = 0` these are the matrices which are upper triangular modulo `J`, and for `r = 1` their
diagonal entries lie in `J` as well. The notation refers to the powers of the ideal `𝔓` of the case
`r = 1`, but the definition is by entries. -/
noncomputable def iwahoriRadicalPow (n : ℕ) (J : Ideal R) (r : ℕ) :
    AddSubgroup (Matrix (Fin n) (Fin n) R) :=
  entryFiltration (weightIdeal n J) (fun i ↦ (i : ℤ)) (fun i ↦ (i : ℤ)) r

/-- Membership in the powers of `𝔓`, in terms of matrix entries. -/
@[simp]
theorem mem_iwahoriRadicalPow_iff {r : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    A ∈ iwahoriRadicalPow n J r ↔ ∀ i j : Fin n, A i j ∈ J ^ ⌈(r + i - j : ℚ) / n⌉₊ := by
  simp [iwahoriRadicalPow, mem_weightIdeal]

/-- The power `𝔓 ^ (n * k)`: all entries lie in `J ^ k`, and those below the diagonal lie in
`J ^ (k + 1)`. -/
theorem mem_iwahoriRadicalPow_mul_iff {k : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    A ∈ iwahoriRadicalPow n J (n * k) ↔ ∀ i j, A i j ∈ J ^ (if j < i then k + 1 else k) := by
  refine mem_iwahoriRadicalPow_iff.trans (forall₂_congr fun i j ↦ ?_)
  have hn : (0 : ℚ) < n := by exact_mod_cast i.pos
  have hi : (i : ℚ) < n := by exact_mod_cast i.isLt
  have hj : (j : ℚ) < n := by exact_mod_cast j.isLt
  have h : (((n * k : ℕ) : ℚ) + i - j) / n = (i - j : ℚ) / n + k := by
    push_cast
    field_simp
    ring
  congr! 2
  rw [h]
  split_ifs with hji
  · have hji : (j : ℚ) < i := by exact_mod_cast hji
    rw [Nat.ceil_add_natCast (div_nonneg (by linarith) hn.le), add_comm k,
      (Nat.ceil_eq_iff one_ne_zero).2]
    exact ⟨by simpa using div_pos (by linarith) hn, by rw [div_le_iff₀ hn]; push_cast; linarith⟩
  · have hji : (i : ℚ) ≤ j := by exact_mod_cast not_lt.1 hji
    refine le_antisymm (Nat.ceil_le.2 ?_) ?_
    · linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : (i - j : ℚ) ≤ 0) hn.le]
    · obtain rfl | hk := Nat.eq_zero_or_pos k
      · exact Nat.zero_le _
      · have h' : (-1 : ℚ) < (i - j : ℚ) / n := by rw [lt_div_iff₀ hn]; linarith
        have : k - 1 < ⌈(i - j : ℚ) / n + k⌉₊ := by
          rw [Nat.lt_ceil, Nat.cast_sub hk, Nat.cast_one]
          linarith
        omega

/-- The power `𝔓 ^ 0` consists of the matrices which are upper triangular modulo `J`. -/
theorem mem_iwahoriRadicalPow_zero_iff {A : Matrix (Fin n) (Fin n) R} :
    A ∈ iwahoriRadicalPow n J 0 ↔ ∀ i j, j < i → A i j ∈ J := by
  rw [← mul_zero n, mem_iwahoriRadicalPow_mul_iff]
  refine forall₂_congr fun i j ↦ ?_
  split_ifs with hij <;> simp [hij]

/-- The power `𝔓 ^ 1` consists of the matrices which are upper triangular modulo `J` and have
diagonal entries in `J`. -/
theorem mem_iwahoriRadicalPow_one_iff {A : Matrix (Fin n) (Fin n) R} :
    A ∈ iwahoriRadicalPow n J 1 ↔ ∀ i j, j ≤ i → A i j ∈ J := by
  refine mem_iwahoriRadicalPow_iff.trans (forall₂_congr fun i j ↦ ?_)
  have hn : (0 : ℚ) < n := by exact_mod_cast i.pos
  by_cases hij : j ≤ i
  · have h : (j : ℚ) ≤ i := by exact_mod_cast hij
    have hi : (i : ℚ) + 1 ≤ n := by exact_mod_cast i.isLt
    rw [(Nat.ceil_eq_iff one_ne_zero).2 ⟨?_, ?_⟩, pow_one, forall_prop_of_true hij]
    · simpa using div_pos (by linarith) hn
    · rw [div_le_iff₀ hn]
      push_cast
      linarith
  · have h : (i : ℚ) + 1 ≤ j := by exact_mod_cast not_le.1 hij
    rw [Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg (by push_cast; linarith) hn.le)]
    simp [hij]

/-- The powers of `𝔓` are decreasing. -/
theorem antitone_iwahoriRadicalPow : Antitone (iwahoriRadicalPow n J) := fun _ _ h ↦
  antitone_entryFiltration antitone_weightIdeal _ _ (Int.ofNat_le.2 h)

/-- The product of matrices in `𝔓 ^ r` and `𝔓 ^ s` lies in `𝔓 ^ (r + s)`. -/
theorem mul_mem_iwahoriRadicalPow {r s : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A ∈ iwahoriRadicalPow n J r) (hB : B ∈ iwahoriRadicalPow n J s) :
    A * B ∈ iwahoriRadicalPow n J (r + s) := by
  rw [iwahoriRadicalPow, Nat.cast_add]
  exact mul_mem_entryFiltration hA hB

private theorem mul_mem_iwahoriRadicalPow_right {r : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A ∈ iwahoriRadicalPow n J 0) (hB : B ∈ iwahoriRadicalPow n J r) :
    A * B ∈ iwahoriRadicalPow n J r := by
  simpa using mul_mem_iwahoriRadicalPow hA hB

private theorem mul_mem_iwahoriRadicalPow_left {r : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A ∈ iwahoriRadicalPow n J r) (hB : B ∈ iwahoriRadicalPow n J 0) :
    A * B ∈ iwahoriRadicalPow n J r := by
  simpa using mul_mem_iwahoriRadicalPow hA hB

/-- The identity matrix is upper triangular modulo `J`. -/
theorem one_mem_iwahoriRadicalPow : (1 : Matrix (Fin n) (Fin n) R) ∈ iwahoriRadicalPow n J 0 :=
  one_mem_entryFiltration _

private theorem inv_mem_iwahoriRadicalPow {g : GL (Fin n) R}
    (hg : g.val ∈ iwahoriRadicalPow n J 0) :
    g⁻¹.val ∈ iwahoriRadicalPow n J 0 := by
  have h : g.val.adjugate ∈ iwahoriRadicalPow n J 0 := by
    simpa [iwahoriRadicalPow] using adjugate_mem_entryFiltration hg
  rw [Matrix.coe_units_inv, Matrix.inv_def, mem_iwahoriRadicalPow_iff]
  exact fun i j ↦ Ideal.mul_mem_left _ _ (mem_iwahoriRadicalPow_iff.1 h i j)

private theorem mem_iwahoriRadicalPow_zero_of_sub_one_mem {r : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A - 1 ∈ iwahoriRadicalPow n J r) : A ∈ iwahoriRadicalPow n J 0 := by
  simpa using add_mem (antitone_iwahoriRadicalPow r.zero_le hA) one_mem_iwahoriRadicalPow

variable (n J) in
/-- The filtration of the group of matrices in `GL_n(R)` which are upper triangular modulo `J` by
the powers of `𝔓`. Here `𝔓` is the ideal of matrices which are upper triangular modulo `J` and have
diagonal entries in `J`, in the ring of matrices which are upper triangular modulo `J`. The step `r`
consists of the matrices `g` for which every entry `(i, j)` of `g - 1` lies in
`J ^ ⌈(r + i - j) / n⌉₊`. -/
def iwahoriFiltration (r : ℕ) : Subgroup (GL (Fin n) R) where
  carrier := {g | ∀ i j : Fin n, (g.val - 1) i j ∈ J ^ ⌈(r + i - j : ℚ) / n⌉₊}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq, ← mem_iwahoriRadicalPow_iff] at hg hh ⊢
    have : (g * h).val - 1 = (g.val - 1) * h.val + (h.val - 1) := by
      rw [Units.val_mul]
      noncomm_ring
    exact this ▸ add_mem
      (mul_mem_iwahoriRadicalPow_left hg (mem_iwahoriRadicalPow_zero_of_sub_one_mem hh)) hh
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq, ← mem_iwahoriRadicalPow_iff] at hg ⊢
    have : g⁻¹.val - 1 = -(g⁻¹.val * (g.val - 1)) := by simp [mul_sub]
    exact this ▸ neg_mem (mul_mem_iwahoriRadicalPow_right
      (inv_mem_iwahoriRadicalPow (mem_iwahoriRadicalPow_zero_of_sub_one_mem hg)) hg)

/-- Membership in the filtration, in terms of matrix entries. -/
@[simp]
theorem mem_iwahoriFiltration_iff {r : ℕ} {g : GL (Fin n) R} :
    g ∈ iwahoriFiltration n J r ↔
      ∀ i j : Fin n, (g.val - 1) i j ∈ J ^ ⌈(r + i - j : ℚ) / n⌉₊ := .rfl

/-- An invertible matrix `g` lies in the step `r` of the filtration exactly when `g - 1` lies in
`𝔓 ^ r`. -/
theorem mem_iwahoriFiltration_iff_sub_one_mem {r : ℕ} {g : GL (Fin n) R} :
    g ∈ iwahoriFiltration n J r ↔ g.val - 1 ∈ iwahoriRadicalPow n J r :=
  mem_iwahoriRadicalPow_iff.symm

/-- The filtration is decreasing. -/
theorem antitone_iwahoriFiltration : Antitone (iwahoriFiltration n J) := fun _ _ h g hg ↦ by
  rw [mem_iwahoriFiltration_iff_sub_one_mem] at hg ⊢
  exact antitone_iwahoriRadicalPow h hg

/-- The step `n * k`: all entries of `g - 1` lie in `J ^ k`, and those below the diagonal lie in
`J ^ (k + 1)`. -/
theorem mem_iwahoriFiltration_mul_iff {k : ℕ} {g : GL (Fin n) R} :
    g ∈ iwahoriFiltration n J (n * k) ↔
      ∀ i j, (g.val - 1) i j ∈ J ^ (if j < i then k + 1 else k) := by
  rw [mem_iwahoriFiltration_iff_sub_one_mem, mem_iwahoriRadicalPow_mul_iff]

/-- The first step of the filtration is the subgroup of matrices which are upper triangular
modulo `J`. -/
@[simp]
theorem iwahoriFiltration_zero :
    iwahoriFiltration n J 0 = upperTriangularCongruenceSubgroup (Fin n) J := by
  ext g
  rw [mem_iwahoriFiltration_iff_sub_one_mem, mem_iwahoriRadicalPow_zero_iff,
    mem_upperTriangularCongruenceSubgroup_iff]
  refine forall₃_congr fun i j hij ↦ ?_
  rw [Matrix.sub_apply, Matrix.one_apply_ne hij.ne', sub_zero]

/-- The step `1` of the filtration is the subgroup of matrices which are upper unitriangular
modulo `J`. -/
@[simp]
theorem iwahoriFiltration_one :
    iwahoriFiltration n J 1 = upperUnitriangularCongruenceSubgroup (Fin n) J := by
  ext g
  rw [mem_iwahoriFiltration_iff_sub_one_mem, mem_iwahoriRadicalPow_one_iff,
    mem_upperUnitriangularCongruenceSubgroup_iff]
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, fun i ↦ by simpa using h i i le_rfl⟩, fun ⟨h, h'⟩ i j hij ↦ ?_⟩
  · simpa [Matrix.one_apply_ne hij.ne'] using h i j hij.le
  · obtain rfl | hij := hij.eq_or_lt
    · simpa using h' j
    · simpa [Matrix.one_apply_ne hij.ne'] using h hij

/-- Every step of the filtration is normalized by the first one. -/
theorem conj_mem_iwahoriFiltration {r : ℕ} {g x : GL (Fin n) R} (hg : g ∈ iwahoriFiltration n J 0)
    (hx : x ∈ iwahoriFiltration n J r) : g * x * g⁻¹ ∈ iwahoriFiltration n J r := by
  rw [mem_iwahoriFiltration_iff_sub_one_mem] at hg hx ⊢
  have hg := mem_iwahoriRadicalPow_zero_of_sub_one_mem hg
  have : (g * x * g⁻¹).val - 1 = g.val * (x.val - 1) * g⁻¹.val := by
    simp [mul_sub, sub_mul]
  exact this ▸ mul_mem_iwahoriRadicalPow_left (mul_mem_iwahoriRadicalPow_right hg hx)
    (inv_mem_iwahoriRadicalPow hg)

/-- The commutator of elements of the steps `s` and `r` lies in the step `s + r`. -/
theorem commutatorElement_mem_iwahoriFiltration {r s : ℕ} {g x : GL (Fin n) R}
    (hg : g ∈ iwahoriFiltration n J s) (hx : x ∈ iwahoriFiltration n J r) :
    ⁅g, x⁆ ∈ iwahoriFiltration n J (s + r) := by
  rw [mem_iwahoriFiltration_iff_sub_one_mem] at hg hx ⊢
  have h : ⁅g, x⁆.val - 1 =
      ((g.val - 1) * (x.val - 1) - (x.val - 1) * (g.val - 1)) * (g⁻¹.val * x⁻¹.val) := by
    have : (g.val - 1) * (x.val - 1) - (x.val - 1) * (g.val - 1) =
        g.val * x.val - x.val * g.val := by
      noncomm_ring
    rw [this, sub_mul, commutatorElement_def]
    simp [mul_assoc]
  rw [h]
  refine mul_mem_iwahoriRadicalPow_left (sub_mem (mul_mem_iwahoriRadicalPow hg hx)
    (add_comm r s ▸ mul_mem_iwahoriRadicalPow hx hg)) (mul_mem_iwahoriRadicalPow_right ?_ ?_)
  · exact inv_mem_iwahoriRadicalPow (mem_iwahoriRadicalPow_zero_of_sub_one_mem hg)
  · exact inv_mem_iwahoriRadicalPow (mem_iwahoriRadicalPow_zero_of_sub_one_mem hx)

/-- Two matrices of the first step whose difference lies in `𝔓 ^ r` are congruent modulo the step
`r`. -/
theorem inv_mul_mem_iwahoriFiltration {r : ℕ} {g x : GL (Fin n) R}
    (hg : g ∈ iwahoriFiltration n J 0)
    (h : x.val - g.val ∈ iwahoriRadicalPow n J r) :
    g⁻¹ * x ∈ iwahoriFiltration n J r := by
  rw [mem_iwahoriFiltration_iff_sub_one_mem] at hg ⊢
  have : (g⁻¹ * x).val - 1 = g⁻¹.val * (x.val - g.val) := by simp [mul_sub]
  exact this ▸ mul_mem_iwahoriRadicalPow_right
    (inv_mem_iwahoriRadicalPow (mem_iwahoriRadicalPow_zero_of_sub_one_mem hg)) h

/-- If `J` lies in the Jacobson radical, every matrix `A` in `𝔓 ^ r` with `r ≠ 0` is of the form
`g - 1` for an element `g` of the step `r`. -/
theorem exists_mem_iwahoriFiltration_coe_eq_one_add (hJ : J ≤ Ring.jacobson R) {r : ℕ} (hr : r ≠ 0)
    {A : Matrix (Fin n) (Fin n) R} (hA : A ∈ iwahoriRadicalPow n J r) :
    ∃ g ∈ iwahoriFiltration n J r, g.val = 1 + A := by
  -- the entries on and below the diagonal lie in `J`
  have hA' {i j : Fin n} (hij : j ≤ i) : A i j ∈ J :=
    mem_iwahoriRadicalPow_one_iff.1
      (antitone_iwahoriRadicalPow (Nat.one_le_iff_ne_zero.2 hr) hA) i j hij
  obtain ⟨g, -, hg⟩ := exists_mem_upperUnitriangularCongruenceSubgroup_coe_eq hJ (M := 1 + A)
    (fun i j hij ↦ by simpa [Matrix.one_apply_ne hij.ne'] using hA' hij.le)
    fun i ↦ by simpa using hA' le_rfl
  exact ⟨g, mem_iwahoriFiltration_iff_sub_one_mem.2 (by rwa [hg, add_sub_cancel_left]), hg⟩

/-- A matrix with all entries in `J ^ (r + 1)` lies in `𝔓 ^ r`. -/
private theorem mem_iwahoriRadicalPow_of_forall_mem_pow {r : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j, A i j ∈ J ^ (r + 1)) : A ∈ iwahoriRadicalPow n J r := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  · refine antitone_iwahoriRadicalPow (Nat.le_mul_of_pos_left r hn)
      (mem_iwahoriRadicalPow_mul_iff.2 fun i j ↦ Ideal.pow_le_pow_right ?_ (hA i j))
    split_ifs <;> omega

/-- **The filtration is complete** if `R` is `J`-adically complete: for a strictly increasing
sequence `s` and elements `g k` of the steps `s k`, there is an invertible matrix that agrees with
every product `g 0 * ⋯ * g (k - 1)` up to right multiplication by an element of the step `s k`. -/
theorem exists_forall_prod_inv_mul_mem_iwahoriFiltration [IsAdicComplete J R] {s : ℕ → ℕ}
    (hs : StrictMono s) {g : ℕ → GL (Fin n) R} (hg : ∀ k, g k ∈ iwahoriFiltration n J (s k)) :
    ∃ x, ∀ k, ((List.range k).map g).prod⁻¹ * x ∈ iwahoriFiltration n J (s k) := by
  set P : ℕ → GL (Fin n) R := fun k ↦ ((List.range k).map g).prod
  have hP₀ (k : ℕ) : P k ∈ iwahoriFiltration n J 0 :=
    list_prod_mem (List.forall_mem_map.2 fun j _ ↦ antitone_iwahoriFiltration (s j).zero_le (hg j))
  have hP {k l : ℕ} (hkl : k ≤ l) : (P l).val - (P k).val ∈ iwahoriRadicalPow n J (s k) := by
    induction l, hkl using Nat.le_induction with
    | base => simp
    | succ l hkl ih =>
      have : (P (l + 1)).val - (P k).val =
          (P l).val * ((g l).val - 1) + ((P l).val - (P k).val) := by
        rw [show P (l + 1) = P l * g l from List.prod_range_succ g l, Units.val_mul]
        noncomm_ring
      have hg' := mem_iwahoriFiltration_iff_sub_one_mem.1
        (antitone_iwahoriFiltration (hs.monotone hkl) (hg l))
      exact this ▸ add_mem (mul_mem_iwahoriRadicalPow_right
        (mem_iwahoriRadicalPow_zero_of_sub_one_mem
          (mem_iwahoriFiltration_iff_sub_one_mem.1 (hP₀ l))) hg') ih
  -- the entries of the matrices `P (n * k)` converge
  have hentry {k l : ℕ} (hkl : k ≤ l) (i j : Fin n) :
      (P (n * l)).val i j - (P (n * k)).val i j ∈ J ^ k := by
    have := mem_iwahoriRadicalPow_mul_iff.1 (antitone_iwahoriRadicalPow (hs.le_apply (x := n * k))
      (hP (Nat.mul_le_mul_left n hkl))) i j
    refine Ideal.pow_le_pow_right ?_ this
    split_ifs <;> omega
  choose X hX using fun i j ↦ IsPrecomplete.prec (I := J) (M := R) inferInstance
    (f := fun k ↦ (P (n * k)).val i j) fun {k l} hkl ↦ by
      rw [SModEq.comm, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      exact hentry hkl i j
  have hlim (k : ℕ) : Matrix.of X - (P k).val ∈ iwahoriRadicalPow n J (s k) := by
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp
    have h₁ : Matrix.of X - (P (n * (s k + k + 1))).val ∈ iwahoriRadicalPow n J (s k) := by
      refine mem_iwahoriRadicalPow_of_forall_mem_pow fun i j ↦ ?_
      have := SModEq.sub_mem.1 (hX i j (s k + k + 1)).symm
      rw [smul_eq_mul, Ideal.mul_top] at this
      exact Ideal.pow_le_pow_right (by omega) this
    have hk : k ≤ n * (s k + k + 1) :=
      (by omega : k ≤ s k + k + 1).trans (Nat.le_mul_of_pos_left _ hn)
    simpa using add_mem h₁ (hP hk)
  -- the limit is invertible, since it is congruent to the invertible matrix `P 1`
  have hP₁ := mem_iwahoriRadicalPow_zero_of_sub_one_mem
    (mem_iwahoriFiltration_iff_sub_one_mem.1 (inv_mem (hP₀ 1)))
  obtain ⟨h, -, hh⟩ := exists_mem_iwahoriFiltration_coe_eq_one_add (IsAdicComplete.le_jacobson J)
    (hs one_pos).ne_bot (mul_mem_iwahoriRadicalPow_right hP₁ (hlim 1))
  have hx : (P 1 * h).val = Matrix.of X := by
    rw [Units.val_mul, hh, mul_add, mul_one, Units.mul_inv_cancel_left, add_sub_cancel]
  exact ⟨P 1 * h, fun k ↦ inv_mul_mem_iwahoriFiltration (hP₀ k) (hx ▸ hlim k)⟩

end TauCeti
