/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
import Mathlib.Algebra.Order.Floor.Semifield
import TauCeti.LinearAlgebra.Matrix.EntryFiltration
import TauCeti.LinearAlgebra.Matrix.Triangular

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

* `TauCeti.iwahoriFiltration n J r`: the step `r` of the filtration.

## Main results

* `TauCeti.iwahoriFiltration_zero`: the first step is the subgroup of matrices which are upper
  triangular modulo `J`.
* `TauCeti.mem_iwahoriFiltration_mul_iff`: the step `n * k` consists of the matrices `g` for which
  the entries of `g - 1` lie in `J ^ k`, and in `J ^ (k + 1)` below the diagonal.
* `TauCeti.conj_mem_iwahoriFiltration`: every step is normal in the first one.
* `TauCeti.commutatorElement_mem_iwahoriFiltration`: commutators with elements of the step `s` raise
  the level by `s`.
* `TauCeti.exists_mem_iwahoriFiltration_coe_eq_one_add`: if `J` lies in the Jacobson radical, every
  matrix with entries of the weights prescribed by the step `r ≠ 0` is `g - 1` for some `g` in this
  step.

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

/-- The matrices whose entries have total weight at least `r`. -/
private noncomputable def radicalPow (n : ℕ) (J : Ideal R) (r : ℕ) :
    AddSubgroup (Matrix (Fin n) (Fin n) R) :=
  entryFiltration (weightIdeal n J) (fun i ↦ (i : ℤ)) (fun i ↦ (i : ℤ)) r

private theorem mem_radicalPow_iff {r : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    A ∈ radicalPow n J r ↔ ∀ i j : Fin n, A i j ∈ J ^ ⌈(r + i - j : ℚ) / n⌉₊ := by
  simp [radicalPow, mem_weightIdeal]

private theorem antitone_radicalPow : Antitone (radicalPow n J) := fun _ _ h ↦
  antitone_entryFiltration antitone_weightIdeal _ _ (Int.ofNat_le.2 h)

private theorem mul_mem_radicalPow {r s : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A ∈ radicalPow n J r) (hB : B ∈ radicalPow n J s) : A * B ∈ radicalPow n J (r + s) := by
  rw [radicalPow, Nat.cast_add]
  exact mul_mem_entryFiltration hA hB

private theorem mul_mem_radicalPow_right {r : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A ∈ radicalPow n J 0) (hB : B ∈ radicalPow n J r) : A * B ∈ radicalPow n J r := by
  simpa using mul_mem_radicalPow hA hB

private theorem mul_mem_radicalPow_left {r : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A ∈ radicalPow n J r) (hB : B ∈ radicalPow n J 0) : A * B ∈ radicalPow n J r := by
  simpa using mul_mem_radicalPow hA hB

private theorem one_mem_radicalPow : (1 : Matrix (Fin n) (Fin n) R) ∈ radicalPow n J 0 :=
  one_mem_entryFiltration _

private theorem inv_mem_radicalPow {g : GL (Fin n) R} (hg : g.val ∈ radicalPow n J 0) :
    g⁻¹.val ∈ radicalPow n J 0 := by
  have h : g.val.adjugate ∈ radicalPow n J 0 := by
    simpa [radicalPow] using adjugate_mem_entryFiltration hg
  rw [Matrix.coe_units_inv, Matrix.inv_def, mem_radicalPow_iff]
  exact fun i j ↦ Ideal.mul_mem_left _ _ (mem_radicalPow_iff.1 h i j)

private theorem mem_radicalPow_zero_of_sub_one_mem {r : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A - 1 ∈ radicalPow n J r) : A ∈ radicalPow n J 0 := by
  simpa using add_mem (antitone_radicalPow r.zero_le hA) one_mem_radicalPow

variable (n J) in
/-- The filtration of the group of matrices in `GL_n(R)` which are upper triangular modulo `J` by
the powers of the ideal `𝔓` of matrices with diagonal entries in `J`: the step `r` consists of the
matrices `g` for which every entry `(i, j)` of `g - 1` lies in `J ^ ⌈(r + i - j) / n⌉₊`. -/
def iwahoriFiltration (r : ℕ) : Subgroup (GL (Fin n) R) where
  carrier := {g | ∀ i j : Fin n, (g.val - 1) i j ∈ J ^ ⌈(r + i - j : ℚ) / n⌉₊}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq, ← mem_radicalPow_iff] at hg hh ⊢
    have : (g * h).val - 1 = (g.val - 1) * h.val + (h.val - 1) := by
      rw [Units.val_mul]
      noncomm_ring
    exact this ▸ add_mem (mul_mem_radicalPow_left hg (mem_radicalPow_zero_of_sub_one_mem hh)) hh
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq, ← mem_radicalPow_iff] at hg ⊢
    have : g⁻¹.val - 1 = -(g⁻¹.val * (g.val - 1)) := by simp [mul_sub]
    exact this ▸ neg_mem
      (mul_mem_radicalPow_right (inv_mem_radicalPow (mem_radicalPow_zero_of_sub_one_mem hg)) hg)

/-- Membership in the filtration, in terms of matrix entries. -/
theorem mem_iwahoriFiltration_iff {r : ℕ} {g : GL (Fin n) R} :
    g ∈ iwahoriFiltration n J r ↔
      ∀ i j : Fin n, (g.val - 1) i j ∈ J ^ ⌈(r + i - j : ℚ) / n⌉₊ := .rfl

private theorem mem_iwahoriFiltration_iff_radicalPow {r : ℕ} {g : GL (Fin n) R} :
    g ∈ iwahoriFiltration n J r ↔ g.val - 1 ∈ radicalPow n J r :=
  mem_radicalPow_iff.symm

/-- The filtration is decreasing. -/
theorem antitone_iwahoriFiltration : Antitone (iwahoriFiltration n J) := fun _ _ h g hg ↦ by
  rw [mem_iwahoriFiltration_iff_radicalPow] at hg ⊢
  exact antitone_radicalPow h hg

/-- The step `n * k`: all entries of `g - 1` lie in `J ^ k`, and those below the diagonal lie in
`J ^ (k + 1)`. -/
theorem mem_iwahoriFiltration_mul_iff {k : ℕ} {g : GL (Fin n) R} :
    g ∈ iwahoriFiltration n J (n * k) ↔
      ∀ i j, (g.val - 1) i j ∈ J ^ (if j < i then k + 1 else k) := by
  refine mem_iwahoriFiltration_iff.trans (forall₂_congr fun i j ↦ ?_)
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

/-- The first step of the filtration is the subgroup of matrices which are upper triangular
modulo `J`. -/
theorem iwahoriFiltration_zero :
    iwahoriFiltration n J 0 = upperTriangularCongruenceSubgroup (Fin n) J := by
  ext g
  rw [← mul_zero n, mem_iwahoriFiltration_mul_iff, mem_upperTriangularCongruenceSubgroup_iff]
  refine forall₂_congr fun i j ↦ ?_
  split_ifs with hji
  · simp [hji, Matrix.one_apply_ne hji.ne']
  · simp [hji]

/-- A matrix of `𝔄` with zero diagonal lies in `𝔓`. -/
private theorem mem_radicalPow_one {A : Matrix (Fin n) (Fin n) R} (hA : A ∈ radicalPow n J 0)
    (hd : ∀ i, A i i = 0) : A ∈ radicalPow n J 1 := by
  rw [mem_radicalPow_iff] at hA ⊢
  intro i j
  have hn : (0 : ℚ) < n := by exact_mod_cast i.pos
  have hi : (i : ℚ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hj₀ : (0 : ℚ) ≤ j := Nat.cast_nonneg _
  obtain hij | rfl | hij := lt_trichotomy i j
  · have hij : (i : ℚ) + 1 ≤ j := by exact_mod_cast hij
    have : ⌈((1 : ℕ) + i - j : ℚ) / n⌉₊ = 0 :=
      Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg (by push_cast; linarith) hn.le)
    rw [this]
    simp
  · simp [hd]
  · have hij : (j : ℚ) < i := by exact_mod_cast hij
    refine Ideal.pow_le_pow_right (Nat.ceil_le.2 ?_) (hA i j)
    have : 1 ≤ ⌈((0 : ℕ) + i - j : ℚ) / n⌉₊ :=
      Nat.one_le_ceil_iff.2 (div_pos (by push_cast; linarith) hn)
    refine le_trans ?_ (Nat.one_le_cast.2 this)
    rw [div_le_one hn]
    push_cast
    linarith

/-- A matrix `g` of the first step with diagonal entries `1` lies in the step `1`. -/
theorem mem_iwahoriFiltration_one_of_apply_self {g : GL (Fin n) R}
    (hg : g ∈ iwahoriFiltration n J 0) (hd : ∀ i, g i i = 1) : g ∈ iwahoriFiltration n J 1 := by
  rw [mem_iwahoriFiltration_iff_radicalPow] at hg ⊢
  exact mem_radicalPow_one hg fun i ↦ by simp [hd]

/-- Every step of the filtration is normalized by the first one. -/
theorem conj_mem_iwahoriFiltration {r : ℕ} {g x : GL (Fin n) R} (hg : g ∈ iwahoriFiltration n J 0)
    (hx : x ∈ iwahoriFiltration n J r) : g * x * g⁻¹ ∈ iwahoriFiltration n J r := by
  rw [mem_iwahoriFiltration_iff_radicalPow] at hg hx ⊢
  have hg := mem_radicalPow_zero_of_sub_one_mem hg
  have : (g * x * g⁻¹).val - 1 = g.val * (x.val - 1) * g⁻¹.val := by
    simp [mul_sub, sub_mul]
  exact this ▸ mul_mem_radicalPow_left (mul_mem_radicalPow_right hg hx) (inv_mem_radicalPow hg)

/-- For `g` and `h` in the steps `r` and `s`, the entries of `(g - 1) * (h - 1)` have the weights
prescribed by the step `r + s`. So `g * h` agrees with `g + h - 1` up to such entries. -/
theorem sub_one_mul_sub_one_apply_mem {r s : ℕ} {g h : GL (Fin n) R}
    (hg : g ∈ iwahoriFiltration n J r) (hh : h ∈ iwahoriFiltration n J s) (i j : Fin n) :
    ((g.val - 1) * (h.val - 1)) i j ∈ J ^ ⌈((r + s : ℕ) + i - j : ℚ) / n⌉₊ := by
  rw [mem_iwahoriFiltration_iff_radicalPow] at hg hh
  exact mem_radicalPow_iff.1 (mul_mem_radicalPow hg hh) i j

/-- The commutator of elements of the steps `s` and `r` lies in the step `s + r`. -/
theorem commutatorElement_mem_iwahoriFiltration {r s : ℕ} {g x : GL (Fin n) R}
    (hg : g ∈ iwahoriFiltration n J s) (hx : x ∈ iwahoriFiltration n J r) :
    ⁅g, x⁆ ∈ iwahoriFiltration n J (s + r) := by
  rw [mem_iwahoriFiltration_iff_radicalPow] at hg hx ⊢
  have h : ⁅g, x⁆.val - 1 =
      ((g.val - 1) * (x.val - 1) - (x.val - 1) * (g.val - 1)) * (g⁻¹.val * x⁻¹.val) := by
    have : (g.val - 1) * (x.val - 1) - (x.val - 1) * (g.val - 1) =
        g.val * x.val - x.val * g.val := by
      noncomm_ring
    rw [this, sub_mul, commutatorElement_def]
    simp [mul_assoc]
  rw [h]
  refine mul_mem_radicalPow_left (sub_mem (mul_mem_radicalPow hg hx)
    (add_comm r s ▸ mul_mem_radicalPow hx hg)) (mul_mem_radicalPow_right ?_ ?_)
  · exact inv_mem_radicalPow (mem_radicalPow_zero_of_sub_one_mem hg)
  · exact inv_mem_radicalPow (mem_radicalPow_zero_of_sub_one_mem hx)

/-- Two matrices of the first step whose difference has entries of the weights prescribed by the
step `r` are congruent modulo the step `r`. -/
theorem inv_mul_mem_iwahoriFiltration {r : ℕ} {g x : GL (Fin n) R}
    (hg : g ∈ iwahoriFiltration n J 0)
    (h : ∀ i j : Fin n, (x.val - g.val) i j ∈ J ^ ⌈(r + i - j : ℚ) / n⌉₊) :
    g⁻¹ * x ∈ iwahoriFiltration n J r := by
  rw [mem_iwahoriFiltration_iff_radicalPow] at hg ⊢
  have : (g⁻¹ * x).val - 1 = g⁻¹.val * (x.val - g.val) := by simp [mul_sub]
  exact this ▸ mul_mem_radicalPow_right
    (inv_mem_radicalPow (mem_radicalPow_zero_of_sub_one_mem hg)) (mem_radicalPow_iff.2 h)

/-- If `J` lies in the Jacobson radical, every matrix `A` with entries of the weights prescribed by
the step `r ≠ 0` is of the form `g - 1` for an element `g` of this step. -/
theorem exists_mem_iwahoriFiltration_coe_eq_one_add (hJ : J ≤ Ring.jacobson R) {r : ℕ} (hr : r ≠ 0)
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, A i j ∈ J ^ ⌈(r + i - j : ℚ) / n⌉₊) :
    ∃ g ∈ iwahoriFiltration n J r, g.val = 1 + A := by
  -- the entries on and below the diagonal lie in `J`
  have hA' {i j : Fin n} (hij : j ≤ i) : A i j ∈ J := by
    have hij : (j : ℚ) ≤ i := by exact_mod_cast hij
    have hr : (1 : ℚ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hr
    refine Ideal.pow_le_self (Nat.ceil_pos.2 (div_pos ?_ ?_)).ne' (hA i j)
    · linarith
    · exact_mod_cast i.pos
  have := isLocalHom_of_le_jacobson hJ
  have hdet : IsUnit (1 + A).det := by
    refine isUnit_det_of_isUpperTriangular_map (f := Ideal.Quotient.mk J) (fun i j hij ↦ ?_)
      fun i ↦ ?_
    · have hij : j < i := hij
      simpa [Matrix.one_apply_ne hij.ne'] using Ideal.Quotient.eq_zero_iff_mem.2 (hA' hij.le)
    · simp [Ideal.Quotient.eq_zero_iff_mem.2 (hA' le_rfl)]
  exact ⟨GeneralLinearGroup.mk'' _ hdet, fun i j ↦ by simpa using hA i j, by simp⟩

end TauCeti
