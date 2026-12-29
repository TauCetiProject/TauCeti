/-
Copyright (c) 2026 Fedor K. Popov and Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra
public import TauCeti.Algebra.Vertex.Comparison.Fields
public import TauCeti.Algebra.DirectSum.HomogeneousExtend
import TauCeti.Algebra.Ring.Parity
import TauCeti.Data.Nat.Factorial.NatCast

/-!
# Opposite-coordinate state coefficients

The native integer grading is bounded below, and need not be nonnegative.
The Virasoro commutator lowers the weight under `L(1)`, making its exponential
on each state a finite Laurent expansion.

The coefficient convention follows Fedor Popov and Leonardo Rastelli's
Lean companion book, with Claude, revision faedf8eb9e3fe275d3ac09e645aac694e496e965,
Section 12.7, Definition 12.29, and the maintained contragredient action at
revision 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1.
Leonardo Rastelli supplied the informal mathematics.
Tau Ceti integration aided by Muse Spark and Codex.
-/

public section

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebraAxioms K V)

noncomputable section

open scoped BigOperators

/-- The finite opposite-coordinate expansion at weight `d`, with a supplied cutoff.
Its inputs are restricted to the weight space when assembling the all-state transform. -/
def oppositeCoordinateHomogeneous (d : ℤ) (q : ℕ) : V →ₗ[K] (ℤ →₀ V) :=
  ∑ j ∈ Finset.range q,
    (Finsupp.lsingle ((j : ℤ) - 2 * d)).comp
      (((-1 : K) ^ d * (j.factorial : K)⁻¹) • (A.L 1 ^ j))

/-- Each term is at Laurent exponent `j - 2d`, with the native `L(1)` iterate as state. -/
theorem oppositeCoordinateHomogeneous_apply (d : ℤ) (q : ℕ) (v : V) :
    A.oppositeCoordinateHomogeneous d q v =
      ∑ j ∈ Finset.range q, Finsupp.single ((j : ℤ) - 2 * d)
        (((-1 : K) ^ d * (j.factorial : K)⁻¹) • (A.L 1 ^ j) v) := by
  simp only [oppositeCoordinateHomogeneous, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, Finsupp.lsingle_apply]

/-- Enlarging any valid cutoff leaves the entire Laurent polynomial unchanged. -/
theorem oppositeCoordinateHomogeneous_eq_of_le {N d : ℤ}
    (hN : ∀ e : ℤ, e < N → A.grading e = ⊥) {v : V} (hv : v ∈ A.grading d)
    {q r : ℕ} (hq : d - N < (q : ℤ)) (hqr : q ≤ r) :
    A.oppositeCoordinateHomogeneous d q v = A.oppositeCoordinateHomogeneous d r v := by
  rw [oppositeCoordinateHomogeneous_apply, oppositeCoordinateHomogeneous_apply]
  apply Finset.sum_subset (Finset.range_mono hqr)
  intro j _ hj
  have hqj : q ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
  rw [A.L_one_pow_eq_zero_of_lower_bound hN hv j (by omega), smul_zero,
    Finsupp.single_zero]

/-- Two arbitrary valid cutoffs give the same homogeneous opposite-coordinate transform. -/
theorem oppositeCoordinateHomogeneous_cutoff_independent {N d : ℤ}
    (hN : ∀ e : ℤ, e < N → A.grading e = ⊥) {v : V} (hv : v ∈ A.grading d)
    {q r : ℕ} (hq : d - N < (q : ℤ)) (hr : d - N < (r : ℤ)) :
    A.oppositeCoordinateHomogeneous d q v = A.oppositeCoordinateHomogeneous d r v := by
  exact (A.oppositeCoordinateHomogeneous_eq_of_le hN hv hq (Nat.le_max_left q r)).trans
    (A.oppositeCoordinateHomogeneous_eq_of_le hN hv hr (Nat.le_max_right q r)).symm

/-- Assemble the finite homogeneous expansions along the native internal direct sum.
The parameter `N` is used as an actual lower bound in the correctness theorems. -/
def oppositeCoordinateWithBound (N : ℤ) : V →ₗ[K] (ℤ →₀ V) :=
  letI := A.isInternal_grading.chooseDecomposition
  DirectSum.homogeneousExtend A.grading fun d ↦
    (A.oppositeCoordinateHomogeneous d ((d - N).toNat + 1)).comp (A.grading d).subtype

/-- On a homogeneous state the all-state map is its finite Laurent expansion. -/
theorem oppositeCoordinateWithBound_apply_of_mem (N : ℤ) {d : ℤ} {v : V}
    (hv : v ∈ A.grading d) :
    A.oppositeCoordinateWithBound N v =
      A.oppositeCoordinateHomogeneous d ((d - N).toNat + 1) v := by
  let _ := A.isInternal_grading.chooseDecomposition
  rw [oppositeCoordinateWithBound, DirectSum.homogeneousExtend_of_mem A.grading _ hv,
    LinearMap.comp_apply, Submodule.subtype_apply]

/-- The all-state Laurent map is independent of the grading lower bound.
Linearity includes the zero state and every finite mixed-weight state. -/
theorem oppositeCoordinateWithBound_independent {N M : ℤ}
    (hN : ∀ e : ℤ, e < N → A.grading e = ⊥)
    (hM : ∀ e : ℤ, e < M → A.grading e = ⊥) :
    A.oppositeCoordinateWithBound N = A.oppositeCoordinateWithBound M := by
  let _ := A.isInternal_grading.chooseDecomposition
  apply DirectSum.decompose_lhom_ext A.grading
  intro d
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]
  rw [A.oppositeCoordinateWithBound_apply_of_mem N v.property,
    A.oppositeCoordinateWithBound_apply_of_mem M v.property]
  exact (A.oppositeCoordinateHomogeneous_eq_of_le hN v.property (by omega)
    (Nat.le_max_left ((d - N).toNat + 1) ((d - M).toNat + 1))).trans
    (A.oppositeCoordinateHomogeneous_eq_of_le hM v.property (by omega)
      (Nat.le_max_right ((d - N).toNat + 1) ((d - M).toNat + 1))).symm

/-- Apply the outer opposite transform to state coefficients while inverting the
inner Laurent coordinate. Exponents are shifted, not inverted a second time. -/
def oppositeCoordinateLift (N : ℤ) : (ℤ →₀ V) →ₗ[K] (ℤ →₀ V) :=
  Finsupp.lsum K fun e ↦
    (Finsupp.lmapDomain V K fun k : ℤ ↦ k - e).comp (A.oppositeCoordinateWithBound N)

/-- The two-coordinate transform on a single inner state coefficient. -/
@[simp]
theorem oppositeCoordinateLift_single (N e : ℤ) (v : V) :
    A.oppositeCoordinateLift N (Finsupp.single e v) =
      Finsupp.mapDomain (fun k : ℤ ↦ k - e) (A.oppositeCoordinateWithBound N v) := by
  simp only [oppositeCoordinateLift, Finsupp.lsum_single, LinearMap.comp_apply,
    Finsupp.lmapDomain_apply]

/-- The second transformation of a homogeneous state has a triangular finite expansion.
Its second cutoff is determined by the actual shifted weight `d - j`; no lower-bound assumption
is needed for this identity between the truncated transforms. -/
theorem oppositeCoordinateLift_homogeneous (N : ℤ) {d : ℤ} {v : V}
    (hv : v ∈ A.grading d) :
    A.oppositeCoordinateLift N (A.oppositeCoordinateWithBound N v) =
      ∑ j ∈ Finset.range ((d - N).toNat + 1),
        ∑ i ∈ Finset.range (((d - N).toNat + 1) - j),
          Finsupp.single ((i + j : ℕ) : ℤ)
            (((-1 : K) ^ j * (j.factorial : K)⁻¹ * (i.factorial : K)⁻¹) •
              (A.L 1 ^ (i + j)) v) := by
  rw [A.oppositeCoordinateWithBound_apply_of_mem N hv]
  rw [A.oppositeCoordinateHomogeneous_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjv : (A.L 1 ^ j) v ∈ A.grading (d - (j : ℤ)) := by
    simpa only [sub_eq_add_neg] using (A.L_one_pow_isHomogeneous j).map_mem hv
  rw [oppositeCoordinateLift_single, map_smul,
    A.oppositeCoordinateWithBound_apply_of_mem N hjv]
  have hqj : (d - (j : ℤ) - N).toNat + 1 = (d - N).toNat + 1 - j := by
    have hj := Finset.mem_range.mp hj
    by_cases hd : N ≤ d
    · omega
    · have : j = 0 := by omega
      subst j
      simp
  rw [hqj]
  rw [A.oppositeCoordinateHomogeneous_apply, ← Finsupp.lmapDomain_apply V K,
    map_smul, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.smul_single]
  rw [show (i : ℤ) - 2 * (d - (j : ℤ)) - ((j : ℤ) - 2 * d) = (i + j : ℕ) by push_cast; ring]
  rw [smul_smul, ← mul_apply_eq_comp, ← pow_add]
  have hs : ((-1 : K) ^ d * (j.factorial : K)⁻¹) *
      ((-1 : K) ^ (d - (j : ℤ)) * (i.factorial : K)⁻¹) =
      (-1 : K) ^ j * (j.factorial : K)⁻¹ * (i.factorial : K)⁻¹ := by
    rw [show ((-1 : K) ^ d * (j.factorial : K)⁻¹) *
        ((-1 : K) ^ (d - (j : ℤ)) * (i.factorial : K)⁻¹) =
        ((-1 : K) ^ d * (-1 : K) ^ (d - (j : ℤ))) *
        (j.factorial : K)⁻¹ * (i.factorial : K)⁻¹ by ring]
    have hsign : (-1 : K) ^ d * (-1 : K) ^ (d - (j : ℤ)) = (-1 : K) ^ j := by
      rw [TauCeti.neg_one_zpow_sub, ← mul_assoc,
        TauCeti.neg_one_zpow_mul_neg_one_zpow, one_mul, zpow_natCast]
    rw [hsign]
  rw [hs]

/-- The truncated transforms applied twice recover every homogeneous state at exponent zero.
The weight-dependent cutoffs form a triangle, so cancellation holds for every `N`. -/
theorem oppositeCoordinateWithBound_involution_of_mem (N : ℤ) {d : ℤ}
    {v : V} (hv : v ∈ A.grading d) :
    A.oppositeCoordinateLift N (A.oppositeCoordinateWithBound N v) = Finsupp.single 0 v := by
  rw [A.oppositeCoordinateLift_homogeneous N hv, ← Finset.sum_range_diag_flip]
  have hr (r : ℕ) : (∑ j ∈ Finset.range (r + 1), Finsupp.single ((r - j + j : ℕ) : ℤ)
      (((-1 : K) ^ j * (j.factorial : K)⁻¹ * ((r - j).factorial : K)⁻¹) •
        (A.L 1 ^ (r - j + j)) v)) = if r = 0 then Finsupp.single 0 v else 0 := by
    have hterms : (∑ j ∈ Finset.range (r + 1), Finsupp.single ((r - j + j : ℕ) : ℤ)
        (((-1 : K) ^ j * (j.factorial : K)⁻¹ * ((r - j).factorial : K)⁻¹) •
          (A.L 1 ^ (r - j + j)) v)) = ∑ j ∈ Finset.range (r + 1), Finsupp.single (r : ℤ)
        (((-1 : K) ^ j * (j.factorial : K)⁻¹ * ((r - j).factorial : K)⁻¹) •
          (A.L 1 ^ r) v) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rw [hterms]
    rw [← Finsupp.single_finsetSum, ← Finset.sum_smul]
    have hfactorial := TauCeti.sum_range_neg_one_pow_mul_ringInverse_factorial
      (show IsUnit (r.factorial : K) from
        isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.factorial_ne_zero r))
    rw [← Finset.sum_range_reflect] at hfactorial
    have hscalar : (∑ j ∈ Finset.range (r + 1),
        (-1 : K) ^ j * (j.factorial : K)⁻¹ * ((r - j).factorial : K)⁻¹) =
          if r = 0 then 1 else 0 := by
      refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans hfactorial
      rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
        Ring.inverse_eq_inv, Ring.inverse_eq_inv]
      ring
    rw [hscalar]
    split_ifs with h
    · subst r; simp
    · simp
  simp_rw [hr]
  simp

/-- The full two-coordinate coefficient involution on the native state space.
The statement includes zero and all finite mixed-weight states, for every cutoff parameter `N`.
A valid grading lower bound is needed to identify this with the full opposite field, not for
this cancellation of the truncated transforms. -/
theorem oppositeCoordinateWithBound_involution (N : ℤ) :
    (A.oppositeCoordinateLift N).comp (A.oppositeCoordinateWithBound N) =
      Finsupp.lsingle 0 := by
  let _ := A.isInternal_grading.chooseDecomposition
  apply DirectSum.decompose_lhom_ext A.grading
  intro d
  apply LinearMap.ext
  intro v
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lsingle_apply] using
    A.oppositeCoordinateWithBound_involution_of_mem N v.property

section FieldCoefficients

variable {M : Type*} [AddCommGroup M] [Module K M]

open scoped VertexOperator

/-- Every exponent coefficient of the cutoff-`q` opposite-coordinate expansion, in the native
mode convention. For a state of weight `d`, a valid grading lower bound `N` and `q > d - N`,
this is the full opposite field. No grading or contragredient action on the module is assumed. -/
theorem inverseFieldCoefficient_oppositeCoordinateHomogeneous
    (F : V →ₗ[K] VertexOperator K M) (d : ℤ) (q : ℕ) (v : V) (k : ℤ) :
    LinearMap.inverseFieldCoefficient F k (A.oppositeCoordinateHomogeneous d q v) =
      ∑ j ∈ Finset.range q, ((-1 : K) ^ d * (j.factorial : K)⁻¹) •
        (F ((A.L 1 ^ j) v))[[2 * d + k - (j : ℤ) - 1]] := by
  rw [A.oppositeCoordinateHomogeneous_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.inverseFieldCoefficient_single]
  rw [show k - ((j : ℤ) - 2 * d) - 1 = 2 * d + k - (j : ℤ) - 1 by ring]
  simp only [map_smul, Pi.smul_apply]

/-- Pair every output mode with an arbitrary linear functional on the weak-module carrier.
At output mode `n`, the source mode is exactly `2d - n - 2 - j`, as in Definition 12.29. -/
theorem inverseFieldCoefficient_pairing
    (F : V →ₗ[K] VertexOperator K M) (d : ℤ) (q : ℕ) (v : V) (n : ℤ)
    (g : Module.Dual K M) (x : M) :
    g (LinearMap.inverseFieldCoefficient F (-n - 1) (A.oppositeCoordinateHomogeneous d q v) x) =
      ∑ j ∈ Finset.range q, ((-1 : K) ^ d * (j.factorial : K)⁻¹) •
        g (((F ((A.L 1 ^ j) v))[[2 * d - n - 2 - (j : ℤ)]]) x) := by
  rw [A.inverseFieldCoefficient_oppositeCoordinateHomogeneous]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [show 2 * d + (-n - 1) - (j : ℤ) - 1 = 2 * d - n - 2 - (j : ℤ) by ring]

end FieldCoefficients

end

end TauCeti.VertexOperatorAlgebraAxioms
