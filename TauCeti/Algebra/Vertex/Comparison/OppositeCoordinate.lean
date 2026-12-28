/-
Copyright (c) 2026 Fedor K. Popov and Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra
public import TauCeti.Algebra.Vertex.Module.Basic
public import TauCeti.Algebra.DirectSum.HomogeneousExtend
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Module
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum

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

/-- A lower bound on the grading gives the precise vanishing range for a homogeneous state. -/
theorem L_one_pow_eq_zero_of_lower_bound {N d : ℤ}
    (hN : ∀ e : ℤ, e < N → A.grading e = ⊥) {v : V} (hv : v ∈ A.grading d)
    (j : ℕ) (hj : d - N < (j : ℤ)) : (A.L 1 ^ j) v = 0 := by
  -- Derive degree −1 from the actual Virasoro commutator and L(0) eigenspaces.
  have hL : (A.L 1).IsHomogeneous A.grading A.grading (-1 : ℤ) := by
    rw [LinearMap.isHomogeneous_def]
    intro d v hv
    change A.L 1 v ∈ A.grading (d - 1)
    rw [A.grading_eq_eigenspace_L_zero, Module.End.mem_eigenspace_iff]
    have h := LinearMap.congr_fun (A.lie_L 0 1) v
    norm_num only [Int.cast_zero, Int.cast_one, zero_sub, Int.zero_add,
      Int.one_ne_zero, ite_false, add_zero] at h
    simp only [Ring.lie_def, mul_apply_eq_comp, LinearMap.sub_apply,
      LinearMap.smul_apply, A.L_zero_apply hv, map_smul] at h
    rw [sub_eq_iff_eq_add] at h
    rw [h, Int.cast_sub, Int.cast_one]
    module
  have h : (A.L 1 ^ j) v ∈ A.grading (d - (j : ℤ)) := by
    simpa [nsmul_eq_mul, sub_eq_add_neg] using (hL.pow j).map_mem hv
  rw [hN _ (by omega)] at h
  exact (Submodule.mem_bot K).mp h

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
theorem oppositeCoordinateLift_single (N e : ℤ) (v : V) :
    A.oppositeCoordinateLift N (Finsupp.single e v) =
      Finsupp.mapDomain (fun k : ℤ ↦ k - e) (A.oppositeCoordinateWithBound N v) := by
  simp only [oppositeCoordinateLift, Finsupp.lsum_single, LinearMap.comp_apply,
    Finsupp.lmapDomain_apply]

private theorem oppositeCoordinate_factorial_convolution (r : ℕ) :
    (∑ j ∈ Finset.range (r + 1),
      (-1 : K) ^ j * (j.factorial : K)⁻¹ * ((r - j).factorial : K)⁻¹) =
        if r = 0 then 1 else 0 := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range (r + 1)) :
      (-1 : K) ^ j * (j.factorial : K)⁻¹ * ((r - j).factorial : K)⁻¹ =
        (r.factorial : K)⁻¹ * ((-1 : K) ^ j * 1 ^ (r - j) * (r.choose j : K)) := by
    rw [Nat.cast_choose K (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj)]
    have h : (r.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    simp only [one_pow, mul_one]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow]
  by_cases hr : r = 0
  · subst r; simp
  · simp [hr]

/-- The full second transformation of a homogeneous state is a finite double expansion.
The second weight is `d - j`; both cutoffs may be taken at the original state weight. -/
theorem oppositeCoordinateLift_homogeneous {N d : ℤ}
    (hN : ∀ e : ℤ, e < N → A.grading e = ⊥) {v : V} (hv : v ∈ A.grading d)
    (q : ℕ) (hq : d - N < (q : ℤ)) :
    A.oppositeCoordinateLift N (A.oppositeCoordinateHomogeneous d q v) =
      ∑ j ∈ Finset.range q, ∑ i ∈ Finset.range q,
        Finsupp.single ((i + j : ℕ) : ℤ)
          (((-1 : K) ^ j * (j.factorial : K)⁻¹ * (i.factorial : K)⁻¹) •
            (A.L 1 ^ (i + j)) v) := by
  rw [A.oppositeCoordinateHomogeneous_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hjv : (A.L 1 ^ j) v ∈ A.grading (d - (j : ℤ)) := by
    rw [A.L_def]
    norm_num only [Int.reduceAdd]
    simpa [nsmul_eq_mul, sub_eq_add_neg] using
      (((A.hasWeight_field A.conformalVector_mem_grading_two).isHomogeneous 2).pow j).map_mem hv
  rw [oppositeCoordinateLift_single, map_smul,
    A.oppositeCoordinateWithBound_apply_of_mem N hjv]
  rw [A.oppositeCoordinateHomogeneous_cutoff_independent hN
    hjv
    (q := (d - (j : ℤ) - N).toNat + 1) (r := q) (by omega) (by omega)]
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
      rw [zpow_sub₀ (by simp), zpow_natCast]
      rw [div_eq_mul_inv, ← inv_pow]
      simp only [inv_neg, inv_one]
      have h : (-1 : K) ^ d * (-1 : K) ^ d = 1 := by
        rw [← mul_zpow]
        simp
      rw [← mul_assoc, h, one_mul]
    rw [hsign]
  rw [hs]

private theorem oppositeCoordinate_regroup {N d : ℤ}
    (hN : ∀ e : ℤ, e < N → A.grading e = ⊥) {v : V} (hv : v ∈ A.grading d)
    (q : ℕ) (hq : d - N < (q : ℤ)) :
    (∑ j ∈ Finset.range q, ∑ i ∈ Finset.range q,
      Finsupp.single ((i + j : ℕ) : ℤ)
        (((-1 : K) ^ j * (j.factorial : K)⁻¹ * (i.factorial : K)⁻¹) •
          (A.L 1 ^ (i + j)) v)) =
    ∑ r ∈ Finset.range q, ∑ j ∈ Finset.range (r + 1), Finsupp.single (r : ℤ)
      (((-1 : K) ^ j * (j.factorial : K)⁻¹ * ((r - j).factorial : K)⁻¹) •
        (A.L 1 ^ r) v) := by
  classical
  let f (j i : ℕ) := Finsupp.single ((i + j : ℕ) : ℤ)
    (((-1 : K) ^ j * (j.factorial : K)⁻¹ * (i.factorial : K)⁻¹) •
      (A.L 1 ^ (i + j)) v)
  let s := (Finset.range q ×ˢ Finset.range q).filter fun p ↦ p.1 + p.2 < q
  have hdiscard : ∑ p ∈ s, f p.1 p.2 =
      ∑ p ∈ Finset.range q ×ˢ Finset.range q, f p.1 p.2 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hpP hp
    have hpq : q ≤ p.1 + p.2 := by
      have h : ¬ p.1 + p.2 < q := fun h ↦ hp (Finset.mem_filter.mpr ⟨hpP, h⟩)
      omega
    simp only [f, A.L_one_pow_eq_zero_of_lower_bound hN hv (p.2 + p.1) (by omega),
      smul_zero, Finsupp.single_zero]
  have hreindex : (∑ r ∈ Finset.range q, ∑ j ∈ Finset.range (r + 1), f j (r - j)) =
      ∑ p ∈ s, f p.1 p.2 := by
    rw [Finset.sum_sigma']
    apply Finset.sum_bij (fun p _ ↦ (p.2, p.1 - p.2))
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_sigma, Finset.mem_range] at ha hb
      simp only [Prod.mk.injEq] at hab
      apply Sigma.ext
      · omega
      · simp only [heq_eq_eq]; exact hab.1
    · intro p hp
      simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · simp
    · intro p _; rfl
  change (∑ j ∈ Finset.range q, ∑ i ∈ Finset.range q, f j i) = _
  rw [← Finset.sum_product (f := fun p : ℕ × ℕ ↦ f p.1 p.2),
    ← hdiscard, ← hreindex]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro j hj
  dsimp [f]
  rw [Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
    ← Nat.cast_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

/-- Opposite coordinates applied twice recover every homogeneous state at Laurent exponent zero. -/
theorem oppositeCoordinateWithBound_involution_of_mem {N d : ℤ}
    (hN : ∀ e : ℤ, e < N → A.grading e = ⊥) {v : V} (hv : v ∈ A.grading d) :
    A.oppositeCoordinateLift N (A.oppositeCoordinateWithBound N v) = Finsupp.single 0 v := by
  rw [A.oppositeCoordinateWithBound_apply_of_mem N hv,
    A.oppositeCoordinateLift_homogeneous hN hv _ (by omega),
    A.oppositeCoordinate_regroup hN hv _ (by omega)]
  have hr (r : ℕ) : (∑ j ∈ Finset.range (r + 1), Finsupp.single (r : ℤ)
      (((-1 : K) ^ j * (j.factorial : K)⁻¹ * ((r - j).factorial : K)⁻¹) •
        (A.L 1 ^ r) v)) = if r = 0 then Finsupp.single 0 v else 0 := by
    change (∑ j ∈ Finset.range (r + 1), (Finsupp.lsingle (r : ℤ) : V →ₗ[K] ℤ →₀ V)
      (((-1 : K) ^ j * (j.factorial : K)⁻¹ * ((r - j).factorial : K)⁻¹) •
        (A.L 1 ^ r) v)) = _
    rw [← map_sum, ← Finset.sum_smul, oppositeCoordinate_factorial_convolution]
    split_ifs with h
    · subst r; simp
    · simp
  simp_rw [hr]
  simp

/-- The full two-coordinate coefficient involution on the native state space.
The statement includes zero and all finite mixed-weight states. -/
theorem oppositeCoordinateWithBound_involution {N : ℤ}
    (hN : ∀ e : ℤ, e < N → A.grading e = ⊥) :
    (A.oppositeCoordinateLift N).comp (A.oppositeCoordinateWithBound N) =
      Finsupp.lsingle 0 := by
  let _ := A.isInternal_grading.chooseDecomposition
  apply DirectSum.decompose_lhom_ext A.grading
  intro d
  apply LinearMap.ext
  intro v
  exact A.oppositeCoordinateWithBound_involution_of_mem hN v.property

section FieldCoefficients

variable {M : Type*} [AddCommGroup M] [Module K M]

open scoped VertexOperator

/-- The coefficient at exponent `k` in the field of a finite state Laurent polynomial,
with the field variable replaced by its inverse exactly once. -/
def inverseFieldCoefficient (F : V →ₗ[K] VertexOperator K M) (k : ℤ) :
    (ℤ →₀ V) →ₗ[K] Module.End K M :=
  Finsupp.lsum K fun e ↦
    (LinearMap.proj (e - k) : (ℤ → Module.End K M) →ₗ[K] Module.End K M).comp
      (HVertexOperator.coeff.comp F)

omit [CharZero K] in
/-- A state at exponent `e` contributes the native field mode `k - e - 1`. -/
theorem inverseFieldCoefficient_single (F : V →ₗ[K] VertexOperator K M)
    (k e : ℤ) (v : V) :
    inverseFieldCoefficient F k (Finsupp.single e v) = (F v)[[k - e - 1]] := by
  simp only [inverseFieldCoefficient, Finsupp.lsum_single, LinearMap.comp_apply]
  change HVertexOperator.coeff (F v) (e - k) = _
  rw [VertexOperator.coeff_eq_ncoeff,
    show -(e - k) - 1 = k - e - 1 by ring]

/-- Every exponent coefficient of the homogeneous opposite field, in the native mode convention.
No grading, spectral decomposition or contragredient action on the module is assumed. -/
theorem inverseFieldCoefficient_oppositeCoordinateHomogeneous
    (F : V →ₗ[K] VertexOperator K M) (d : ℤ) (q : ℕ) (v : V) (k : ℤ) :
    inverseFieldCoefficient F k (A.oppositeCoordinateHomogeneous d q v) =
      ∑ j ∈ Finset.range q, ((-1 : K) ^ d * (j.factorial : K)⁻¹) •
        (F ((A.L 1 ^ j) v))[[2 * d + k - (j : ℤ) - 1]] := by
  rw [A.oppositeCoordinateHomogeneous_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inverseFieldCoefficient_single]
  rw [show k - ((j : ℤ) - 2 * d) - 1 = 2 * d + k - (j : ℤ) - 1 by ring]
  simp only [map_smul, Pi.smul_apply]

/-- Pair every output mode with an arbitrary linear functional on the weak-module carrier.
At output mode `n`, the source mode is exactly `2d - n - 2 - j`, as in Definition 12.29. -/
theorem inverseFieldCoefficient_pairing
    (F : V →ₗ[K] VertexOperator K M) (d : ℤ) (q : ℕ) (v : V) (n : ℤ)
    (g : Module.Dual K M) (x : M) :
    g (inverseFieldCoefficient F (-n - 1) (A.oppositeCoordinateHomogeneous d q v) x) =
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
