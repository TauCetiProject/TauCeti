/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.Cone
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL
import TauCeti.LinearAlgebra.Matrix.Rank.Kernel.ConjTranspose

/-!
# Partial-trace identities, local expectations, and annihilation criteria

This file extends `TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra` with reusable
partial-trace, expectation, and kernel-inclusion results that do not depend on topological quantum
order predicates or quantum error-correcting code theory:

* Local-algebra identities: `conjTranspose_inclusion`,
  `Matrix.IsHermitian.quantumSpinPartialTrace`, `partialTrace_single`,
  `partialTrace_diagonal_single`, `partialTrace_inclusion_union_right`,
  `partialTrace_inclusion_of_disjoint`, `ker_partialTrace_one`,
  `ker_partialTrace_inclusion_eq`, and `l2_opNorm_inclusion_le`.
* The normalized local expectation `localExpectation hA P O = (O * partialTrace hA P).trace /
  P.trace`, with linearity, adjoint compatibility, support and ambient inclusion invariance
  (`localExpectation_inclusion`, `localExpectation_inclusion_left`), positivity over star-ordered
  fields (`localExpectation_nonneg`), and the `ℓ²` operator-norm bound `‖localExpectation hA P O‖
  ≤ ‖O‖` for any positive semidefinite `P` (`norm_localExpectation_le`).
* Partial-trace annihilation and kernel-inclusion criteria over an `RCLike` field:
  `inclusion_mul_eq_zero_iff_mul_partialTrace`, `mul_inclusion_eq_zero_iff_partialTrace_mul`,
  `mul_inclusion_mul_eq_zero_iff_of_posSemidef`, `annihilates_local_of_ker_partialTrace_le`,
  `ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero`, and
  `Matrix.PosSemidef.ker_partialTrace_le_of_subset`.
-/

public section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TauCeti.QuantumSpin

section BasicIdentities

variable {L S R : Type*} [DecidableEq L] [Fintype S] {A A' B Λ Λ' Λ₁ Λ₂ : Finset L}

/-- The partial trace of a Hermitian matrix is Hermitian. -/
theorem _root_.Matrix.IsHermitian.quantumSpinPartialTrace [AddCommMonoid R] [StarAddMonoid R]
    (h : Λ ⊆ Λ') {X : Matrix (Λ' → S) (Λ' → S) R} (hX : X.IsHermitian) :
    (partialTrace h X).IsHermitian := by
  rw [IsHermitian, ← partialTrace_conjTranspose, hX.eq]

/-- The local-algebra inclusion commutes with conjugate transposition. -/
@[simp]
theorem conjTranspose_inclusion [CommSemiring R] [DecidableEq S] [StarRing R]
    (hA : A ⊆ Λ) (O : Matrix (A → S) (A → S) R) :
    (inclusion hA O)ᴴ = inclusion hA Oᴴ := by
  simp only [← star_eq_conjTranspose, map_star]

/-- The partial trace of a matrix unit `a • |s⟩⟨t|` over `Λ \ A` equals `a • |s|_A⟩⟨t|_A|` when
`s` and `t` agree off `A`, and `0` otherwise. -/
theorem partialTrace_single [CommSemiring R] [DecidableEq S] [StarRing R]
    (hA : A ⊆ Λ) (s t : Λ → S) (a : R) :
    partialTrace hA (Matrix.single s t a) =
      if ∀ i : Λ, (i : L) ∉ A → s i = t i then
        Matrix.single (Finset.restrict₂ (π := fun _ ↦ S) hA s)
          (Finset.restrict₂ (π := fun _ ↦ S) hA t) a
      else 0 := by
  refine Matrix.ext_iff_trace_mul_left.mpr fun y ↦ ?_
  rw [← partialTrace_inclusion_mul, trace_partialTrace, Matrix.trace_mul_single, inclusion_apply]
  have hagree : (∀ i : Λ, (i : L) ∉ A → t i = s i) ↔
      ∀ i : Λ, (i : L) ∉ A → s i = t i :=
    forall₂_congr fun _ _ ↦ eq_comm
  rw [if_congr hagree rfl rfl]
  split_ifs with h
  · rw [Matrix.trace_mul_single]
  · simp

/-- The partial trace of a single diagonal matrix unit `|σ₀⟩⟨σ₀|` is `|σ₀|_A⟩⟨σ₀|_A|`. -/
theorem partialTrace_diagonal_single [CommSemiring R] [DecidableEq S] [StarRing R]
    (hA : A ⊆ Λ) (σ₀ : Λ → S) :
    partialTrace hA (Matrix.diagonal (Set.indicator {σ₀} (1 : (Λ → S) → R))) =
      Matrix.diagonal (Set.indicator {Finset.restrict₂ (π := fun _ ↦ S) hA σ₀} 1) := by
  rw [Set.indicator_singleton, Pi.one_apply, Matrix.diagonal_single, partialTrace_single,
    ite_eq_left (fun _ _ ↦ rfl), ← Matrix.diagonal_single, Set.indicator_singleton, Pi.one_apply]

/-- Tracing out `Λ₂` from an observable supported on `Λ₂` in the union `Λ₁ ∪ Λ₂` of disjoint
regions gives `x.trace • 1`. -/
theorem partialTrace_inclusion_union_right [CommSemiring R] [DecidableEq S] [StarRing R]
    (hd : Disjoint Λ₁ Λ₂) (x : Matrix (Λ₂ → S) (Λ₂ → S) R) :
    partialTrace (Finset.subset_union_left : Λ₁ ⊆ Λ₁ ∪ Λ₂)
        (inclusion (Finset.subset_union_right : Λ₂ ⊆ Λ₁ ∪ Λ₂) x) =
      x.trace • 1 := by
  refine Matrix.ext_iff_trace_mul_left.mpr fun y ↦ ?_
  rw [← partialTrace_inclusion_mul, trace_partialTrace, trace_inclusion_mul_inclusion hd,
    mul_smul_comm, Matrix.mul_one, trace_smul, smul_eq_mul, mul_comm]

/-- Tracing out `Λ \ Λ₁` from an observable supported on a disjoint region `Λ₂ ⊆ Λ` yields a
scalar multiple of the identity, scaled by `x.trace` and the number of configurations outside
`Λ₁ ∪ Λ₂`. -/
theorem partialTrace_inclusion_of_disjoint [CommSemiring R] [DecidableEq S] [StarRing R]
    (h₁ : Λ₁ ⊆ Λ) (h₂ : Λ₂ ⊆ Λ) (hd : Disjoint Λ₁ Λ₂) (x : Matrix (Λ₂ → S) (Λ₂ → S) R) :
    partialTrace h₁ (inclusion h₂ x) =
      (Fintype.card ({i : Λ // (i : L) ∉ Λ₁ ∪ Λ₂} → S) : R) • x.trace • 1 := by
  have hU : Λ₁ ∪ Λ₂ ⊆ Λ := Finset.union_subset h₁ h₂
  rw [← partialTrace_partialTrace Finset.subset_union_left hU,
    ← inclusion_inclusion Finset.subset_union_right hU, partialTrace_inclusion,
    partialTrace_smul, partialTrace_inclusion_union_right hd]

/-- Over a characteristic-zero commutative semiring without zero divisors and with nonempty local
basis, `partialTrace hA 1` has trivial kernel. -/
theorem ker_partialTrace_one [CommSemiring R] [NoZeroDivisors R] [CharZero R] [Nonempty S]
    [DecidableEq S] (hA : A ⊆ Λ) :
    LinearMap.ker (partialTrace hA (1 : Matrix (Λ → S) (Λ → S) R)).mulVecLin = ⊥ := by
  ext v
  have hc : (Fintype.card ({i : Λ // (i : L) ∉ A} → S) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [LinearMap.mem_ker, mulVecLin_apply, partialTrace_one, smul_mulVec, one_mulVec,
    Submodule.mem_bot, funext_iff, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero,
    hc, false_or]

/-- Tracing out the complement of `A` from `inclusion hB Q` yields the same kernel as tracing out
`B \ A` from `Q`. -/
theorem ker_partialTrace_inclusion_eq [Semifield R] [CharZero R] [StarRing R] [Nonempty S]
    [DecidableEq S] (hAB : A ⊆ B) (hB : B ⊆ Λ) (Q : Matrix (B → S) (B → S) R) :
    LinearMap.ker (partialTrace (hAB.trans hB) (inclusion hB Q)).mulVecLin =
      LinearMap.ker (partialTrace hAB Q).mulVecLin := by
  rw [← partialTrace_partialTrace hAB hB, partialTrace_inclusion, partialTrace_smul]
  ext v
  simp [Nat.cast_eq_zero.not.mpr Fintype.card_ne_zero]

/-- The local-algebra inclusion is a contraction for the `ℓ²` operator norm. -/
theorem l2_opNorm_inclusion_le {𝕜 : Type*} [RCLike 𝕜] [DecidableEq S]
    (hA : A ⊆ Λ) (O : Matrix (A → S) (A → S) 𝕜) :
    ‖inclusion hA O‖ ≤ ‖O‖ := by
  have hcont : Continuous (inclusion (S := S) (R := 𝕜) hA) :=
    (inclusion (S := S) (R := 𝕜) hA).toAlgHom.toLinearMap.continuous_of_finiteDimensional
  exact NonUnitalStarAlgHom.norm_apply_le_of_continuous (𝕜 := 𝕜) (inclusion hA) hcont O

end BasicIdentities

section LocalExpectation

variable {L S R : Type*} [DecidableEq L] [Fintype S] {A A' Λ Λ' : Finset L}

/-- The normalized expectation value of a local observable `O` on `A` against a matrix `P` on `Λ`,
defined via the reduced operator `partialTrace hA P`. When `P` is a nonzero idempotent satisfying
TQO-1 on `A` over a characteristic-zero star field, this is the unique scalar `c` with
`P * inclusion hA O * P = c • P`. -/
noncomputable def localExpectation [Semifield R] (hA : A ⊆ Λ)
    (P : Matrix (Λ → S) (Λ → S) R) (O : Matrix (A → S) (A → S) R) : R :=
  (O * partialTrace hA P).trace / P.trace

theorem localExpectation_def [Semifield R] (hA : A ⊆ Λ)
    (P : Matrix (Λ → S) (Λ → S) R) (O : Matrix (A → S) (A → S) R) :
    localExpectation hA P O = (O * partialTrace hA P).trace / P.trace :=
  (rfl)

theorem localExpectation_eq_trace_inclusion_mul_div [Semifield R] [DecidableEq S] [StarRing R]
    (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R) (O : Matrix (A → S) (A → S) R) :
    localExpectation hA P O = (inclusion hA O * P).trace / P.trace := by
  rw [localExpectation_def, ← partialTrace_inclusion_mul, trace_partialTrace]

@[simp]
theorem localExpectation_zero [Semifield R] (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R) :
    localExpectation hA P 0 = 0 := by
  simp [localExpectation_def]

@[simp]
theorem localExpectation_add [Semifield R] (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R)
    (O₁ O₂ : Matrix (A → S) (A → S) R) :
    localExpectation hA P (O₁ + O₂) = localExpectation hA P O₁ + localExpectation hA P O₂ := by
  simp [localExpectation_def, add_mul, trace_add, add_div]

@[simp]
theorem localExpectation_smul [Semifield R] (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R)
    (a : R) (O : Matrix (A → S) (A → S) R) :
    localExpectation hA P (a • O) = a * localExpectation hA P O := by
  simp [localExpectation_def, trace_smul, smul_eq_mul, mul_div_assoc]

@[simp]
theorem localExpectation_sub [Field R] (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R)
    (O₁ O₂ : Matrix (A → S) (A → S) R) :
    localExpectation hA P (O₁ - O₂) = localExpectation hA P O₁ - localExpectation hA P O₂ := by
  simp [localExpectation_def, sub_mul, trace_sub, sub_div]

/-- Whenever `P.trace ≠ 0`, `localExpectation hA P 1 = 1`. -/
theorem localExpectation_one [Semifield R] [DecidableEq S] (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) R} (hP : P.trace ≠ 0) :
    localExpectation hA P 1 = 1 := by
  rw [localExpectation_def, Matrix.one_mul, trace_partialTrace, div_self hP]

/-- For a Hermitian `P`, `localExpectation` commutes with conjugate transposition. -/
theorem localExpectation_conjTranspose [Semifield R] [StarRing R] (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) R} (hP : P.IsHermitian) (O : Matrix (A → S) (A → S) R) :
    localExpectation hA P Oᴴ = star (localExpectation hA P O) := by
  rw [localExpectation_def, localExpectation_def, star_div₀]
  congr 1
  · rw [← trace_conjTranspose, conjTranspose_mul, ← partialTrace_conjTranspose, hP.eq,
      trace_mul_comm]
  · rw [← trace_conjTranspose, hP.eq]

/-- For Hermitian `P` and `O`, `localExpectation hA P O` is self-adjoint. -/
theorem isSelfAdjoint_localExpectation [Semifield R] [StarRing R] (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) R} (hP : P.IsHermitian) {O : Matrix (A → S) (A → S) R}
    (hO : O.IsHermitian) :
    IsSelfAdjoint (localExpectation hA P O) := by
  rw [IsSelfAdjoint, ← localExpectation_conjTranspose hA hP O, hO.eq]

/-- Support independence: `localExpectation` of an observable supported on `A' ⊆ A` is the same
whether computed on `A` or on `A'`. -/
@[simp]
theorem localExpectation_inclusion [Semifield R] [DecidableEq S] [StarRing R]
    (hA' : A' ⊆ A) (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R) (O : Matrix (A' → S) (A' → S) R) :
    localExpectation hA P (inclusion hA' O) = localExpectation (hA'.trans hA) P O := by
  rw [localExpectation_eq_trace_inclusion_mul_div,
    localExpectation_eq_trace_inclusion_mul_div, inclusion_inclusion]

/-- Ambient volume independence: enlarging the volume containing `P` does not change
`localExpectation`. -/
@[simp]
theorem localExpectation_inclusion_left [Semifield R] [CharZero R] [DecidableEq S] [StarRing R]
    [Nonempty S] (hA : A ⊆ Λ) (hΛ : Λ ⊆ Λ') (P : Matrix (Λ → S) (Λ → S) R)
    (O : Matrix (A → S) (A → S) R) :
    localExpectation (hA.trans hΛ) (inclusion hΛ P) O = localExpectation hA P O := by
  set c : R := (Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : R)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [localExpectation_def, localExpectation_def, ← partialTrace_partialTrace hA hΛ,
    partialTrace_inclusion, partialTrace_smul, mul_smul_comm, trace_smul, smul_eq_mul,
    ← trace_partialTrace hΛ (inclusion hΛ P), partialTrace_inclusion, trace_smul, smul_eq_mul,
    mul_div_mul_left _ _ hc]

/-- For positive semidefinite `P` and `O` over a star-ordered field, `localExpectation hA P O` is
nonnegative. -/
theorem localExpectation_nonneg [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [IsOrderedRing R] (hA : A ⊆ Λ) {P : Matrix (Λ → S) (Λ → S) R} (hP : P.PosSemidef)
    {O : Matrix (A → S) (A → S) R} (hO : O.PosSemidef) :
    0 ≤ localExpectation hA P O := by
  classical
  rw [localExpectation_def, div_eq_mul_inv]
  have hnum : 0 ≤ (O * partialTrace hA P).trace := by
    simpa using hO.trace_conjTranspose_mul_mul_mul_nonneg (hP.quantumSpinPartialTrace hA)
      (1 : Matrix (A → S) (A → S) R)
  have hden : 0 ≤ P.trace := hP.trace_nonneg
  have hinv : 0 ≤ P.trace⁻¹ := by
    obtain ht | ht := eq_or_ne P.trace 0
    · simp [ht]
    · have hcc : P.trace⁻¹ = star P.trace⁻¹ * P.trace * P.trace⁻¹ := by
        rw [star_inv₀, (IsSelfAdjoint.of_nonneg hden).star_eq, inv_mul_cancel₀ ht, one_mul]
      exact hcc ▸ star_left_conjugate_nonneg hden _
  exact mul_nonneg hnum hinv

/-- For any positive semidefinite `P` over an `RCLike` field, `‖localExpectation hA P O‖ ≤ ‖O‖` in
the `ℓ²` operator norm. -/
theorem norm_localExpectation_le {𝕜 : Type*} [RCLike 𝕜] [DecidableEq S] (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (O : Matrix (A → S) (A → S) 𝕜) :
    ‖localExpectation hA P O‖ ≤ ‖O‖ := by
  by_cases htr : P.trace = 0
  · simp [localExpectation_def, htr]
  · set ρ : Matrix (A → S) (A → S) 𝕜 := partialTrace hA P
    have hρ : ρ.PosSemidef := hP.quantumSpinPartialTrace hA
    let U : unitary (Matrix (A → S) (A → S) 𝕜) := hρ.isHermitian.eigenvectorUnitary
    let ev : (A → S) → ℝ := hρ.isHermitian.eigenvalues
    let D : Matrix (A → S) (A → S) 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ ev)
    let M : Matrix (A → S) (A → S) 𝕜 := (star U : Matrix _ _ 𝕜) * O * (U : Matrix _ _ 𝕜)
    have hspec : ρ = (U : Matrix _ _ 𝕜) * D * (star U : Matrix _ _ 𝕜) := by
      simpa only [Unitary.conjStarAlgAut_apply, D] using hρ.isHermitian.spectral_theorem
    have hnum_eq : (O * ρ).trace = ∑ i, M i i * (ev i : 𝕜) := by
      have hcyc : (O * ρ).trace = (M * D).trace := by
        rw [hspec]
        calc
          (O * ((U : Matrix _ _ 𝕜) * D * (star U : Matrix _ _ 𝕜))).trace
              = ((O * (U : Matrix _ _ 𝕜)) * D * (star U : Matrix _ _ 𝕜)).trace := by
                simp only [Matrix.mul_assoc]
          _ = ((star U : Matrix _ _ 𝕜) * (O * (U : Matrix _ _ 𝕜)) * D).trace :=
                trace_mul_cycle _ _ _
          _ = (M * D).trace := by simp only [M, Matrix.mul_assoc]
      rw [hcyc, trace, Finset.sum_congr rfl]
      intro i _
      simp [D, diag_apply, mul_diagonal]
    have htr_eq : P.trace = ((∑ i, ev i : ℝ) : 𝕜) := by
      have hρtr : ρ.trace = P.trace := trace_partialTrace hA P
      rw [← hρtr, hspec, trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
      simp [D, trace_diagonal]
    have hsum_nonneg : 0 ≤ ∑ i, ev i :=
      Finset.sum_nonneg fun i _ ↦ hρ.eigenvalues_nonneg i
    have hMnorm : ‖M‖ = ‖O‖ := by
      dsimp only [M]
      rw [CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]
    have hnum_le : ‖(O * ρ).trace‖ ≤ ‖O‖ * ‖P.trace‖ := by
      rw [hnum_eq, htr_eq, RCLike.norm_ofReal, abs_of_nonneg hsum_nonneg]
      calc
        ‖∑ i, M i i * (ev i : 𝕜)‖ ≤ ∑ i, ‖M i i * (ev i : 𝕜)‖ := norm_sum_le _ _
        _ = ∑ i, ‖M i i‖ * ev i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hρ.eigenvalues_nonneg i)]
        _ ≤ ∑ i, ‖M‖ * ev i := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (M.norm_apply_le_l2_opNorm i i) (hρ.eigenvalues_nonneg i)
        _ = ‖O‖ * ∑ i, ev i := by rw [← Finset.mul_sum, hMnorm]
    rw [localExpectation_def, norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr htr)).mpr hnum_le

end LocalExpectation

section PartialTraceAnnihilation

variable {L S 𝕜 : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] [RCLike 𝕜]
  {A A' Λ : Finset L}

private theorem mul_inclusion_eq_zero_iff_inclusion_conjTranspose_mul (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.IsHermitian) (O : Matrix (A → S) (A → S) 𝕜) :
    P * inclusion hA O = 0 ↔ inclusion hA Oᴴ * P = 0 := by
  have h : (inclusion hA Oᴴ * P)ᴴ = P * inclusion hA O := by
    rw [conjTranspose_mul, hP.eq, conjTranspose_inclusion, conjTranspose_conjTranspose]
  rw [← conjTranspose_eq_zero (M := P * inclusion hA O), ← h, conjTranspose_conjTranspose]

/-- For a positive semidefinite `P`, a local observable `O` on `A` annihilates `P` on the left if
and only if `O` annihilates the reduced operator `partialTrace hA P` on the left. -/
theorem inclusion_mul_eq_zero_iff_mul_partialTrace (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (O : Matrix (A → S) (A → S) 𝕜) :
    inclusion hA O * P = 0 ↔ O * partialTrace hA P = 0 := by
  constructor
  · intro h0
    have h1 : O * partialTrace hA P = partialTrace hA (inclusion hA O * P) :=
      (partialTrace_inclusion_mul hA O P).symm
    rw [h1, h0, partialTrace_zero]
  · intro h0
    have htr0 : (inclusion hA (Oᴴ * O) * P).trace = 0 := by
      rw [← trace_partialTrace hA, partialTrace_inclusion_mul, Matrix.mul_assoc, h0,
        Matrix.mul_zero, trace_zero]
    have hzero_mat : inclusion hA (Oᴴ * O) * P = 0 := by
      have hposO : (inclusion hA (Oᴴ * O)).PosSemidef := by
        rw [map_mul, ← conjTranspose_inclusion]
        exact posSemidef_conjTranspose_mul_self _
      exact (hposO.re_trace_mul_eq_zero_iff hP).mp (by rw [htr0, map_zero])
    rw [← conjTranspose_mul_self_mul_eq_zero (A := inclusion hA O) (B := P)]
    simpa [map_mul, ← conjTranspose_inclusion] using hzero_mat

/-- Right-multiplication version of `inclusion_mul_eq_zero_iff_mul_partialTrace`. -/
theorem mul_inclusion_eq_zero_iff_partialTrace_mul (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (O : Matrix (A → S) (A → S) 𝕜) :
    P * inclusion hA O = 0 ↔ partialTrace hA P * O = 0 := by
  rw [mul_inclusion_eq_zero_iff_inclusion_conjTranspose_mul hA hP.isHermitian O,
    inclusion_mul_eq_zero_iff_mul_partialTrace hA hP Oᴴ]
  have hr : (Oᴴ * partialTrace hA P)ᴴ = partialTrace hA P * O := by
    rw [conjTranspose_mul, (hP.isHermitian.quantumSpinPartialTrace hA).eq,
      conjTranspose_conjTranspose]
  rw [← conjTranspose_eq_zero (M := partialTrace hA P * O), ← hr, conjTranspose_conjTranspose]

/-- For positive semidefinite `P` and `O`, the compression `P * inclusion hA O * P` vanishes if
and only if `O * partialTrace hA P = 0`. -/
theorem mul_inclusion_mul_eq_zero_iff_of_posSemidef (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef)
    {O : Matrix (A → S) (A → S) 𝕜} (hO : O.PosSemidef) :
    P * inclusion hA O * P = 0 ↔ O * partialTrace hA P = 0 := by
  have hpos : 0 ≤ inclusion hA O := map_nonneg (inclusion hA) hO.nonneg
  have hstar : star P = P := by simpa [star_eq_conjTranspose] using hP.isHermitian.eq
  have hl : P * inclusion hA O * P = 0 ↔ inclusion hA O * P = 0 := by
    have := star_left_conjugate_eq_zero_iff (c := P) hpos
    rwa [hstar] at this
  rw [hl, inclusion_mul_eq_zero_iff_mul_partialTrace hA hP]

/-- If `ker (partialTrace hA P) ≤ ker (partialTrace hA Q)` for Hermitian `P` and positive
semidefinite `Q`, then every local observable on `A` annihilating `P` on the left also annihilates
`Q`. -/
theorem annihilates_local_of_ker_partialTrace_le (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.IsHermitian) (hQ : Q.PosSemidef)
    (hker : LinearMap.ker (partialTrace hA P).mulVecLin ≤
      LinearMap.ker (partialTrace hA Q).mulVecLin)
    (O : Matrix (A → S) (A → S) 𝕜) (hzero : inclusion hA O * P = 0) :
    inclusion hA O * Q = 0 := by
  have hOP : O * partialTrace hA P = 0 := by
    rw [← partialTrace_inclusion_mul hA O P, hzero, partialTrace_zero]
  rw [inclusion_mul_eq_zero_iff_mul_partialTrace hA hQ]
  exact (hP.quantumSpinPartialTrace hA).mul_eq_zero_of_ker_mulVecLin_le
    (hQ.quantumSpinPartialTrace hA).isHermitian hker hOP

/-- Converse characterization of reduced-kernel inclusion via local left annihilators, for
positive semidefinite `P` and `Q`. -/
theorem ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    LinearMap.ker (partialTrace hA P).mulVecLin ≤ LinearMap.ker (partialTrace hA Q).mulVecLin ↔
      ∀ O : Matrix (A → S) (A → S) 𝕜, inclusion hA O * P = 0 → inclusion hA O * Q = 0 := by
  refine ⟨annihilates_local_of_ker_partialTrace_le hA hP.isHermitian hQ, fun h v hv ↦ ?_⟩
  rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
  let O : Matrix (A → S) (A → S) 𝕜 := Matrix.vecMulVec v (star v)
  have hmul_zero (M : Matrix (A → S) (A → S) 𝕜) (hM : M.IsHermitian) :
      O * M = 0 ↔ v = 0 ∨ M *ᵥ v = 0 := by
    dsimp only [O]
    rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_eq_zero, ← hM.eq, Matrix.vecMul_conjTranspose]
    have hss : (star (star v) : (A → S) → 𝕜) = v := funext fun i ↦ star_star (v i)
    rw [hss, hM.eq]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (funext fun i ↦ by simpa using congrFun h i)
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (by simp [h])
  have hOP : O * partialTrace hA P = 0 :=
    (hmul_zero _ (hP.isHermitian.quantumSpinPartialTrace hA)).mpr (Or.inr hv)
  have hOQ : O * partialTrace hA Q = 0 := by
    rw [← inclusion_mul_eq_zero_iff_mul_partialTrace hA hQ]
    exact h O ((inclusion_mul_eq_zero_iff_mul_partialTrace hA hP O).mpr hOP)
  rcases (hmul_zero _ (hQ.isHermitian.quantumSpinPartialTrace hA)).mp hOQ with rfl | hQv
  · simp
  · exact hQv

omit [DecidableEq S] in
/-- Reduced-kernel inclusion is inherited by smaller subregions `A' ⊆ A` for positive semidefinite
`P` and `Q`. -/
theorem _root_.Matrix.PosSemidef.ker_partialTrace_le_of_subset {hA : A ⊆ Λ}
    {P Q : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hker : LinearMap.ker (partialTrace hA P).mulVecLin ≤
      LinearMap.ker (partialTrace hA Q).mulVecLin) (hA' : A' ⊆ A) :
    LinearMap.ker (partialTrace (hA'.trans hA) P).mulVecLin ≤
      LinearMap.ker (partialTrace (hA'.trans hA) Q).mulVecLin := by
  classical
  rw [ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero (hA'.trans hA) hP hQ]
  intro O hO
  have hO' : inclusion hA (inclusion hA' O) * P = 0 := by rwa [inclusion_inclusion]
  simpa only [inclusion_inclusion] using
    annihilates_local_of_ker_partialTrace_le hA hP.isHermitian hQ hker (inclusion hA' O) hO'

end PartialTraceAnnihilation

end TauCeti.QuantumSpin
