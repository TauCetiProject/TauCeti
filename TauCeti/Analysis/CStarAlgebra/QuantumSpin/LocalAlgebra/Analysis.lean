/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Unitization
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Analytic and positivity properties of local quantum spin algebras

This module extends `TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra.Basic` with:

* **Norm contractivity** (`TauCeti.QuantumSpin.l2_opNorm_inclusion_le`): over an `RCLike` field
  `𝕜`, the inclusion of local algebras `inclusion hA` is contractive in the Euclidean operator
  norm.
* **Local annihilation against positive semidefinite matrices**: over a star-ordered commutative
  ring `R` with a proper star, a local observable `O` on `A ⊆ Λ` annihilates a positive
  semidefinite matrix `P` from the left (resp. right) if and only if it annihilates
  `partialTrace hA P` from the left (resp. right)
  (`TauCeti.QuantumSpin.inclusion_mul_eq_zero_iff_mul_partialTrace_eq_zero`,
  `TauCeti.QuantumSpin.mul_inclusion_eq_zero_iff_partialTrace_mul_eq_zero`). Consequently,
  `inclusion hA O * P = 0` holds if and only if `range Oᴴ.mulVecLin ≤ ker (partialTrace hA P)`,
  and inclusion of reduced kernels `ker (partialTrace hA P) ≤ ker (partialTrace hA Q)` is
  equivalent to implication between left-annihilating local observables
  (`TauCeti.QuantumSpin.ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero`).
-/

public section

open Matrix

namespace TauCeti.QuantumSpin

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {A Λ : Finset L}

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

open scoped Matrix.Norms.L2Operator in
/-- Inclusion of local algebras is contractive in the Euclidean operator norm. -/
theorem l2_opNorm_inclusion_le (hA : A ⊆ Λ) (O : Matrix (A → S) (A → S) 𝕜) :
    ‖inclusion hA O‖ ≤ ‖O‖ :=
  NonUnitalStarAlgHom.norm_apply_le_of_continuous (𝕜 := 𝕜) (inclusion hA)
    (inclusion (R := 𝕜) hA).toLinearMap.continuous_of_finiteDimensional O

end RCLike

section StarOrderedRing

variable {R : Type*} [CommRing R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [IsProperStar R]

/-- A local observable annihilates a positive semidefinite matrix `P` from the left if and only if
it annihilates the partial trace `partialTrace hA P` from the left. -/
theorem inclusion_mul_eq_zero_iff_mul_partialTrace_eq_zero (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) R} (hP : P.PosSemidef) (O : Matrix (A → S) (A → S) R) :
    inclusion hA O * P = 0 ↔ O * partialTrace hA P = 0 := by
  constructor
  · intro h
    rw [← partialTrace_inclusion_mul, h, partialTrace_zero]
  · intro h
    set M := inclusion hA O * P * (inclusion hA O)ᴴ
    have hM_psd : M.PosSemidef := hP.mul_mul_conjTranspose_same (inclusion hA O)
    have hM_pt : partialTrace hA M = 0 := by
      have hM_eq : M = inclusion hA O * P * inclusion hA Oᴴ := by
        simp [M, ← star_eq_conjTranspose, map_star]
      rw [hM_eq, partialTrace_inclusion_mul_mul_inclusion, h, Matrix.zero_mul]
    have hM_zero : M = 0 :=
      hM_psd.eq_zero_of_trace_eq_zero (by rw [← trace_partialTrace hA, hM_pt, trace_zero])
    have hPmul : P * (inclusion hA O)ᴴ = 0 :=
      Matrix.ext_iff_mulVec.2 fun x ↦ by
        rw [zero_mulVec, ← mulVec_mulVec]
        refine hP.dotProduct_mulVec_zero_iff.1 ?_
        have hq : star ((inclusion hA O)ᴴ *ᵥ x) ⬝ᵥ (P *ᵥ ((inclusion hA O)ᴴ *ᵥ x)) =
            star x ⬝ᵥ (M *ᵥ x) := by
          rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
            mulVec_mulVec, mulVec_mulVec]
        rw [hq, hM_zero, zero_mulVec, dotProduct_zero]
    rw [← conjTranspose_eq_zero (M := P * (inclusion hA O)ᴴ), conjTranspose_mul,
      conjTranspose_conjTranspose, hP.isHermitian.eq] at hPmul
    exact hPmul

/-- A local observable annihilates a positive semidefinite matrix `P` from the right if and only if
it annihilates the partial trace `partialTrace hA P` from the right. -/
theorem mul_inclusion_eq_zero_iff_partialTrace_mul_eq_zero (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) R} (hP : P.PosSemidef) (O : Matrix (A → S) (A → S) R) :
    P * inclusion hA O = 0 ↔ partialTrace hA P * O = 0 := by
  have hL := inclusion_mul_eq_zero_iff_mul_partialTrace_eq_zero hA hP Oᴴ
  have h1 : P * inclusion hA O = 0 ↔ inclusion hA Oᴴ * P = 0 := by
    rw [← conjTranspose_eq_zero (M := P * inclusion hA O), conjTranspose_mul, hP.isHermitian.eq,
      ← star_eq_conjTranspose (inclusion hA O), ← map_star, star_eq_conjTranspose]
  have h2 : partialTrace hA P * O = 0 ↔ Oᴴ * partialTrace hA P = 0 := by
    rw [← conjTranspose_eq_zero (M := partialTrace hA P * O), conjTranspose_mul,
      ← partialTrace_conjTranspose, hP.isHermitian.eq]
  exact h1.trans (hL.trans h2.symm)

/-- A local observable `O` satisfies `inclusion hA O * P = 0` for positive semidefinite `P` if and
only if the range of `Oᴴ` is contained in the kernel of `partialTrace hA P`. -/
theorem inclusion_mul_eq_zero_iff_range_conjTranspose_le_ker_partialTrace (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) R} (hP : P.PosSemidef) (O : Matrix (A → S) (A → S) R) :
    inclusion hA O * P = 0 ↔
      LinearMap.range Oᴴ.mulVecLin ≤ LinearMap.ker (partialTrace hA P).mulVecLin := by
  rw [inclusion_mul_eq_zero_iff_mul_partialTrace_eq_zero hA hP,
    ← conjTranspose_eq_zero (M := O * partialTrace hA P), conjTranspose_mul,
    ← partialTrace_conjTranspose, hP.isHermitian.eq, mul_eq_zero_iff_range_mulVecLin_le_ker]

/-- For positive semidefinite matrices, inclusion of reduced kernels is equivalent to implication
between left-annihilating local observables. -/
theorem ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) R} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    LinearMap.ker (partialTrace hA P).mulVecLin ≤ LinearMap.ker (partialTrace hA Q).mulVecLin ↔
      ∀ O : Matrix (A → S) (A → S) R, inclusion hA O * P = 0 → inclusion hA O * Q = 0 := by
  constructor
  · intro hle O hzero
    rw [inclusion_mul_eq_zero_iff_range_conjTranspose_le_ker_partialTrace hA hP] at hzero
    rw [inclusion_mul_eq_zero_iff_range_conjTranspose_le_ker_partialTrace hA hQ]
    exact hzero.trans hle
  · intro h v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    rcases isEmpty_or_nonempty (A → S) with _ | ⟨⟨j₀⟩⟩
    · exact Subsingleton.elim _ _
    · let O : Matrix (A → S) (A → S) R := Matrix.of fun _ j ↦ star (v j)
      have hO_mul (T : Matrix (A → S) (A → S) R) :
          T * Oᴴ = Matrix.of fun i _ ↦ (T *ᵥ v) i := by
        ext i _
        simp [O, Matrix.mul_apply, mulVec, dotProduct]
      have hOP : inclusion hA O * P = 0 := by
        rw [inclusion_mul_eq_zero_iff_mul_partialTrace_eq_zero hA hP,
          ← conjTranspose_eq_zero (M := O * partialTrace hA P), conjTranspose_mul,
          ← partialTrace_conjTranspose, hP.isHermitian.eq, hO_mul, hv]
        ext i _
        simp
      have hOQ : inclusion hA O * Q = 0 := h O hOP
      rw [inclusion_mul_eq_zero_iff_mul_partialTrace_eq_zero hA hQ,
        ← conjTranspose_eq_zero (M := O * partialTrace hA Q), conjTranspose_mul,
        ← partialTrace_conjTranspose, hQ.isHermitian.eq, hO_mul] at hOQ
      ext i
      simpa using congrFun (congrFun hOQ i) j₀

end StarOrderedRing

end TauCeti.QuantumSpin
