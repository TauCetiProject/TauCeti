/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
import Mathlib.Analysis.CStarAlgebra.Unitization
import TauCeti.Analysis.Matrix.PosSemidef.Cone
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Analytic and positivity properties of local quantum spin algebras

Over an `RCLike` field `𝕜`, this module extends `TauCeti.QuantumSpin.LocalAlgebra` with:

* **Norm contractivity** (`TauCeti.QuantumSpin.l2_opNorm_inclusion_le`): the inclusion of local
  algebras `inclusion hA` is contractive in the Euclidean operator norm.
* **Local annihilation against positive semidefinite matrices**: a local observable `O` on `A ⊆ Λ`
  annihilates a positive semidefinite matrix `P` from the left (resp. right) if and only if it
  annihilates `partialTrace hA P` from the left (resp. right)
  (`TauCeti.QuantumSpin.inclusion_mul_eq_zero_iff_mul_partialTrace_eq_zero`,
  `TauCeti.QuantumSpin.mul_inclusion_eq_zero_iff_partialTrace_mul_eq_zero`). Consequently,
  `inclusion hA O * P = 0` holds if and only if `range Oᴴ.mulVecLin ≤ ker (partialTrace hA P)`,
  and inclusion of reduced kernels `ker (partialTrace hA P) ≤ ker (partialTrace hA Q)` is
  equivalent to implication between left-annihilating local observables
  (`TauCeti.QuantumSpin.ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero`).
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti.QuantumSpin

variable {L S 𝕜 : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] [RCLike 𝕜] {A Λ : Finset L}

open scoped Matrix.Norms.L2Operator in
/-- Inclusion of local algebras is contractive in the Euclidean operator norm. -/
theorem l2_opNorm_inclusion_le (hA : A ⊆ Λ) (O : Matrix (A → S) (A → S) 𝕜) :
    ‖inclusion hA O‖ ≤ ‖O‖ :=
  NonUnitalStarAlgHom.norm_apply_le_of_continuous (𝕜 := 𝕜) (inclusion hA)
    (inclusion (R := 𝕜) hA).toLinearMap.continuous_of_finiteDimensional O

/-- A local observable annihilates a positive semidefinite matrix `P` from the left if and only if
it annihilates the partial trace `partialTrace hA P` from the left. -/
theorem inclusion_mul_eq_zero_iff_mul_partialTrace_eq_zero (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (O : Matrix (A → S) (A → S) 𝕜) :
    inclusion hA O * P = 0 ↔ O * partialTrace hA P = 0 := by
  calc inclusion hA O * P = 0
      ↔ (inclusion hA O)ᴴ * inclusion hA O * P = 0 := (conjTranspose_mul_self_mul_eq_zero _ _).symm
    _ ↔ RCLike.re (((inclusion hA O)ᴴ * inclusion hA O * P).trace) = 0 :=
        ((posSemidef_conjTranspose_mul_self _).re_trace_mul_eq_zero_iff hP).symm
    _ ↔ RCLike.re ((Oᴴ * O * partialTrace hA P).trace) = 0 := by
        have hmap : (inclusion hA O)ᴴ * inclusion hA O = inclusion hA (Oᴴ * O) := by
          rw [← star_eq_conjTranspose, ← map_star, ← map_mul, star_eq_conjTranspose]
        rw [hmap, ← trace_partialTrace hA, partialTrace_inclusion_mul]
    _ ↔ Oᴴ * O * partialTrace hA P = 0 :=
        (posSemidef_conjTranspose_mul_self O).re_trace_mul_eq_zero_iff
          (hP.quantumSpinPartialTrace hA)
    _ ↔ O * partialTrace hA P = 0 := conjTranspose_mul_self_mul_eq_zero _ _

/-- A local observable annihilates a positive semidefinite matrix `P` from the right if and only if
it annihilates the partial trace `partialTrace hA P` from the right. -/
theorem mul_inclusion_eq_zero_iff_partialTrace_mul_eq_zero (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (O : Matrix (A → S) (A → S) 𝕜) :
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
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (O : Matrix (A → S) (A → S) 𝕜) :
    inclusion hA O * P = 0 ↔
      LinearMap.range Oᴴ.mulVecLin ≤ LinearMap.ker (partialTrace hA P).mulVecLin := by
  rw [inclusion_mul_eq_zero_iff_mul_partialTrace_eq_zero hA hP,
    ← conjTranspose_eq_zero (M := O * partialTrace hA P), conjTranspose_mul,
    ← partialTrace_conjTranspose, hP.isHermitian.eq, mul_eq_zero_iff_range_mulVecLin_le_ker]

/-- For positive semidefinite matrices, inclusion of reduced kernels is equivalent to implication
between left-annihilating local observables. -/
theorem ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    LinearMap.ker (partialTrace hA P).mulVecLin ≤ LinearMap.ker (partialTrace hA Q).mulVecLin ↔
      ∀ O : Matrix (A → S) (A → S) 𝕜, inclusion hA O * P = 0 → inclusion hA O * Q = 0 := by
  constructor
  · intro hle O hzero
    rw [inclusion_mul_eq_zero_iff_range_conjTranspose_le_ker_partialTrace hA hP] at hzero
    rw [inclusion_mul_eq_zero_iff_range_conjTranspose_le_ker_partialTrace hA hQ]
    exact hzero.trans hle
  · intro h
    obtain ⟨X, -, hX⟩ :=
      Matrix.exists_col_mem_insert_zero_and_span_range_col_eq
        (LinearMap.ker (partialTrace hA P).mulVecLin : Set ((A → S) → 𝕜))
    have hrange : LinearMap.range X.mulVecLin = LinearMap.ker (partialTrace hA P).mulVecLin := by
      rw [Matrix.range_mulVecLin, hX, Submodule.span_eq]
    have hXP : inclusion hA Xᴴ * P = 0 :=
      (inclusion_mul_eq_zero_iff_range_conjTranspose_le_ker_partialTrace hA hP Xᴴ).2 <| by
        rw [conjTranspose_conjTranspose, hrange]
    have hXQ :=
      (inclusion_mul_eq_zero_iff_range_conjTranspose_le_ker_partialTrace hA hQ Xᴴ).1 (h Xᴴ hXP)
    rwa [conjTranspose_conjTranspose, hrange] at hXQ

end TauCeti.QuantumSpin
