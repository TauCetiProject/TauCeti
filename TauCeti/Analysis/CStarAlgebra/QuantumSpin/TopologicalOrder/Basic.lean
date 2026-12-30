/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.InformationTheory.Coding.Quantum.Distance
public import TauCeti.InformationTheory.Coding.Quantum.KnillLaflamme
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Data.Matrix.Basis
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.Cone
import TauCeti.InformationTheory.Coding.Quantum.LocalOperator
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL
import TauCeti.LinearAlgebra.Matrix.Rank.Idempotent
import TauCeti.LinearAlgebra.Matrix.Rank.Kernel.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

/-!
# Local topological quantum order conditions

This file defines the two local topological quantum order conditions for finite quantum spin
systems on the native local algebras `TauCeti.QuantumSpin.inclusion` and
`TauCeti.QuantumSpin.partialTrace`:

* **TQO-1** (`TauCeti.QuantumSpin.IsLocallyIndistinguishable`): for a region `A ⊆ Λ` and a matrix
  `P` on `Λ` (typically a ground-state projector), every observable `O` supported on `A` satisfies
  `P * inclusion hA O * P = c • P` for some scalar `c`.
* **TQO-2** (`TauCeti.QuantumSpin.ReducedKernelsAgree`): for a region `A ⊆ Λ` and two matrices
  `P` and `Q` on `Λ` (typically the global ground-state projector and a local ground-state
  projector), the reduced operators `partialTrace hA P` and `partialTrace hA Q` have equal
  kernels. Notice that this requires equality of supports (kernels), not equality of normalized
  reduced density operators.

For TQO-1, we define the canonical scalar `TauCeti.QuantumSpin.localExpectation`, prove its
uniqueness whenever `P ≠ 0`, its linearity, adjoint compatibility, positivity, norm contraction
(with respect to the `ℓ²` C⋆-operator norm), invariance under shrinking `A` and enlarging `Λ`, and
independence of the choice of unit ground vector. Over `ℂ`, we connect TQO-1 directly to
`Submodule.IsDetectable`, `Submodule.IsCorrectable` (including the finite erasure basis of matrix
units), and `Submodule.DetectsUpTo` for qubit systems.

For TQO-2, we prove equivalence with equality of reduced ranges for Hermitian operators,
invariance under normalized partial traces and ambient inclusions, stability under shrinking `A`,
the local-annihilation consequence `inclusion hA O * P = 0 → inclusion hA O * Q = 0` (and its
converse), and the combined TQO-1 + TQO-2 annihilation of subtracted commuting local terms.
Concrete finite-qubit independence and non-vacuity witnesses live in
`TauCeti.Analysis.CStarAlgebra.QuantumSpin.TopologicalOrder.Examples`.

## References

* S. Bravyi, M. B. Hastings, and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, `arXiv:1001.0344v1`, §2.2 and Corollary 2.1, pp. 8–9.
* E. Knill and R. Laflamme, *A theory of quantum error-correcting codes*, Phys. Rev. A 55 (1997),
  §3, Theorems 3.1 and 3.2; `arXiv:quant-ph/9604034`.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace TauCeti.QuantumSpin

section TQO1Defs

variable {L S R : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
  [CommSemiring R] [StarRing R] {A A' Λ Λ' : Finset L}

/-- **Local indistinguishability (TQO-1)** of a matrix `P` on `Λ` with respect to a subregion
`A ⊆ Λ`: every observable `O` supported on `A` acts as a scalar multiple of `P` when compressed
to `P`, i.e., `P * inclusion hA O * P = c • P` for some `c : R`. -/
def IsLocallyIndistinguishable (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R) : Prop :=
  ∀ O : Matrix (A → S) (A → S) R, ∃ c : R, P * inclusion hA O * P = c • P

theorem isLocallyIndistinguishable_iff (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R) :
    IsLocallyIndistinguishable hA P ↔
      ∀ O : Matrix (A → S) (A → S) R, ∃ c : R, P * inclusion hA O * P = c • P :=
  Iff.rfl

theorem IsLocallyIndistinguishable.exists_mul_inclusion_mul_eq_smul {hA : A ⊆ Λ}
    {P : Matrix (Λ → S) (Λ → S) R} (h : IsLocallyIndistinguishable hA P)
    (O : Matrix (A → S) (A → S) R) :
    ∃ c : R, P * inclusion hA O * P = c • P :=
  h O

@[simp]
theorem isLocallyIndistinguishable_zero (hA : A ⊆ Λ) :
    IsLocallyIndistinguishable hA (0 : Matrix (Λ → S) (Λ → S) R) :=
  fun _ ↦ ⟨0, by simp⟩

/-- Every idempotent matrix is locally indistinguishable on the empty region. -/
theorem isLocallyIndistinguishable_empty {P : Matrix (Λ → S) (Λ → S) R}
    (hP : IsIdempotentElem P) :
    IsLocallyIndistinguishable (Finset.empty_subset Λ) P := by
  intro O
  let e₀ : ↥(∅ : Finset L) → S := fun i ↦ (Finset.notMem_empty _ i.property).elim
  have hO : O = O e₀ e₀ • 1 := by
    ext σ τ
    have hσ : σ = e₀ := funext fun i ↦ (Finset.notMem_empty _ i.property).elim
    have hτ : τ = e₀ := funext fun i ↦ (Finset.notMem_empty _ i.property).elim
    simp [hσ, hτ]
  refine ⟨O e₀ e₀, ?_⟩
  rw [hO, map_smul, map_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP.eq]
  congr 1; simp

/-- Local indistinguishability is inherited by every smaller subregion `A' ⊆ A`. -/
theorem IsLocallyIndistinguishable.mono {hA : A ⊆ Λ} {P : Matrix (Λ → S) (Λ → S) R}
    (h : IsLocallyIndistinguishable hA P) (hA' : A' ⊆ A) :
    IsLocallyIndistinguishable (hA'.trans hA) P := by
  intro O
  obtain ⟨c, hc⟩ := h (inclusion hA' O)
  exact ⟨c, by simpa only [inclusion_inclusion] using hc⟩

/-- Scaling `P` preserves local indistinguishability. -/
theorem IsLocallyIndistinguishable.smul {hA : A ⊆ Λ} {P : Matrix (Λ → S) (Λ → S) R}
    (h : IsLocallyIndistinguishable hA P) (a : R) :
    IsLocallyIndistinguishable hA (a • P) := by
  intro O
  obtain ⟨c, hc⟩ := h O
  refine ⟨a * c, ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hc, smul_smul, smul_smul, smul_smul]
  congr 1; rw [mul_comm (a * c) a, mul_assoc]

/-- Local indistinguishability is invariant under enlarging the ambient volume `Λ ⊆ Λ'`. -/
theorem isLocallyIndistinguishable_inclusion_iff [Nonempty S] (hA : A ⊆ Λ) (hΛ : Λ ⊆ Λ')
    (P : Matrix (Λ → S) (Λ → S) R) :
    IsLocallyIndistinguishable (hA.trans hΛ) (inclusion hΛ P) ↔
      IsLocallyIndistinguishable hA P := by
  refine forall_congr' fun O ↦ exists_congr fun c ↦ ?_
  rw [← inclusion_inclusion hA hΛ O, ← map_mul, ← map_mul, ← map_smul]
  exact (inclusion_injective hΛ).eq_iff

end TQO1Defs

section TQO1Field

variable {L S R : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
  [Field R] [StarRing R] {A Λ : Finset L}

/-- Scaling `P` by a nonzero scalar preserves and reflects local indistinguishability. -/
theorem isLocallyIndistinguishable_smul_iff (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R)
    {a : R} (ha : a ≠ 0) :
    IsLocallyIndistinguishable hA (a • P) ↔ IsLocallyIndistinguishable hA P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul a⟩
  simpa [smul_smul, inv_mul_cancel₀ ha] using h.smul a⁻¹

end TQO1Field

section LocalExpectation

variable {L S 𝕜 : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] [RCLike 𝕜]
  {A A' Λ : Finset L}

/-- Taking traces of `P * inclusion hA O * P = c • P` for an idempotent `P` relates `c` to the
reduced operator `partialTrace hA P`. -/
theorem trace_mul_partialTrace_eq_mul_trace_of_mul_inclusion_mul_eq_smul
    (hA : A ⊆ Λ) {P : Matrix (Λ → S) (Λ → S) 𝕜} (hP : IsIdempotentElem P)
    {O : Matrix (A → S) (A → S) 𝕜} {c : 𝕜} (hc : P * inclusion hA O * P = c • P) :
    (O * partialTrace hA P).trace = c * P.trace := by
  calc
    (O * partialTrace hA P).trace = (partialTrace hA (inclusion hA O * P)).trace := by
      rw [partialTrace_inclusion_mul]
    _ = (inclusion hA O * P).trace := trace_partialTrace hA _
    _ = (inclusion hA O * (P * P)).trace := by rw [hP.eq]
    _ = (P * inclusion hA O * P).trace := by
      rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    _ = (c • P).trace := by rw [hc]
    _ = c * P.trace := by rw [trace_smul, smul_eq_mul]

/-- Trace form of `P * inclusion hA O * P = c • P` in the ambient volume `Λ`. -/
theorem trace_inclusion_mul_eq_mul_trace_of_mul_inclusion_mul_eq_smul
    (hA : A ⊆ Λ) {P : Matrix (Λ → S) (Λ → S) 𝕜} (hP : IsIdempotentElem P)
    {O : Matrix (A → S) (A → S) 𝕜} {c : 𝕜} (hc : P * inclusion hA O * P = c • P) :
    (inclusion hA O * P).trace = c * P.trace := by
  rw [← trace_partialTrace hA, partialTrace_inclusion_mul]
  exact trace_mul_partialTrace_eq_mul_trace_of_mul_inclusion_mul_eq_smul hA hP hc

/-- The normalized expectation value of a local observable `O` on `A` against a matrix `P` on `Λ`,
defined via the reduced operator `partialTrace hA P`. When `P` is a nonzero star projection
satisfying TQO-1 on `A`, this is the unique scalar `c` with `P * inclusion hA O * P = c • P`. -/
noncomputable def localExpectation (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) 𝕜)
    (O : Matrix (A → S) (A → S) 𝕜) : 𝕜 :=
  (O * partialTrace hA P).trace / P.trace

omit [DecidableEq S] in
theorem localExpectation_def (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) 𝕜)
    (O : Matrix (A → S) (A → S) 𝕜) :
    localExpectation hA P O = (O * partialTrace hA P).trace / P.trace :=
  (rfl)

theorem localExpectation_eq_trace_inclusion_mul_div (hA : A ⊆ Λ)
    (P : Matrix (Λ → S) (Λ → S) 𝕜) (O : Matrix (A → S) (A → S) 𝕜) :
    localExpectation hA P O = (inclusion hA O * P).trace / P.trace := by
  rw [localExpectation_def, ← partialTrace_inclusion_mul, trace_partialTrace]

omit [DecidableEq S] in
@[simp]
theorem localExpectation_zero (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) 𝕜) :
    localExpectation hA P 0 = 0 := by
  simp [localExpectation_def]

omit [DecidableEq S] in
theorem localExpectation_add (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) 𝕜)
    (O₁ O₂ : Matrix (A → S) (A → S) 𝕜) :
    localExpectation hA P (O₁ + O₂) = localExpectation hA P O₁ + localExpectation hA P O₂ := by
  simp [localExpectation_def, add_mul, trace_add, add_div]

omit [DecidableEq S] in
theorem localExpectation_smul (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) 𝕜)
    (a : 𝕜) (O : Matrix (A → S) (A → S) 𝕜) :
    localExpectation hA P (a • O) = a * localExpectation hA P O := by
  simp [localExpectation_def, trace_smul, smul_eq_mul, mul_div_assoc]

omit [DecidableEq S] in
theorem localExpectation_sub (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) 𝕜)
    (O₁ O₂ : Matrix (A → S) (A → S) 𝕜) :
    localExpectation hA P (O₁ - O₂) = localExpectation hA P O₁ - localExpectation hA P O₂ := by
  simp [localExpectation_def, sub_mul, trace_sub, sub_div]

/-- For a nonzero positive semidefinite `P`, `localExpectation hA P 1 = 1`. -/
theorem localExpectation_one (hA : A ⊆ Λ) {P : Matrix (Λ → S) (Λ → S) 𝕜}
    (hP : P.PosSemidef) (hP0 : P ≠ 0) :
    localExpectation hA P 1 = 1 := by
  have htr : P.trace ≠ 0 := mt hP.trace_eq_zero_iff.mp hP0
  rw [localExpectation_def, Matrix.one_mul, trace_partialTrace, div_self htr]

omit [DecidableEq S] in
/-- For a Hermitian `P`, `localExpectation` commutes with conjugate transposition. -/
theorem localExpectation_conjTranspose (hA : A ⊆ Λ) {P : Matrix (Λ → S) (Λ → S) 𝕜}
    (hP : P.IsHermitian) (O : Matrix (A → S) (A → S) 𝕜) :
    localExpectation hA P Oᴴ = star (localExpectation hA P O) := by
  rw [localExpectation_def, localExpectation_def, star_div₀]
  congr 1
  · rw [← trace_conjTranspose, conjTranspose_mul, ← partialTrace_conjTranspose, hP.eq,
      trace_mul_comm]
  · rw [← trace_conjTranspose, hP.eq]

/-- Block choice independence: `localExpectation` of an observable supported on `A' ⊆ A` is the
same whether computed on `A` or on `A'`. -/
theorem localExpectation_inclusion (hA' : A' ⊆ A) (hA : A ⊆ Λ)
    (P : Matrix (Λ → S) (Λ → S) 𝕜) (O : Matrix (A' → S) (A' → S) 𝕜) :
    localExpectation hA P (inclusion hA' O) = localExpectation (hA'.trans hA) P O := by
  rw [localExpectation_eq_trace_inclusion_mul_div,
    localExpectation_eq_trace_inclusion_mul_div, inclusion_inclusion]

omit [DecidableEq S] in
/-- For Hermitian `P` and `O`, `localExpectation hA P O` is self-adjoint (real). -/
theorem isSelfAdjoint_localExpectation (hA : A ⊆ Λ) {P : Matrix (Λ → S) (Λ → S) 𝕜}
    (hP : P.IsHermitian) {O : Matrix (A → S) (A → S) 𝕜} (hO : O.IsHermitian) :
    IsSelfAdjoint (localExpectation hA P O) := by
  rw [IsSelfAdjoint, ← localExpectation_conjTranspose hA hP O, hO.eq]

omit [DecidableEq S] in
/-- For positive semidefinite `P` and `O`, `localExpectation hA P O` is nonnegative. -/
theorem localExpectation_nonneg (hA : A ⊆ Λ) {P : Matrix (Λ → S) (Λ → S) 𝕜}
    (hP : P.PosSemidef) {O : Matrix (A → S) (A → S) 𝕜} (hO : O.PosSemidef) :
    0 ≤ localExpectation hA P O := by
  classical
  rw [localExpectation_def]
  have hnum : 0 ≤ (O * partialTrace hA P).trace := by
    simpa using hO.trace_conjTranspose_mul_mul_mul_nonneg (hP.quantumSpinPartialTrace hA)
      (1 : Matrix (A → S) (A → S) 𝕜)
  have hden : 0 ≤ P.trace := hP.trace_nonneg
  rw [div_eq_mul_inv]
  refine RCLike.nonneg_iff.mpr ?_
  rw [RCLike.nonneg_iff] at hnum hden
  have hden_real : P.trace = ((RCLike.re P.trace : ℝ) : 𝕜) :=
    (RCLike.conj_eq_iff_re.mp (RCLike.conj_eq_iff_im.mpr hden.2)).symm
  rw [hden_real, ← RCLike.ofReal_inv, RCLike.mul_re, RCLike.mul_im,
    RCLike.ofReal_re, RCLike.ofReal_im, hnum.2]
  exact ⟨by simpa using mul_nonneg hnum.1 (inv_nonneg.mpr hden.1), by simp⟩

/-- Uniqueness of the TQO-1 scalar for a nonzero star projection `P`. -/
theorem eq_localExpectation_of_mul_inclusion_mul_eq_smul (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (hP : IsStarProjection P) (hP0 : P ≠ 0)
    {O : Matrix (A → S) (A → S) 𝕜} {c : 𝕜} (hc : P * inclusion hA O * P = c • P) :
    c = localExpectation hA P O := by
  have htr : P.trace ≠ 0 := mt hP.nonneg.posSemidef.trace_eq_zero_iff.mp hP0
  rw [localExpectation_def,
    trace_mul_partialTrace_eq_mul_trace_of_mul_inclusion_mul_eq_smul hA hP.isIdempotentElem hc,
    mul_div_cancel_right₀ _ htr]

/-- Under TQO-1 for a star projection `P`, the compression `P * inclusion hA O * P` equals
`localExpectation hA P O • P`. This holds even when `P = 0`. -/
theorem IsLocallyIndistinguishable.mul_inclusion_mul_eq_localExpectation_smul {hA : A ⊆ Λ}
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (h : IsLocallyIndistinguishable hA P)
    (hP : IsStarProjection P) (O : Matrix (A → S) (A → S) 𝕜) :
    P * inclusion hA O * P = localExpectation hA P O • P := by
  by_cases hP0 : P = 0
  · simp [hP0]
  · obtain ⟨c, hc⟩ := h O
    rwa [← eq_localExpectation_of_mul_inclusion_mul_eq_smul hA hP hP0 hc]

/-- Under TQO-1 for a nonzero star projection `P`, `P * inclusion hA O * P = c • P` holds if and
only if `c = localExpectation hA P O`. -/
theorem IsLocallyIndistinguishable.mul_inclusion_mul_eq_smul_iff {hA : A ⊆ Λ}
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (h : IsLocallyIndistinguishable hA P)
    (hP : IsStarProjection P) (hP0 : P ≠ 0) (O : Matrix (A → S) (A → S) 𝕜) (c : 𝕜) :
    P * inclusion hA O * P = c • P ↔ c = localExpectation hA P O :=
  ⟨eq_localExpectation_of_mul_inclusion_mul_eq_smul hA hP hP0, fun hc ↦ by
    rw [hc]
    exact h.mul_inclusion_mul_eq_localExpectation_smul hP O⟩

/-- Subtracting `localExpectation hA P O` kills the compression of `inclusion hA O` to `P`. -/
theorem IsLocallyIndistinguishable.mul_inclusion_sub_localExpectation_mul {hA : A ⊆ Λ}
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (h : IsLocallyIndistinguishable hA P)
    (hP : IsStarProjection P) (O : Matrix (A → S) (A → S) 𝕜) :
    P * inclusion hA (O - localExpectation hA P O • 1) * P = 0 := by
  rw [map_sub, map_smul, map_one, Matrix.mul_sub, Matrix.sub_mul,
    h.mul_inclusion_mul_eq_localExpectation_smul hP O,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hP.isIdempotentElem.eq, sub_self]

/-- Under TQO-1 for a star projection `P`, `‖localExpectation hA P O‖ ≤ ‖O‖` in the `ℓ²`
operator norm. -/
theorem IsLocallyIndistinguishable.norm_localExpectation_le {hA : A ⊆ Λ}
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (h : IsLocallyIndistinguishable hA P)
    (hP : IsStarProjection P) (O : Matrix (A → S) (A → S) 𝕜) :
    ‖localExpectation hA P O‖ ≤ ‖O‖ := by
  by_cases hP0 : P = 0
  · simp [localExpectation_def, hP0]
  · have hPnorm : ‖P‖ = 1 := hP.norm_eq_one_iff.mpr hP0
    have hcomp := h.mul_inclusion_mul_eq_localExpectation_smul hP O
    have hincl : ‖inclusion hA O‖ ≤ ‖O‖ := by
      have hsub : (inclusion hA O).submatrix (configurationEquiv hA).symm
          (configurationEquiv hA).symm =
          O ⊗ₖ (1 : Matrix ({i : Λ // (i : L) ∉ A} → S) _ 𝕜) := submatrix_inclusion hA O
      calc
        ‖inclusion hA O‖ = ‖(inclusion hA O).submatrix (configurationEquiv hA).symm
            (configurationEquiv hA).symm‖ := (l2_opNorm_submatrix_equiv _ _ _).symm
        _ = ‖O ⊗ₖ (1 : Matrix ({i : Λ // (i : L) ∉ A} → S) _ 𝕜)‖ := by rw [hsub]
        _ ≤ ‖O‖ * ‖(1 : Matrix ({i : Λ // (i : L) ∉ A} → S) _ 𝕜)‖ := l2_opNorm_kronecker_le _ _
        _ ≤ ‖O‖ * 1 := mul_le_mul_of_nonneg_left l2_opNorm_one_le (norm_nonneg _)
        _ = ‖O‖ := mul_one _
    calc
      ‖localExpectation hA P O‖ = ‖localExpectation hA P O‖ * ‖P‖ := by rw [hPnorm, mul_one]
      _ = ‖localExpectation hA P O • P‖ := (norm_smul _ _).symm
      _ = ‖P * inclusion hA O * P‖ := by rw [← hcomp]
      _ ≤ ‖P * inclusion hA O‖ := hP.l2_opNorm_mul_le_right _
      _ ≤ ‖inclusion hA O‖ := hP.l2_opNorm_mul_le_left _
      _ ≤ ‖O‖ := hincl

/-- Range characterization of TQO-1 for a star projection `P`. -/
theorem isLocallyIndistinguishable_iff_forall_mem_range (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (hP : IsStarProjection P) :
    IsLocallyIndistinguishable hA P ↔
      ∀ O : Matrix (A → S) (A → S) 𝕜, ∃ c : 𝕜,
        ∀ ψ ∈ LinearMap.range P.mulVecLin, ∀ φ ∈ LinearMap.range P.mulVecLin,
          star ψ ⬝ᵥ (inclusion hA O *ᵥ φ) = c * (star ψ ⬝ᵥ φ) := by
  simp only [isLocallyIndistinguishable_iff, hP.mul_mul_eq_smul_iff]

/-- Under TQO-1, every matrix element of `inclusion hA O` on the range of `P` is
`localExpectation hA P O * ⟨ψ, φ⟩`. -/
theorem IsLocallyIndistinguishable.star_dotProduct_mulVec_eq_localExpectation {hA : A ⊆ Λ}
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (h : IsLocallyIndistinguishable hA P)
    (hP : IsStarProjection P) (O : Matrix (A → S) (A → S) 𝕜)
    {ψ φ : (Λ → S) → 𝕜} (hψ : ψ ∈ LinearMap.range P.mulVecLin)
    (hφ : φ ∈ LinearMap.range P.mulVecLin) :
    star ψ ⬝ᵥ (inclusion hA O *ᵥ φ) = localExpectation hA P O * (star ψ ⬝ᵥ φ) :=
  (hP.mul_mul_eq_smul_iff _ _).mp (h.mul_inclusion_mul_eq_localExpectation_smul hP O) ψ hψ φ hφ

/-- Ground-state choice independence: under TQO-1, all unit vectors in the range of `P` have the
same expectation value for `inclusion hA O`. -/
theorem IsLocallyIndistinguishable.star_dotProduct_mulVec_eq_of_unit {hA : A ⊆ Λ}
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (h : IsLocallyIndistinguishable hA P)
    (hP : IsStarProjection P) (O : Matrix (A → S) (A → S) 𝕜)
    {ψ φ : (Λ → S) → 𝕜} (hψ : ψ ∈ LinearMap.range P.mulVecLin)
    (hφ : φ ∈ LinearMap.range P.mulVecLin)
    (hψ1 : star ψ ⬝ᵥ ψ = 1) (hφ1 : star φ ⬝ᵥ φ = 1) :
    star ψ ⬝ᵥ (inclusion hA O *ᵥ ψ) = star φ ⬝ᵥ (inclusion hA O *ᵥ φ) := by
  rw [h.star_dotProduct_mulVec_eq_localExpectation hP O hψ hψ,
    h.star_dotProduct_mulVec_eq_localExpectation hP O hφ hφ, hψ1, hφ1]

/-- Under TQO-1, orthogonal vectors in the range of `P` have zero matrix element under every
observable supported on `A`. -/
theorem IsLocallyIndistinguishable.star_dotProduct_mulVec_eq_zero_of_ortho {hA : A ⊆ Λ}
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (h : IsLocallyIndistinguishable hA P)
    (hP : IsStarProjection P) (O : Matrix (A → S) (A → S) 𝕜)
    {ψ φ : (Λ → S) → 𝕜} (hψ : ψ ∈ LinearMap.range P.mulVecLin)
    (hφ : φ ∈ LinearMap.range P.mulVecLin) (horth : star ψ ⬝ᵥ φ = 0) :
    star ψ ⬝ᵥ (inclusion hA O *ᵥ φ) = 0 := by
  rw [h.star_dotProduct_mulVec_eq_localExpectation hP O hψ hφ, horth, mul_zero]

end LocalExpectation

section QuantumCodeComparison

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {A Λ : Finset L}

/-- Over `ℂ`, TQO-1 for a star projection `P` is equivalent to every local observable on `A` being
detectable by the code `LinearMap.range P.mulVecLin`. -/
theorem isLocallyIndistinguishable_iff_forall_isDetectable (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) ℂ} (hP : IsStarProjection P) :
    IsLocallyIndistinguishable hA P ↔
      ∀ O : Matrix (A → S) (A → S) ℂ,
        (LinearMap.range P.mulVecLin).IsDetectable (inclusion hA O) := by
  simp only [isLocallyIndistinguishable_iff, Submodule.isDetectable_range_mulVecLin_iff hP]

/-- Any star projection of rank at most one automatically satisfies TQO-1 on every subregion. -/
theorem isLocallyIndistinguishable_of_rank_le_one (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) ℂ} (hP : IsStarProjection P) (hrank : P.rank ≤ 1) :
    IsLocallyIndistinguishable hA P := by
  rw [isLocallyIndistinguishable_iff_forall_isDetectable hA hP]
  intro O
  apply Submodule.isDetectable_of_finrank_le_one
  rwa [Matrix.finrank_range_mulVecLin]

/-- Over `ℂ`, TQO-1 on `A` is equivalent to the code `LinearMap.range P.mulVecLin` correcting the
full family of erasure operators supported on `A`. -/
theorem isLocallyIndistinguishable_iff_isCorrectable_inclusion (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) ℂ} (hP : IsStarProjection P) :
    IsLocallyIndistinguishable hA P ↔
      (LinearMap.range P.mulVecLin).IsCorrectable
        (fun O : Matrix (A → S) (A → S) ℂ ↦ inclusion hA O) := by
  rw [isLocallyIndistinguishable_iff_forall_isDetectable hA hP,
    Submodule.isCorrectable_iff_isDetectable]
  constructor
  · intro h O₁ O₂
    rw [← star_eq_conjTranspose, ← map_star, ← map_mul]
    exact h _
  · intro h O
    simpa only [conjTranspose_one, map_one, Matrix.one_mul] using h 1 O

/-- Over `ℂ`, TQO-1 on `A` is equivalent to the code `LinearMap.range P.mulVecLin` correcting the
finite erasure basis of matrix units supported on `A`. -/
theorem isLocallyIndistinguishable_iff_isCorrectable_single (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) ℂ} (hP : IsStarProjection P) :
    IsLocallyIndistinguishable hA P ↔
      (LinearMap.range P.mulVecLin).IsCorrectable
        (fun p : (A → S) × (A → S) ↦ inclusion hA (Matrix.single p.1 p.2 1)) := by
  rw [isLocallyIndistinguishable_iff_isCorrectable_inclusion hA hP]
  let E : (A → S) × (A → S) → Matrix (Λ → S) (Λ → S) ℂ :=
    fun p ↦ inclusion hA (Matrix.single p.1 p.2 1)
  have hspan : Submodule.span ℂ (Set.range E) =
      LinearMap.range (inclusion (S := S) (R := ℂ) hA).toAlgHom.toLinearMap := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact ⟨Matrix.single p.1 p.2 1, rfl⟩
    · rintro _ ⟨O, rfl⟩
      change inclusion hA O ∈ Submodule.span ℂ (Set.range E)
      rw [Matrix.matrix_eq_sum_single O, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      have hsingle : Matrix.single i j (O i j) = O i j • Matrix.single i j (1 : ℂ) := by
        ext a b
        simp [Matrix.single_apply]
      rw [hsingle, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  constructor
  · intro h
    rw [Submodule.isCorrectable_iff_isDetectable] at h ⊢
    intro p q
    exact h (Matrix.single p.1 p.2 1) (Matrix.single q.1 q.2 1)
  · intro h
    rw [← Submodule.isCorrectable_span_iff (E := E)] at h
    rw [Submodule.isCorrectable_iff_isDetectable] at h ⊢
    intro O₁ O₂
    have h1 : inclusion hA O₁ ∈ Submodule.span ℂ (Set.range E) := by
      rw [hspan]; exact ⟨O₁, rfl⟩
    have h2 : inclusion hA O₂ ∈ Submodule.span ℂ (Set.range E) := by
      rw [hspan]; exact ⟨O₂, rfl⟩
    exact h ⟨inclusion hA O₁, h1⟩ ⟨inclusion hA O₂, h2⟩

/-- For a qubit system (`S = ZMod 2`), a star projection whose code detects every Pauli error of
weight at most `t` satisfies TQO-1 on every region `A` with `A.card ≤ t`. -/
theorem isLocallyIndistinguishable_of_detectsUpTo [Fintype L]
    {P : Matrix (↥(Finset.univ : Finset L) → ZMod 2)
      (↥(Finset.univ : Finset L) → ZMod 2) ℂ}
    (hP : IsStarProjection P) {t : ℕ}
    (hdet : (LinearMap.range
      (reindexStarAlgEquiv ℂ ℂ
        ((Equiv.subtypeUnivEquiv Finset.mem_univ).arrowCongr (.refl (ZMod 2))) P).mulVecLin)
      |>.DetectsUpTo t)
    (hA : A.card ≤ t) :
    IsLocallyIndistinguishable (Finset.subset_univ A) P := by
  let e : (↥(Finset.univ : Finset L) → ZMod 2) ≃ (L → ZMod 2) :=
    (Equiv.subtypeUnivEquiv Finset.mem_univ).arrowCongr (.refl (ZMod 2))
  let U : Matrix (L → ZMod 2) (L → ZMod 2) ℂ := reindexStarAlgEquiv ℂ ℂ e P
  have hU : IsStarProjection U := hP.map (reindexStarAlgEquiv ℂ ℂ e).toStarAlgHom
  rw [isLocallyIndistinguishable_iff]
  intro O
  have hd : (LinearMap.range U.mulVecLin).IsDetectable (A.localOp O) :=
    hdet.isDetectable_localOp hA O
  obtain ⟨c, hc⟩ := (Submodule.isDetectable_range_mulVecLin_iff hU).mp hd
  refine ⟨c, ?_⟩
  have hback := congrArg (reindexStarAlgEquiv ℂ ℂ e).symm hc
  have hlocal : (reindexStarAlgEquiv ℂ ℂ e).symm (A.localOp O) =
      inclusion (Finset.subset_univ A) O := by
    rw [StarAlgEquiv.symm_apply_eq]
    ext σ τ
    simp only [coe_reindexStarAlgEquiv, reindex_apply, submatrix_apply,
      Finset.localOp_apply, inclusion_apply]
    refine if_congr ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩ rfl rfl
    · simpa [e] using h (i : L) hi
    · simpa [e] using h ⟨i, Finset.mem_univ i⟩ hi
  simpa only [U, map_mul, map_smul, StarAlgEquiv.symm_apply_apply, hlocal] using hback

end QuantumCodeComparison

section TQO2Defs

variable {L S R : Type*} [DecidableEq L] [Fintype S] [CommSemiring R] {A Λ Λ' : Finset L}

/-- **Local/global ground-space consistency (TQO-2)**: the unnormalized partial traces of `P` and
`Q` onto `A ⊆ Λ` have equal kernels. -/
def ReducedKernelsAgree (hA : A ⊆ Λ) (P Q : Matrix (Λ → S) (Λ → S) R) : Prop :=
  LinearMap.ker (partialTrace hA P).mulVecLin = LinearMap.ker (partialTrace hA Q).mulVecLin

theorem reducedKernelsAgree_iff (hA : A ⊆ Λ) (P Q : Matrix (Λ → S) (Λ → S) R) :
    ReducedKernelsAgree hA P Q ↔
      LinearMap.ker (partialTrace hA P).mulVecLin = LinearMap.ker (partialTrace hA Q).mulVecLin :=
  Iff.rfl

@[refl]
theorem ReducedKernelsAgree.refl (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R) :
    ReducedKernelsAgree hA P P := by
  rw [reducedKernelsAgree_iff]

@[symm]
theorem ReducedKernelsAgree.symm {hA : A ⊆ Λ} {P Q : Matrix (Λ → S) (Λ → S) R}
    (h : ReducedKernelsAgree hA P Q) : ReducedKernelsAgree hA Q P :=
  Eq.symm h

theorem ReducedKernelsAgree.trans {hA : A ⊆ Λ} {P Q M : Matrix (Λ → S) (Λ → S) R}
    (h₁ : ReducedKernelsAgree hA P Q) (h₂ : ReducedKernelsAgree hA Q M) :
    ReducedKernelsAgree hA P M :=
  Eq.trans h₁ h₂

end TQO2Defs

section TQO2Field

variable {L S R : Type*} [DecidableEq L] [Fintype S] [Field R] {A B Λ : Finset L}

theorem reducedKernelsAgree_smul_left (hA : A ⊆ Λ) (P Q : Matrix (Λ → S) (Λ → S) R)
    {c : R} (hc : c ≠ 0) :
    ReducedKernelsAgree hA (c • P) Q ↔ ReducedKernelsAgree hA P Q := by
  have hker : LinearMap.ker (c • partialTrace hA P).mulVecLin =
      LinearMap.ker (partialTrace hA P).mulVecLin := by
    ext v
    simp [hc]
  simp only [reducedKernelsAgree_iff, partialTrace_smul, hker]

theorem reducedKernelsAgree_smul_right (hA : A ⊆ Λ) (P Q : Matrix (Λ → S) (Λ → S) R)
    {c : R} (hc : c ≠ 0) :
    ReducedKernelsAgree hA P (c • Q) ↔ ReducedKernelsAgree hA P Q := by
  constructor <;> intro h
  · exact ((reducedKernelsAgree_smul_left hA Q P hc).mp h.symm).symm
  · exact ((reducedKernelsAgree_smul_left hA Q P hc).mpr h.symm).symm

/-- Over a field of characteristic zero with nonempty local basis, TQO-2 is equivalent to equality
of the kernels of the normalized partial traces `expectation hA P` and `expectation hA Q`. -/
theorem reducedKernelsAgree_iff_ker_expectation_eq [CharZero R] [Nonempty S]
    (hA : A ⊆ Λ) (P Q : Matrix (Λ → S) (Λ → S) R) :
    ReducedKernelsAgree hA P Q ↔
      LinearMap.ker (expectation hA P).mulVecLin = LinearMap.ker (expectation hA Q).mulVecLin := by
  have hker (M : Matrix (Λ → S) (Λ → S) R) :
      LinearMap.ker (expectation hA M).mulVecLin = LinearMap.ker (partialTrace hA M).mulVecLin := by
    ext v
    simp [expectation_apply]
  simp only [reducedKernelsAgree_iff, hker]

/-- Tracing out the complement of `A` from `inclusion hB Q_B` yields the same kernel as tracing
out `B \ A` from `Q_B`. -/
theorem ker_partialTrace_inclusion_eq [CharZero R] [StarRing R] [Nonempty S] [DecidableEq S]
    (hAB : A ⊆ B) (hB : B ⊆ Λ) (Q : Matrix (B → S) (B → S) R) :
    LinearMap.ker (partialTrace (hAB.trans hB) (inclusion hB Q)).mulVecLin =
      LinearMap.ker (partialTrace hAB Q).mulVecLin := by
  rw [← partialTrace_partialTrace hAB hB, partialTrace_inclusion, partialTrace_smul]
  ext v
  simp

/-- Collar/ambient choice independence: comparing `P` on `Λ` with `inclusion hB Q` is the same as
comparing `partialTrace hAB Q` directly with `partialTrace (hAB.trans hB) P`. -/
theorem reducedKernelsAgree_inclusion_right_iff [CharZero R] [StarRing R] [Nonempty S]
    [DecidableEq S] (hAB : A ⊆ B) (hB : B ⊆ Λ)
    (P : Matrix (Λ → S) (Λ → S) R) (Q : Matrix (B → S) (B → S) R) :
    ReducedKernelsAgree (hAB.trans hB) P (inclusion hB Q) ↔
      LinearMap.ker (partialTrace (hAB.trans hB) P).mulVecLin =
        LinearMap.ker (partialTrace hAB Q).mulVecLin := by
  rw [reducedKernelsAgree_iff, ker_partialTrace_inclusion_eq hAB hB Q]

/-- Ambient volume independence for TQO-2. -/
theorem reducedKernelsAgree_inclusion_iff [CharZero R] [StarRing R] [Nonempty S]
    [DecidableEq S] (hA : A ⊆ Λ) (hΛ : Λ ⊆ Λ') (P Q : Matrix (Λ → S) (Λ → S) R) :
    ReducedKernelsAgree (hA.trans hΛ) (inclusion hΛ P) (inclusion hΛ Q) ↔
      ReducedKernelsAgree hA P Q := by
  rw [reducedKernelsAgree_iff, reducedKernelsAgree_iff,
    ker_partialTrace_inclusion_eq hA hΛ P, ker_partialTrace_inclusion_eq hA hΛ Q]

/-- Support/range equivalence for TQO-2: for Hermitian operators over a star-ordered field, the
reduced kernels agree if and only if the reduced ranges agree. -/
theorem reducedKernelsAgree_iff_range_eq [PartialOrder R] [StarRing R] [StarOrderedRing R]
    (hA : A ⊆ Λ) {P Q : Matrix (Λ → S) (Λ → S) R}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    ReducedKernelsAgree hA P Q ↔
      LinearMap.range (partialTrace hA P).mulVecLin =
        LinearMap.range (partialTrace hA Q).mulVecLin := by
  have hP' : (partialTrace hA P).IsHermitian := by
    rw [IsHermitian, ← partialTrace_conjTranspose, hP.eq]
  have hQ' : (partialTrace hA Q).IsHermitian := by
    rw [IsHermitian, ← partialTrace_conjTranspose, hQ.eq]
  exact hP'.ker_mulVecLin_eq_iff_range_mulVecLin_eq hQ'

end TQO2Field

section TQO2Annihilation

variable {L S 𝕜 : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] [RCLike 𝕜]
  {A A' Λ : Finset L}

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
        rw [map_mul, ← star_eq_conjTranspose, map_star, star_eq_conjTranspose]
        exact posSemidef_conjTranspose_mul_self _
      exact (hposO.re_trace_mul_eq_zero_iff hP).mp (by rw [htr0, map_zero])
    rw [← conjTranspose_mul_self_mul_eq_zero (A := inclusion hA O) (B := P)]
    simpa [map_mul, ← star_eq_conjTranspose, map_star] using hzero_mat

/-- Right-multiplication version of `inclusion_mul_eq_zero_iff_mul_partialTrace`. -/
theorem mul_inclusion_eq_zero_iff_partialTrace_mul (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (O : Matrix (A → S) (A → S) 𝕜) :
    P * inclusion hA O = 0 ↔ partialTrace hA P * O = 0 := by
  have h1 := inclusion_mul_eq_zero_iff_mul_partialTrace hA hP Oᴴ
  have hl : (inclusion hA Oᴴ * P)ᴴ = P * inclusion hA O := by
    rw [conjTranspose_mul, hP.isHermitian.eq, ← star_eq_conjTranspose, ← map_star,
      star_eq_conjTranspose, conjTranspose_conjTranspose]
  have hr : (Oᴴ * partialTrace hA P)ᴴ = partialTrace hA P * O := by
    rw [conjTranspose_mul, (hP.quantumSpinPartialTrace hA).isHermitian.eq,
      conjTranspose_conjTranspose]
  rw [← conjTranspose_eq_zero (M := P * inclusion hA O), ← hl, conjTranspose_conjTranspose,
    ← conjTranspose_eq_zero (M := partialTrace hA P * O), ← hr, conjTranspose_conjTranspose]
  exact h1

/-- For positive semidefinite `P` and `O`, the compression `P * inclusion hA O * P` vanishes if
and only if `O * partialTrace hA P = 0`. -/
theorem mul_inclusion_mul_eq_zero_iff_of_posSemidef (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef)
    {O : Matrix (A → S) (A → S) 𝕜} (hO : O.PosSemidef) :
    P * inclusion hA O * P = 0 ↔ O * partialTrace hA P = 0 := by
  obtain ⟨S, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hO
  have hleft : P * inclusion hA (Sᴴ * S) * P = 0 ↔ inclusion hA S * P = 0 := by
    have hS : (inclusion hA S)ᴴ = inclusion hA Sᴴ := by
      rw [← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose]
    have hmul : P * inclusion hA (Sᴴ * S) * P =
        (inclusion hA S * P)ᴴ * (inclusion hA S * P) := by
      rw [map_mul, conjTranspose_mul, hP.isHermitian.eq, hS]
      simp only [Matrix.mul_assoc]
    rw [hmul, conjTranspose_mul_self_eq_zero]
  rw [hleft, inclusion_mul_eq_zero_iff_mul_partialTrace hA hP,
    conjTranspose_mul_self_mul_eq_zero]

/-- If `ker (partialTrace hA P) ≤ ker (partialTrace hA Q)` for positive semidefinite `P` and `Q`,
then every local observable on `A` annihilating `P` on the left also annihilates `Q`. -/
theorem annihilates_local_of_ker_partialTrace_le (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hker : LinearMap.ker (partialTrace hA P).mulVecLin ≤
      LinearMap.ker (partialTrace hA Q).mulVecLin)
    (O : Matrix (A → S) (A → S) 𝕜) (hzero : inclusion hA O * P = 0) :
    inclusion hA O * Q = 0 := by
  rw [inclusion_mul_eq_zero_iff_mul_partialTrace hA hP] at hzero
  rw [inclusion_mul_eq_zero_iff_mul_partialTrace hA hQ]
  exact (hP.quantumSpinPartialTrace hA).isHermitian.mul_eq_zero_of_ker_mulVecLin_le
    (hQ.quantumSpinPartialTrace hA).isHermitian hker hzero

/-- **TQO-2 local annihilation consequence** (BHM Corollary 2.1): if `P` and `Q` are positive
semidefinite with equal reduced kernels on `A`, then `inclusion hA O * P = 0` implies
`inclusion hA O * Q = 0` for every observable `O` supported on `A`. -/
theorem annihilates_local_of_reducedKernelsAgree (hA : A ⊆ Λ)
    (P Q : Matrix (Λ → S) (Λ → S) 𝕜) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hker : ReducedKernelsAgree hA P Q) (O : Matrix (A → S) (A → S) 𝕜)
    (hzero : inclusion hA O * P = 0) :
    inclusion hA O * Q = 0 :=
  annihilates_local_of_ker_partialTrace_le hA hP hQ hker.le O hzero

/-- Symmetric left-annihilation equivalence under TQO-2. -/
theorem annihilates_local_iff_of_reducedKernelsAgree (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hker : ReducedKernelsAgree hA P Q) (O : Matrix (A → S) (A → S) 𝕜) :
    inclusion hA O * P = 0 ↔ inclusion hA O * Q = 0 :=
  ⟨annihilates_local_of_reducedKernelsAgree hA P Q hP hQ hker O,
    annihilates_local_of_reducedKernelsAgree hA Q P hQ hP hker.symm O⟩

/-- Symmetric right-annihilation equivalence under TQO-2. -/
theorem mul_inclusion_eq_zero_iff_of_reducedKernelsAgree (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hker : ReducedKernelsAgree hA P Q) (O : Matrix (A → S) (A → S) 𝕜) :
    P * inclusion hA O = 0 ↔ Q * inclusion hA O = 0 := by
  have h1 := annihilates_local_iff_of_reducedKernelsAgree hA hP hQ hker Oᴴ
  have hl (M : Matrix (Λ → S) (Λ → S) 𝕜) (hM : M.PosSemidef) :
      (inclusion hA Oᴴ * M)ᴴ = M * inclusion hA O := by
    rw [conjTranspose_mul, hM.isHermitian.eq, ← star_eq_conjTranspose, ← map_star,
      star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [← conjTranspose_eq_zero (M := P * inclusion hA O), ← hl P hP, conjTranspose_conjTranspose,
    ← conjTranspose_eq_zero (M := Q * inclusion hA O), ← hl Q hQ, conjTranspose_conjTranspose]
  exact h1

/-- Converse characterization of reduced-kernel inclusion via local left annihilators. -/
theorem ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    LinearMap.ker (partialTrace hA P).mulVecLin ≤ LinearMap.ker (partialTrace hA Q).mulVecLin ↔
      ∀ O : Matrix (A → S) (A → S) 𝕜, inclusion hA O * P = 0 → inclusion hA O * Q = 0 := by
  refine ⟨annihilates_local_of_ker_partialTrace_le hA hP hQ, fun h v hv ↦ ?_⟩
  rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
  let O : Matrix (A → S) (A → S) 𝕜 := Matrix.vecMulVec v (star v)
  have hOP : O * partialTrace hA P = 0 := by
    have hrow : star v ᵥ* partialTrace hA P = 0 := by
      have hH := (hP.quantumSpinPartialTrace hA).isHermitian
      have hstar : star (partialTrace hA P *ᵥ v) = 0 := by simp [hv]
      simpa only [star_mulVec, hH.eq] using hstar
    ext i j
    have hj : ∑ k, star v k * partialTrace hA P k j = 0 := congrFun hrow j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    dsimp only [O]
    simp_rw [vecMulVec_apply, mul_assoc]
    rw [← Finset.mul_sum, hj, mul_zero]
  have hOQ : O * partialTrace hA Q = 0 := by
    rw [← inclusion_mul_eq_zero_iff_mul_partialTrace hA hQ]
    exact h O ((inclusion_mul_eq_zero_iff_mul_partialTrace hA hP O).mpr hOP)
  have hdot : star v ⬝ᵥ (partialTrace hA Q *ᵥ v) = 0 := by
    have htr : (partialTrace hA Q * O).trace = 0 := by
      rw [trace_mul_comm, hOQ, trace_zero]
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at htr
    exact htr
  exact (hQ.quantumSpinPartialTrace hA).dotProduct_mulVec_zero_iff.mp hdot

/-- Converse characterization of TQO-2 via local left annihilators. -/
theorem reducedKernelsAgree_iff_forall_inclusion_mul_eq_zero (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    ReducedKernelsAgree hA P Q ↔
      ∀ O : Matrix (A → S) (A → S) 𝕜, inclusion hA O * P = 0 ↔ inclusion hA O * Q = 0 := by
  rw [reducedKernelsAgree_iff, le_antisymm_iff,
    ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero hA hP hQ,
    ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero hA hQ hP]
  exact ⟨fun ⟨h₁, h₂⟩ O ↦ ⟨h₁ O, h₂ O⟩, fun h ↦ ⟨fun O ↦ (h O).mp, fun O ↦ (h O).mpr⟩⟩

omit [DecidableEq S] in
/-- Reduced-kernel inclusion is inherited by smaller subregions `A' ⊆ A`. -/
theorem ker_partialTrace_le_of_subset {hA : A ⊆ Λ}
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
    annihilates_local_of_ker_partialTrace_le hA hP hQ hker (inclusion hA' O) hO'

omit [DecidableEq S] in
/-- TQO-2 is inherited by every smaller subregion `A' ⊆ A` for positive semidefinite operators. -/
theorem ReducedKernelsAgree.mono {hA : A ⊆ Λ} {P Q : Matrix (Λ → S) (Λ → S) 𝕜}
    (h : ReducedKernelsAgree hA P Q) (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hA' : A' ⊆ A) :
    ReducedKernelsAgree (hA'.trans hA) P Q :=
  le_antisymm (ker_partialTrace_le_of_subset hP hQ h.le hA')
    (ker_partialTrace_le_of_subset hQ hP h.symm.le hA')

/-- Combined TQO-1 and TQO-2 consequence for a local operator commuting with `P`: subtracting its
local expectation value yields an operator annihilating both `P` and `Q`. -/
theorem annihilates_local_sub_localExpectation_of_commute (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) 𝕜} (hP : IsStarProjection P) (hQ : Q.PosSemidef)
    (htqo1 : IsLocallyIndistinguishable hA P) (htqo2 : ReducedKernelsAgree hA P Q)
    {O : Matrix (A → S) (A → S) 𝕜} (hcomm : Commute (inclusion hA O) P) :
    inclusion hA (O - localExpectation hA P O • 1) * P = 0 ∧
      inclusion hA (O - localExpectation hA P O • 1) * Q = 0 := by
  have hP0 : inclusion hA (O - localExpectation hA P O • 1) * P = 0 := by
    have hcomp := htqo1.mul_inclusion_sub_localExpectation_mul hP O
    have hcomm' : Commute P (inclusion hA (O - localExpectation hA P O • 1)) := by
      rw [map_sub, map_smul, map_one]
      exact hcomm.symm.sub_right ((Commute.one_right P).smul_right _)
    rw [Matrix.mul_assoc, ← hcomm'.eq, ← Matrix.mul_assoc, hP.isIdempotentElem.eq] at hcomp
    rwa [← hcomm'.eq]
  exact ⟨hP0, annihilates_local_of_reducedKernelsAgree hA P Q
    hP.nonneg.posSemidef hQ htqo2 _ hP0⟩

end TQO2Annihilation

end TauCeti.QuantumSpin
