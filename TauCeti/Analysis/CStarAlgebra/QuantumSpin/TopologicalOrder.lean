/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.InformationTheory.Coding.Quantum.KnillLaflamme
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.Cone
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Local indistinguishability and reduced-kernel agreement for quantum spin systems

For a finite region `A ⊆ Λ` of a quantum spin system with single-site basis `S` and a matrix
`P` on the configurations of `Λ`, this module develops the two local topological-order
conditions and their basic API:

* **Local indistinguishability** (`TauCeti.QuantumSpin.IsLocallyIndistinguishable`): every
  observable `O` localized in `A` satisfies `P * inclusion hA O * P = c • P` for some scalar `c`.
  Over an `RCLike` field, when `P` is a nonzero star projection, the scalar is unique and equals
  the normalized pairing
  `TauCeti.QuantumSpin.localScalar hA P O = (partialTrace hA P * O).trace / P.trace`. We prove
  monotonicity to smaller subregions, ambient-volume invariance (over a nonempty local basis),
  nonzero rescaling invariance (over a field), the algebraic and positivity properties of
  `localScalar` (including ambient-volume invariance over a nonempty local basis in characteristic
  zero), the vector-expectation formula, the operator-norm bound `‖localScalar hA P O‖ ≤ ‖O‖`,
  and the equivalence for a star projection `P` over `ℂ` with error detection and erasure
  correction for the code `range P.mulVecLin` via the Knill–Laflamme theorem.
* **Reduced-kernel agreement** (`TauCeti.QuantumSpin.ReducedKernelsAgree`): two matrices `P` and
  `Q` on `Λ` satisfy `ker (partialTrace hA P) = ker (partialTrace hA Q)`. This is an equivalence
  relation invariant over a field under nonzero rescaling, over a field of characteristic zero with
  a nonempty local basis under ambient-volume inclusion and under replacing unnormalized partial
  traces by normalized expectations, and over an `RCLike` field (for nonzero positive semidefinite
  matrices) under normalizing by the trace. Over a field with an involution, for Hermitian matrices
  it is equivalent to equality of the ranges of the reduced operators; over a star-ordered
  commutative ring with a proper star, for positive semidefinite matrices it is equivalent to
  vanishing of the reduced quadratic forms on the same vectors. Over an `RCLike` field, for
  positive semidefinite matrices `P` and `Q`, it is equivalent to having the same
  left-annihilating local observables `inclusion hA O * P = 0 ↔ inclusion hA O * Q = 0`, which
  gives monotonicity to smaller regions (for positive semidefinite `P` and `Q`) and the local
  annihilation consequence `inclusion hA (O - c • 1) * Q = 0` when `P` is a star projection, `Q`
  is positive semidefinite, and `O` commutes with `P` and satisfies
  `P * inclusion hA O * P = c • P`.

Finally, we record explicit finite witnesses showing that the two conditions are logically
independent (even for nonzero star projections `P` and `Q` with `P * Q = P`), that reduced-kernel
agreement does not force equality of normalized reduced density matrices, and that both conditions
hold jointly for a rank-two star projection on three qubits.

## References

* S. Bravyi, M. B. Hastings, S. Michalakis, *Topological quantum order: stability under local
  perturbations*, J. Math. Phys. 51 (2010), 093512; arXiv:1001.0344v1, §2.2 and Corollary 2.1,
  pp. 8–9.
* E. Knill, R. Laflamme, *A theory of quantum error-correcting codes*, Phys. Rev. A 55 (1997),
  §3; arXiv:quant-ph/9604034.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker

namespace TauCeti.QuantumSpin

variable {L S R K 𝕜 : Type*} [DecidableEq L] {A A' Λ Λ' : Finset L}

/-! ### Local indistinguishability -/

section LocalIndistinguishability

variable [Fintype S] [DecidableEq S]

section CommSemiring

variable [CommSemiring R] [StarRing R]

/-- **Local indistinguishability** on a region `A ⊆ Λ`: every observable localized in `A`
compresses under `P` to a scalar multiple of `P`. -/
def IsLocallyIndistinguishable (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R) : Prop :=
  ∀ O : Matrix (A → S) (A → S) R, ∃ c : R, P * inclusion hA O * P = c • P

theorem isLocallyIndistinguishable_iff (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R) :
    IsLocallyIndistinguishable hA P ↔
      ∀ O : Matrix (A → S) (A → S) R, ∃ c : R, P * inclusion hA O * P = c • P :=
  Iff.rfl

@[simp]
theorem isLocallyIndistinguishable_zero (hA : A ⊆ Λ) :
    IsLocallyIndistinguishable hA (0 : Matrix (Λ → S) (Λ → S) R) :=
  fun _ ↦ ⟨0, by simp⟩

/-- Every idempotent matrix is locally indistinguishable on the empty region. -/
theorem isLocallyIndistinguishable_empty {P : Matrix (Λ → S) (Λ → S) R}
    (hP : IsIdempotentElem P) :
    IsLocallyIndistinguishable (Finset.empty_subset Λ) P := by
  intro O
  have hO : O = O default default • (1 : Matrix (↥(∅ : Finset L) → S) _ R) := by
    ext σ τ
    simp [Subsingleton.elim σ default, Subsingleton.elim τ default]
  refine ⟨O default default, ?_⟩
  conv_lhs => rw [hO]
  rw [map_smul, map_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP.eq]

/-- Local indistinguishability passes to smaller regions. -/
theorem IsLocallyIndistinguishable.mono {P : Matrix (Λ → S) (Λ → S) R} (h : A' ⊆ A)
    (hA : A ⊆ Λ) (hP : IsLocallyIndistinguishable hA P) :
    IsLocallyIndistinguishable (h.trans hA) P := by
  intro O
  obtain ⟨c, hc⟩ := hP (inclusion h O)
  exact ⟨c, by simpa only [inclusion_inclusion] using hc⟩

/-- Including `P` into a larger ambient volume preserves local indistinguishability. -/
theorem IsLocallyIndistinguishable.inclusion_ambient (hA : A ⊆ Λ) (hΛ : Λ ⊆ Λ')
    {P : Matrix (Λ → S) (Λ → S) R} (hP : IsLocallyIndistinguishable hA P) :
    IsLocallyIndistinguishable (hA.trans hΛ) (inclusion hΛ P) := by
  intro O
  obtain ⟨c, hc⟩ := hP O
  refine ⟨c, ?_⟩
  rw [← inclusion_inclusion hA hΛ, ← map_mul, ← map_mul, hc, map_smul]

/-- Over a nonempty local basis, local indistinguishability is invariant under inclusion into a
larger ambient volume. -/
theorem isLocallyIndistinguishable_inclusion_iff [Nonempty S] (hA : A ⊆ Λ) (hΛ : Λ ⊆ Λ')
    (P : Matrix (Λ → S) (Λ → S) R) :
    IsLocallyIndistinguishable (hA.trans hΛ) (inclusion hΛ P) ↔
      IsLocallyIndistinguishable hA P := by
  refine ⟨fun h O ↦ ?_, IsLocallyIndistinguishable.inclusion_ambient hA hΛ⟩
  obtain ⟨c, hc⟩ := h O
  refine ⟨c, inclusion_injective hΛ ?_⟩
  simpa only [← inclusion_inclusion hA hΛ, map_mul, map_smul] using hc

end CommSemiring

section CommRing

variable [CommRing R] [NoZeroDivisors R] [StarRing R]

/-- When `P ≠ 0`, the scalar realizing local indistinguishability is unique for every local
observable. -/
theorem IsLocallyIndistinguishable.existsUnique {hA : A ⊆ Λ} {P : Matrix (Λ → S) (Λ → S) R}
    (hTQO : IsLocallyIndistinguishable hA P) (hP : P ≠ 0) (O : Matrix (A → S) (A → S) R) :
    ∃! c : R, P * inclusion hA O * P = c • P := by
  obtain ⟨c, hc⟩ := hTQO O
  refine ⟨c, hc, fun d hd ↦ ?_⟩
  have hsub : (d - c) • P = 0 := by rw [sub_smul, ← hd, ← hc, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hP)

end CommRing

section Field

variable [Field K] [StarRing K]

/-- Rescaling `P` by a nonzero scalar preserves and reflects local indistinguishability. -/
theorem isLocallyIndistinguishable_smul_iff (hA : A ⊆ Λ) {a : K} (ha : a ≠ 0)
    (P : Matrix (Λ → S) (Λ → S) K) :
    IsLocallyIndistinguishable hA (a • P) ↔ IsLocallyIndistinguishable hA P := by
  have hstep (b : K) (Q : Matrix (Λ → S) (Λ → S) K)
      (hQ : IsLocallyIndistinguishable hA Q) : IsLocallyIndistinguishable hA (b • Q) := by
    intro O
    obtain ⟨c, hc⟩ := hQ O
    refine ⟨b * c, ?_⟩
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hc, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  refine ⟨fun h ↦ ?_, hstep a P⟩
  have := hstep a⁻¹ (a • P) h
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using this

end Field

end LocalIndistinguishability

/-! ### The induced local scalar functional -/

section LocalScalar

variable [Fintype S]

section Field

variable [Field K]

/-- The **induced local scalar** `tr(Tr_{Λ \ A}(P) O) / tr(P)` associated to a region `A ⊆ Λ`
and a matrix `P` on `Λ`. Over an `RCLike` field, when `P` is a nonzero star projection satisfying
local indistinguishability on `A` (and more generally over any star field when `P` is idempotent
with `P.trace ≠ 0`), this is the unique scalar `c` with `P * inclusion hA O * P = c • P`. -/
def localScalar (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) K)
    (O : Matrix (A → S) (A → S) K) : K :=
  (partialTrace hA P * O).trace / P.trace

theorem localScalar_def (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) K)
    (O : Matrix (A → S) (A → S) K) :
    localScalar hA P O = (partialTrace hA P * O).trace / P.trace :=
  (rfl)

@[simp]
theorem localScalar_zero (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) K) :
    localScalar hA P 0 = 0 := by
  simp [localScalar_def]

@[simp]
theorem localScalar_add (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) K)
    (O₁ O₂ : Matrix (A → S) (A → S) K) :
    localScalar hA P (O₁ + O₂) = localScalar hA P O₁ + localScalar hA P O₂ := by
  simp [localScalar_def, Matrix.mul_add, add_div]

@[simp]
theorem localScalar_sub (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) K)
    (O₁ O₂ : Matrix (A → S) (A → S) K) :
    localScalar hA P (O₁ - O₂) = localScalar hA P O₁ - localScalar hA P O₂ := by
  simp [localScalar_def, Matrix.mul_sub, sub_div]

@[simp]
theorem localScalar_smul (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) K)
    (c : K) (O : Matrix (A → S) (A → S) K) :
    localScalar hA P (c • O) = c * localScalar hA P O := by
  simp [localScalar_def, Matrix.mul_smul, mul_div_assoc]

@[simp]
theorem localScalar_one [DecidableEq S] (hA : A ⊆ Λ) {P : Matrix (Λ → S) (Λ → S) K}
    (hP : P.trace ≠ 0) :
    localScalar hA P 1 = 1 := by
  simp [localScalar_def, div_self hP]

@[simp]
theorem localScalar_smul_left (hA : A ⊆ Λ) {a : K} (ha : a ≠ 0)
    (P : Matrix (Λ → S) (Λ → S) K) (O : Matrix (A → S) (A → S) K) :
    localScalar hA (a • P) O = localScalar hA P O := by
  simp only [localScalar_def, partialTrace_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  exact mul_div_mul_left _ _ ha

/-- For a Hermitian matrix `P`, the induced local scalar commutes with taking adjoints. -/
theorem localScalar_conjTranspose [StarRing K] (hA : A ⊆ Λ) {P : Matrix (Λ → S) (Λ → S) K}
    (hP : P.IsHermitian) (O : Matrix (A → S) (A → S) K) :
    localScalar hA P Oᴴ = star (localScalar hA P O) := by
  rw [localScalar_def, localScalar_def, star_div₀, ← trace_conjTranspose,
    ← trace_conjTranspose P, hP.eq, conjTranspose_mul, ← partialTrace_conjTranspose, hP.eq,
    trace_mul_comm]

/-- The induced local scalar is compatible with inclusions between subregions. -/
@[simp]
theorem localScalar_inclusion [DecidableEq S] [StarRing K] (h : A' ⊆ A) (hA : A ⊆ Λ)
    (P : Matrix (Λ → S) (Λ → S) K) (O : Matrix (A' → S) (A' → S) K) :
    localScalar hA P (inclusion h O) = localScalar (h.trans hA) P O := by
  rw [localScalar_def, localScalar_def, ← trace_partialTrace h, partialTrace_mul_inclusion,
    partialTrace_partialTrace]

/-- Over a nonempty local basis in characteristic zero, the induced local scalar is invariant
under including `P` into a larger ambient volume. -/
@[simp]
theorem localScalar_inclusion_left [CharZero K] [Nonempty S] [DecidableEq S] [StarRing K]
    (hA : A ⊆ Λ) (hΛ : Λ ⊆ Λ') (P : Matrix (Λ → S) (Λ → S) K) (O : Matrix (A → S) (A → S) K) :
    localScalar (hA.trans hΛ) (inclusion hΛ P) O = localScalar hA P O := by
  have hcard : (Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [localScalar_def, localScalar_def, ← partialTrace_partialTrace hA hΛ,
    partialTrace_inclusion, partialTrace_smul, Matrix.smul_mul, trace_smul,
    ← trace_partialTrace hΛ, partialTrace_inclusion, trace_smul, smul_eq_mul, smul_eq_mul]
  exact mul_div_mul_left _ _ hcard

end Field

section RCLike

variable [RCLike 𝕜]

/-- For positive semidefinite `P` and `O`, the induced local scalar is nonnegative. -/
theorem localScalar_nonneg (hA : A ⊆ Λ) {P : Matrix (Λ → S) (Λ → S) 𝕜}
    {O : Matrix (A → S) (A → S) 𝕜} (hP : P.PosSemidef) (hO : O.PosSemidef) :
    0 ≤ localScalar hA P O := by
  classical
  rw [localScalar_def, div_eq_mul_inv]
  have hnum : 0 ≤ (partialTrace hA P * O).trace := by
    simpa only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using
      (hP.quantumSpinPartialTrace hA).trace_conjTranspose_mul_mul_mul_nonneg hO 1
  have hden : 0 ≤ P.trace := hP.trace_nonneg
  have hinv : 0 ≤ P.trace⁻¹ := by
    rcases eq_or_ne P.trace 0 with h0 | hne
    · simp [h0]
    · have hreal : (RCLike.re P.trace : 𝕜) = P.trace :=
        RCLike.conj_eq_iff_re.1 (RCLike.conj_eq_iff_im.2 (RCLike.nonneg_iff.1 hden).2)
      have hpos : 0 < RCLike.re P.trace :=
        lt_of_le_of_ne (RCLike.nonneg_iff.1 hden).1 fun h0 ↦ hne (by rw [← hreal, ← h0]; simp)
      rw [← hreal, ← RCLike.ofReal_inv]
      exact RCLike.nonneg_iff.2 ⟨by simp [div_nonneg hpos.le (RCLike.normSq_nonneg _)], by simp⟩
  exact mul_nonneg hnum hinv

variable [DecidableEq S]

/-- If a nonzero star projection `P` satisfies `P * inclusion hA O * P = c • P`, then
`localScalar hA P O = c`. -/
theorem localScalar_eq_of_mul_inclusion_mul_eq_smul (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) 𝕜} (hP : IsStarProjection P) (hP0 : P ≠ 0)
    {O : Matrix (A → S) (A → S) 𝕜} {c : 𝕜} (hc : P * inclusion hA O * P = c • P) :
    localScalar hA P O = c := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have htr_ne : P.trace ≠ 0 := fun h0 ↦ by
    have hPpsd : P.PosSemidef := by
      have h := posSemidef_conjTranspose_mul_self P
      rwa [← star_eq_conjTranspose, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq] at h
    exact hP0 (hPpsd.trace_eq_zero_iff.1 h0)
  have hnum : (partialTrace hA P * O).trace = c * P.trace := by
    calc (partialTrace hA P * O).trace
        = (partialTrace hA (P * inclusion hA O)).trace := by rw [partialTrace_mul_inclusion]
      _ = (P * inclusion hA O).trace := trace_partialTrace hA _
      _ = (P * (P * inclusion hA O)).trace := by rw [← Matrix.mul_assoc, hPP]
      _ = (P * inclusion hA O * P).trace := trace_mul_comm P _
      _ = (c • P).trace := by rw [hc]
      _ = c * P.trace := by rw [trace_smul, smul_eq_mul]
  rw [localScalar_def, hnum, mul_div_cancel_right₀ _ htr_ne]

/-- Under local indistinguishability for a nonzero star projection `P`, every local observable
compresses to `localScalar hA P O • P`. -/
theorem IsLocallyIndistinguishable.mul_inclusion_mul_eq_localScalar_smul
    {hA : A ⊆ Λ} {P : Matrix (Λ → S) (Λ → S) 𝕜} (hTQO : IsLocallyIndistinguishable hA P)
    (hP : IsStarProjection P) (hP0 : P ≠ 0) (O : Matrix (A → S) (A → S) 𝕜) :
    P * inclusion hA O * P = localScalar hA P O • P := by
  obtain ⟨c, hc⟩ := hTQO O
  rwa [localScalar_eq_of_mul_inclusion_mul_eq_smul hA hP hP0 hc]

/-- Subtracting the induced local scalar makes a local observable vanish when compressed by `P`. -/
theorem IsLocallyIndistinguishable.mul_inclusion_sub_localScalar_mul_eq_zero
    {hA : A ⊆ Λ} {P : Matrix (Λ → S) (Λ → S) 𝕜} (hTQO : IsLocallyIndistinguishable hA P)
    (hP : IsStarProjection P) (hP0 : P ≠ 0) (O : Matrix (A → S) (A → S) 𝕜) :
    P * inclusion hA (O - localScalar hA P O • 1) * P = 0 := by
  rw [map_sub, map_smul, map_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hP.isIdempotentElem.eq,
    IsLocallyIndistinguishable.mul_inclusion_mul_eq_localScalar_smul hTQO hP hP0 O, sub_self]

/-- If a local observable commutes with a nonzero star projection `P` satisfying local
indistinguishability, subtracting its induced local scalar annihilates `P`. -/
theorem IsLocallyIndistinguishable.inclusion_sub_localScalar_mul_eq_zero_of_commute
    {hA : A ⊆ Λ} {P : Matrix (Λ → S) (Λ → S) 𝕜} (hTQO : IsLocallyIndistinguishable hA P)
    (hP : IsStarProjection P) (hP0 : P ≠ 0) {O : Matrix (A → S) (A → S) 𝕜}
    (hcomm : Commute (inclusion hA O) P) :
    inclusion hA (O - localScalar hA P O • 1) * P = 0 := by
  have hsub := IsLocallyIndistinguishable.mul_inclusion_sub_localScalar_mul_eq_zero hTQO hP hP0 O
  have hcomm' : Commute (inclusion hA (O - localScalar hA P O • 1)) P := by
    rw [map_sub, map_smul, map_one]
    exact hcomm.sub_left ((Commute.one_left P).smul_left _)
  calc inclusion hA (O - localScalar hA P O • 1) * P
      = inclusion hA (O - localScalar hA P O • 1) * (P * P) := by rw [hP.isIdempotentElem.eq]
    _ = P * inclusion hA (O - localScalar hA P O • 1) * P := by rw [← Matrix.mul_assoc, hcomm'.eq]
    _ = 0 := hsub

/-- The induced local scalar can be read off from the expectation value in any nonzero vector of
`range P.mulVecLin`. -/
theorem IsLocallyIndistinguishable.localScalar_eq_dotProduct
    {hA : A ⊆ Λ} {P : Matrix (Λ → S) (Λ → S) 𝕜} (hTQO : IsLocallyIndistinguishable hA P)
    (hP : IsStarProjection P) {ψ : (Λ → S) → 𝕜} (hψ : ψ ∈ LinearMap.range P.mulVecLin)
    (hψ0 : ψ ≠ 0) (O : Matrix (A → S) (A → S) 𝕜) :
    localScalar hA P O = (star ψ ⬝ᵥ (inclusion hA O *ᵥ ψ)) / (star ψ ⬝ᵥ ψ) := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hψ0 (by simpa using hψ)
  have hcomp := IsLocallyIndistinguishable.mul_inclusion_mul_eq_localScalar_smul hTQO hP hP0 O
  have hval := hP.mul_mul_eq_smul_iff.1 hcomp ψ hψ ψ hψ
  have hnorm : star ψ ⬝ᵥ ψ ≠ 0 := fun h0 ↦ hψ0 (dotProduct_star_self_eq_zero.1 h0)
  rw [hval, mul_div_cancel_right₀ _ hnorm]

open scoped Matrix.Norms.L2Operator in
/-- Inclusion of local algebras is contractive in the Euclidean operator norm. -/
theorem l2_opNorm_inclusion_le (hA : A ⊆ Λ) (O : Matrix (A → S) (A → S) 𝕜) :
    ‖inclusion hA O‖ ≤ ‖O‖ := by
  calc ‖inclusion hA O‖
      = ‖(inclusion hA O).submatrix (configurationEquiv hA).symm
          (configurationEquiv hA).symm‖ := by
          rw [l2_opNorm_submatrix_equiv]
    _ = ‖O ⊗ₖ (1 : Matrix ({i : Λ // (i : L) ∉ A} → S) _ 𝕜)‖ := by
          rw [submatrix_inclusion]
    _ ≤ ‖O‖ * ‖(1 : Matrix ({i : Λ // (i : L) ∉ A} → S) _ 𝕜)‖ :=
          l2_opNorm_kronecker_le O 1
    _ ≤ ‖O‖ * 1 := by gcongr; exact (IsStarProjection.one _).norm_le
    _ = ‖O‖ := mul_one _

open scoped Matrix.Norms.L2Operator in
/-- In the Euclidean operator norm, the induced local scalar is contractive:
`‖localScalar hA P O‖ ≤ ‖O‖`. -/
theorem IsLocallyIndistinguishable.norm_localScalar_le
    {hA : A ⊆ Λ} {P : Matrix (Λ → S) (Λ → S) 𝕜} (hTQO : IsLocallyIndistinguishable hA P)
    (hP : IsStarProjection P) (hP0 : P ≠ 0) (O : Matrix (A → S) (A → S) 𝕜) :
    ‖localScalar hA P O‖ ≤ ‖O‖ := by
  have hcomp := IsLocallyIndistinguishable.mul_inclusion_mul_eq_localScalar_smul hTQO hP hP0 O
  have hPnorm : ‖P‖ = 1 := hP.norm_eq_one_iff.2 hP0
  calc ‖localScalar hA P O‖
      = ‖localScalar hA P O‖ * ‖P‖ := by rw [hPnorm, mul_one]
    _ = ‖localScalar hA P O • P‖ := (norm_smul _ _).symm
    _ = ‖P * inclusion hA O * P‖ := by rw [hcomp]
    _ ≤ ‖P‖ * ‖inclusion hA O‖ * ‖P‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖inclusion hA O‖ := by rw [hPnorm]; ring
    _ ≤ ‖O‖ := l2_opNorm_inclusion_le hA O

end RCLike

end LocalScalar

/-! ### Quantum code and erasure comparison -/

section QuantumCode

variable [Fintype S] [DecidableEq S]

/-- For a star projection `P` over `ℂ`, local indistinguishability on `A ⊆ Λ` holds if and only
if the code `range P.mulVecLin` detects every observable localized in `A`. -/
theorem isLocallyIndistinguishable_iff_forall_isDetectable (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) ℂ} (hP : IsStarProjection P) :
    IsLocallyIndistinguishable hA P ↔
      ∀ O : Matrix (A → S) (A → S) ℂ, (LinearMap.range P.mulVecLin).IsDetectable (inclusion hA O) :=
  forall_congr' fun _ ↦ hP.isDetectable_range_mulVecLin_iff.symm

/-- For a star projection `P` over `ℂ`, local indistinguishability on `A ⊆ Λ` holds if and only
if the code `range P.mulVecLin` corrects the full local operator algebra on `A` (erasure of `A`). -/
theorem isLocallyIndistinguishable_iff_isCorrectable (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) ℂ} (hP : IsStarProjection P) :
    IsLocallyIndistinguishable hA P ↔
      (LinearMap.range P.mulVecLin).IsCorrectable (inclusion hA) := by
  rw [isLocallyIndistinguishable_iff_forall_isDetectable hA hP,
    Submodule.isCorrectable_iff_isDetectable]
  constructor
  · intro h O₁ O₂
    rw [← star_eq_conjTranspose, ← map_star, ← map_mul]
    exact h (star O₁ * O₂)
  · intro h O
    simpa only [conjTranspose_one, map_one, Matrix.one_mul] using h 1 O

/-- A star projection of rank at most one is automatically locally indistinguishable on every
subregion. -/
theorem isLocallyIndistinguishable_of_finrank_range_le_one (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) ℂ} (hP : IsStarProjection P)
    (hdim : Module.finrank ℂ (LinearMap.range P.mulVecLin) ≤ 1) :
    IsLocallyIndistinguishable hA P :=
  (isLocallyIndistinguishable_iff_forall_isDetectable hA hP).2 fun O ↦
    Submodule.isDetectable_of_finrank_le_one hdim (inclusion hA O)

end QuantumCode

/-! ### Reduced-kernel agreement and local annihilation -/

section ReducedKernelsAgree

variable [Fintype S]

section CommSemiring

variable [CommSemiring R]

/-- **Reduced-kernel agreement** on a region `A ⊆ Λ`: the unnormalized partial traces of `P` and
`Q` onto `A` have the same kernel. -/
def ReducedKernelsAgree (hA : A ⊆ Λ) (P Q : Matrix (Λ → S) (Λ → S) R) : Prop :=
  LinearMap.ker (partialTrace hA P).mulVecLin = LinearMap.ker (partialTrace hA Q).mulVecLin

theorem reducedKernelsAgree_iff (hA : A ⊆ Λ) (P Q : Matrix (Λ → S) (Λ → S) R) :
    ReducedKernelsAgree hA P Q ↔
      LinearMap.ker (partialTrace hA P).mulVecLin = LinearMap.ker (partialTrace hA Q).mulVecLin :=
  Iff.rfl

@[simp]
theorem reducedKernelsAgree_refl (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R) :
    ReducedKernelsAgree hA P P :=
  (reducedKernelsAgree_iff hA P P).2 rfl

theorem ReducedKernelsAgree.symm {hA : A ⊆ Λ} {P Q : Matrix (Λ → S) (Λ → S) R}
    (h : ReducedKernelsAgree hA P Q) : ReducedKernelsAgree hA Q P :=
  Eq.symm h

theorem ReducedKernelsAgree.trans {hA : A ⊆ Λ} {P Q T : Matrix (Λ → S) (Λ → S) R}
    (h₁ : ReducedKernelsAgree hA P Q) (h₂ : ReducedKernelsAgree hA Q T) :
    ReducedKernelsAgree hA P T :=
  Eq.trans h₁ h₂

end CommSemiring

section Field

variable [Field K]

@[simp]
theorem reducedKernelsAgree_smul_left_iff (hA : A ⊆ Λ) {a : K} (ha : a ≠ 0)
    (P Q : Matrix (Λ → S) (Λ → S) K) :
    ReducedKernelsAgree hA (a • P) Q ↔ ReducedKernelsAgree hA P Q := by
  have hsmul : (a • partialTrace hA P).mulVecLin = a • (partialTrace hA P).mulVecLin :=
    LinearMap.ext (smul_mulVec a _)
  simp only [reducedKernelsAgree_iff, partialTrace_smul, hsmul, LinearMap.ker_smul _ _ ha]

@[simp]
theorem reducedKernelsAgree_smul_right_iff (hA : A ⊆ Λ) {a : K} (ha : a ≠ 0)
    (P Q : Matrix (Λ → S) (Λ → S) K) :
    ReducedKernelsAgree hA P (a • Q) ↔ ReducedKernelsAgree hA P Q := by
  have hsmul : (a • partialTrace hA Q).mulVecLin = a • (partialTrace hA Q).mulVecLin :=
    LinearMap.ext (smul_mulVec a _)
  simp only [reducedKernelsAgree_iff, partialTrace_smul, hsmul, LinearMap.ker_smul _ _ ha]

/-- Over a nonempty local basis in characteristic zero, reduced-kernel agreement is the same for
unnormalized partial traces and for normalized conditional expectations. -/
theorem reducedKernelsAgree_iff_ker_expectation_eq [CharZero K] [Nonempty S] (hA : A ⊆ Λ)
    (P Q : Matrix (Λ → S) (Λ → S) K) :
    ReducedKernelsAgree hA P Q ↔
      LinearMap.ker (expectation hA P).mulVecLin =
        LinearMap.ker (expectation hA Q).mulVecLin := by
  have hc : (Fintype.card ({i : Λ // (i : L) ∉ A} → S) : K)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hsmul (M : Matrix (A → S) (A → S) K) :
      ((Fintype.card ({i : Λ // (i : L) ∉ A} → S) : K)⁻¹ • M).mulVecLin =
        (Fintype.card ({i : Λ // (i : L) ∉ A} → S) : K)⁻¹ • M.mulVecLin :=
    LinearMap.ext (smul_mulVec _ _)
  rw [reducedKernelsAgree_iff, expectation_apply, expectation_apply, hsmul, hsmul,
    LinearMap.ker_smul _ _ hc, LinearMap.ker_smul _ _ hc]

/-- Over a nonempty local basis in characteristic zero, reduced-kernel agreement is invariant under
inclusion into a larger ambient volume. -/
@[simp]
theorem reducedKernelsAgree_inclusion_iff [CharZero K] [Nonempty S] [DecidableEq S] [StarRing K]
    (hA : A ⊆ Λ) (hΛ : Λ ⊆ Λ') (P Q : Matrix (Λ → S) (Λ → S) K) :
    ReducedKernelsAgree (hA.trans hΛ) (inclusion hΛ P) (inclusion hΛ Q) ↔
      ReducedKernelsAgree hA P Q := by
  have hc : (Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsmul (M : Matrix (A → S) (A → S) K) :
      ((Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : K) • M).mulVecLin =
        (Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : K) • M.mulVecLin :=
    LinearMap.ext (smul_mulVec _ _)
  rw [reducedKernelsAgree_iff, reducedKernelsAgree_iff, ← partialTrace_partialTrace hA hΛ,
    ← partialTrace_partialTrace hA hΛ, partialTrace_inclusion, partialTrace_inclusion,
    partialTrace_smul, partialTrace_smul, hsmul, hsmul,
    LinearMap.ker_smul _ _ hc, LinearMap.ker_smul _ _ hc]

/-- Over a field with an involution, reduced-kernel agreement for Hermitian matrices is equivalent
to equality of the ranges of their reduced operators. -/
theorem reducedKernelsAgree_iff_range_eq [StarRing K] (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) K} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    ReducedKernelsAgree hA P Q ↔
      LinearMap.range (partialTrace hA P).mulVecLin =
        LinearMap.range (partialTrace hA Q).mulVecLin := by
  have hPA : (partialTrace hA P).IsHermitian := by
    rw [IsHermitian, ← partialTrace_conjTranspose, hP.eq]
  have hQA : (partialTrace hA Q).IsHermitian := by
    rw [IsHermitian, ← partialTrace_conjTranspose, hQ.eq]
  exact hPA.ker_mulVecLin_eq_iff_range_eq hQA

end Field

section PosSemidef

/-- For positive semidefinite matrices over a star-ordered commutative ring with a proper star,
reduced-kernel agreement is equivalent to vanishing of the two reduced quadratic forms on the same
vectors. -/
theorem reducedKernelsAgree_iff_forall_dotProduct_mulVec_eq_zero [CommRing R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [IsProperStar R] (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) R} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    ReducedKernelsAgree hA P Q ↔
      ∀ v : (A → S) → R,
        star v ⬝ᵥ (partialTrace hA P *ᵥ v) = 0 ↔
          star v ⬝ᵥ (partialTrace hA Q *ᵥ v) = 0 := by
  rw [reducedKernelsAgree_iff, Submodule.ext_iff]
  refine forall_congr' fun v ↦ ?_
  simp only [LinearMap.mem_ker, mulVecLin_apply,
    (hP.quantumSpinPartialTrace hA).dotProduct_mulVec_zero_iff,
    (hQ.quantumSpinPartialTrace hA).dotProduct_mulVec_zero_iff]

end PosSemidef

section RCLike

variable [RCLike 𝕜]

/-- For nonzero positive semidefinite matrices, reduced-kernel agreement is equivalent to equality
of the kernels of the trace-normalized reduced density matrices. -/
theorem reducedKernelsAgree_iff_ker_div_trace_eq (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) :
    ReducedKernelsAgree hA P Q ↔
      LinearMap.ker (P.trace⁻¹ • partialTrace hA P).mulVecLin =
        LinearMap.ker (Q.trace⁻¹ • partialTrace hA Q).mulVecLin := by
  classical
  have hPt : P.trace⁻¹ ≠ 0 := inv_ne_zero fun h ↦ hP0 (hP.trace_eq_zero_iff.1 h)
  have hQt : Q.trace⁻¹ ≠ 0 := inv_ne_zero fun h ↦ hQ0 (hQ.trace_eq_zero_iff.1 h)
  have hsmul (c : 𝕜) (M : Matrix (A → S) (A → S) 𝕜) : (c • M).mulVecLin = c • M.mulVecLin :=
    LinearMap.ext (smul_mulVec c _)
  rw [reducedKernelsAgree_iff, hsmul, hsmul, LinearMap.ker_smul _ _ hPt, LinearMap.ker_smul _ _ hQt]

variable [DecidableEq S]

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
  · intro h v hv
    by_cases hne : Nonempty (A → S)
    · obtain ⟨σ₀⟩ := hne
      let O : Matrix (A → S) (A → S) 𝕜 := Matrix.of fun _ j ↦ star (v j)
      have hrow (T : Matrix (Λ → S) (Λ → S) 𝕜) (hT : T.IsHermitian) (i j : A → S) :
          (O * partialTrace hA T) i j = star ((partialTrace hA T *ᵥ v) j) := by
        have hT' : (partialTrace hA T).IsHermitian := by
          rw [IsHermitian, ← partialTrace_conjTranspose, hT.eq]
        simp only [O, Matrix.mul_apply, of_apply, mulVec, dotProduct, star_sum, star_mul']
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← hT'.apply k j, mul_comm]
      have hOP : O * partialTrace hA P = 0 := by
        ext i j
        have hPv : (partialTrace hA P *ᵥ v) j = 0 := congrFun (LinearMap.mem_ker.1 hv) j
        rw [hrow P hP.isHermitian i j, hPv, star_zero, Matrix.zero_apply]
      have hOQ : O * partialTrace hA Q = 0 :=
        (inclusion_mul_eq_zero_iff_mul_partialTrace_eq_zero hA hQ O).1
          (h O ((inclusion_mul_eq_zero_iff_mul_partialTrace_eq_zero hA hP O).2 hOP))
      refine LinearMap.mem_ker.2 (funext fun j ↦ ?_)
      have h0 : (O * partialTrace hA Q) σ₀ j = 0 := by rw [hOQ]; rfl
      rw [hrow Q hQ.isHermitian σ₀ j, star_eq_zero] at h0
      exact h0
    · rw [not_nonempty_iff] at hne
      exact Subsingleton.elim _ _

/-- For positive semidefinite matrices, reduced-kernel agreement holds if and only if the same
local observables annihilate `P` and `Q` from the left. -/
theorem reducedKernelsAgree_iff_forall_inclusion_mul_eq_zero (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    ReducedKernelsAgree hA P Q ↔
      ∀ O : Matrix (A → S) (A → S) 𝕜, inclusion hA O * P = 0 ↔ inclusion hA O * Q = 0 := by
  rw [reducedKernelsAgree_iff, le_antisymm_iff,
    ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero hA hP hQ,
    ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero hA hQ hP, ← forall_and]
  exact forall_congr' fun _ ↦ Iff.symm iff_iff_implies_and_implies

/-- **Local annihilation from reduced-kernel agreement**: if `P` and `Q` are positive semidefinite
with agreeing reduced kernels on `A`, any local observable annihilating `P` from the left also
annihilates `Q` from the left. -/
theorem ReducedKernelsAgree.inclusion_mul_eq_zero {hA : A ⊆ Λ}
    {P Q : Matrix (Λ → S) (Λ → S) 𝕜} (hker : ReducedKernelsAgree hA P Q)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) {O : Matrix (A → S) (A → S) 𝕜}
    (hzero : inclusion hA O * P = 0) :
    inclusion hA O * Q = 0 :=
  ((reducedKernelsAgree_iff_forall_inclusion_mul_eq_zero hA hP hQ).1 hker O).1 hzero

theorem ReducedKernelsAgree.inclusion_mul_eq_zero_iff {hA : A ⊆ Λ}
    {P Q : Matrix (Λ → S) (Λ → S) 𝕜} (hker : ReducedKernelsAgree hA P Q)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (O : Matrix (A → S) (A → S) 𝕜) :
    inclusion hA O * P = 0 ↔ inclusion hA O * Q = 0 :=
  (reducedKernelsAgree_iff_forall_inclusion_mul_eq_zero hA hP hQ).1 hker O

theorem ReducedKernelsAgree.mul_inclusion_eq_zero {hA : A ⊆ Λ}
    {P Q : Matrix (Λ → S) (Λ → S) 𝕜} (hker : ReducedKernelsAgree hA P Q)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) {O : Matrix (A → S) (A → S) 𝕜}
    (hzero : P * inclusion hA O = 0) :
    Q * inclusion hA O = 0 := by
  have hzero' : inclusion hA Oᴴ * P = 0 := by
    rw [← conjTranspose_eq_zero (M := P * inclusion hA O), conjTranspose_mul, hP.isHermitian.eq,
      ← star_eq_conjTranspose (inclusion hA O), ← map_star, star_eq_conjTranspose] at hzero
    exact hzero
  have hQ' := hker.inclusion_mul_eq_zero hP hQ hzero'
  rw [← conjTranspose_eq_zero (M := Q * inclusion hA O), conjTranspose_mul, hQ.isHermitian.eq,
    ← star_eq_conjTranspose (inclusion hA O), ← map_star, star_eq_conjTranspose]
  exact hQ'

/-- **Combined consequence of local indistinguishability and reduced-kernel agreement** (BHM
Corollary 2.1): if `O` is localized in `A`, commutes with a star projection `P`, and satisfies
`P * inclusion hA O * P = c • P`, then `inclusion hA (O - c • 1)` annihilates any positive
semidefinite `Q` whose reduced kernel on `A` agrees with that of `P`. -/
theorem ReducedKernelsAgree.inclusion_sub_smul_mul_eq_zero {hA : A ⊆ Λ}
    {P Q : Matrix (Λ → S) (Λ → S) 𝕜} (hker : ReducedKernelsAgree hA P Q)
    (hP : IsStarProjection P) (hQ : Q.PosSemidef) {O : Matrix (A → S) (A → S) 𝕜} {c : 𝕜}
    (hcomm : Commute (inclusion hA O) P) (hscalar : P * inclusion hA O * P = c • P) :
    inclusion hA (O - c • 1) * Q = 0 := by
  have hcomm' : Commute (inclusion hA (O - c • 1)) P := by
    rw [map_sub, map_smul, map_one]
    exact hcomm.sub_left ((Commute.one_left P).smul_left _)
  have hzeroP : inclusion hA (O - c • 1) * P = 0 := by
    calc inclusion hA (O - c • 1) * P
        = inclusion hA (O - c • 1) * (P * P) := by rw [hP.isIdempotentElem.eq]
      _ = P * inclusion hA (O - c • 1) * P := by rw [← Matrix.mul_assoc, hcomm'.eq]
      _ = P * inclusion hA O * P - c • P := by
          rw [map_sub, map_smul, map_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_one, hP.isIdempotentElem.eq]
      _ = 0 := sub_eq_zero.2 hscalar
  have hPpsd : P.PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self P
    rwa [← star_eq_conjTranspose, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq] at h
  exact hker.inclusion_mul_eq_zero hPpsd hQ hzeroP

/-- Specialization of `ReducedKernelsAgree.inclusion_sub_smul_mul_eq_zero` to a locally
indistinguishable nonzero star projection `P`, using its canonical scalar `localScalar hA P O`. -/
theorem ReducedKernelsAgree.inclusion_sub_localScalar_mul_eq_zero {hA : A ⊆ Λ}
    {P Q : Matrix (Λ → S) (Λ → S) 𝕜} (hker : ReducedKernelsAgree hA P Q)
    (hTQO : IsLocallyIndistinguishable hA P) (hP : IsStarProjection P) (hP0 : P ≠ 0)
    (hQ : Q.PosSemidef) {O : Matrix (A → S) (A → S) 𝕜} (hcomm : Commute (inclusion hA O) P) :
    inclusion hA (O - localScalar hA P O • 1) * Q = 0 :=
  hker.inclusion_sub_smul_mul_eq_zero hP hQ hcomm
    (IsLocallyIndistinguishable.mul_inclusion_mul_eq_localScalar_smul hTQO hP hP0 O)

end RCLike

/-- Reduced-kernel agreement for positive semidefinite matrices passes to smaller regions. -/
theorem ReducedKernelsAgree.mono [RCLike 𝕜] {hA : A ⊆ Λ} {P Q : Matrix (Λ → S) (Λ → S) 𝕜}
    (h : A' ⊆ A) (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hker : ReducedKernelsAgree hA P Q) :
    ReducedKernelsAgree (h.trans hA) P Q := by
  classical
  rw [reducedKernelsAgree_iff_forall_inclusion_mul_eq_zero (h.trans hA) hP hQ]
  intro O
  simpa only [inclusion_inclusion] using hker.inclusion_mul_eq_zero_iff hP hQ (inclusion h O)

end ReducedKernelsAgree

/-! ### Independence and nontrivial witnesses -/

section Witnesses

private abbrev FullFin (n : ℕ) := ↥(Finset.univ : Finset (Fin n))
private abbrev ZeroFin (n : ℕ) [NeZero n] := ↥({0} : Finset (Fin n))

private theorem pair_indicator_dot_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (p q r t : ι) (hpq : p ≠ q) (hrt : r ≠ t) :
    (fun σ ↦ if σ = p ∨ σ = q then (1 : ℂ) else 0) ⬝ᵥ
      (M *ᵥ fun σ ↦ if σ = r ∨ σ = t then (1 : ℂ) else 0) =
    M p r + M p t + M q r + M q t := by
  have hsplit (f : ι → ℂ) (x y : ι) (hxy : x ≠ y) :
      ∑ σ, (if σ = x ∨ σ = y then (1 : ℂ) else 0) * f σ = f x + f y := by
    have : ∀ σ, (if σ = x ∨ σ = y then (1 : ℂ) else 0) * f σ =
        (if σ = x then f σ else 0) + (if σ = y then f σ else 0) := fun σ ↦ by
      by_cases hx : σ = x <;> by_cases hy : σ = y
      · exact (hxy (hx.symm.trans hy)).elim
      · simp [hx, hxy]
      · simp [hy, hxy.symm]
      · simp [hx, hy]
    simp_rw [this, Finset.sum_add_distrib]
    simp
  simp only [dotProduct, mulVec]
  rw [hsplit _ p q hpq]
  simp_rw [mul_comm (M _ _)]
  rw [hsplit _ r t hrt, hsplit _ r t hrt]
  ring

private theorem sum_pair_indicator_eq_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ι) (hpq : p ≠ q) :
    (fun σ ↦ if σ = p ∨ σ = q then (1 : ℂ) else 0) ⬝ᵥ
      (fun σ ↦ if σ = p ∨ σ = q then (1 : ℂ) else 0) = 2 := by
  have : ∀ σ, (if σ = p ∨ σ = q then (1 : ℂ) else 0) *
      (if σ = p ∨ σ = q then (1 : ℂ) else 0) =
      (if σ = p then (1 : ℂ) else 0) + (if σ = q then 1 else 0) := fun σ ↦ by
    by_cases hp : σ = p <;> by_cases hq : σ = q
    · exact (hpq (hp.symm.trans hq)).elim
    · simp [hp, hpq]
    · simp [hq, hpq.symm]
    · simp [hp, hq]
  simp only [dotProduct, this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  norm_num

/-- Local indistinguishability does not imply reduced-kernel agreement, even for nonzero star
projections `P` and `Q` with `P * Q = P`. -/
theorem exists_isLocallyIndistinguishable_not_reducedKernelsAgree :
    ∃ (P Q : Matrix (↥(Finset.univ : Finset (Fin 2)) → Fin 2)
        (↥(Finset.univ : Finset (Fin 2)) → Fin 2) ℂ),
      IsStarProjection P ∧ IsStarProjection Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧ P * Q = P ∧
        IsLocallyIndistinguishable (Finset.subset_univ ({0} : Finset (Fin 2))) P ∧
        ¬ ReducedKernelsAgree (Finset.subset_univ ({0} : Finset (Fin 2))) P Q := by
  let hA : ({0} : Finset (Fin 2)) ⊆ Finset.univ := Finset.subset_univ _
  let σ₀ : FullFin 2 → Fin 2 := fun _ ↦ 0
  let P : Matrix (FullFin 2 → Fin 2) _ ℂ := Matrix.diagonal fun σ ↦ if σ = σ₀ then 1 else 0
  have hP : IsStarProjection P :=
    Matrix.isStarProjection_diagonal_iff.2 fun σ ↦ by
      by_cases h : σ = σ₀ <;> simp [h, IsStarProjection.one, IsStarProjection.zero]
  have hP0 : P ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h σ₀) σ₀
    simp [P] at this
  have hTQO : IsLocallyIndistinguishable hA P := fun O ↦ ⟨inclusion hA O σ₀ σ₀, by
    ext σ τ
    simp only [P, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases hσ : σ = σ₀ <;> by_cases hτ : τ = σ₀
    · simp [hσ, hτ]
    · simp [hσ, hτ, Ne.symm hτ]
    · simp [hσ, hτ]
    · simp [Matrix.diagonal_apply, hσ, hτ]⟩
  have hnotker : ¬ ReducedKernelsAgree hA P 1 := by
    intro hker
    let s₁ : ZeroFin 2 → Fin 2 := fun _ ↦ 1
    let v : (ZeroFin 2 → Fin 2) → ℂ := Pi.single s₁ 1
    have hmemP : v ∈ LinearMap.ker (partialTrace hA P).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      funext σ
      rw [mulVec_single_one, col_apply, partialTrace_apply]
      refine Finset.sum_eq_zero fun ζ _ ↦ ?_
      have hne : (configurationEquiv hA).symm (s₁, ζ) ≠ σ₀ := fun h ↦ by
        have h0 := congrFun h ⟨0, Finset.mem_univ 0⟩
        rw [configurationEquiv_symm_apply_of_mem hA (s₁, ζ) (by simp)] at h0
        exact one_ne_zero h0
      simp only [P, Matrix.diagonal_apply]
      split_ifs with heq h0
      · exact (hne (heq.symm.trans h0)).elim
      · rfl
      · rfl
    have hQ0 := congrFun (LinearMap.mem_ker.1 (hker ▸ hmemP)) s₁
    simp only [mulVecLin_apply, partialTrace_one, smul_mulVec, one_mulVec, v, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at hQ0
    exact (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hQ0
  exact ⟨P, 1, hP, IsStarProjection.one _, hP0, one_ne_zero, Matrix.mul_one P, hTQO, hnotker⟩

private def fin2_compl_equiv :
    ({i : FullFin 2 // (i : Fin 2) ∉ ({0} : Finset (Fin 2))} → Fin 2) ≃ Fin 2 where
  toFun ζ := ζ ⟨⟨1, Finset.mem_univ 1⟩, by simp⟩
  invFun c _ := c
  left_inv ζ := funext fun ⟨⟨val, hval⟩, hx⟩ ↦ by
    refine congrArg ζ (Subtype.ext (Subtype.ext ?_))
    fin_cases val
    · exact (hx (by simp)).elim
    · rfl
  right_inv _ := rfl

private def fin2_zero_equiv : (ZeroFin 2 → Fin 2) ≃ Fin 2 where
  toFun a := a ⟨0, by simp⟩
  invFun c _ := c
  left_inv a := funext fun ⟨x, hx⟩ ↦ by
    have : x = 0 := Finset.mem_singleton.1 hx
    subst this; rfl
  right_inv _ := rfl

private noncomputable def witnessTwoProj : Matrix (FullFin 2 → Fin 2) (FullFin 2 → Fin 2) ℂ :=
  Matrix.diagonal fun σ ↦ if σ = (fun _ ↦ 1) then 0 else 1

private theorem partialTrace_witnessTwoProj (a b : ZeroFin 2 → Fin 2) :
    partialTrace (Finset.subset_univ ({0} : Finset (Fin 2))) witnessTwoProj a b =
      if a = b then (if a = (fun _ ↦ 1) then 1 else 2) else 0 := by
  let hA : ({0} : Finset (Fin 2)) ⊆ Finset.univ := Finset.subset_univ _
  let σ₁₁ : FullFin 2 → Fin 2 := fun _ ↦ 1
  let s₁ : ZeroFin 2 → Fin 2 := fun _ ↦ 1
  rw [partialTrace_apply]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, ← fin2_compl_equiv.symm.sum_comp, Fin.sum_univ_two]
    have hne_cfg (c : Fin 2) (h : ¬(a = s₁ ∧ c = 1)) :
        (configurationEquiv hA).symm (a, fin2_compl_equiv.symm c) ≠ σ₁₁ := fun heq ↦ h ⟨
      funext fun ⟨x, hx⟩ ↦ by
        have hx0 : x = 0 := Finset.mem_singleton.1 hx
        subst hx0
        have h0 := congrFun heq ⟨0, Finset.mem_univ 0⟩
        rw [configurationEquiv_symm_apply_of_mem hA _ (by simp)] at h0
        exact h0,
      by
        have h1 := congrFun heq ⟨1, Finset.mem_univ 1⟩
        rw [configurationEquiv_symm_apply_of_notMem hA _ (by simp)] at h1
        exact h1⟩
    by_cases ha : a = s₁
    · subst ha
      have h1 : (configurationEquiv hA).symm (s₁, fin2_compl_equiv.symm 1) = σ₁₁ :=
        funext fun x ↦ by
          by_cases hx : (x : Fin 2) ∈ ({0} : Finset (Fin 2))
          · rw [configurationEquiv_symm_apply_of_mem hA _ hx]
          · rw [configurationEquiv_symm_apply_of_notMem hA _ hx]; rfl
      simp only [witnessTwoProj, Matrix.diagonal_apply_eq]
      rw [ite_eq_right (hne_cfg 0 (by simp)), h1, ite_eq_left rfl, add_zero]
      exact (ite_eq_left (rfl : s₁ = fun _ ↦ 1)).symm
    · have ha' : a ≠ fun _ ↦ 1 := ha
      have h0 : (configurationEquiv hA).symm (a, fin2_compl_equiv.symm 0) ≠ fun _ ↦ 1 :=
        hne_cfg 0 (by simp [ha])
      have h1' : (configurationEquiv hA).symm (a, fin2_compl_equiv.symm 1) ≠ fun _ ↦ 1 :=
        hne_cfg 1 (by simp [ha])
      simp only [witnessTwoProj, Matrix.diagonal_apply_eq, ite_eq_right h0, ite_eq_right h1',
        ite_eq_right ha']
      norm_num
  · rw [ite_eq_right hab]
    refine Finset.sum_eq_zero fun ζ _ ↦ ?_
    have hne : (configurationEquiv hA).symm (a, ζ) ≠ (configurationEquiv hA).symm (b, ζ) :=
      fun h ↦ hab (congrArg Prod.fst ((configurationEquiv hA).symm.injective h))
    simp [witnessTwoProj, hne]

private theorem not_isLocallyIndistinguishable_witnessTwoProj :
    ¬ IsLocallyIndistinguishable (Finset.subset_univ ({0} : Finset (Fin 2))) witnessTwoProj := by
  let hA : ({0} : Finset (Fin 2)) ⊆ Finset.univ := Finset.subset_univ _
  let s₀ : ZeroFin 2 → Fin 2 := fun _ ↦ 0
  intro hTQO
  obtain ⟨c, hc⟩ := hTQO (Matrix.diagonal fun a : ZeroFin 2 → Fin 2 ↦ if a = s₀ then 1 else 0)
  let σ₀₀ : FullFin 2 → Fin 2 := fun _ ↦ 0
  let σ₁₀ : FullFin 2 → Fin 2 := fun x ↦ if (x : Fin 2) = 0 then 1 else 0
  have h00 : σ₀₀ ≠ fun _ ↦ (1 : Fin 2) := fun h ↦ zero_ne_one (congrFun h ⟨0, Finset.mem_univ 0⟩)
  have h10 : σ₁₀ ≠ fun _ ↦ (1 : Fin 2) := fun h ↦
    (by decide : (0 : Fin 2) ≠ 1) (by simpa [σ₁₀] using congrFun h ⟨1, Finset.mem_univ 1⟩)
  have hc1 : c = 1 := by
    have := congrFun (congrFun hc σ₀₀) σ₀₀
    have hres : Finset.restrict₂ (π := fun _ ↦ Fin 2) hA σ₀₀ = s₀ := rfl
    simpa [witnessTwoProj, h00, hres, σ₀₀, s₀, inclusion_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal] using this.symm
  have hc0 : c = 0 := by
    have := congrFun (congrFun hc σ₁₀) σ₁₀
    have hne : Finset.restrict₂ (π := fun _ ↦ Fin 2) hA σ₁₀ ≠ s₀ := fun h ↦
      (by decide : (1 : Fin 2) ≠ 0) (by simpa [σ₁₀, s₀] using congrFun h ⟨0, by simp⟩)
    simpa [witnessTwoProj, h10, hne, inclusion_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal] using this.symm
  exact one_ne_zero (hc1.symm.trans hc0)

/-- Reduced-kernel agreement does not imply local indistinguishability and does not require
equality of the normalized reduced density matrices, even for nonzero star projections `P` and `Q`
with `P * Q = P`. -/
theorem exists_reducedKernelsAgree_not_isLocallyIndistinguishable :
    ∃ (P Q : Matrix (↥(Finset.univ : Finset (Fin 2)) → Fin 2)
        (↥(Finset.univ : Finset (Fin 2)) → Fin 2) ℂ),
      IsStarProjection P ∧ IsStarProjection Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧ P * Q = P ∧
        ReducedKernelsAgree (Finset.subset_univ ({0} : Finset (Fin 2))) P Q ∧
        ¬ IsLocallyIndistinguishable (Finset.subset_univ ({0} : Finset (Fin 2))) P ∧
        P.trace⁻¹ • partialTrace (Finset.subset_univ ({0} : Finset (Fin 2))) P ≠
          Q.trace⁻¹ • partialTrace (Finset.subset_univ ({0} : Finset (Fin 2))) Q := by
  let hA : ({0} : Finset (Fin 2)) ⊆ Finset.univ := Finset.subset_univ _
  let s₀ : ZeroFin 2 → Fin 2 := fun _ ↦ 0
  have hP : IsStarProjection witnessTwoProj :=
    Matrix.isStarProjection_diagonal_iff.2 fun σ ↦ by
      by_cases h : σ = fun _ ↦ 1 <;> simp [h, IsStarProjection.one, IsStarProjection.zero]
  have hP0 : witnessTwoProj ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h (fun _ ↦ 0)) (fun _ ↦ 0)
    have hne : (fun _ : FullFin 2 ↦ (0 : Fin 2)) ≠ fun _ ↦ 1 := fun h' ↦
      zero_ne_one (congrFun h' ⟨0, Finset.mem_univ 0⟩)
    simp [witnessTwoProj, hne] at h0
  have h1PT : partialTrace hA (1 : Matrix (FullFin 2 → Fin 2) _ ℂ) = (2 : ℂ) • 1 := by
    rw [partialTrace_one, Fintype.card_congr fin2_compl_equiv]; simp
  have hker : ReducedKernelsAgree hA witnessTwoProj 1 := by
    ext v
    simp only [LinearMap.mem_ker, mulVecLin_apply, h1PT, smul_mulVec, one_mulVec,
      smul_eq_zero, OfNat.ofNat_ne_zero, false_or]
    refine ⟨fun hv ↦ funext fun a ↦ ?_, by rintro rfl; simp⟩
    have ha := congrFun hv a
    simp only [mulVec, dotProduct, partialTrace_witnessTwoProj, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at ha
    rw [Pi.zero_apply]
    by_cases h1 : a = fun _ ↦ 1
    · subst h1; simpa only [↓reduceIte, one_mul] using ha
    · rw [ite_eq_right h1] at ha
      simpa only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using ha
  have hne_norm :
      witnessTwoProj.trace⁻¹ • partialTrace hA witnessTwoProj ≠
        (1 : Matrix (FullFin 2 → Fin 2) _ ℂ).trace⁻¹ • partialTrace hA 1 := by
    intro heq
    have hval := congrFun (congrFun heq s₀) s₀
    have hPtr : witnessTwoProj.trace = 3 := by
      rw [← trace_partialTrace hA, Matrix.trace, ← fin2_zero_equiv.symm.sum_comp, Fin.sum_univ_two]
      have h0 : fin2_zero_equiv.symm 0 ≠ fun _ ↦ 1 := fun h ↦
        zero_ne_one (congrFun h ⟨0, by simp⟩)
      have h1 : fin2_zero_equiv.symm 1 = fun _ ↦ 1 := funext fun _ ↦ rfl
      simp [Matrix.diag_apply, partialTrace_witnessTwoProj, h0, h1]
      norm_num
    have h1tr : (1 : Matrix (FullFin 2 → Fin 2) _ ℂ).trace = 4 := by simp [Matrix.trace_one]
    have h01 : s₀ ≠ fun _ ↦ 1 := fun h ↦ zero_ne_one (congrFun h ⟨0, by simp⟩)
    simp [hPtr, h1tr, partialTrace_witnessTwoProj, h01, h1PT] at hval
  exact ⟨witnessTwoProj, 1, hP, IsStarProjection.one _, hP0, one_ne_zero, Matrix.mul_one _, hker,
    not_isLocallyIndistinguishable_witnessTwoProj, hne_norm⟩

private def mkCfg3 (f : Fin 3 → ZMod 2) : FullFin 3 → ZMod 2 := fun x ↦ f x.val

private theorem mkCfg3_ne {f g : Fin 3 → ZMod 2} (i : Fin 3) (hi : f i ≠ g i) :
    mkCfg3 f ≠ mkCfg3 g :=
  fun h ↦ hi (by simpa [mkCfg3] using congrFun h ⟨i, by simp⟩)

private def rankTwoVec₀ (σ : FullFin 3 → ZMod 2) : ℂ :=
  if σ = mkCfg3 ![0, 0, 0] ∨ σ = mkCfg3 ![1, 1, 1] then 1 else 0

private def rankTwoVec₁ (σ : FullFin 3 → ZMod 2) : ℂ :=
  if σ = mkCfg3 ![0, 0, 1] ∨ σ = mkCfg3 ![1, 1, 0] then 1 else 0

private noncomputable def rankTwoProj : Matrix (FullFin 3 → ZMod 2) (FullFin 3 → ZMod 2) ℂ :=
  (2 : ℂ)⁻¹ • (vecMulVec rankTwoVec₀ rankTwoVec₀ + vecMulVec rankTwoVec₁ rankTwoVec₁)

private theorem rankTwoVec_dot :
    rankTwoVec₀ ⬝ᵥ rankTwoVec₀ = 2 ∧ rankTwoVec₁ ⬝ᵥ rankTwoVec₁ = 2 ∧
      rankTwoVec₀ ⬝ᵥ rankTwoVec₁ = 0 ∧ rankTwoVec₁ ⬝ᵥ rankTwoVec₀ = 0 := by
  have h01 : rankTwoVec₀ ⬝ᵥ rankTwoVec₁ = 0 := Finset.sum_eq_zero fun σ _ ↦ by
    by_cases h0 : σ = mkCfg3 ![0, 0, 0] ∨ σ = mkCfg3 ![1, 1, 1]
    · rcases h0 with rfl | rfl
      · simp [rankTwoVec₀, rankTwoVec₁, mkCfg3_ne (f := ![0, 0, 0]) (g := ![0, 0, 1]) 2 (by decide),
          mkCfg3_ne (f := ![0, 0, 0]) (g := ![1, 1, 0]) 0 (by decide)]
      · simp [rankTwoVec₀, rankTwoVec₁, mkCfg3_ne (f := ![1, 1, 1]) (g := ![0, 0, 1]) 0 (by decide),
          mkCfg3_ne (f := ![1, 1, 1]) (g := ![1, 1, 0]) 2 (by decide)]
    · simp [rankTwoVec₀, h0]
  exact ⟨sum_pair_indicator_eq_two _ _ (mkCfg3_ne 0 (by decide)),
    sum_pair_indicator_eq_two _ _ (mkCfg3_ne 0 (by decide)),
    h01, by rw [dotProduct_comm, h01]⟩

private theorem isStarProjection_rankTwoProj : IsStarProjection rankTwoProj := by
  obtain ⟨h00, h11, h01, h10⟩ := rankTwoVec_dot
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    simp only [rankTwoProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.vecMulVec_mul_vecMulVec, h00, h11, h01, h10]
    ext σ τ
    simp only [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [IsSelfAdjoint, star_eq_conjTranspose]
    have h0s : star rankTwoVec₀ = rankTwoVec₀ := funext fun σ ↦ by
      by_cases h : σ = mkCfg3 ![0, 0, 0] ∨ σ = mkCfg3 ![1, 1, 1] <;> simp [rankTwoVec₀, h]
    have h1s : star rankTwoVec₁ = rankTwoVec₁ := funext fun σ ↦ by
      by_cases h : σ = mkCfg3 ![0, 0, 1] ∨ σ = mkCfg3 ![1, 1, 0] <;> simp [rankTwoVec₁, h]
    simp [rankTwoProj, conjTranspose_smul, conjTranspose_add, conjTranspose_vecMulVec, h0s, h1s]

private theorem isLocallyIndistinguishable_rankTwoProj :
    IsLocallyIndistinguishable (Finset.subset_univ ({0} : Finset (Fin 3))) rankTwoProj := by
  intro O
  let hA : ({0} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
  let s0 : ZeroFin 3 → ZMod 2 := fun _ ↦ 0
  let s1 : ZeroFin 3 → ZMod 2 := fun _ ↦ 1
  let c := (O s0 s0 + O s1 s1) / 2
  have hoff (f g : Fin 3 → ZMod 2) (i : Fin 3) (hi : i ≠ 0) (hfg : f i ≠ g i) :
      inclusion hA O (mkCfg3 f) (mkCfg3 g) = 0 := by
    rw [inclusion_apply, ite_eq_right]
    exact fun h ↦ hfg (by simpa [mkCfg3] using h ⟨i, by simp⟩ (by simpa using hi))
  have hdiag (f : Fin 3 → ZMod 2) (s : ZeroFin 3 → ZMod 2) (hs : f 0 = s ⟨0, by simp⟩) :
      inclusion hA O (mkCfg3 f) (mkCfg3 f) = O s s := by
    have hr : Finset.restrict₂ (π := fun _ ↦ ZMod 2) hA (mkCfg3 f) = s := funext fun ⟨x, hx⟩ ↦ by
      have : x = 0 := Finset.mem_singleton.1 hx; subst this; exact hs
    rw [inclusion_apply, ite_eq_left (fun _ _ ↦ rfl), hr]
  have h00 : rankTwoVec₀ ⬝ᵥ (inclusion hA O *ᵥ rankTwoVec₀) = 2 * c := by
    unfold rankTwoVec₀
    rw [pair_indicator_dot_mulVec _ _ _ _ _ (mkCfg3_ne 0 (by decide)) (mkCfg3_ne 0 (by decide)),
      hdiag ![0, 0, 0] s0 rfl, hdiag ![1, 1, 1] s1 rfl,
      hoff ![0, 0, 0] ![1, 1, 1] 1 (by decide) (by decide),
      hoff ![1, 1, 1] ![0, 0, 0] 1 (by decide) (by decide)]; dsimp only [c]; ring
  have h11 : rankTwoVec₁ ⬝ᵥ (inclusion hA O *ᵥ rankTwoVec₁) = 2 * c := by
    unfold rankTwoVec₁
    rw [pair_indicator_dot_mulVec _ _ _ _ _ (mkCfg3_ne 0 (by decide)) (mkCfg3_ne 0 (by decide)),
      hdiag ![0, 0, 1] s0 rfl, hdiag ![1, 1, 0] s1 rfl,
      hoff ![0, 0, 1] ![1, 1, 0] 1 (by decide) (by decide),
      hoff ![1, 1, 0] ![0, 0, 1] 1 (by decide) (by decide)]; dsimp only [c]; ring
  have h01 : rankTwoVec₀ ⬝ᵥ (inclusion hA O *ᵥ rankTwoVec₁) = 0 := by
    unfold rankTwoVec₀ rankTwoVec₁
    rw [pair_indicator_dot_mulVec _ _ _ _ _ (mkCfg3_ne 0 (by decide)) (mkCfg3_ne 0 (by decide)),
      hoff ![0, 0, 0] ![0, 0, 1] 2 (by decide) (by decide),
      hoff ![0, 0, 0] ![1, 1, 0] 1 (by decide) (by decide),
      hoff ![1, 1, 1] ![0, 0, 1] 1 (by decide) (by decide),
      hoff ![1, 1, 1] ![1, 1, 0] 2 (by decide) (by decide)]; ring
  have h10 : rankTwoVec₁ ⬝ᵥ (inclusion hA O *ᵥ rankTwoVec₀) = 0 := by
    unfold rankTwoVec₀ rankTwoVec₁
    rw [pair_indicator_dot_mulVec _ _ _ _ _ (mkCfg3_ne 0 (by decide)) (mkCfg3_ne 0 (by decide)),
      hoff ![0, 0, 1] ![0, 0, 0] 2 (by decide) (by decide),
      hoff ![0, 0, 1] ![1, 1, 1] 1 (by decide) (by decide),
      hoff ![1, 1, 0] ![0, 0, 0] 1 (by decide) (by decide),
      hoff ![1, 1, 0] ![1, 1, 1] 2 (by decide) (by decide)]; ring
  refine ⟨c, ?_⟩
  have hmul_vv (a b d e : (FullFin 3 → ZMod 2) → ℂ) :
      vecMulVec a b * inclusion hA O * vecMulVec d e =
        (b ⬝ᵥ (inclusion hA O *ᵥ d)) • vecMulVec a e := by
    rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec]
    ext σ τ; simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [rankTwoProj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul,
    Matrix.mul_add, hmul_vv, h00, h11, h01, h10, zero_smul, add_zero, zero_add]
  ext σ τ; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

private def rankTwoCfgs : Fin 4 → FullFin 3 → ZMod 2 :=
  ![mkCfg3 ![0, 0, 0], mkCfg3 ![1, 1, 1], mkCfg3 ![0, 0, 1], mkCfg3 ![1, 1, 0]]

private theorem rankTwoCfgs_snd_ne {i j : Fin 4} (hij : i ≠ j) :
    (configurationEquiv (Finset.subset_univ ({0} : Finset (Fin 3))) (rankTwoCfgs i)).2 ≠
      (configurationEquiv (Finset.subset_univ ({0} : Finset (Fin 3))) (rankTwoCfgs j)).2 := by
  intro heq
  have h1 := congrFun heq ⟨⟨1, by simp⟩, by simp⟩
  have h2 := congrFun heq ⟨⟨2, by simp⟩, by simp⟩
  fin_cases i <;> fin_cases j <;>
    simp_all [rankTwoCfgs, mkCfg3, configurationEquiv_apply_snd]

private theorem rankTwoProj_entry_term (a b : ZeroFin 3 → ZMod 2)
    (ζ : {i : FullFin 3 // (i : Fin 3) ∉ ({0} : Finset (Fin 3))} → ZMod 2) :
    let hA : ({0} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
    rankTwoProj ((configurationEquiv hA).symm (a, ζ)) ((configurationEquiv hA).symm (b, ζ)) =
      (2 : ℂ)⁻¹ * ∑ k : Fin 4,
        if (a, ζ) = configurationEquiv hA (rankTwoCfgs k) ∧
            (b, ζ) = configurationEquiv hA (rankTwoCfgs k) then (1 : ℂ) else 0 := by
  intro hA
  have hiff (x : ZeroFin 3 → ZMod 2) (k : Fin 4) :
      (configurationEquiv hA).symm (x, ζ) = rankTwoCfgs k ↔
        (x, ζ) = configurationEquiv hA (rankTwoCfgs k) :=
    (configurationEquiv hA).symm_apply_eq
  have hpair_ind (i j : Fin 4) (hij : i ≠ j) :
      (if (a, ζ) = configurationEquiv hA (rankTwoCfgs i) then (1 : ℂ) else 0) *
        (if (b, ζ) = configurationEquiv hA (rankTwoCfgs j) then 1 else 0) = 0 := by
    split_ifs with hi hj
    · exact (rankTwoCfgs_snd_ne hij (by rw [← congrArg Prod.snd hi, ← congrArg Prod.snd hj])).elim
    · ring
    · ring
    · ring
  have hdiag_ind (k : Fin 4) :
      (if (a, ζ) = configurationEquiv hA (rankTwoCfgs k) then (1 : ℂ) else 0) *
        (if (b, ζ) = configurationEquiv hA (rankTwoCfgs k) then 1 else 0) =
      if (a, ζ) = configurationEquiv hA (rankTwoCfgs k) ∧
          (b, ζ) = configurationEquiv hA (rankTwoCfgs k) then 1 else 0 := by
    by_cases h1 : (a, ζ) = configurationEquiv hA (rankTwoCfgs k) <;>
      by_cases h2 : (b, ζ) = configurationEquiv hA (rankTwoCfgs k) <;> simp [h1, h2]
  have hsum_ind (i j : Fin 4) (hij : i ≠ j) (x : ZeroFin 3 → ZMod 2) :
      (if (x, ζ) = configurationEquiv hA (rankTwoCfgs i) ∨
          (x, ζ) = configurationEquiv hA (rankTwoCfgs j) then (1 : ℂ) else 0) =
      (if (x, ζ) = configurationEquiv hA (rankTwoCfgs i) then 1 else 0) +
        (if (x, ζ) = configurationEquiv hA (rankTwoCfgs j) then 1 else 0) := by
    by_cases h1 : (x, ζ) = configurationEquiv hA (rankTwoCfgs i) <;>
      by_cases h2 : (x, ζ) = configurationEquiv hA (rankTwoCfgs j)
    · exact (rankTwoCfgs_snd_ne hij (by rw [← congrArg Prod.snd h1, ← congrArg Prod.snd h2])).elim
    · have hcij : rankTwoCfgs i ≠ rankTwoCfgs j := fun h ↦ rankTwoCfgs_snd_ne hij (by rw [h])
      simp [h1, hcij]
    · have hcji : rankTwoCfgs j ≠ rankTwoCfgs i := fun h ↦ rankTwoCfgs_snd_ne hij (by rw [h])
      simp [h2, hcji]
    · simp [h1, h2]
  simp only [rankTwoProj, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul,
    rankTwoVec₀, rankTwoVec₁, Fin.sum_univ_four,
    show mkCfg3 ![0, 0, 0] = rankTwoCfgs 0 from rfl,
    show mkCfg3 ![1, 1, 1] = rankTwoCfgs 1 from rfl,
    show mkCfg3 ![0, 0, 1] = rankTwoCfgs 2 from rfl,
    show mkCfg3 ![1, 1, 0] = rankTwoCfgs 3 from rfl, hiff,
    hsum_ind 0 1 (by decide), hsum_ind 2 3 (by decide)]
  simp only [add_mul, mul_add, hpair_ind 0 1 (by decide), hpair_ind 1 0 (by decide),
    hpair_ind 2 3 (by decide), hpair_ind 3 2 (by decide), hdiag_ind, add_zero, zero_add, add_assoc]

private theorem partialTrace_rankTwoProj :
    partialTrace (Finset.subset_univ ({0} : Finset (Fin 3))) rankTwoProj = 1 := by
  let hA : ({0} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
  have h1_val (k : Fin 4) : ((configurationEquiv hA (rankTwoCfgs k)).1) ⟨0, by simp⟩ =
      if k = 0 ∨ k = 2 then 0 else 1 := by
    fin_cases k <;> simp [rankTwoCfgs, mkCfg3, configurationEquiv_apply_fst]
  ext a b
  rw [partialTrace_apply, Matrix.one_apply]
  simp_rw [rankTwoProj_entry_term a b, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcnt (k : Fin 4) :
      ∑ ζ, (if (a, ζ) = configurationEquiv hA (rankTwoCfgs k) ∧
          (b, ζ) = configurationEquiv hA (rankTwoCfgs k) then (1 : ℂ) else 0) =
      if a = b ∧ a = (configurationEquiv hA (rankTwoCfgs k)).1 then 1 else 0 := by
    by_cases h : a = b ∧ a = (configurationEquiv hA (rankTwoCfgs k)).1
    · rcases h with ⟨rfl, ha⟩
      simp_rw [show ∀ ζ, ((a, ζ) = configurationEquiv hA (rankTwoCfgs k) ∧
          (a, ζ) = configurationEquiv hA (rankTwoCfgs k)) ↔
          ζ = (configurationEquiv hA (rankTwoCfgs k)).2 from fun _ ↦ by simp [Prod.ext_iff, ha]]
      simp [ha]
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun ζ _ ↦ ite_eq_right fun ⟨ha, hb⟩ ↦ h
        ⟨(congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm, congrArg Prod.fst ha⟩
  simp_rw [hcnt]
  by_cases hab : a = b
  · subst hab
    have hval : a ⟨0, by simp⟩ = 0 ∨ a ⟨0, by simp⟩ = 1 :=
      (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) _
    have heq_iff (k : Fin 4) : a = Finset.restrict₂ (π := fun _ ↦ ZMod 2) hA (rankTwoCfgs k) ↔
        a ⟨0, by simp⟩ = if k = 0 ∨ k = 2 then 0 else 1 := by
      rw [← configurationEquiv_apply_fst hA, ← h1_val k]
      exact ⟨fun h ↦ congrFun h ⟨0, by simp⟩, fun h ↦ funext fun ⟨x, hx⟩ ↦ by
        have : x = 0 := Finset.mem_singleton.1 hx; subst this; exact h⟩
    rw [Fin.sum_univ_four]
    rcases hval with h0 | h1
    · simp [heq_iff, h0]; norm_num
    · simp [heq_iff, h1]; norm_num
  · simp [hab]

/-- Local indistinguishability and reduced-kernel agreement hold jointly for a rank-two star
projection on three qubits (the subspace spanned by `|000⟩ + |111⟩` and `|001⟩ + |110⟩` against
the identity on site `0`). -/
theorem exists_isLocallyIndistinguishable_and_reducedKernelsAgree_rank_two :
    ∃ (P : Matrix (↥(Finset.univ : Finset (Fin 3)) → ZMod 2)
        (↥(Finset.univ : Finset (Fin 3)) → ZMod 2) ℂ),
      IsStarProjection P ∧ P.rank = 2 ∧
        IsLocallyIndistinguishable (Finset.subset_univ ({0} : Finset (Fin 3))) P ∧
        ReducedKernelsAgree (Finset.subset_univ ({0} : Finset (Fin 3))) P 1 := by
  let hA : ({0} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
  obtain ⟨h00, h11, -, -⟩ := rankTwoVec_dot
  have hrank : rankTwoProj.rank = 2 := by
    have htr : rankTwoProj.trace = 2 := by
      simp only [rankTwoProj, trace_smul, trace_add, trace_vecMulVec, h00, h11, smul_eq_mul]
      norm_num
    have heq := isStarProjection_rankTwoProj.isIdempotentElem.trace_eq_rank
    rw [htr] at heq
    exact_mod_cast heq.symm
  have hker : ReducedKernelsAgree hA rankTwoProj 1 := by
    set c : ℂ := (Fintype.card ({i : FullFin 3 // (i : Fin 3) ∉ ({0} : Finset (Fin 3))} →
      ZMod 2) : ℂ)
    have hc : c ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hsmul : (c • (1 : Matrix (ZeroFin 3 → ZMod 2) (ZeroFin 3 → ZMod 2) ℂ)).mulVecLin =
        c • (1 : Matrix (ZeroFin 3 → ZMod 2) (ZeroFin 3 → ZMod 2) ℂ).mulVecLin :=
      LinearMap.ext (smul_mulVec c _)
    rw [reducedKernelsAgree_iff, partialTrace_rankTwoProj, partialTrace_one, hsmul,
      LinearMap.ker_smul _ _ hc]
  exact ⟨rankTwoProj, isStarProjection_rankTwoProj, hrank,
    isLocallyIndistinguishable_rankTwoProj, hker⟩

end Witnesses

end TauCeti.QuantumSpin
