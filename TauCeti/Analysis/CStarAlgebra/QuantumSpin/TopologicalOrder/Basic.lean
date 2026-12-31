/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.PartialTrace
public import TauCeti.InformationTheory.Coding.Quantum.LocalOperator
import TauCeti.Algebra.Group.Idempotent
import TauCeti.LinearAlgebra.Matrix.MulVec.Kernel
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank.Factorization
import TauCeti.LinearAlgebra.Matrix.Rank.Kernel.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.LinearAlgebra.Span.Basic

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

For TQO-1, we prove monotonicity under shrinking `A`, invariance under enlarging the ambient
volume `Λ` (when the local basis is nonempty), and scalar-scaling stability. Using
`TauCeti.QuantumSpin.localExpectation` and the
scalar-compression trace laws in `TauCeti.Analysis.CStarAlgebra.QuantumSpin.PartialTrace`, we prove
the compression formula `P * inclusion hA O * P = localExpectation hA P O • P` for idempotents over
a characteristic-zero star field, the left-annihilation rule
`inclusion_sub_localExpectation_mul_eq_zero` when `inclusion hA O` commutes with `P`, range and
matrix-element characterizations for star projections,
and automatic TQO-1 for any matrix of rank at most one over a star field. Over `ℂ`, we connect
TQO-1 directly to `Submodule.IsDetectable`, `Submodule.IsCorrectable` (including the finite erasure
basis of matrix units), and `Submodule.DetectsUpTo` for qubit systems.

For TQO-2, we prove equivalence with equality of reduced ranges for Hermitian operators over any
field with star, invariance under scaling by non-zero-divisors over commutative semirings,
invariance under ambient inclusions when the cast configuration count is a non-zero-divisor,
invariance under normalized partial traces (over characteristic-zero semifields with nonempty
local basis), stability under shrinking `A` for positive semidefinite operators over
proper star-ordered commutative rings, the local-annihilation consequence
`inclusion hA O * P = 0 → inclusion hA O * Q = 0` for Hermitian `P` and positive semidefinite `Q`
(and its converse for positive semidefinite `P` and `Q`), and the combined TQO-1 + TQO-2
annihilation of subtracted local terms commuting with a star projection `P` over a star-ordered
field. Concrete finite-qubit
independence and non-vacuity witnesses live in
`TauCeti.Analysis.CStarAlgebra.QuantumSpin.TopologicalOrder.Examples`.

## References

* S. Bravyi, M. B. Hastings, and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, `arXiv:1001.0344v1`, §2.2 and Corollary 2.1, pp. 8–9.
* E. Knill and R. Laflamme, *A theory of quantum error-correcting codes*, Phys. Rev. A 55 (1997),
  §3, Theorems 3.1 and 3.2; `arXiv:quant-ph/9604034`.
-/

public section

open Matrix
open scoped ComplexOrder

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

@[simp]
theorem isLocallyIndistinguishable_zero (hA : A ⊆ Λ) :
    IsLocallyIndistinguishable hA (0 : Matrix (Λ → S) (Λ → S) R) :=
  fun _ ↦ ⟨0, by simp⟩

/-- Every idempotent matrix is locally indistinguishable on the empty region. -/
theorem _root_.IsIdempotentElem.isLocallyIndistinguishable_empty {P : Matrix (Λ → S) (Λ → S) R}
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
  conv_lhs => rw [hO]
  simp only [map_smul, map_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP.eq]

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
  simp only [Matrix.smul_mul, Matrix.mul_smul, hc, smul_smul]
  congr 1
  ac_rfl

/-- With a nonempty local basis, local indistinguishability is invariant under enlarging the
ambient volume `Λ ⊆ Λ'`. -/
@[simp]
theorem isLocallyIndistinguishable_inclusion_iff [Nonempty S] (hA : A ⊆ Λ) (hΛ : Λ ⊆ Λ')
    (P : Matrix (Λ → S) (Λ → S) R) :
    IsLocallyIndistinguishable (hA.trans hΛ) (inclusion hΛ P) ↔
      IsLocallyIndistinguishable hA P := by
  refine forall_congr' fun O ↦ exists_congr fun c ↦ ?_
  rw [← inclusion_inclusion hA hΛ O, ← map_mul, ← map_mul, ← map_smul]
  exact (inclusion_injective hΛ).eq_iff

/-- Range characterization of TQO-1 for a star projection `P`. -/
theorem isLocallyIndistinguishable_iff_forall_mem_range (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) R} (hP : IsStarProjection P) :
    IsLocallyIndistinguishable hA P ↔
      ∀ O : Matrix (A → S) (A → S) R, ∃ c : R,
        ∀ ψ ∈ LinearMap.range P.mulVecLin, ∀ φ ∈ LinearMap.range P.mulVecLin,
          star ψ ⬝ᵥ (inclusion hA O *ᵥ φ) = c * (star ψ ⬝ᵥ φ) := by
  simp only [isLocallyIndistinguishable_iff, hP.mul_mul_eq_smul_iff]

/-- Ground-state choice independence: under TQO-1 for a star projection `P`, all vectors in the
range of `P` with equal `star ψ ⬝ᵥ ψ = star φ ⬝ᵥ φ` (in particular, all unit vectors) have the same
expectation value for `inclusion hA O`. -/
theorem IsLocallyIndistinguishable.star_dotProduct_mulVec_eq_of_star_dotProduct_eq {hA : A ⊆ Λ}
    {P : Matrix (Λ → S) (Λ → S) R} (h : IsLocallyIndistinguishable hA P)
    (hP : IsStarProjection P) (O : Matrix (A → S) (A → S) R)
    {ψ φ : (Λ → S) → R} (hψ : ψ ∈ LinearMap.range P.mulVecLin)
    (hφ : φ ∈ LinearMap.range P.mulVecLin)
    (hnorm : star ψ ⬝ᵥ ψ = star φ ⬝ᵥ φ) :
    star ψ ⬝ᵥ (inclusion hA O *ᵥ ψ) = star φ ⬝ᵥ (inclusion hA O *ᵥ φ) := by
  obtain ⟨c, hc⟩ := h O
  have heq := (hP.mul_mul_eq_smul_iff _ _).mp hc
  rw [heq ψ hψ ψ hψ, heq φ hφ φ hφ, hnorm]

/-- Under TQO-1 for a star projection `P`, orthogonal vectors in the range of `P` have zero matrix
element under every observable supported on `A`. -/
theorem IsLocallyIndistinguishable.star_dotProduct_mulVec_eq_zero_of_ortho {hA : A ⊆ Λ}
    {P : Matrix (Λ → S) (Λ → S) R} (h : IsLocallyIndistinguishable hA P)
    (hP : IsStarProjection P) (O : Matrix (A → S) (A → S) R)
    {ψ φ : (Λ → S) → R} (hψ : ψ ∈ LinearMap.range P.mulVecLin)
    (hφ : φ ∈ LinearMap.range P.mulVecLin) (horth : star ψ ⬝ᵥ φ = 0) :
    star ψ ⬝ᵥ (inclusion hA O *ᵥ φ) = 0 := by
  obtain ⟨c, hc⟩ := h O
  rw [(hP.mul_mul_eq_smul_iff _ _).mp hc ψ hψ φ hφ, horth, mul_zero]

end TQO1Defs

section TQO1Semifield

variable {L S R : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
  [Semifield R] [StarRing R] {A Λ : Finset L}

/-- Scaling `P` by a nonzero scalar preserves and reflects local indistinguishability. -/
@[simp]
theorem isLocallyIndistinguishable_smul_iff (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R)
    {a : R} (ha : a ≠ 0) :
    IsLocallyIndistinguishable hA (a • P) ↔ IsLocallyIndistinguishable hA P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul a⟩
  simpa [smul_smul, inv_mul_cancel₀ ha] using h.smul a⁻¹

end TQO1Semifield

section TQO1Field

variable {L S R : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
  [Field R] [StarRing R] {A Λ : Finset L}

/-- Any matrix of rank at most one over a field with star satisfies TQO-1 on every subregion. -/
theorem isLocallyIndistinguishable_of_rank_le_one (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) R} (hrank : P.rank ≤ 1) :
    IsLocallyIndistinguishable hA P := fun O ↦
  ⟨(P * inclusion hA O).trace, Matrix.mul_mul_eq_trace_mul_smul_of_rank_le_one hrank _⟩

section CharZero

variable [CharZero R]

/-- Under TQO-1 for an idempotent `P`, the compression `P * inclusion hA O * P` equals
`localExpectation hA P O • P`. This holds even when `P = 0`. -/
theorem IsLocallyIndistinguishable.mul_inclusion_mul_eq_localExpectation_smul {hA : A ⊆ Λ}
    {P : Matrix (Λ → S) (Λ → S) R} (h : IsLocallyIndistinguishable hA P)
    (hP : IsIdempotentElem P) (O : Matrix (A → S) (A → S) R) :
    P * inclusion hA O * P = localExpectation hA P O • P := by
  by_cases hP0 : P = 0
  · simp [hP0]
  · obtain ⟨c, hc⟩ := h O
    rwa [← eq_localExpectation_of_mul_inclusion_mul_eq_smul hA hP hP0 hc]

/-- Under TQO-1 for a nonzero idempotent `P`, `P * inclusion hA O * P = c • P` holds if and only if
`c = localExpectation hA P O`. -/
theorem IsLocallyIndistinguishable.mul_inclusion_mul_eq_smul_iff {hA : A ⊆ Λ}
    {P : Matrix (Λ → S) (Λ → S) R} (h : IsLocallyIndistinguishable hA P)
    (hP : IsIdempotentElem P) (hP0 : P ≠ 0) (O : Matrix (A → S) (A → S) R) (c : R) :
    P * inclusion hA O * P = c • P ↔ c = localExpectation hA P O :=
  ⟨eq_localExpectation_of_mul_inclusion_mul_eq_smul hA hP hP0, fun hc ↦ by
    rw [hc]
    exact h.mul_inclusion_mul_eq_localExpectation_smul hP O⟩

/-- Under TQO-1 on `A` for an idempotent `P`, subtracting `localExpectation hA P O` kills the
compression of `inclusion hA O` to `P`. -/
theorem IsLocallyIndistinguishable.mul_inclusion_sub_localExpectation_mul {hA : A ⊆ Λ}
    {P : Matrix (Λ → S) (Λ → S) R} (h : IsLocallyIndistinguishable hA P)
    (hP : IsIdempotentElem P) (O : Matrix (A → S) (A → S) R) :
    P * inclusion hA (O - localExpectation hA P O • 1) * P = 0 := by
  simp only [map_sub, map_smul, map_one, Matrix.mul_sub, Matrix.sub_mul,
    h.mul_inclusion_mul_eq_localExpectation_smul hP O,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hP.eq, sub_self]

/-- Under TQO-1 on `A` for an idempotent `P`, if a local observable `O` on `A` commutes with `P`,
then subtracting `localExpectation hA P O` yields an operator annihilating `P` on the left. -/
theorem IsLocallyIndistinguishable.inclusion_sub_localExpectation_mul_eq_zero {hA : A ⊆ Λ}
    {P : Matrix (Λ → S) (Λ → S) R} (h : IsLocallyIndistinguishable hA P)
    (hP : IsIdempotentElem P) {O : Matrix (A → S) (A → S) R}
    (hcomm : Commute (inclusion hA O) P) :
    inclusion hA (O - localExpectation hA P O • 1) * P = 0 := by
  have hcomp := h.mul_inclusion_sub_localExpectation_mul hP O
  have hcomm' : Commute (inclusion hA (O - localExpectation hA P O • 1)) P := by
    rw [map_sub, map_smul, map_one]
    exact hcomm.sub_left ((Commute.one_left P).smul_left _)
  rwa [Matrix.mul_assoc, hP.mul_mul_eq_mul_of_commute hcomm'] at hcomp

/-- Under TQO-1 for a star projection `P`, every matrix element of `inclusion hA O` on the range
of `P` is `localExpectation hA P O * (star ψ ⬝ᵥ φ)`. -/
theorem IsLocallyIndistinguishable.star_dotProduct_mulVec_eq_localExpectation_mul_dotProduct
    {hA : A ⊆ Λ} {P : Matrix (Λ → S) (Λ → S) R} (h : IsLocallyIndistinguishable hA P)
    (hP : IsStarProjection P) (O : Matrix (A → S) (A → S) R)
    {ψ φ : (Λ → S) → R} (hψ : ψ ∈ LinearMap.range P.mulVecLin)
    (hφ : φ ∈ LinearMap.range P.mulVecLin) :
    star ψ ⬝ᵥ (inclusion hA O *ᵥ φ) = localExpectation hA P O * (star ψ ⬝ᵥ φ) :=
  (hP.mul_mul_eq_smul_iff _ _).mp
    (h.mul_inclusion_mul_eq_localExpectation_smul hP.isIdempotentElem O) ψ hψ φ hφ

end CharZero

end TQO1Field

section QuantumCodeComparison

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {A Λ : Finset L}

/-- Over `ℂ`, TQO-1 for a star projection `P` is equivalent to every local observable on `A` being
detectable by the code `LinearMap.range P.mulVecLin`. -/
theorem isLocallyIndistinguishable_iff_forall_isDetectable (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) ℂ} (hP : IsStarProjection P) :
    IsLocallyIndistinguishable hA P ↔
      ∀ O : Matrix (A → S) (A → S) ℂ,
        (LinearMap.range P.mulVecLin).IsDetectable (inclusion hA O) := by
  simp only [isLocallyIndistinguishable_iff, hP.isDetectable_range_mulVecLin_iff]

/-- Over `ℂ`, TQO-1 on `A` for a star projection `P` is equivalent to the code
`LinearMap.range P.mulVecLin` correcting the full family of erasure operators supported on `A`. -/
theorem isLocallyIndistinguishable_iff_isCorrectable_inclusion (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) ℂ} (hP : IsStarProjection P) :
    IsLocallyIndistinguishable hA P ↔
      (LinearMap.range P.mulVecLin).IsCorrectable
        (fun O : Matrix (A → S) (A → S) ℂ ↦ inclusion hA O) := by
  rw [isLocallyIndistinguishable_iff_forall_isDetectable hA hP,
    Submodule.isCorrectable_iff_isDetectable]
  constructor
  · intro h O₁ O₂
    rw [conjTranspose_inclusion, ← map_mul]
    exact h _
  · intro h O
    simpa only [conjTranspose_one, map_one, Matrix.one_mul] using h 1 O

/-- Over `ℂ`, TQO-1 on `A` for a star projection `P` is equivalent to the code
`LinearMap.range P.mulVecLin` correcting the finite erasure basis of matrix units supported on
`A`. -/
theorem isLocallyIndistinguishable_iff_isCorrectable_single (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) ℂ} (hP : IsStarProjection P) :
    IsLocallyIndistinguishable hA P ↔
      (LinearMap.range P.mulVecLin).IsCorrectable
        (fun p : (A → S) × (A → S) ↦ inclusion hA (Matrix.single p.1 p.2 1)) := by
  rw [isLocallyIndistinguishable_iff_isCorrectable_inclusion hA hP]
  let f := (inclusion (S := S) (R := ℂ) hA).toAlgHom.toLinearMap
  have hspan :
      Submodule.span ℂ (Set.range (fun O : Matrix (A → S) (A → S) ℂ ↦ inclusion hA O)) =
        Submodule.span ℂ
          (Set.range (fun p : (A → S) × (A → S) ↦ inclusion hA (Matrix.single p.1 p.2 1))) := by
    have h := Submodule.span_range_eq_span_range_comp_of_span_eq_top (S := ℂ)
      (Matrix.stdBasis ℂ (A → S) (A → S)).span_eq f
    have hf : (f : Matrix (A → S) (A → S) ℂ → Matrix (Λ → S) (Λ → S) ℂ) =
        fun O ↦ inclusion hA O := by
      ext O σ τ
      simp only [f, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom]
    have hcomp :
        (fun O : Matrix (A → S) (A → S) ℂ ↦ inclusion hA O) ∘
            Matrix.stdBasis ℂ (A → S) (A → S) =
          fun p : (A → S) × (A → S) ↦ inclusion hA (Matrix.single p.1 p.2 1) := by
      ext ⟨i, j⟩ σ τ
      simp only [Function.comp_apply, Matrix.stdBasis_eq_single]
    rw [hf, hcomp] at h
    exact h
  rw [← Submodule.isCorrectable_span_iff,
    ← Submodule.isCorrectable_span_iff (E := fun p : (A → S) × (A → S) ↦
      inclusion hA (Matrix.single p.1 p.2 1))]
  exact hspan ▸ Iff.rfl

/-- For a qubit system (`S = ZMod 2`), a star projection whose code detects every Pauli error of
weight at most `t` satisfies TQO-1 on every region `A` with `A.card ≤ t`. -/
theorem _root_.IsStarProjection.isLocallyIndistinguishable_of_detectsUpTo [Fintype L]
    {P : Matrix (↥(Finset.univ : Finset L) → ZMod 2)
      (↥(Finset.univ : Finset L) → ZMod 2) ℂ}
    (hP : IsStarProjection P) {t : ℕ}
    (hdet : (LinearMap.range
      (reindexStarAlgEquiv ℂ ℂ (TauCeti.univConfigEquiv (S := ZMod 2)) P).mulVecLin).DetectsUpTo t)
    (hA : A.card ≤ t) :
    IsLocallyIndistinguishable (Finset.subset_univ A) P := by
  let U : Matrix (L → ZMod 2) (L → ZMod 2) ℂ :=
    reindexStarAlgEquiv ℂ ℂ (TauCeti.univConfigEquiv (S := ZMod 2)) P
  have hU : IsStarProjection U :=
    hP.map (reindexStarAlgEquiv ℂ ℂ (TauCeti.univConfigEquiv (S := ZMod 2)))
  rw [isLocallyIndistinguishable_iff]
  intro O
  have hd : (LinearMap.range U.mulVecLin).IsDetectable (A.localOp O) :=
    hdet.isDetectable_localOp hA O
  obtain ⟨c, hc⟩ := hU.isDetectable_range_mulVecLin_iff.mp hd
  refine ⟨c, ?_⟩
  have hback := congrArg (reindexStarAlgEquiv ℂ ℂ (TauCeti.univConfigEquiv (S := ZMod 2))).symm hc
  simpa only [U, map_mul, map_smul, Finset.localOp_eq_reindex_inclusion,
    StarAlgEquiv.symm_apply_apply] using hback

end QuantumCodeComparison

section TQO2Defs

variable {L S R : Type*} [DecidableEq L] [Fintype S] [CommSemiring R] {A Λ : Finset L}

/-- **Local/global ground-space consistency (TQO-2)**: the unnormalized partial traces of `P` and
`Q` onto `A ⊆ Λ` have equal kernels. -/
def ReducedKernelsAgree (hA : A ⊆ Λ) (P Q : Matrix (Λ → S) (Λ → S) R) : Prop :=
  LinearMap.ker (partialTrace hA P).mulVecLin = LinearMap.ker (partialTrace hA Q).mulVecLin

theorem reducedKernelsAgree_iff (hA : A ⊆ Λ) (P Q : Matrix (Λ → S) (Λ → S) R) :
    ReducedKernelsAgree hA P Q ↔
      LinearMap.ker (partialTrace hA P).mulVecLin = LinearMap.ker (partialTrace hA Q).mulVecLin :=
  Iff.rfl

@[simp, refl]
theorem ReducedKernelsAgree.refl (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R) :
    ReducedKernelsAgree hA P P := by
  rw [reducedKernelsAgree_iff]

@[symm]
theorem ReducedKernelsAgree.symm {hA : A ⊆ Λ} {P Q : Matrix (Λ → S) (Λ → S) R}
    (h : ReducedKernelsAgree hA P Q) : ReducedKernelsAgree hA Q P :=
  Eq.symm h

@[trans]
theorem ReducedKernelsAgree.trans {hA : A ⊆ Λ} {P Q M : Matrix (Λ → S) (Λ → S) R}
    (h₁ : ReducedKernelsAgree hA P Q) (h₂ : ReducedKernelsAgree hA Q M) :
    ReducedKernelsAgree hA P M :=
  Eq.trans h₁ h₂

end TQO2Defs

section TQO2Scaling

variable {L S R : Type*} [DecidableEq L] [Fintype S] [CommSemiring R]
  {A B Λ Λ' : Finset L}

@[simp]
theorem reducedKernelsAgree_smul_left (hA : A ⊆ Λ) (P Q : Matrix (Λ → S) (Λ → S) R)
    {c : R} (hc : c ∈ nonZeroDivisors R) :
    ReducedKernelsAgree hA (c • P) Q ↔ ReducedKernelsAgree hA P Q := by
  rw [reducedKernelsAgree_iff, reducedKernelsAgree_iff, partialTrace_smul,
    Matrix.ker_mulVecLin_smul _ hc]

@[simp]
theorem reducedKernelsAgree_smul_right (hA : A ⊆ Λ) (P Q : Matrix (Λ → S) (Λ → S) R)
    {c : R} (hc : c ∈ nonZeroDivisors R) :
    ReducedKernelsAgree hA P (c • Q) ↔ ReducedKernelsAgree hA P Q := by
  constructor <;> intro h
  · exact ((reducedKernelsAgree_smul_left hA Q P hc).mp h.symm).symm
  · exact ((reducedKernelsAgree_smul_left hA Q P hc).mpr h.symm).symm

/-- Collar/ambient choice independence: over a commutative semiring, comparing `P` on `Λ` with
`inclusion hB Q` is the same as comparing `partialTrace hAB Q` directly with
`partialTrace (hAB.trans hB) P`, whenever `(Fintype.card S : R) ^ (Λ \ B).card` is a
non-zero-divisor. -/
theorem reducedKernelsAgree_inclusion_right_iff [StarRing R] [DecidableEq S]
    (hAB : A ⊆ B) (hB : B ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R) (Q : Matrix (B → S) (B → S) R)
    (hc : (Fintype.card S : R) ^ (Λ \ B).card ∈ nonZeroDivisors R) :
    ReducedKernelsAgree (hAB.trans hB) P (inclusion hB Q) ↔
      LinearMap.ker (partialTrace (hAB.trans hB) P).mulVecLin =
        LinearMap.ker (partialTrace hAB Q).mulVecLin := by
  rw [reducedKernelsAgree_iff, ker_partialTrace_inclusion_eq hAB hB Q hc]

/-- Ambient volume independence for TQO-2 over a commutative semiring whenever
`(Fintype.card S : R) ^ (Λ' \ Λ).card` is a non-zero-divisor. -/
@[simp]
theorem reducedKernelsAgree_inclusion_iff [StarRing R] [DecidableEq S]
    (hA : A ⊆ Λ) (hΛ : Λ ⊆ Λ') (P Q : Matrix (Λ → S) (Λ → S) R)
    (hc : (Fintype.card S : R) ^ (Λ' \ Λ).card ∈ nonZeroDivisors R) :
    ReducedKernelsAgree (hA.trans hΛ) (inclusion hΛ P) (inclusion hΛ Q) ↔
      ReducedKernelsAgree hA P Q := by
  rw [reducedKernelsAgree_iff, reducedKernelsAgree_iff,
    ker_partialTrace_inclusion_eq hA hΛ P hc, ker_partialTrace_inclusion_eq hA hΛ Q hc]

end TQO2Scaling

section TQO2Semifield

variable {L S R : Type*} [DecidableEq L] [Fintype S] [Semifield R] {A Λ : Finset L}

/-- Over a semifield of characteristic zero with nonempty local basis, TQO-2 is equivalent to
equality of the kernels of the normalized partial traces `expectation hA P` and
`expectation hA Q`. -/
theorem reducedKernelsAgree_iff_ker_expectation_eq [CharZero R] [Nonempty S]
    (hA : A ⊆ Λ) (P Q : Matrix (Λ → S) (Λ → S) R) :
    ReducedKernelsAgree hA P Q ↔
      LinearMap.ker (expectation hA P).mulVecLin = LinearMap.ker (expectation hA Q).mulVecLin := by
  have hc : (Fintype.card ({i : Λ // (i : L) ∉ A} → S) : R)⁻¹ ∈ nonZeroDivisors R :=
    mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  simp only [reducedKernelsAgree_iff, expectation_apply, Matrix.ker_mulVecLin_smul _ hc]

end TQO2Semifield

section TQO2Field

variable {L S R : Type*} [DecidableEq L] [Fintype S] [Field R] [StarRing R] {A Λ : Finset L}

/-- Support/range equivalence for TQO-2: for Hermitian operators over a field with star, the
reduced kernels agree if and only if the reduced ranges agree. -/
theorem reducedKernelsAgree_iff_range_eq (hA : A ⊆ Λ) {P Q : Matrix (Λ → S) (Λ → S) R}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    ReducedKernelsAgree hA P Q ↔
      LinearMap.range (partialTrace hA P).mulVecLin =
        LinearMap.range (partialTrace hA Q).mulVecLin :=
  (hP.quantumSpinPartialTrace hA).ker_mulVecLin_eq_iff_range_mulVecLin_eq
    (hQ.quantumSpinPartialTrace hA)

end TQO2Field

section TQO2Annihilation

variable {L S R : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
  [CommRing R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R]
  {A A' Λ : Finset L}

/-- **TQO-2 local annihilation consequence** (BHM Corollary 2.1): over a proper star-ordered
commutative ring, if `P` is Hermitian and `Q` is positive semidefinite with equal reduced kernels
on `A`, then `inclusion hA O * P = 0` implies `inclusion hA O * Q = 0` for every observable `O`
supported on `A`. -/
theorem annihilates_local_of_reducedKernelsAgree (hA : A ⊆ Λ)
    (P Q : Matrix (Λ → S) (Λ → S) R) (hP : P.IsHermitian) (hQ : Q.PosSemidef)
    (hker : ReducedKernelsAgree hA P Q) (O : Matrix (A → S) (A → S) R)
    (hzero : inclusion hA O * P = 0) :
    inclusion hA O * Q = 0 :=
  annihilates_local_of_ker_partialTrace_le hA hP hQ hker.le O hzero

/-- Symmetric left-annihilation equivalence under TQO-2 for positive semidefinite `P` and `Q` over
a proper star-ordered commutative ring. -/
theorem annihilates_local_iff_of_reducedKernelsAgree (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) R} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hker : ReducedKernelsAgree hA P Q) (O : Matrix (A → S) (A → S) R) :
    inclusion hA O * P = 0 ↔ inclusion hA O * Q = 0 :=
  ⟨annihilates_local_of_reducedKernelsAgree hA P Q hP.isHermitian hQ hker O,
    annihilates_local_of_reducedKernelsAgree hA Q P hQ.isHermitian hP hker.symm O⟩

/-- Symmetric right-annihilation equivalence under TQO-2 for positive semidefinite `P` and `Q` over
a proper star-ordered commutative ring. -/
theorem mul_inclusion_eq_zero_iff_of_reducedKernelsAgree (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) R} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hker : ReducedKernelsAgree hA P Q) (O : Matrix (A → S) (A → S) R) :
    P * inclusion hA O = 0 ↔ Q * inclusion hA O = 0 := by
  rw [mul_inclusion_eq_zero_iff_partialTrace_mul hA hP,
    mul_inclusion_eq_zero_iff_partialTrace_mul hA hQ,
    Matrix.mul_eq_zero_iff_range_mulVecLin_le_ker,
    Matrix.mul_eq_zero_iff_range_mulVecLin_le_ker, hker]

/-- Converse characterization of TQO-2 via local left annihilators for positive semidefinite `P`
and `Q` over a proper star-ordered commutative ring. -/
theorem reducedKernelsAgree_iff_forall_inclusion_mul_eq_zero (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) R} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    ReducedKernelsAgree hA P Q ↔
      ∀ O : Matrix (A → S) (A → S) R, inclusion hA O * P = 0 ↔ inclusion hA O * Q = 0 := by
  rw [reducedKernelsAgree_iff, le_antisymm_iff,
    ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero hA hP hQ,
    ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero hA hQ hP]
  exact ⟨fun ⟨h₁, h₂⟩ O ↦ ⟨h₁ O, h₂ O⟩, fun h ↦ ⟨fun O ↦ (h O).mp, fun O ↦ (h O).mpr⟩⟩

omit [DecidableEq S] in
/-- TQO-2 is inherited by every smaller subregion `A' ⊆ A` for positive semidefinite operators over
a proper star-ordered commutative ring. -/
theorem ReducedKernelsAgree.mono {hA : A ⊆ Λ} {P Q : Matrix (Λ → S) (Λ → S) R}
    (h : ReducedKernelsAgree hA P Q) (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hA' : A' ⊆ A) :
    ReducedKernelsAgree (hA'.trans hA) P Q :=
  le_antisymm (hP.ker_partialTrace_le_of_subset hQ h.le hA')
    (hQ.ker_partialTrace_le_of_subset hP h.symm.le hA')

end TQO2Annihilation

section TQO2AnnihilationField

variable {L S R : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
  [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  {A Λ : Finset L}

/-- Combined TQO-1 and TQO-2 consequence for a star projection `P`, a positive semidefinite `Q`,
and a local operator `O` on `A` commuting with `P`: subtracting its local expectation value yields
an operator annihilating both `P` and `Q`. -/
theorem annihilates_local_sub_localExpectation_of_commute (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) R} (hP : IsStarProjection P) (hQ : Q.PosSemidef)
    (htqo1 : IsLocallyIndistinguishable hA P) (htqo2 : ReducedKernelsAgree hA P Q)
    {O : Matrix (A → S) (A → S) R} (hcomm : Commute (inclusion hA O) P) :
    inclusion hA (O - localExpectation hA P O • 1) * P = 0 ∧
      inclusion hA (O - localExpectation hA P O • 1) * Q = 0 := by
  let _ : CharZero R := IsOrderedRing.toCharZero
  have hP0 := htqo1.inclusion_sub_localExpectation_mul_eq_zero hP.isIdempotentElem hcomm
  have hPH : P.IsHermitian := by
    simpa [IsHermitian, star_eq_conjTranspose] using hP.isSelfAdjoint.star_eq
  exact ⟨hP0, annihilates_local_of_reducedKernelsAgree hA P Q hPH hQ htqo2 _ hP0⟩

end TQO2AnnihilationField

end TauCeti.QuantumSpin
