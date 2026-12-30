/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra.Analysis
public import TauCeti.InformationTheory.Coding.Quantum.KnillLaflamme
import TauCeti.Algebra.Order.Star.Basic
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Data.Finset.Pi
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Kernel
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank.Idempotent
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Projectivization.HermitianProjector
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Local indistinguishability and reduced-kernel agreement for quantum spin systems

For a finite region `A ⊆ Λ` of a quantum spin system with single-site basis `S` and a matrix
`P` on the configurations of `Λ`, this module develops the two local topological-order
conditions and their basic API:

* **Local indistinguishability** (`TauCeti.QuantumSpin.IsLocallyIndistinguishable`): every
  observable `O` localized in `A` satisfies `P * inclusion hA O * P = c • P` for some scalar `c`.
  When `P ≠ 0` over a cancellative commutative semiring, the scalar is unique; over a star
  semifield, when `P` is idempotent with `P.trace ≠ 0`, any compression scalar `c` equals the
  normalized pairing
  `TauCeti.QuantumSpin.localScalar hA P O = (partialTrace hA P * O).trace / P.trace`. We prove
  monotonicity to smaller subregions, ambient-volume invariance (over a nonempty local basis),
  nonzero rescaling invariance (over a star semifield), automatic satisfaction by matrices of rank
  at most one (over a star field), the algebraic and positivity properties of `localScalar`
  (including ambient-volume invariance over a nonempty local basis in characteristic zero, and
  nonnegativity for positive semidefinite `P` and `O` over a star-ordered field), the
  explicit-scalar compression and commuting-annihilation laws (for idempotents over a commutative
  star ring) and their `localScalar` specializations (for idempotents over a characteristic-zero
  star field), the vector-expectation formula (for star projections over a star-ordered field), the
  operator-norm bound `‖localScalar hA P O‖ ≤ ‖O‖` (for any positive semidefinite matrix over an
  `RCLike` field), and the equivalence for a star projection `P` over `ℂ` with error detection and
  erasure correction for the code `range P.mulVecLin` via the Knill–Laflamme theorem.
* **Reduced-kernel agreement** (`TauCeti.QuantumSpin.ReducedKernelsAgree`): two matrices `P` and
  `Q` on `Λ` satisfy `ker (partialTrace hA P) = ker (partialTrace hA Q)`. This is an equivalence
  relation invariant under nonzero rescaling (over a commutative semiring without zero divisors),
  under replacing unnormalized partial traces by normalized expectations and under ambient-volume
  inclusion (over a semifield of characteristic zero with a nonempty local basis), and under
  normalizing by the trace (over a star-ordered field for positive semidefinite matrices). Over a
  field with an involution, for Hermitian matrices it is equivalent to equality of the ranges of
  the reduced operators; over a star-ordered commutative ring with a proper star, for positive
  semidefinite matrices it is equivalent to vanishing of the reduced quadratic forms on the same
  vectors and to having the same left-annihilating local observables
  `inclusion hA O * P = 0 ↔ inclusion hA O * Q = 0`, which gives monotonicity to smaller regions
  (for positive semidefinite `P` and `Q`) and the local left- and right-annihilation implications
  of BHM Corollary 2.1 (`inclusion hA O * P = 0 → inclusion hA O * Q = 0` and
  `P * inclusion hA O = 0 → Q * inclusion hA O = 0`), as well as
  `inclusion hA (O - c • 1) * Q = 0` when `P` is a star projection, `Q` is positive semidefinite,
  and `O` commutes with `P` and satisfies `P * inclusion hA O * P = c • P`. Over a star-ordered
  field, this specializes to `inclusion hA (O - localScalar hA P O • 1) * Q = 0` when `P` is
  locally indistinguishable.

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
open scoped ComplexOrder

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
theorem _root_.IsIdempotentElem.isLocallyIndistinguishable_empty {P : Matrix (Λ → S) (Λ → S) R}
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
@[simp]
theorem isLocallyIndistinguishable_inclusion_iff [Nonempty S] (hA : A ⊆ Λ) (hΛ : Λ ⊆ Λ')
    (P : Matrix (Λ → S) (Λ → S) R) :
    IsLocallyIndistinguishable (hA.trans hΛ) (inclusion hΛ P) ↔
      IsLocallyIndistinguishable hA P := by
  refine ⟨fun h O ↦ ?_, IsLocallyIndistinguishable.inclusion_ambient hA hΛ⟩
  obtain ⟨c, hc⟩ := h O
  refine ⟨c, inclusion_injective hΛ ?_⟩
  simpa only [← inclusion_inclusion hA hΛ, map_mul, map_smul] using hc

/-- When `P ≠ 0`, the scalar realizing local indistinguishability is unique for every local
observable. -/
theorem IsLocallyIndistinguishable.existsUnique [IsCancelMulZero R]
    {hA : A ⊆ Λ} {P : Matrix (Λ → S) (Λ → S) R}
    (hTQO : IsLocallyIndistinguishable hA P) (hP : P ≠ 0) (O : Matrix (A → S) (A → S) R) :
    ∃! c : R, P * inclusion hA O * P = c • P := by
  obtain ⟨c, hc⟩ := hTQO O
  refine ⟨c, hc, fun d hd ↦ ?_⟩
  obtain ⟨σ, τ, hστ⟩ : ∃ σ τ, P σ τ ≠ 0 := by
    by_contra! h
    exact hP (Matrix.ext h)
  have heq : d * P σ τ = c * P σ τ := by
    simpa only [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun (hd.symm.trans hc) σ) τ
  exact mul_right_cancel₀ hστ heq

end CommSemiring

section CommRing

variable [CommRing R] [StarRing R]

/-- Compressing a scalar-shifted local observable `O - c • 1` by an idempotent matrix `P`
shifts the compression `P * inclusion hA O * P` by `-c • P`. -/
theorem mul_inclusion_sub_smul_mul (hA : A ⊆ Λ) {P : Matrix (Λ → S) (Λ → S) R}
    (hP : IsIdempotentElem P) (O : Matrix (A → S) (A → S) R) (c : R) :
    P * inclusion hA (O - c • 1) * P = P * inclusion hA O * P - c • P := by
  rw [map_sub, map_smul, map_one, hP.mul_sub_smul_one_mul]

/-- If a local observable `O` commutes with an idempotent matrix `P` and compresses under `P`
to `c • P`, then `inclusion hA (O - c • 1)` annihilates `P` from the left. -/
theorem inclusion_sub_smul_mul_eq_zero_of_commute {hA : A ⊆ Λ}
    {P : Matrix (Λ → S) (Λ → S) R} (hP : IsIdempotentElem P)
    {O : Matrix (A → S) (A → S) R} {c : R}
    (hcomm : Commute (inclusion hA O) P) (hscalar : P * inclusion hA O * P = c • P) :
    inclusion hA (O - c • 1) * P = 0 := by
  rw [map_sub, map_smul, map_one]
  exact hP.sub_smul_one_mul_eq_zero_of_commute hcomm hscalar

end CommRing

section Semifield

variable [Semifield K] [StarRing K]

/-- Rescaling `P` by a nonzero scalar preserves and reflects local indistinguishability. -/
@[simp]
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
    ac_rfl
  refine ⟨fun h ↦ ?_, hstep a P⟩
  have := hstep a⁻¹ (a • P) h
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using this

end Semifield

section Field

variable [Field K] [StarRing K]

/-- Every matrix of rank at most one over a star field is locally indistinguishable on every
subregion. -/
theorem isLocallyIndistinguishable_of_finrank_range_le_one (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) K}
    (hdim : Module.finrank K (LinearMap.range P.mulVecLin) ≤ 1) :
    IsLocallyIndistinguishable hA P := by
  obtain ⟨⟨y, _⟩, hy⟩ := finrank_le_one_iff.1 hdim
  have hmem : ∀ v, P *ᵥ v ∈ Submodule.span K {y} := fun v ↦ by
    obtain ⟨c, hc⟩ := hy ⟨P *ᵥ v, v, Matrix.mulVecLin_apply P v⟩
    exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
  obtain ⟨ξ, rfl⟩ := Matrix.forall_mulVec_mem_span_singleton_iff.1 hmem
  intro O
  exact ⟨ξ ⬝ᵥ (inclusion hA O *ᵥ y),
    Matrix.vecMulVec_mul_mul_vecMulVec y ξ (inclusion hA O) y ξ⟩

end Field

end LocalIndistinguishability

/-! ### The induced local scalar functional -/

section LocalScalar

variable [Fintype S]

section Semifield

variable [Semifield K]

/-- The **induced local scalar** `tr(Tr_{Λ \ A}(P) O) / tr(P)` associated to a region `A ⊆ Λ`
and a matrix `P` on `Λ`. Over a star semifield, whenever `P` is idempotent with `P.trace ≠ 0` and
satisfies `P * inclusion hA O * P = c • P`, this is the unique such scalar `c`; in particular,
over a star field of characteristic zero, when `P` is a nonzero idempotent satisfying local
indistinguishability on `A`, it gives the unique compression scalar for every local observable
`O`. -/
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
theorem localScalar_zero_left (hA : A ⊆ Λ) (O : Matrix (A → S) (A → S) K) :
    localScalar hA (0 : Matrix (Λ → S) (Λ → S) K) O = 0 := by
  simp [localScalar_def]

@[simp]
theorem localScalar_add (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) K)
    (O₁ O₂ : Matrix (A → S) (A → S) K) :
    localScalar hA P (O₁ + O₂) = localScalar hA P O₁ + localScalar hA P O₂ := by
  simp [localScalar_def, Matrix.mul_add, add_div]

@[simp]
theorem localScalar_sum {ι : Type*} (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) K)
    (s : Finset ι) (f : ι → Matrix (A → S) (A → S) K) :
    localScalar hA P (∑ i ∈ s, f i) = ∑ i ∈ s, localScalar hA P (f i) := by
  simp [localScalar_def, Matrix.mul_sum, trace_sum, Finset.sum_div]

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
@[simp]
theorem localScalar_conjTranspose [StarRing K] (hA : A ⊆ Λ) {P : Matrix (Λ → S) (Λ → S) K}
    (hP : P.IsHermitian) (O : Matrix (A → S) (A → S) K) :
    localScalar hA P Oᴴ = star (localScalar hA P O) := by
  have hP_tr : star P.trace = P.trace := by
    rw [← trace_conjTranspose, hP.eq]
  have hnum : star (partialTrace hA P * O).trace = (partialTrace hA P * Oᴴ).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, ← partialTrace_conjTranspose, hP.eq,
      trace_mul_comm]
  rw [localScalar_def, localScalar_def, star_div₀, hnum, hP_tr]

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
  set c : K := (Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : K)
  have hc : c ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hnum : (partialTrace (hA.trans hΛ) (inclusion hΛ P) * O).trace =
      c * (partialTrace hA P * O).trace := by
    rw [← partialTrace_partialTrace hA hΛ, partialTrace_inclusion, partialTrace_smul,
      Matrix.smul_mul, trace_smul, smul_eq_mul]
  have hden : (inclusion hΛ P).trace = c * P.trace := by
    rw [← trace_partialTrace hΛ, partialTrace_inclusion, trace_smul, smul_eq_mul]
  rw [localScalar_def, localScalar_def, hnum, hden, mul_div_mul_left _ _ hc]

/-- If an idempotent matrix `P` with nonzero trace satisfies `P * inclusion hA O * P = c • P`,
then `localScalar hA P O = c`. -/
theorem localScalar_eq_of_mul_inclusion_mul_eq_smul [DecidableEq S] [StarRing K] (hA : A ⊆ Λ)
    {P : Matrix (Λ → S) (Λ → S) K} (hP : IsIdempotentElem P) (htr : P.trace ≠ 0)
    {O : Matrix (A → S) (A → S) K} {c : K} (hc : P * inclusion hA O * P = c • P) :
    localScalar hA P O = c := by
  have hnum : (partialTrace hA P * O).trace = c * P.trace := by
    calc (partialTrace hA P * O).trace
        = (partialTrace hA (P * inclusion hA O)).trace := by rw [partialTrace_mul_inclusion]
      _ = (P * inclusion hA O).trace := trace_partialTrace hA _
      _ = (P * (P * inclusion hA O)).trace := by rw [← Matrix.mul_assoc, hP.eq]
      _ = (P * inclusion hA O * P).trace := trace_mul_comm P _
      _ = (c • P).trace := by rw [hc]
      _ = c * P.trace := by rw [trace_smul, smul_eq_mul]
  rw [localScalar_def, hnum, mul_div_cancel_right₀ _ htr]

end Semifield

section Field

variable [Field K]

@[simp]
theorem localScalar_neg (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) K)
    (O : Matrix (A → S) (A → S) K) :
    localScalar hA P (-O) = -localScalar hA P O := by
  simp [localScalar_def, neg_div]

@[simp]
theorem localScalar_sub (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) K)
    (O₁ O₂ : Matrix (A → S) (A → S) K) :
    localScalar hA P (O₁ - O₂) = localScalar hA P O₁ - localScalar hA P O₂ := by
  simp [localScalar_def, Matrix.mul_sub, sub_div]

/-- For positive semidefinite `P` and `O` over a star-ordered field, the induced local scalar is
nonnegative. -/
theorem localScalar_nonneg [PartialOrder K] [StarRing K] [StarOrderedRing K]
    (hA : A ⊆ Λ) {P : Matrix (Λ → S) (Λ → S) K} {O : Matrix (A → S) (A → S) K}
    (hP : P.PosSemidef) (hO : O.PosSemidef) :
    0 ≤ localScalar hA P O := by
  classical
  rw [localScalar_def, div_eq_mul_inv]
  have hnum : 0 ≤ (partialTrace hA P * O).trace := by
    simpa only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using
      (hP.quantumSpinPartialTrace hA).trace_conjTranspose_mul_mul_mul_nonneg hO 1
  have hinv : 0 ≤ P.trace⁻¹ := by
    rcases eq_or_ne P.trace 0 with ht | ht
    · simp [ht]
    · exact StarOrderedRing.nonneg_of_mul_eq_one hP.trace_nonneg (inv_mul_cancel₀ ht)
  exact mul_nonneg hnum hinv

section CharZero

variable [CharZero K] [DecidableEq S] [StarRing K]

/-- Under local indistinguishability for an idempotent matrix `P` over a characteristic-zero star
field, every local observable compresses to `localScalar hA P O • P`. -/
theorem IsLocallyIndistinguishable.mul_inclusion_mul_eq_localScalar_smul
    {hA : A ⊆ Λ} {P : Matrix (Λ → S) (Λ → S) K} (hTQO : IsLocallyIndistinguishable hA P)
    (hP : IsIdempotentElem P) (O : Matrix (A → S) (A → S) K) :
    P * inclusion hA O * P = localScalar hA P O • P := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  · obtain ⟨c, hc⟩ := hTQO O
    have htr : P.trace ≠ 0 := mt hP.trace_eq_zero_iff.1 hP0
    rwa [localScalar_eq_of_mul_inclusion_mul_eq_smul hA hP htr hc]

/-- For an idempotent matrix `P` satisfying local indistinguishability over a characteristic-zero
star field, subtracting the induced local scalar makes a local observable vanish when compressed
by `P`. -/
theorem IsLocallyIndistinguishable.mul_inclusion_sub_localScalar_mul_eq_zero
    {hA : A ⊆ Λ} {P : Matrix (Λ → S) (Λ → S) K} (hTQO : IsLocallyIndistinguishable hA P)
    (hP : IsIdempotentElem P) (O : Matrix (A → S) (A → S) K) :
    P * inclusion hA (O - localScalar hA P O • 1) * P = 0 := by
  rw [mul_inclusion_sub_smul_mul hA hP, hTQO.mul_inclusion_mul_eq_localScalar_smul hP O, sub_self]

/-- If a local observable commutes with an idempotent matrix `P` satisfying local
indistinguishability over a characteristic-zero star field, subtracting its induced local scalar
annihilates `P`. -/
theorem IsLocallyIndistinguishable.inclusion_sub_localScalar_mul_eq_zero_of_commute
    {hA : A ⊆ Λ} {P : Matrix (Λ → S) (Λ → S) K} (hTQO : IsLocallyIndistinguishable hA P)
    (hP : IsIdempotentElem P) {O : Matrix (A → S) (A → S) K}
    (hcomm : Commute (inclusion hA O) P) :
    inclusion hA (O - localScalar hA P O • 1) * P = 0 :=
  inclusion_sub_smul_mul_eq_zero_of_commute hP hcomm
    (hTQO.mul_inclusion_mul_eq_localScalar_smul hP O)

end CharZero

/-- For a locally indistinguishable star projection `P` over a star-ordered field, the induced
local scalar can be read off from the expectation value in any nonzero vector of
`range P.mulVecLin`. -/
theorem IsLocallyIndistinguishable.localScalar_eq_dotProduct_div_dotProduct
    [DecidableEq S] [PartialOrder K] [StarRing K] [StarOrderedRing K]
    {hA : A ⊆ Λ} {P : Matrix (Λ → S) (Λ → S) K} (hTQO : IsLocallyIndistinguishable hA P)
    (hP : IsStarProjection P) {ψ : (Λ → S) → K} (hψ : ψ ∈ LinearMap.range P.mulVecLin)
    (hψ0 : ψ ≠ 0) (O : Matrix (A → S) (A → S) K) :
    localScalar hA P O = (star ψ ⬝ᵥ (inclusion hA O *ᵥ ψ)) / (star ψ ⬝ᵥ ψ) := by
  have : CharZero K := AddMonoidWithOne.toCharZero
  have hcomp := hTQO.mul_inclusion_mul_eq_localScalar_smul hP.isIdempotentElem O
  have hval := hP.mul_mul_eq_smul_iff.1 hcomp ψ hψ ψ hψ
  have hnorm : star ψ ⬝ᵥ ψ ≠ 0 := fun h0 ↦ hψ0 (dotProduct_star_self_eq_zero.1 h0)
  rw [hval, mul_div_cancel_right₀ _ hnorm]

end Field

section RCLike

variable [RCLike 𝕜] [DecidableEq S]

open scoped Matrix.Norms.L2Operator in
/-- In the Euclidean operator norm, for any positive semidefinite matrix `P`, the induced local
scalar is contractive: `‖localScalar hA P O‖ ≤ ‖O‖`. -/
theorem norm_localScalar_le (hA : A ⊆ Λ) {P : Matrix (Λ → S) (Λ → S) 𝕜}
    (hP : P.PosSemidef) (O : Matrix (A → S) (A → S) 𝕜) :
    ‖localScalar hA P O‖ ≤ ‖O‖ := by
  have hre_nonneg : 0 ≤ RCLike.re P.trace := (RCLike.nonneg_iff.1 hP.trace_nonneg).1
  have hnum : (partialTrace hA P * O).trace = (P * inclusion hA O).trace := by
    rw [← partialTrace_mul_inclusion, trace_partialTrace]
  have hbound : ‖(P * inclusion hA O).trace‖ ≤ RCLike.re P.trace * ‖O‖ :=
    (hP.norm_trace_mul_le_re_trace_mul_l2_opNorm (inclusion hA O)).trans <|
      mul_le_mul_of_nonneg_left (l2_opNorm_inclusion_le hA O) hre_nonneg
  rw [localScalar_def, norm_div, hnum, ← RCLike.re_eq_norm.2 hP.trace_nonneg]
  exact div_le_of_le_mul₀ hre_nonneg (norm_nonneg O) (by simpa [mul_comm] using hbound)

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

@[simp, refl]
theorem ReducedKernelsAgree.refl (hA : A ⊆ Λ) (P : Matrix (Λ → S) (Λ → S) R) :
    ReducedKernelsAgree hA P P :=
  (reducedKernelsAgree_iff hA P P).2 rfl

@[symm]
theorem ReducedKernelsAgree.symm {hA : A ⊆ Λ} {P Q : Matrix (Λ → S) (Λ → S) R}
    (h : ReducedKernelsAgree hA P Q) : ReducedKernelsAgree hA Q P :=
  (reducedKernelsAgree_iff hA Q P).2 ((reducedKernelsAgree_iff hA P Q).1 h).symm

@[trans]
theorem ReducedKernelsAgree.trans {hA : A ⊆ Λ} {P Q T : Matrix (Λ → S) (Λ → S) R}
    (h₁ : ReducedKernelsAgree hA P Q) (h₂ : ReducedKernelsAgree hA Q T) :
    ReducedKernelsAgree hA P T :=
  (reducedKernelsAgree_iff hA P T).2
    (((reducedKernelsAgree_iff hA P Q).1 h₁).trans ((reducedKernelsAgree_iff hA Q T).1 h₂))

/-- Reduced-kernel agreement on a region `A ⊆ Λ` is an equivalence relation. -/
theorem reducedKernelsAgree_equivalence (hA : A ⊆ Λ) :
    Equivalence (ReducedKernelsAgree (S := S) (R := R) hA) :=
  ⟨ReducedKernelsAgree.refl hA, ReducedKernelsAgree.symm, ReducedKernelsAgree.trans⟩

@[simp]
theorem reducedKernelsAgree_smul_left_iff [NoZeroDivisors R] (hA : A ⊆ Λ) {a : R} (ha : a ≠ 0)
    (P Q : Matrix (Λ → S) (Λ → S) R) :
    ReducedKernelsAgree hA (a • P) Q ↔ ReducedKernelsAgree hA P Q := by
  simp only [reducedKernelsAgree_iff, partialTrace_smul, Matrix.ker_mulVecLin_smul ha]

@[simp]
theorem reducedKernelsAgree_smul_right_iff [NoZeroDivisors R] (hA : A ⊆ Λ) {a : R} (ha : a ≠ 0)
    (P Q : Matrix (Λ → S) (Λ → S) R) :
    ReducedKernelsAgree hA P (a • Q) ↔ ReducedKernelsAgree hA P Q := by
  simp only [reducedKernelsAgree_iff, partialTrace_smul, Matrix.ker_mulVecLin_smul ha]

end CommSemiring

section Semifield

variable [Semifield K]

/-- Over a nonempty local basis in characteristic zero, reduced-kernel agreement is the same for
unnormalized partial traces and for normalized conditional expectations. -/
theorem reducedKernelsAgree_iff_ker_expectation_eq [CharZero K] [Nonempty S] (hA : A ⊆ Λ)
    (P Q : Matrix (Λ → S) (Λ → S) K) :
    ReducedKernelsAgree hA P Q ↔
      LinearMap.ker (expectation hA P).mulVecLin =
        LinearMap.ker (expectation hA Q).mulVecLin := by
  have hc : (Fintype.card ({i : Λ // (i : L) ∉ A} → S) : K)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  simp only [reducedKernelsAgree_iff, expectation_apply, Matrix.ker_mulVecLin_smul hc]

/-- Over a nonempty local basis in characteristic zero, reduced-kernel agreement is invariant under
inclusion into a larger ambient volume. -/
@[simp]
theorem reducedKernelsAgree_inclusion_iff [CharZero K] [Nonempty S] [DecidableEq S] [StarRing K]
    (hA : A ⊆ Λ) (hΛ : Λ ⊆ Λ') (P Q : Matrix (Λ → S) (Λ → S) K) :
    ReducedKernelsAgree (hA.trans hΛ) (inclusion hΛ P) (inclusion hΛ Q) ↔
      ReducedKernelsAgree hA P Q := by
  rw [reducedKernelsAgree_iff_ker_expectation_eq, reducedKernelsAgree_iff_ker_expectation_eq,
    ← expectation_expectation hA hΛ, ← expectation_expectation hA hΛ, expectation_inclusion,
    expectation_inclusion]

end Semifield

section Field

variable [Field K]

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

/-- For positive semidefinite matrices over a star-ordered field, reduced-kernel agreement is
equivalent to equality of the kernels of the trace-normalized reduced density matrices. -/
theorem reducedKernelsAgree_iff_ker_inv_trace_smul_eq [Field K] [PartialOrder K]
    [StarRing K] [StarOrderedRing K] (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) K} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    ReducedKernelsAgree hA P Q ↔
      LinearMap.ker (P.trace⁻¹ • partialTrace hA P).mulVecLin =
        LinearMap.ker (Q.trace⁻¹ • partialTrace hA Q).mulVecLin := by
  classical
  have hker_norm {T : Matrix (Λ → S) (Λ → S) K} (hT : T.PosSemidef) :
      LinearMap.ker (T.trace⁻¹ • partialTrace hA T).mulVecLin =
        LinearMap.ker (partialTrace hA T).mulVecLin := by
    rcases eq_or_ne T 0 with rfl | hT0
    · simp
    · exact Matrix.ker_mulVecLin_smul (inv_ne_zero fun h ↦ hT0 (hT.eq_zero_of_trace_eq_zero h)) _
  rw [reducedKernelsAgree_iff, hker_norm hP, hker_norm hQ]

section StarOrderedRing

variable [CommRing R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R]
  [DecidableEq S]

/-- For positive semidefinite matrices, reduced-kernel agreement holds if and only if the same
local observables annihilate `P` and `Q` from the left. -/
theorem reducedKernelsAgree_iff_forall_inclusion_mul_eq_zero (hA : A ⊆ Λ)
    {P Q : Matrix (Λ → S) (Λ → S) R} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    ReducedKernelsAgree hA P Q ↔
      ∀ O : Matrix (A → S) (A → S) R, inclusion hA O * P = 0 ↔ inclusion hA O * Q = 0 := by
  rw [reducedKernelsAgree_iff, le_antisymm_iff,
    ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero hA hP hQ,
    ker_partialTrace_le_iff_forall_inclusion_mul_eq_zero hA hQ hP, ← forall_and]
  exact forall_congr' fun _ ↦ Iff.symm iff_iff_implies_and_implies

/-- **Local annihilation from reduced-kernel agreement** (BHM Corollary 2.1): if `P` and `Q` are
positive semidefinite with agreeing reduced kernels on `A`, any local observable annihilating `P`
from the left also annihilates `Q` from the left. -/
theorem ReducedKernelsAgree.inclusion_mul_eq_zero {hA : A ⊆ Λ}
    {P Q : Matrix (Λ → S) (Λ → S) R} (hker : ReducedKernelsAgree hA P Q)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) {O : Matrix (A → S) (A → S) R}
    (hzero : inclusion hA O * P = 0) :
    inclusion hA O * Q = 0 :=
  ((reducedKernelsAgree_iff_forall_inclusion_mul_eq_zero hA hP hQ).1 hker O).1 hzero

/-- If `P` and `Q` are positive semidefinite with agreeing reduced kernels on `A`, a local
observable annihilates `P` from the left if and only if it annihilates `Q` from the left. -/
theorem ReducedKernelsAgree.inclusion_mul_eq_zero_iff {hA : A ⊆ Λ}
    {P Q : Matrix (Λ → S) (Λ → S) R} (hker : ReducedKernelsAgree hA P Q)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (O : Matrix (A → S) (A → S) R) :
    inclusion hA O * P = 0 ↔ inclusion hA O * Q = 0 :=
  (reducedKernelsAgree_iff_forall_inclusion_mul_eq_zero hA hP hQ).1 hker O

/-- If `P` and `Q` are positive semidefinite with agreeing reduced kernels on `A`, any local
observable annihilating `P` from the right also annihilates `Q` from the right. -/
theorem ReducedKernelsAgree.mul_inclusion_eq_zero {hA : A ⊆ Λ}
    {P Q : Matrix (Λ → S) (Λ → S) R} (hker : ReducedKernelsAgree hA P Q)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) {O : Matrix (A → S) (A → S) R}
    (hzero : P * inclusion hA O = 0) :
    Q * inclusion hA O = 0 := by
  rw [mul_inclusion_eq_zero_iff_partialTrace_mul_eq_zero hA hP,
    mul_eq_zero_iff_range_mulVecLin_le_ker] at hzero
  rw [mul_inclusion_eq_zero_iff_partialTrace_mul_eq_zero hA hQ,
    mul_eq_zero_iff_range_mulVecLin_le_ker]
  exact (reducedKernelsAgree_iff hA P Q).1 hker ▸ hzero

/-- **Combined consequence of local indistinguishability and reduced-kernel agreement**: as an
application of `ReducedKernelsAgree.inclusion_mul_eq_zero` (BHM Corollary 2.1), if `O` is
localized in `A`, commutes with a star projection `P`, and satisfies
`P * inclusion hA O * P = c • P`, then `inclusion hA (O - c • 1)` annihilates any positive
semidefinite `Q` whose reduced kernel on `A` agrees with that of `P`. -/
theorem ReducedKernelsAgree.inclusion_sub_smul_mul_eq_zero {hA : A ⊆ Λ}
    {P Q : Matrix (Λ → S) (Λ → S) R} (hker : ReducedKernelsAgree hA P Q)
    (hP : IsStarProjection P) (hQ : Q.PosSemidef) {O : Matrix (A → S) (A → S) R} {c : R}
    (hcomm : Commute (inclusion hA O) P) (hscalar : P * inclusion hA O * P = c • P) :
    inclusion hA (O - c • 1) * Q = 0 := by
  have hP_psd : P.PosSemidef := by
    have h : Pᴴ * P = P := by
      rw [← star_eq_conjTranspose, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
    exact h ▸ posSemidef_conjTranspose_mul_self P
  exact hker.inclusion_mul_eq_zero hP_psd hQ
    (inclusion_sub_smul_mul_eq_zero_of_commute hP.isIdempotentElem hcomm hscalar)

end StarOrderedRing

/-- Specialization of `ReducedKernelsAgree.inclusion_sub_smul_mul_eq_zero` to a locally
indistinguishable star projection `P` over a star-ordered field, using its canonical scalar
`localScalar hA P O`. -/
theorem ReducedKernelsAgree.inclusion_sub_localScalar_mul_eq_zero
    [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K] [DecidableEq S]
    {hA : A ⊆ Λ} {P Q : Matrix (Λ → S) (Λ → S) K} (hker : ReducedKernelsAgree hA P Q)
    (hTQO : IsLocallyIndistinguishable hA P) (hP : IsStarProjection P)
    (hQ : Q.PosSemidef) {O : Matrix (A → S) (A → S) K} (hcomm : Commute (inclusion hA O) P) :
    inclusion hA (O - localScalar hA P O • 1) * Q = 0 := by
  have : CharZero K := AddMonoidWithOne.toCharZero
  exact hker.inclusion_sub_smul_mul_eq_zero hP hQ hcomm
    (hTQO.mul_inclusion_mul_eq_localScalar_smul hP.isIdempotentElem O)

end PosSemidef

/-- Reduced-kernel agreement for positive semidefinite matrices passes to smaller regions. -/
theorem ReducedKernelsAgree.mono [CommRing R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [IsProperStar R] {hA : A ⊆ Λ} {P Q : Matrix (Λ → S) (Λ → S) R}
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
  let P : Matrix (FullFin 2 → Fin 2) _ ℂ :=
    Matrix.diagonal (({σ₀} : Set (FullFin 2 → Fin 2)).indicator 1)
  have hP : IsStarProjection P := Matrix.isStarProjection_diagonal_indicator_one {σ₀}
  have hP0 : P ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h σ₀) σ₀
    simp [P] at this
  have hTQO : IsLocallyIndistinguishable hA P :=
    isLocallyIndistinguishable_of_finrank_range_le_one hA <| by
      rw [Matrix.finrank_range_mulVecLin, Matrix.rank_diagonal_indicator_one]
      simp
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
        have h1 := congrArg Prod.fst ((Equiv.symm_apply_eq (configurationEquiv hA)).1 h)
        rw [configurationEquiv_apply_fst, Finset.restrict₂_const] at h1
        exact one_ne_zero (congrFun h1 ⟨0, by simp⟩)
      simp only [P, Matrix.diagonal_apply, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
      split_ifs with heq h0
      · exact (hne (heq.symm.trans h0)).elim
      · rfl
      · rfl
    have hQ0 := congrFun (LinearMap.mem_ker.1 ((reducedKernelsAgree_iff hA P 1).1 hker ▸ hmemP)) s₁
    simp only [mulVecLin_apply, partialTrace_one, smul_mulVec, one_mulVec, v, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at hQ0
    exact (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hQ0
  exact ⟨P, 1, hP, IsStarProjection.one _, hP0, one_ne_zero, Matrix.mul_one P, hTQO, hnotker⟩

private local instance :
    Unique {i : FullFin 2 // (i : Fin 2) ∉ ({0} : Finset (Fin 2))} where
  default := ⟨⟨1, Finset.mem_univ 1⟩, by simp⟩
  uniq := fun ⟨⟨val, _⟩, hx⟩ ↦ Subtype.ext <| Subtype.ext <| by
    fin_cases val
    · exact (hx (by simp)).elim
    · rfl

private noncomputable def witnessTwoProj : Matrix (FullFin 2 → Fin 2) (FullFin 2 → Fin 2) ℂ :=
  Matrix.diagonal (({fun _ ↦ 1}ᶜ : Set (FullFin 2 → Fin 2)).indicator 1)

private theorem partialTrace_witnessTwoProj :
    partialTrace (Finset.subset_univ ({0} : Finset (Fin 2))) witnessTwoProj =
      Matrix.diagonal fun a : ZeroFin 2 → Fin 2 ↦ if a = (fun _ ↦ 1) then (1 : ℂ) else 2 := by
  let hA : ({0} : Finset (Fin 2)) ⊆ Finset.univ := Finset.subset_univ _
  let σ₁₁ : FullFin 2 → Fin 2 := fun _ ↦ 1
  let s₁ : ZeroFin 2 → Fin 2 := fun _ ↦ 1
  let e := Equiv.funUnique {i : FullFin 2 // (i : Fin 2) ∉ ({0} : Finset (Fin 2))} (Fin 2)
  have hσ₁₁ : configurationEquiv hA σ₁₁ = (s₁, e.symm 1) :=
    Prod.ext (by rw [configurationEquiv_apply_fst, Finset.restrict₂_const]) <| funext fun i ↦ by
      simp [e, Equiv.funUnique_symm_apply, uniqueElim_const, σ₁₁]
  have hcfg (a : ZeroFin 2 → Fin 2) (c : Fin 2) :
      (configurationEquiv hA).symm (a, e.symm c) = (fun _ ↦ 1) ↔ a = s₁ ∧ c = 1 := by
    rw [Equiv.symm_apply_eq, hσ₁₁, Prod.mk.injEq, e.symm.injective.eq_iff]
  ext a b
  rw [partialTrace_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, ← e.symm.sum_comp, Fin.sum_univ_two]
    by_cases ha : a = s₁
    · subst ha
      simp only [witnessTwoProj, Matrix.diagonal_apply_eq, Set.indicator_apply,
        Set.mem_compl_iff, Set.mem_singleton_iff, Pi.one_apply, hcfg, true_and,
        show s₁ = (fun _ ↦ 1) from rfl, ↓reduceIte]
      norm_num
    · have ha' : a ≠ fun _ ↦ 1 := ha
      simp only [witnessTwoProj, Matrix.diagonal_apply_eq, Set.indicator_apply,
        Set.mem_compl_iff, Set.mem_singleton_iff, Pi.one_apply, hcfg, ha, false_and,
        not_false_eq_true, ha', ↓reduceIte]
      norm_num
  · rw [ite_eq_right hab]
    refine Finset.sum_eq_zero fun ζ _ ↦ ?_
    have hne : (configurationEquiv hA).symm (a, ζ) ≠ (configurationEquiv hA).symm (b, ζ) := by
      simp [hab]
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
    simpa [witnessTwoProj, h00, σ₀₀, s₀, inclusion_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal] using this.symm
  have hc0 : c = 0 := by
    have := congrFun (congrFun hc σ₁₀) σ₁₀
    have hne : Finset.restrict₂ (π := fun _ ↦ Fin 2) hA σ₁₀ ≠ s₀ := fun h ↦
      (by decide : (1 : Fin 2) ≠ 0)
        (by simpa [Finset.restrict₂_def, σ₁₀, s₀] using congrFun h ⟨0, by simp⟩)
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
  have hP : IsStarProjection witnessTwoProj := Matrix.isStarProjection_diagonal_indicator_one _
  have hP0 : witnessTwoProj ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h (fun _ ↦ 0)) (fun _ ↦ 0)
    have hne : (fun _ : FullFin 2 ↦ (0 : Fin 2)) ≠ fun _ ↦ 1 := fun h' ↦
      zero_ne_one (congrFun h' ⟨0, Finset.mem_univ 0⟩)
    simp [witnessTwoProj, hne] at h0
  have h1PT : partialTrace hA (1 : Matrix (FullFin 2 → Fin 2) _ ℂ) = (2 : ℂ) • 1 := by
    rw [partialTrace_one,
      Fintype.card_congr (Equiv.funUnique
        {i : FullFin 2 // (i : Fin 2) ∉ ({0} : Finset (Fin 2))} (Fin 2))]
    simp
  have hker : ReducedKernelsAgree hA witnessTwoProj 1 := by
    have hne (a : ZeroFin 2 → Fin 2) : (if a = (fun _ ↦ 1) then (1 : ℂ) else 2) ≠ 0 := by
      split_ifs <;> norm_num
    rw [reducedKernelsAgree_iff, partialTrace_witnessTwoProj, Matrix.ker_mulVecLin_diagonal,
      h1PT, Matrix.ker_mulVecLin_smul two_ne_zero, Matrix.mulVecLin_one, LinearMap.ker_id]
    simp [hne]
  have hne_norm :
      witnessTwoProj.trace⁻¹ • partialTrace hA witnessTwoProj ≠
        (1 : Matrix (FullFin 2 → Fin 2) _ ℂ).trace⁻¹ • partialTrace hA 1 := by
    intro heq
    have hval := congrFun (congrFun heq s₀) s₀
    have h01 : s₀ ≠ fun _ ↦ 1 := fun h ↦ zero_ne_one (congrFun h ⟨0, by simp⟩)
    have hPtr : witnessTwoProj.trace = 3 := by
      rw [← trace_partialTrace hA, partialTrace_witnessTwoProj, Matrix.trace_eq_sum_const,
        Fin.sum_univ_two]
      simp [s₀, h01]
      norm_num
    have h1tr : (1 : Matrix (FullFin 2 → Fin 2) _ ℂ).trace = 4 := by simp [Matrix.trace_one]
    simp [hPtr, h1tr, partialTrace_witnessTwoProj, h01, h1PT] at hval
  exact ⟨witnessTwoProj, 1, hP, IsStarProjection.one _, hP0, one_ne_zero, Matrix.mul_one _, hker,
    not_isLocallyIndistinguishable_witnessTwoProj, hne_norm⟩

private def mkCfg3 (f : Fin 3 → ZMod 2) : FullFin 3 → ZMod 2 := fun x ↦ f x.val

private theorem mkCfg3_ne {f g : Fin 3 → ZMod 2} (i : Fin 3) (hi : f i ≠ g i) :
    mkCfg3 f ≠ mkCfg3 g :=
  fun h ↦ hi (by simpa [mkCfg3] using congrFun h ⟨i, by simp⟩)

private noncomputable def rankTwoVec₀ : (FullFin 3 → ZMod 2) → ℂ :=
  (({mkCfg3 ![0, 0, 0], mkCfg3 ![1, 1, 1]} : Finset (FullFin 3 → ZMod 2)) : Set _).indicator 1

private noncomputable def rankTwoVec₁ : (FullFin 3 → ZMod 2) → ℂ :=
  (({mkCfg3 ![0, 0, 1], mkCfg3 ![1, 1, 0]} : Finset (FullFin 3 → ZMod 2)) : Set _).indicator 1

private theorem star_rankTwoVec :
    star rankTwoVec₀ = rankTwoVec₀ ∧ star rankTwoVec₁ = rankTwoVec₁ :=
  ⟨funext fun σ ↦ by simp [rankTwoVec₀, Set.indicator_apply],
    funext fun σ ↦ by simp [rankTwoVec₁, Set.indicator_apply]⟩

private noncomputable def rankTwoProj : Matrix (FullFin 3 → ZMod 2) (FullFin 3 → ZMod 2) ℂ :=
  TauCeti.rankOneHermitianProjector rankTwoVec₀ + TauCeti.rankOneHermitianProjector rankTwoVec₁

private theorem inclusion_mkCfg3_ne (f g : Fin 3 → ZMod 2) (i : Fin 3) (hi : i ≠ 0)
    (hfg : f i ≠ g i) (O : Matrix (ZeroFin 3 → ZMod 2) (ZeroFin 3 → ZMod 2) ℂ) :
    inclusion (Finset.subset_univ ({0} : Finset (Fin 3))) O (mkCfg3 f) (mkCfg3 g) = 0 := by
  rw [inclusion_apply, ite_eq_right]
  exact fun h ↦ hfg (by simpa [mkCfg3] using h ⟨i, by simp⟩ (by simpa using hi))

private theorem indicator_pair_dotProduct_inclusion_mulVec_eq_zero
    {f₁ f₂ g₁ g₂ : Fin 3 → ZMod 2}
    (hf : mkCfg3 f₁ ≠ mkCfg3 f₂) (hg : mkCfg3 g₁ ≠ mkCfg3 g₂)
    (h11 : ∃ i : Fin 3, i ≠ 0 ∧ f₁ i ≠ g₁ i) (h12 : ∃ i : Fin 3, i ≠ 0 ∧ f₁ i ≠ g₂ i)
    (h21 : ∃ i : Fin 3, i ≠ 0 ∧ f₂ i ≠ g₁ i) (h22 : ∃ i : Fin 3, i ≠ 0 ∧ f₂ i ≠ g₂ i)
    (O : Matrix (ZeroFin 3 → ZMod 2) (ZeroFin 3 → ZMod 2) ℂ) :
    (({mkCfg3 f₁, mkCfg3 f₂} : Finset (FullFin 3 → ZMod 2)) : Set _).indicator 1 ⬝ᵥ
      (inclusion (Finset.subset_univ ({0} : Finset (Fin 3))) O *ᵥ
        (({mkCfg3 g₁, mkCfg3 g₂} : Finset (FullFin 3 → ZMod 2)) : Set _).indicator 1) = 0 := by
  obtain ⟨i₁₁, hi₁₁, hne₁₁⟩ := h11
  obtain ⟨i₁₂, hi₁₂, hne₁₂⟩ := h12
  obtain ⟨i₂₁, hi₂₁, hne₂₁⟩ := h21
  obtain ⟨i₂₂, hi₂₂, hne₂₂⟩ := h22
  rw [Matrix.indicator_one_dotProduct_mulVec_indicator_one, Finset.sum_pair hf,
    Finset.sum_pair hg, Finset.sum_pair hg,
    inclusion_mkCfg3_ne f₁ g₁ i₁₁ hi₁₁ hne₁₁, inclusion_mkCfg3_ne f₁ g₂ i₁₂ hi₁₂ hne₁₂,
    inclusion_mkCfg3_ne f₂ g₁ i₂₁ hi₂₁ hne₂₁, inclusion_mkCfg3_ne f₂ g₂ i₂₂ hi₂₂ hne₂₂]
  ring

private theorem rankTwoVec_dot :
    rankTwoVec₀ ⬝ᵥ rankTwoVec₀ = 2 ∧ rankTwoVec₁ ⬝ᵥ rankTwoVec₁ = 2 ∧
      rankTwoVec₀ ⬝ᵥ rankTwoVec₁ = 0 ∧ rankTwoVec₁ ⬝ᵥ rankTwoVec₀ = 0 := by
  have h01 : rankTwoVec₀ ⬝ᵥ rankTwoVec₁ = 0 := by
    simpa only [rankTwoVec₀, rankTwoVec₁, map_one, one_mulVec] using
      indicator_pair_dotProduct_inclusion_mulVec_eq_zero
        (f₁ := ![0, 0, 0]) (f₂ := ![1, 1, 1]) (g₁ := ![0, 0, 1]) (g₂ := ![1, 1, 0])
        (mkCfg3_ne 0 (by decide)) (mkCfg3_ne 0 (by decide))
        (by decide) (by decide) (by decide) (by decide) 1
  refine ⟨?_, ?_, h01, by rw [dotProduct_comm, h01]⟩
  · rw [rankTwoVec₀, Matrix.indicator_one_dotProduct_self,
      Finset.card_pair (mkCfg3_ne 0 (by decide))]
    norm_num
  · rw [rankTwoVec₁, Matrix.indicator_one_dotProduct_self,
      Finset.card_pair (mkCfg3_ne 0 (by decide))]
    norm_num

private theorem rankTwoProj_eq :
    rankTwoProj =
      (2 : ℂ)⁻¹ • (vecMulVec rankTwoVec₀ rankTwoVec₀ + vecMulVec rankTwoVec₁ rankTwoVec₁) := by
  obtain ⟨h00, h11, -, -⟩ := rankTwoVec_dot
  obtain ⟨h0s, h1s⟩ := star_rankTwoVec
  simp only [rankTwoProj, TauCeti.rankOneHermitianProjector_def, h0s, h1s, h00, h11, smul_add]

private theorem isStarProjection_rankTwoProj : IsStarProjection rankTwoProj := by
  obtain ⟨-, -, h01, -⟩ := rankTwoVec_dot
  obtain ⟨h0s, h1s⟩ := star_rankTwoVec
  refine (TauCeti.isStarProjection_rankOneHermitianProjector rankTwoVec₀).add
    (TauCeti.isStarProjection_rankOneHermitianProjector rankTwoVec₁) ?_
  simp only [TauCeti.rankOneHermitianProjector_def, h0s, h1s, smul_mul_smul_comm,
    Matrix.vecMulVec_mul_vecMulVec, h01, zero_smul, Matrix.vecMulVec_zero, smul_zero]

private theorem rankTwoVec_inclusion_diag
    (O : Matrix (ZeroFin 3 → ZMod 2) (ZeroFin 3 → ZMod 2) ℂ) :
    let hA : ({0} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
    let s0 : ZeroFin 3 → ZMod 2 := fun _ ↦ 0
    let s1 : ZeroFin 3 → ZMod 2 := fun _ ↦ 1
    rankTwoVec₀ ⬝ᵥ (inclusion hA O *ᵥ rankTwoVec₀) = O s0 s0 + O s1 s1 ∧
      rankTwoVec₁ ⬝ᵥ (inclusion hA O *ᵥ rankTwoVec₁) = O s0 s0 + O s1 s1 := by
  intro hA s0 s1
  have hdiag (f : Fin 3 → ZMod 2) (s : ZeroFin 3 → ZMod 2) (hs : f 0 = s ⟨0, by simp⟩) :
      inclusion hA O (mkCfg3 f) (mkCfg3 f) = O s s := by
    have hr : Finset.restrict₂ (π := fun _ ↦ ZMod 2) hA (mkCfg3 f) = s := funext fun ⟨x, hx⟩ ↦ by
      have : x = 0 := Finset.mem_singleton.1 hx; subst this; rw [Finset.restrict₂_def]; exact hs
    rw [inclusion_apply, ite_eq_left (fun _ _ ↦ rfl), hr]
  have hpair (f g : Fin 3 → ZMod 2) (hf0 : f 0 = 0) (hg0 : g 0 = 1) (h1 : f 1 ≠ g 1) :
      (({mkCfg3 f, mkCfg3 g} : Finset (FullFin 3 → ZMod 2)) : Set _).indicator 1 ⬝ᵥ
        (inclusion hA O *ᵥ
          (({mkCfg3 f, mkCfg3 g} : Finset (FullFin 3 → ZMod 2)) : Set _).indicator 1) =
        O s0 s0 + O s1 s1 := by
    have hne : mkCfg3 f ≠ mkCfg3 g := mkCfg3_ne 0 (by rw [hf0, hg0]; decide)
    rw [Matrix.indicator_one_dotProduct_mulVec_indicator_one, Finset.sum_pair hne,
      Finset.sum_pair hne, Finset.sum_pair hne, hdiag f s0 hf0, hdiag g s1 hg0,
      inclusion_mkCfg3_ne f g 1 (by decide) h1,
      inclusion_mkCfg3_ne g f 1 (by decide) h1.symm]
    ring
  exact ⟨hpair ![0, 0, 0] ![1, 1, 1] rfl rfl (by decide),
    hpair ![0, 0, 1] ![1, 1, 0] rfl rfl (by decide)⟩

private theorem isLocallyIndistinguishable_rankTwoProj :
    IsLocallyIndistinguishable (Finset.subset_univ ({0} : Finset (Fin 3))) rankTwoProj := by
  have h01 (O : Matrix (ZeroFin 3 → ZMod 2) (ZeroFin 3 → ZMod 2) ℂ) :
      rankTwoVec₀ ⬝ᵥ
        (inclusion (Finset.subset_univ ({0} : Finset (Fin 3))) O *ᵥ rankTwoVec₁) = 0 := by
    rw [rankTwoVec₀, rankTwoVec₁]
    exact indicator_pair_dotProduct_inclusion_mulVec_eq_zero
      (mkCfg3_ne 0 (by decide)) (mkCfg3_ne 0 (by decide))
      (by decide) (by decide) (by decide) (by decide) O
  have h10 (O : Matrix (ZeroFin 3 → ZMod 2) (ZeroFin 3 → ZMod 2) ℂ) :
      rankTwoVec₁ ⬝ᵥ
        (inclusion (Finset.subset_univ ({0} : Finset (Fin 3))) O *ᵥ rankTwoVec₀) = 0 := by
    rw [rankTwoVec₁, rankTwoVec₀]
    exact indicator_pair_dotProduct_inclusion_mulVec_eq_zero
      (mkCfg3_ne 0 (by decide)) (mkCfg3_ne 0 (by decide))
      (by decide) (by decide) (by decide) (by decide) O
  intro O
  obtain ⟨h00, h11⟩ := rankTwoVec_inclusion_diag O
  let c := (O (fun _ ↦ 0) (fun _ ↦ 0) + O (fun _ ↦ 1) (fun _ ↦ 1)) / 2
  refine ⟨c, ?_⟩
  simp only [rankTwoProj_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.vecMulVec_mul_mul_vecMulVec, h00, h11, h01, h10, zero_smul, add_zero,
    zero_add]
  ext σ τ
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, c]
  ring

private theorem partialTrace_rankTwoProj :
    partialTrace (Finset.subset_univ ({0} : Finset (Fin 3))) rankTwoProj = 1 := by
  let hA : ({0} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
  refine Matrix.ext_iff_trace_mul_right.2 fun O ↦ ?_
  obtain ⟨h00, h11⟩ := rankTwoVec_inclusion_diag O
  have hOtr : O.trace = O (fun _ ↦ 0) (fun _ ↦ 0) + O (fun _ ↦ 1) (fun _ ↦ 1) := by
    rw [Matrix.trace_eq_sum_const, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide)]
  rw [Matrix.one_mul]
  calc (partialTrace hA rankTwoProj * O).trace
      = (partialTrace hA (rankTwoProj * inclusion hA O)).trace := by
          rw [partialTrace_mul_inclusion]
    _ = (rankTwoProj * inclusion hA O).trace := trace_partialTrace hA _
    _ = (2 : ℂ)⁻¹ *
          ((vecMulVec rankTwoVec₀ rankTwoVec₀ * inclusion hA O).trace +
            (vecMulVec rankTwoVec₁ rankTwoVec₁ * inclusion hA O).trace) := by
          simp only [rankTwoProj_eq, Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add,
            smul_eq_mul]
    _ = (2 : ℂ)⁻¹ *
          (rankTwoVec₀ ⬝ᵥ (inclusion hA O *ᵥ rankTwoVec₀) +
            rankTwoVec₁ ⬝ᵥ (inclusion hA O *ᵥ rankTwoVec₁)) := by
          rw [← Matrix.dotProduct_mulVec_eq_trace_vecMulVec_mul,
            ← Matrix.dotProduct_mulVec_eq_trace_vecMulVec_mul]
    _ = O.trace := by rw [h00, h11, hOtr]; ring

/-- On the region `{0}`, local indistinguishability of `P` and reduced-kernel agreement of `P`
with the identity on all three qubits hold jointly for a rank-two star projection `P` (the witness
projects onto the span of `|000⟩ + |111⟩` and `|001⟩ + |110⟩`). -/
theorem exists_isLocallyIndistinguishable_and_reducedKernelsAgree_rank_two :
    ∃ (P : Matrix (↥(Finset.univ : Finset (Fin 3)) → ZMod 2)
        (↥(Finset.univ : Finset (Fin 3)) → ZMod 2) ℂ),
      IsStarProjection P ∧ P.rank = 2 ∧
        IsLocallyIndistinguishable (Finset.subset_univ ({0} : Finset (Fin 3))) P ∧
        ReducedKernelsAgree (Finset.subset_univ ({0} : Finset (Fin 3))) P 1 := by
  let hA : ({0} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
  obtain ⟨h00, h11, -, -⟩ := rankTwoVec_dot
  obtain ⟨h0s, h1s⟩ := star_rankTwoVec
  have hrank : rankTwoProj.rank = 2 :=
    isStarProjection_rankTwoProj.isIdempotentElem.rank_eq_of_trace_eq <| by
      have h0 : star rankTwoVec₀ ⬝ᵥ rankTwoVec₀ ≠ 0 := by rw [h0s, h00]; norm_num
      have h1 : star rankTwoVec₁ ⬝ᵥ rankTwoVec₁ ≠ 0 := by rw [h1s, h11]; norm_num
      rw [rankTwoProj, trace_add, TauCeti.trace_rankOneHermitianProjector h0,
        TauCeti.trace_rankOneHermitianProjector h1]
      norm_num
  have hker : ReducedKernelsAgree hA rankTwoProj 1 := by
    have hc : (Fintype.card ({i : FullFin 3 // (i : Fin 3) ∉ ({0} : Finset (Fin 3))} →
        ZMod 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [reducedKernelsAgree_iff, partialTrace_rankTwoProj, partialTrace_one,
      Matrix.ker_mulVecLin_smul hc]
  exact ⟨rankTwoProj, isStarProjection_rankTwoProj, hrank,
    isLocallyIndistinguishable_rankTwoProj, hker⟩

end Witnesses

end TauCeti.QuantumSpin
