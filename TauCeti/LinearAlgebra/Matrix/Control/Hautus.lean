/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Observability
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Algebra.Algebra.Spectrum
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The Hautus eigenvector and rank tests

The Popov–Belevitch–Hautus test reads observability and controllability off eigenvectors. An
eigenvector `v` of the state matrix `A` with `C v = 0` spans an `A`-invariant line in the kernel
of `C`, so it is unobservable; dually, a left eigenvector `w` of `A` with `w B = 0` annihilates
the reachable subspace. So an observable pair `(A, C)` has no eigenvector in the kernel of `C`,
and a controllable pair `(A, B)` has no left eigenvector annihilating the columns of `B`; these
directions hold over every commutative semiring.

Over an algebraically closed field the converses hold: a nonzero unobservable subspace is
`A`-invariant and finite-dimensional, so `A` has an eigenvector in it
(`Module.End.exists_eigenvalue`), and controllability follows by the duality
`Matrix.isObservable_iff_isControllable_transpose`.

Over a commutative ring, surjectivity of the Hautus matrix `[μI − A, B]` at a single scalar
relates the spectrum of a closed loop to the spectrum of a quotient on which the inputs vanish.

## Main results

* `Matrix.IsObservable.eq_zero_of_mulVec_eq_smul`: an observable pair has no eigenvector in the
  kernel of the output matrix.
* `Matrix.IsControllable.eq_zero_of_vecMul_eq_smul`: a controllable pair has no left eigenvector
  annihilating the input matrix.
* `Matrix.mulVec_fromCols_surjective_of_notMem_spectrum_add_mul` gives surjectivity outside
  the spectrum of any closed loop `A + B * F`.
* `Matrix.notMem_spectrum_of_mulVec_fromCols_surjective` excludes `μ` from the spectrum of
  every such quotient when the Hautus matrix at `μ` is surjective.
* `Matrix.isObservable_iff_forall_mulVec_eq_smul`,
  `Matrix.isControllable_iff_forall_vecMul_eq_smul`: over an algebraically closed field these
  eigenvector conditions characterize observability and controllability.
* `Matrix.isControllable_iff_forall_rank_fromCols`: controllability is equivalent to full row
  rank of `[c I − A, B]` for every scalar `c` in an algebraically closed extension.
* `Matrix.rank_fromRows_smul_one_sub_lt_card_iff` characterizes a drop in column rank at `c`
  over a nontrivial commutative ring by a nonzero vector `v` with `A v = c • v` and `C v = 0`.
* `Matrix.rank_fromCols_smul_one_sub_lt_card_iff` gives the dual criterion for finitely many
  inputs over any field, using a left eigenvector of `A` annihilating the columns of `B`.
* `Matrix.rank_fromRows_smul_one_sub_eq_rank_fromCols_transpose` identifies the rank of the
  vertical Hautus matrix over a field with the horizontal rank for the transposed pair.
* `Matrix.isObservable_iff_forall_rank_fromRows`: observability is equivalent to full column rank
  of the vertical block with entries `c I − A` and `C` for every scalar `c` in an algebraically
  closed extension.

## References

* M. L. J. Hautus, *Controllability and observability conditions of linear autonomous systems*,
  Indag. Math. **31** (1969), 443–448.
* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998: Lemma 3.3.7.
-/

public section

namespace Matrix

variable {R K : Type*} {n m p : Type*} [Fintype n] [DecidableEq n]

section CommSemiring

variable [CommSemiring R] {A : Matrix n n R}

/-- An eigenvector of `A` in the kernel of `C` is unobservable. -/
theorem mem_unobservableSubspace_of_mulVec_eq_smul {C : Matrix p n R} {c : R} {v : n → R}
    (hv : A *ᵥ v = c • v) (hC : C *ᵥ v = 0) : v ∈ unobservableSubspace A C := by
  refine le_unobservableSubspace (W := Submodule.span R {v}) (fun x hx => ?_) (fun x hx => ?_)
    (Submodule.mem_span_singleton_self v)
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [mulVec_smul, hC, smul_zero]
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [mulVec_smul, hv, smul_smul]
    exact Submodule.mem_span_singleton.2 ⟨a * c, rfl⟩

/-- **Hautus test, easy direction.** An observable pair `(A, C)` has no eigenvector in the kernel
of `C`. -/
theorem IsObservable.eq_zero_of_mulVec_eq_smul {C : Matrix p n R} (h : IsObservable A C)
    {c : R} {v : n → R} (hv : A *ᵥ v = c • v) (hC : C *ᵥ v = 0) : v = 0 := by
  have hmem := mem_unobservableSubspace_of_mulVec_eq_smul hv hC
  rwa [(isObservable_iff A C).1 h, Submodule.mem_bot] at hmem

/-- A left eigenvector of `A` annihilating the columns of `B` annihilates the reachable
subspace. -/
theorem dotProduct_eq_zero_of_mem_reachableSubspace [Fintype m] {B : Matrix n m R} {c : R}
    {w : n → R} (hw : w ᵥ* A = c • w) (hB : w ᵥ* B = 0) {x : n → R}
    (hx : x ∈ reachableSubspace A B) : w ⬝ᵥ x = 0 := by
  refine (reachableSubspace_le (W := LinearMap.ker (dotProductEquiv R n w)) (fun u => ?_)
    (fun y hy => ?_)) hx
  · simp [dotProduct_mulVec, hB]
  · simp only [LinearMap.mem_ker, dotProductEquiv_apply_apply] at hy ⊢
    rw [dotProduct_mulVec, hw, smul_dotProduct, hy, smul_zero]

/-- **Hautus test, easy direction.** A controllable pair `(A, B)` has no left eigenvector
annihilating the columns of `B`. -/
theorem IsControllable.eq_zero_of_vecMul_eq_smul [Fintype m] {B : Matrix n m R}
    (h : IsControllable A B) {c : R} {w : n → R} (hw : w ᵥ* A = c • w) (hB : w ᵥ* B = 0) :
    w = 0 := by
  have hx (x : n → R) : w ⬝ᵥ x = 0 := by
    refine dotProduct_eq_zero_of_mem_reachableSubspace hw hB ?_
    rw [(isControllable_iff A B).1 h]
    exact Submodule.mem_top
  funext i
  simpa using hx (Pi.single i 1)

end CommSemiring

/-! ### The Hautus matrix at a single scalar -/

section CommRing

variable [CommRing R] [Fintype m] {A : Matrix n n R} {B : Matrix n m R} {μ : R}

/-- If `μ` lies outside the closed-loop spectrum, the Hautus matrix at `μ` is surjective. -/
theorem mulVec_fromCols_surjective_of_notMem_spectrum_add_mul {F : Matrix m n R}
    (h : μ ∉ spectrum R (A + B * F)) :
    Function.Surjective (fromCols (μ • 1 - A) B).mulVec := by
  rw [spectrum.notMem_iff_isUnit_smul_one_sub, ← mulVec_surjective_iff_isUnit] at h
  intro y
  obtain ⟨x, rfl⟩ := h y
  refine ⟨Sum.elim x (-(F *ᵥ x)), ?_⟩
  rw [fromCols_mulVec_sumElim]
  simp only [sub_mulVec, add_mulVec, mulVec_neg, mulVec_mulVec, ← sub_eq_add_neg, sub_sub]

/-- If a surjection `Q` intertwines `A` with `D` and annihilates the inputs, every scalar at
which the Hautus matrix is surjective lies outside the spectrum of `D`. -/
theorem notMem_spectrum_of_mulVec_fromCols_surjective
    {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Matrix ι ι R} {Q : Matrix ι n R}
    (hQ : Function.Surjective Q.mulVec) (hA : Q * A = D * Q) (hB : Q * B = 0)
    (h : Function.Surjective (fromCols (μ • 1 - A) B).mulVec) :
    μ ∉ spectrum R D := by
  rw [spectrum.notMem_iff_isUnit_smul_one_sub, ← mulVec_surjective_iff_isUnit]
  intro y
  obtain ⟨z, rfl⟩ := hQ.comp h y
  refine ⟨Q *ᵥ (z ∘ Sum.inl), ?_⟩
  simp [mulVec_add, mulVec_mulVec, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, hA, hB]

end CommRing

omit [Fintype n] in
/-- Over a field, the vertical Hautus matrix for `(A, C)` and the horizontal Hautus matrix
for `(Aᵀ, Cᵀ)` have the same rank at each scalar `c`. -/
theorem rank_fromRows_smul_one_sub_eq_rank_fromCols_transpose
    {L : Type*} [Field L] [Finite n] [Finite p]
    (A : Matrix n n L) (C : Matrix p n L) (c : L) :
    (fromRows (c • 1 - A) C).rank = (fromCols (c • 1 - Aᵀ) Cᵀ).rank := by
  rw [← rank_transpose]
  simp only [transpose_fromRows, transpose_sub, transpose_smul, transpose_one]

/-- Over a nontrivial commutative ring, the vertical Hautus matrix at `c` fails to have full
column rank exactly when some nonzero vector `v` satisfies `A v = c • v` and `C v = 0`. -/
theorem rank_fromRows_smul_one_sub_lt_card_iff [CommRing K] [Nontrivial K]
    (A : Matrix n n K) (C : Matrix p n K) (c : K) :
    (fromRows (c • 1 - A) C).rank < Fintype.card n ↔
      ∃ v ≠ 0, A *ᵥ v = c • v ∧ C *ᵥ v = 0 := by
  rw [← not_iff_not, (rank_le_card_width _).not_lt_iff_eq, rank_eq_card_iff_mulVec_injective,
    ← coe_mulVecLin, injective_iff_map_eq_zero]
  simp only [mulVecLin_apply, fromRows_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff,
    smul_one_eq_diagonal, diagonal_const_sub_mulVec_eq_zero_iff, not_exists, not_and', not_ne_iff]

/-- Over a field, for finitely many inputs, the horizontal Hautus matrix at `c` fails to have
full row rank exactly when `A` has a left eigenvector with eigenvalue `c` annihilating the
columns of `B`. -/
theorem rank_fromCols_smul_one_sub_lt_card_iff [Field K] [Finite m]
    (A : Matrix n n K) (B : Matrix n m K) (c : K) :
    (fromCols (c • 1 - A) B).rank < Fintype.card n ↔
      ∃ w ≠ 0, w ᵥ* A = c • w ∧ w ᵥ* B = 0 := by
  simpa only [rank_fromRows_smul_one_sub_eq_rank_fromCols_transpose, transpose_transpose,
    mulVec_transpose] using rank_fromRows_smul_one_sub_lt_card_iff Aᵀ Bᵀ c

section IsAlgClosed

variable [Field K] [IsAlgClosed K] {A : Matrix n n K}

/-- **Hautus test for observability.** Over an algebraically closed field, `(A, C)` is observable
if and only if `A` has no eigenvector in the kernel of `C`. -/
theorem isObservable_iff_forall_mulVec_eq_smul {C : Matrix p n K} :
    IsObservable A C ↔ ∀ (c : K) (v : n → K), A *ᵥ v = c • v → C *ᵥ v = 0 → v = 0 := by
  refine ⟨fun h c v hv hC => h.eq_zero_of_mulVec_eq_smul hv hC, fun h => ?_⟩
  by_contra hne
  set W := unobservableSubspace A C
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 (mt (isObservable_iff A C).2 hne)
  -- `A` restricts to the invariant subspace `W`, where it has an eigenvector.
  let f : Module.End K W :=
    A.mulVecLin.restrict fun _ hx => mulVec_mem_unobservableSubspace_of_mem hx
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  have hfw : A *ᵥ (w : n → K) = c • (w : n → K) := congrArg Subtype.val hw.apply_eq_smul
  exact hw.2 (Subtype.ext (h c w hfw (mulVec_eq_zero_of_mem_unobservableSubspace w.property)))

/-- **Hautus test for controllability.** Over an algebraically closed field, `(A, B)` is
controllable if and only if `A` has no left eigenvector annihilating the columns of `B`. -/
theorem isControllable_iff_forall_vecMul_eq_smul [Fintype m] {B : Matrix n m K} :
    IsControllable A B ↔ ∀ (c : K) (w : n → K), w ᵥ* A = c • w → w ᵥ* B = 0 → w = 0 := by
  rw [← transpose_transpose A, ← transpose_transpose B,
    ← isObservable_iff_isControllable_transpose, isObservable_iff_forall_mulVec_eq_smul]
  simp only [mulVec_transpose, transpose_transpose]

/-- **Hautus rank test.** Over an algebraically closed field, `(A, B)` is controllable if and
only if the horizontal block matrix `[c I − A, B]` has rank `Fintype.card n`
for every scalar `c` (Sontag, Lemma 3.3.7). -/
theorem isControllable_iff_forall_rank_fromCols_of_isAlgClosed [Fintype m] {B : Matrix n m K} :
    IsControllable A B ↔ ∀ c : K, (fromCols (c • (1 : Matrix n n K) - A) B).rank =
      Fintype.card n := by
  simp only [isControllable_iff_forall_vecMul_eq_smul, ← (rank_le_card_height _).not_lt_iff_eq,
    rank_fromCols_smul_one_sub_lt_card_iff, not_exists, not_and', not_ne_iff, and_imp]

/-- **Hautus rank test for observability.** Over an algebraically closed field, `(A, C)` is
observable if and only if the vertical block with entries `c I − A` and `C` has full column
rank for every scalar `c`. -/
theorem isObservable_iff_forall_rank_fromRows_of_isAlgClosed {C : Matrix p n K} :
    IsObservable A C ↔ ∀ c : K, (fromRows (c • 1 - A) C).rank = Fintype.card n := by
  simp only [isObservable_iff_forall_mulVec_eq_smul, ← (rank_le_card_width _).not_lt_iff_eq,
    rank_fromRows_smul_one_sub_lt_card_iff, not_exists, not_and', not_ne_iff, and_imp]

end IsAlgClosed

section Field

variable [Field K] {A : Matrix n n K} {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]

/-- **Hautus rank test for controllability.** A pair `(A, B)` over `K` is controllable if and
only if the horizontal block matrix `[c I − A, B]` has full row rank for every `c` in an
algebraically closed extension `L`, with entries mapped along `algebraMap K L`. -/
theorem isControllable_iff_forall_rank_fromCols [Fintype m] {B : Matrix n m K} :
    IsControllable A B ↔ ∀ c : L,
      (fromCols (c • 1 - A.map (algebraMap K L)) (B.map (algebraMap K L))).rank =
        Fintype.card n := by
  rw [← isControllable_iff_forall_rank_fromCols_of_isAlgClosed]
  rw [isControllable_iff_rank_ctrbMatrix, isControllable_iff_rank_ctrbMatrix,
    ← ctrbMatrix_map, rank_map]

/-- **Hautus rank test for observability.** A pair `(A, C)` over `K` is observable if and
only if the vertical block with entries `c I − A` and `C` has full column rank for every `c` in an
algebraically closed extension `L`, with entries mapped along `algebraMap K L`. -/
theorem isObservable_iff_forall_rank_fromRows [Finite p] {C : Matrix p n K} :
    IsObservable A C ↔ ∀ c : L,
      (fromRows (c • 1 - A.map (algebraMap K L)) (C.map (algebraMap K L))).rank =
        Fintype.card n := by
  let := Fintype.ofFinite p
  rw [isObservable_iff_isControllable_transpose, isControllable_iff_forall_rank_fromCols (L := L)]
  simp only [rank_fromRows_smul_one_sub_eq_rank_fromCols_transpose, transpose_map]

end Field

end Matrix
