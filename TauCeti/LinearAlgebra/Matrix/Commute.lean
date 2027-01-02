/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Matrix.scalar` occurs in the statements below, and the `2 × 2` entry lemma `Fin.sum_univ_two`
-- in the proofs.
public import Mathlib.LinearAlgebra.Matrix.Notation
-- The trace occurs in the statements below on matrices commuting with two others, and on matrices
-- with a common eigenvector.
public import Mathlib.LinearAlgebra.Matrix.Trace
-- The line `K ∙ v` killed by a nonzero `2 × 2` matrix occurs in the statements below.
public import Mathlib.LinearAlgebra.Span.Defs
-- The discriminant of a `2 × 2` matrix occurs in the statements below.
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
-- Non-public: a proper subspace of `Fin 2 → K` has dimension at most one, in the proofs only.
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
-- Non-public: the entry equations are rearranged by `linear_combination`, in the proofs only.
import Mathlib.Tactic.LinearCombination
-- Non-public: polarized Cayley–Hamilton computes the trace-zero commutant, in the proofs only.
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# The commutant of a `2 × 2` matrix

A `2 × 2` matrix over a field is **regular** as soon as it is not scalar: it is then cyclic
(nonderogatory), and the matrices commuting with it are exactly the polynomials in it. In size `2`
those polynomials are the affine combinations `a • 1 + b • M`, so the commutant of a non-scalar
`M : Matrix (Fin 2) (Fin 2) F` is the two-dimensional algebra `F[M]` — in particular it is
commutative.

Mathlib's `Matrix.mem_range_scalar_iff_commute_transvectionStruct` describes the matrices commuting
with *everything*; what is proved here is the commutant of a *single* matrix, in size two, read off
the three independent entry equations of `M * N = N * M` by splitting on which of the two
off-diagonal entries or the diagonal difference of `M` is nonzero.

Being scalar is recorded over a semiring. Computing the commutant divides by an entry of `M` and
needs a field, but that the commutant is commutative only cancels one, so it holds over any
commutative ring without zero divisors.

When the discriminant `(tr M) ^ 2 - 4 det M` is a unit, over any commutative ring, the trace-zero
matrices commuting with `M` are the multiples of `2 • M - tr M`, whose square is the scalar
`disc M`. Over a field this says that a matrix with distinct characteristic roots has a
one-dimensional trace-zero commutant, in every characteristic; it computes the invariants of the
trace-zero adjoint representation under such a matrix.

Over a field, a nonzero `2 × 2` matrix `N` kills at most a line, so a square-zero matrix `M`
commuting with `N` maps that line into itself, by a scalar whose square is zero: `M` kills the
line too.

The commutant computation is what determines the centralizers of elements of `GL (Fin 2) F` in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer`.

## Main results

* `TauCeti.mem_range_scalar_fin_two_iff`: a `2 × 2` matrix is scalar exactly when its off-diagonal
  entries vanish and its two diagonal entries agree.
* `TauCeti.commute_fin_two_iff_entries`: over a commutative ring, two `2 × 2` matrices commute
  exactly when their off-diagonal entries and diagonal differences satisfy three cross-multiplied
  equations.
* `TauCeti.commute_fin_two_iff`: a matrix commutes with a non-scalar `2 × 2` matrix `M` over a field
  exactly when it is of the form `a • 1 + b • M`.
* `TauCeti.eq_scalar_add_smul_of_commute_fin_two`: over any commutative ring, when the lower-left
  entry of `M` is invertible, the coefficients `a` and `b` are explicit linear functions of the
  first column of the commuting matrix.
* `TauCeti.two_smul_sub_scalar_trace_sq_eq_scalar_discr`: `(2 • M - tr M) ^ 2 = disc M`, and
  `IsUnit.commute_fin_two_iff_exists_eq_smul_of_trace_eq_zero`: when `disc M` is a unit, a
  trace-zero matrix commutes with `M` exactly when it is a multiple of `2 • M - tr M`. These
  multiples are distinct when `disc M` is cancellable
  (`IsRightRegular.smul_two_smul_sub_scalar_trace_injective`).
* `TauCeti.commute_of_commute_fin_two`: over a commutative ring without zero divisors, two matrices
  commuting with a common non-scalar `2 × 2` matrix commute with each other.
* `TauCeti.eq_zero_of_commute_of_trace_eq_zero_fin_two`: if moreover `2 ≠ 0`, a trace-free `2 × 2`
  matrix commuting with two noncommuting matrices is `0`.
* `Matrix.mem_span_singleton_of_mulVec_eq_zero_fin_two`: a nonzero `2 × 2` matrix over a field
  kills at most a line, and `Matrix.mulVec_eq_zero_of_commute_of_sq_eq_zero_fin_two`: a
  square-zero matrix commuting with it kills that line.
* `Matrix.mem_span_singleton_of_not_commute_fin_two`: two common eigenvectors of `2 × 2` matrices
  over a field that do not commute are proportional.
* `Matrix.commute_of_mulVec_eq_smul_of_trace_eq_fin_two`: over a commutative ring without zero
  divisors, two `2 × 2` matrices with a common nonzero eigenvector commute if the trace of each is
  twice its eigenvalue.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} {M N P : Matrix (Fin 2) (Fin 2) R}

/-- A `2 × 2` matrix is scalar exactly when its off-diagonal entries vanish and its two diagonal
entries agree. -/
theorem mem_range_scalar_fin_two_iff [Semiring R] :
    M ∈ Set.range (Matrix.scalar (Fin 2)) ↔ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
  constructor
  · rintro ⟨c, rfl⟩
    simp [Matrix.scalar_apply]
  · rintro ⟨h01, h10, h00⟩
    refine ⟨M 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, h01, h10, h00]

section CommRing

variable [CommRing R]

/-- **Entrywise criterion for commuting `2 × 2` matrices**, over any commutative ring. The two
diagonal entries of `M * N - N * M` are negatives of each other, leaving three conditions: the
`2 × 2` minors of the triples `(M 0 1, M 1 0, M 0 0 - M 1 1)` and `(N 0 1, N 1 0, N 0 0 - N 1 1)`
vanish, so that over a field these triples are proportional. -/
theorem commute_fin_two_iff_entries :
    Commute M N ↔ M 0 1 * N 1 0 = N 0 1 * M 1 0 ∧
      M 0 1 * (N 0 0 - N 1 1) = N 0 1 * (M 0 0 - M 1 1) ∧
      M 1 0 * (N 0 0 - N 1 1) = N 1 0 * (M 0 0 - M 1 1) := by
  rw [Commute, SemiconjBy, ← Matrix.ext_iff, Fin.forall_fin_two, Fin.forall_fin_two,
    Fin.forall_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · rintro ⟨⟨h00, h01⟩, h10, -⟩
    exact ⟨by linear_combination h00, by linear_combination -h01, by linear_combination h10⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by linear_combination h1, by linear_combination -h2⟩,
      by linear_combination h3, by linear_combination -h1⟩

/-- A `2 × 2` matrix whose off-diagonal entries and diagonal difference are `b` times those of `M`
is `a • 1 + b • M` with `a = N 0 0 - b * M 0 0`. -/
private theorem eq_scalar_add_smul_fin_two (b : R) (h01 : N 0 1 = b * M 0 1)
    (h10 : N 1 0 = b * M 1 0) (hd : N 0 0 - N 1 1 = b * (M 0 0 - M 1 1)) :
    N = Matrix.scalar (Fin 2) (N 0 0 - b * M 0 0) + b • M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, h01, h10]
  linear_combination -hd

/-- Over a commutative ring without zero divisors, two matrices commuting with a common non-scalar
`2 × 2` matrix commute with each other; over a field this is because both lie in the commutative
algebra `F[M]` (`TauCeti.commute_fin_two_iff`).

Some hypothesis on `R` is needed: over `ZMod 4`, both `!![0, 1; 2, 0]` and `!![0, 0; 0, 2]`
commute with `!![0, 2; 0, 0]` but not with each other. -/
theorem commute_of_commute_fin_two [NoZeroDivisors R]
    (hM : M ∉ Set.range (Matrix.scalar (Fin 2))) (hN : Commute M N) (hP : Commute M P) :
    Commute N P := by
  rw [commute_fin_two_iff_entries] at hN hP ⊢
  rw [mem_range_scalar_fin_two_iff] at hM
  -- Being non-scalar, `M` has a nonzero off-diagonal entry or distinct diagonal entries, and
  -- the proportionality relations of `N` and of `P` to `M` can be cancelled by it.
  by_cases h01 : M 0 1 = 0
  · by_cases h10 : M 1 0 = 0
    · have hd : M 0 0 - M 1 1 ≠ 0 := sub_ne_zero.mpr fun h => hM ⟨h01, h10, h⟩
      refine ⟨mul_left_cancel₀ hd ?_, mul_left_cancel₀ hd ?_, mul_left_cancel₀ hd ?_⟩ <;> grind
    · refine ⟨mul_left_cancel₀ h10 ?_, mul_left_cancel₀ h10 ?_, mul_left_cancel₀ h10 ?_⟩ <;> grind
  · refine ⟨mul_left_cancel₀ h01 ?_, mul_left_cancel₀ h01 ?_, mul_left_cancel₀ h01 ?_⟩ <;> grind

/-- **The trace-free centralizer of a noncommuting pair of `2 × 2` matrices vanishes**: over a
commutative ring without zero divisors in which `2 ≠ 0`, a trace-free matrix `M` commuting with two
matrices `N` and `P` which do not commute with each other is `0`. It is scalar by
`TauCeti.commute_of_commute_fin_two`, and a scalar matrix `c • 1` has trace `2 * c`.

In characteristic `2` the identity matrix is trace-free, so the hypothesis `2 ≠ 0` is needed. -/
theorem eq_zero_of_commute_of_trace_eq_zero_fin_two [NoZeroDivisors R] [NeZero (2 : R)]
    (hNP : ¬Commute N P) (hN : Commute M N) (hP : Commute M P) (htr : M.trace = 0) : M = 0 := by
  by_contra h0
  refine hNP (commute_of_commute_fin_two ?_ hN hP)
  rintro ⟨c, rfl⟩
  have hc : c = 0 := by simpa [Matrix.trace_fin_two, ← two_mul, NeZero.ne (2 : R)] using htr
  exact h0 (by simp [hc])

/-- **Coordinates in the commutant of a `2 × 2` matrix with invertible lower-left entry**, over
any commutative ring. If `u * M 1 0 = 1`, a matrix `N` commuting with `M` is
`a • 1 + c • M` with `c = u * N 1 0` and `a = N 0 0 - c * M 0 0`: the vector `(1, 0)` is cyclic
for `M`, and `N` is determined by its first column. -/
theorem eq_scalar_add_smul_of_commute_fin_two {u : R} (hu : u * M 1 0 = 1) (h : Commute M N) :
    N = Matrix.scalar (Fin 2) (N 0 0 - u * N 1 0 * M 0 0) + (u * N 1 0) • M := by
  obtain ⟨h1, -, h3⟩ := commute_fin_two_iff_entries.mp h
  exact eq_scalar_add_smul_fin_two (u * N 1 0) (by linear_combination (-N 0 1) * hu - u * h1)
    (by linear_combination (-N 1 0) * hu) (by linear_combination (N 1 1 - N 0 0) * hu + u * h3)

/-- The trace-zero matrix `2 • M - tr M` squares to the scalar matrix of the discriminant
`(tr M) ^ 2 - 4 det M` of `M`, over any commutative ring. Unlike `Matrix.sub_scalar_sq_eq_discr`,
which is the same identity divided by `4`, it does not need `2` to be invertible. -/
theorem two_smul_sub_scalar_trace_sq_eq_scalar_discr :
    ((2 : R) • M - Matrix.scalar (Fin 2) M.trace) ^ 2 = Matrix.scalar (Fin 2) M.discr := by
  rw [discr_fin_two, trace_fin_two, det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end CommRing

section Field

variable {F : Type*} [Field F] {M N : Matrix (Fin 2) (Fin 2) F}

/-- **The commutant of a non-scalar `2 × 2` matrix.** A matrix commutes with a non-scalar
`M : Matrix (Fin 2) (Fin 2) F` exactly when it lies in the two-dimensional subalgebra spanned by
`1` and `M`; equivalently, a non-scalar `2 × 2` matrix is cyclic, so its commutant is `F[M]`.

The hypothesis is necessary: everything commutes with a scalar matrix. -/
theorem commute_fin_two_iff (hM : M ∉ Set.range (Matrix.scalar (Fin 2))) :
    Commute M N ↔ ∃ a b : F, N = Matrix.scalar (Fin 2) a + b • M := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := commute_fin_two_iff_entries.mp h
    rw [mem_range_scalar_fin_two_iff] at hM
    -- Being non-scalar, `M` has a nonzero off-diagonal entry or distinct diagonal entries, and
    -- the ratio of the corresponding entries of `N` and `M` is the coefficient of `M`.
    by_cases h01 : M 0 1 = 0
    · by_cases h10 : M 1 0 = 0
      · have _ : M 0 0 - M 1 1 ≠ 0 := sub_ne_zero.mpr fun h => hM ⟨h01, h10, h⟩
        refine ⟨_, _, eq_scalar_add_smul_fin_two ((N 0 0 - N 1 1) / (M 0 0 - M 1 1)) ?_ ?_ ?_⟩ <;>
          grind
      · refine ⟨_, _, eq_scalar_add_smul_fin_two (N 1 0 / M 1 0) ?_ ?_ ?_⟩ <;> grind
    · refine ⟨_, _, eq_scalar_add_smul_fin_two (N 0 1 / M 0 1) ?_ ?_ ?_⟩ <;> grind
  · rintro ⟨a, b, rfl⟩
    exact ((Matrix.scalar_commute a (Commute.all a) M).symm).add_right
      ((Commute.refl M).smul_right b)

end Field

end TauCeti

namespace IsUnit

variable {R : Type*} [CommRing R] {M N : Matrix (Fin 2) (Fin 2) R}

/-- **The trace-zero commutant of a `2 × 2` matrix with invertible discriminant** is the line
spanned by `2 • M - tr M`, over any commutative ring. Over a field the hypothesis says that the
characteristic roots of `M` are distinct; then the commutant of `M` is the plane `R[M]`, which
meets the trace-zero matrices in a line even in characteristic `2`, where `2 • M - tr M` is the
nonzero scalar `tr M`.

The hypothesis cannot be dropped: for `M = 1` the discriminant is `0` and every trace-zero matrix
commutes with `M`, while `2 • M - tr M = 0`. -/
theorem commute_fin_two_iff_exists_eq_smul_of_trace_eq_zero (hM : IsUnit M.discr)
    (hN : N.trace = 0) :
    Commute M N ↔ ∃ c : R, N = c • ((2 : R) • M - Matrix.scalar (Fin 2) M.trace) := by
  set T := (2 : R) • M - Matrix.scalar (Fin 2) M.trace
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hM.exists_left_inv
    -- Polarized Cayley–Hamilton and `M N = N M` give `T N = tr (M N)`; multiply by `T`, whose
    -- square is the scalar `disc M`.
    have hTN : T * N = (M * N).trace • (1 : Matrix (Fin 2) (Fin 2) R) := by
      have hpol := mul_add_mul_eq_fin_two M N
      rw [← h.eq, hN, zero_smul, add_zero, mul_zero, sub_zero, ← two_smul R] at hpol
      simp only [T, sub_mul, smul_mul_assoc, hpol, Matrix.scalar_apply, ← smul_eq_diagonal_mul]
      abel
    have hT : T ^ 2 * N = (M * N).trace • T := by rw [sq, mul_assoc, hTN, mul_smul_comm, mul_one]
    rw [TauCeti.two_smul_sub_scalar_trace_sq_eq_scalar_discr, Matrix.scalar_apply,
      ← smul_eq_diagonal_mul] at hT
    refine ⟨u * (M * N).trace, ?_⟩
    rw [mul_smul, ← hT, smul_smul, hu, one_smul]
  · rintro ⟨c, rfl⟩
    exact ((((Commute.refl M).smul_right 2).sub_right
      (Matrix.scalar_commute _ (Commute.all _) M).symm)).smul_right c

end IsUnit

/-- The multiples of `2 • M - tr M` are distinct when the discriminant of `M` is cancellable, for
instance invertible. -/
theorem IsRightRegular.smul_two_smul_sub_scalar_trace_injective {R : Type*} [CommRing R]
    {M : Matrix (Fin 2) (Fin 2) R} (hM : IsRightRegular M.discr) :
    Function.Injective fun c : R ↦ c • ((2 : R) • M - Matrix.scalar (Fin 2) M.trace) := by
  intro c c' h
  -- Multiply by `2 • M - tr M`, whose square is the scalar `disc M`.
  have h' := congrArg (fun X ↦ X * ((2 : R) • M - Matrix.scalar (Fin 2) M.trace)) h
  simp only [smul_mul_assoc, ← sq, TauCeti.two_smul_sub_scalar_trace_sq_eq_scalar_discr] at h'
  exact hM (by simpa using congrFun (congrFun h' 0) 0)

namespace Matrix

/-- Over a commutative ring without zero divisors, two `2 × 2` matrices with a common nonzero
eigenvector `v`, for the eigenvalues `a` and `b`, commute if their traces are `2 a` and `2 b`. -/
theorem commute_of_mulVec_eq_smul_of_trace_eq_fin_two {R : Type*} [CommRing R] [NoZeroDivisors R]
    {M N : Matrix (Fin 2) (Fin 2) R} {a b : R} (hM : M.trace = 2 * a) (hN : N.trace = 2 * b)
    {v : Fin 2 → R} (hv : v ≠ 0) (hMv : M *ᵥ v = a • v) (hNv : N *ᵥ v = b • v) :
    Commute M N := by
  have hM₀ := congrFun hMv 0
  have hM₁ := congrFun hMv 1
  have hN₀ := congrFun hNv 0
  have hN₁ := congrFun hNv 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, trace_fin_two]
    at hM hN hM₀ hM₁ hN₀ hN₁
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := Fin.exists_fin_two.1 (Function.ne_iff.1 hv)
  rw [TauCeti.commute_fin_two_iff_entries]
  obtain h | h := hv' <;>
    refine ⟨mul_left_cancel₀ h ?_, mul_left_cancel₀ h ?_, mul_left_cancel₀ h ?_⟩ <;> grind

variable {K : Type*} [Field K]

/-- A nonzero `2 × 2` matrix over a field kills at most a line: if `N ≠ 0` kills a nonzero
vector `v`, every vector killed by `N` is a multiple of `v`. -/
theorem mem_span_singleton_of_mulVec_eq_zero_fin_two {N : Matrix (Fin 2) (Fin 2) K} (hN : N ≠ 0)
    {v u : Fin 2 → K} (hv : v ≠ 0) (hNv : N *ᵥ v = 0) (hNu : N *ᵥ u = 0) : u ∈ K ∙ v := by
  have hker : LinearMap.ker (toLin' N) ≠ ⊤ := fun h ↦
    hN (toLin'.injective (by rw [LinearMap.ker_eq_top.1 h, map_zero]))
  have hlt := Submodule.finrank_lt hker
  rw [Module.finrank_fin_fun] at hlt
  have hle : K ∙ v ≤ LinearMap.ker (toLin' N) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (by simpa using hNv)
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hv]; omega)
  rw [heq]
  simpa using hNu

/-- Two common eigenvectors `u` and `v ≠ 0` of `2 × 2` matrices over a field that do not commute
are proportional: `u` lies on the line spanned by `v`. -/
theorem mem_span_singleton_of_not_commute_fin_two {M N : Matrix (Fin 2) (Fin 2) K}
    (hMN : ¬Commute M N) {u v : Fin 2 → K} {a b c d : K} (hv : v ≠ 0) (hMv : M *ᵥ v = a • v)
    (hNv : N *ᵥ v = b • v) (hMu : M *ᵥ u = c • u) (hNu : N *ᵥ u = d • u) : u ∈ K ∙ v := by
  -- The additive commutator of the matrices is nonzero and kills both vectors.
  have h {w : Fin 2 → K} {s t : K} (hMw : M *ᵥ w = s • w) (hNw : N *ᵥ w = t • w) :
      (M * N - N * M) *ᵥ w = 0 := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hMw, hNw, mulVec_smul, mulVec_smul, hMw, hNw,
      smul_comm, sub_self]
  exact mem_span_singleton_of_mulVec_eq_zero_fin_two (fun h0 ↦ hMN (sub_eq_zero.1 h0)) hv
    (h hMv hNv) (h hMu hNu)

/-- Over a field, a square-zero `2 × 2` matrix commuting with a nonzero `2 × 2` matrix `N` kills
every vector that `N` kills. -/
theorem mulVec_eq_zero_of_commute_of_sq_eq_zero_fin_two {N M : Matrix (Fin 2) (Fin 2) K}
    (hN : N ≠ 0) (hM : M ^ 2 = 0) (hNM : Commute N M) {v : Fin 2 → K} (hNv : N *ᵥ v = 0) :
    M *ᵥ v = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact mulVec_zero M
  -- `M v` is killed by `N`, so it is a multiple `d • v`; then `d ^ 2 • v = M ^ 2 *ᵥ v = 0`.
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1
    (mem_span_singleton_of_mulVec_eq_zero_fin_two hN hv hNv
      (u := M *ᵥ v) (by rw [mulVec_mulVec, hNM.eq, ← mulVec_mulVec, hNv, mulVec_zero]))
  have h : (d * d) • v = 0 := by
    rw [← smul_smul, hd, ← mulVec_smul, hd, mulVec_mulVec, ← sq, hM, zero_mulVec]
  rw [← hd, (smul_eq_zero.1 h).resolve_right hv |> mul_self_eq_zero.1, zero_smul]

end Matrix
