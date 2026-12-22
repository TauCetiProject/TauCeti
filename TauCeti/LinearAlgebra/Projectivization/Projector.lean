/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.Data.Matrix.DotProduct
public import TauCeti.LinearAlgebra.Matrix.Symmetric
public import TauCeti.LinearAlgebra.Projectivization.AffineChart
public import TauCeti.LinearAlgebra.Trace.Idempotent

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The rank-one projector of a line

For a vector `x : ι → K` over a field `K`, `TauCeti.rankOneProjector x` is the matrix
`x xᵀ / (xᵀ x)`, with entries `x i * x j / ∑ k, x k ^ 2`. When `xᵀ x ≠ 0` it is the orthogonal
projector onto the line spanned by `x`. It is unchanged when `x` is rescaled, so it descends to a
map `Projectivization.projector : ℙ K (ι → K) → Matrix ι ι K`.

The *projector locus* `TauCeti.projectorLocus ι K` consists of the symmetric idempotent matrices of
trace one. In characteristic zero, a matrix of the locus is the rank-one projector of each of its
rows with nonzero diagonal entry (`TauCeti.rankOneProjector_row_eq_self`): these rows recover the
line, and give the inverse of the projector map on the standard affine charts. Over an ordered
field `xᵀ x ≠ 0` for every nonzero `x`, and the projector map is a bijection from `ℙ K (ι → K)`
onto the projector locus. Since the locus is cut out by polynomial equations in the entries, this
realizes projective space as an algebraic set of matrices. Over `ℝ` this is the standard embedding
of real projective space as a compact real algebraic set; its topological properties are in
`TauCeti.Topology.Algebra.Projectivization.Projector` and its semialgebraic and Nash properties
are in `TauCeti.Geometry.RealAlgebraic.ProjectorEmbedding`.

## Main declarations

* `TauCeti.rankOneProjector x`: the matrix `x xᵀ / (xᵀ x)`.
* `TauCeti.projectorLocus ι K`: the symmetric idempotent matrices of trace one.
* `Projectivization.projector`: the rank-one projector of a line of `ι → K`.

## Main results

* `TauCeti.rankOneProjector_mem_projectorLocus`: the projector of a vector with `xᵀ x ≠ 0` lies
  in the locus.
* `TauCeti.rank_rankOneProjector` and
  `TauCeti.rankOneProjector_mul_rankOneProjector_eq_zero_of_dotProduct_eq_zero`: the projector of
  a vector with `xᵀ x ≠ 0` has rank one, and the projectors of two orthogonal vectors multiply to
  zero. These are the pieces of spectral decompositions with known eigenvectors.
* `TauCeti.rankOneProjector_row_eq_self`: a matrix in the locus is the projector of each of its
  rows with nonzero diagonal entry. Its proof uses two matrix facts:
  `Matrix.IsSymm.mulVec_row_of_isIdempotentElem` (a symmetric idempotent fixes its rows) and
  `Matrix.IsIdempotentElem.trace_eq_zero_iff` (in characteristic zero an idempotent of trace zero
  vanishes).
* `Projectivization.projector_apply_eq_one`: on a subsingleton coordinate type, every entry of the
  projector is `1`.
* `Projectivization.mk_projector_row`: a line is recovered from any row of its projector with
  nonzero diagonal entry.
* `Projectivization.projector_injective` and `Projectivization.range_projector`: the projector
  map is a bijection from `ℙ K (ι → K)` onto the projector locus.
* `Projectivization.image_projector_affineOpen` and `Projectivization.affineChart_eq_projector_div`:
  the projector map sends the standard affine open `{x_i ≠ 0}` onto the matrices of the locus with
  nonzero `i`-th diagonal entry, and the standard affine chart at `i` reads the coordinates of a
  line off its projector `A` as the ratios `A (i.succAbove k) i / A i i`.
* `Projectivization.projector_apply_self_nonneg` and
  `Projectivization.projector_apply_self_pos_iff`: the diagonal entries of a projector are
  nonnegative, and the `i`-th one is positive exactly on the standard affine open `{x_i ≠ 0}`.
* `Projectivization.exists_projector_eq_vecMulVec`: the projector of a real line is the outer
  product `x xᵀ` of a unit vector.

## References

S. Łojasiewicz, *Triangulation of semi-analytic sets*, Annali della Scuola Normale Superiore di Pisa
(3) 18 (1964), 449–474, §3, p. 464, for the use of this embedding to reduce triangulation of
real projective spaces to the affine case. The formula here uses all homogeneous coordinates; the
printed formula omits one of them.

The affine-chart lemmas `Projectivization.projector_apply_self_eq_zero_iff`,
`Projectivization.image_projector_affineOpen` and `Projectivization.affineChart_eq_projector_div`
are adapted from the corresponding Hermitian projector lemmas in
`TauCeti.LinearAlgebra.Projectivization.HermitianProjector`.
-/

public section

open Matrix
open scoped LinearAlgebra.Projectivization

namespace TauCeti

variable {ι K : Type*} [Fintype ι] [Field K]

/-- The rank-one projector `x xᵀ / (xᵀ x)` of a vector `x : ι → K`. When `xᵀ x ≠ 0` it is the
orthogonal projector onto the line spanned by `x`; when `xᵀ x = 0`, for instance for `x = 0`, it
is the zero matrix. -/
def rankOneProjector (x : ι → K) : Matrix ι ι K :=
  (x ⬝ᵥ x)⁻¹ • vecMulVec x x

theorem rankOneProjector_def (x : ι → K) :
    rankOneProjector x = (x ⬝ᵥ x)⁻¹ • vecMulVec x x :=
  (rfl)

theorem rankOneProjector_apply (x : ι → K) (i j : ι) :
    rankOneProjector x i j = x i * x j / (x ⬝ᵥ x) := by
  simp [rankOneProjector, vecMulVec_apply, div_eq_inv_mul]

@[simp]
theorem rankOneProjector_zero : rankOneProjector (0 : ι → K) = 0 := by
  simp [rankOneProjector]

/-- The rank-one projector only depends on the line spanned by the vector. -/
@[simp]
theorem rankOneProjector_smul {c : K} (hc : c ≠ 0) (x : ι → K) :
    rankOneProjector (c • x) = rankOneProjector x := by
  ext i j
  simp only [rankOneProjector_apply, Pi.smul_apply, smul_eq_mul, dotProduct_smul,
    smul_dotProduct]
  field_simp

theorem rankOneProjector_mulVec (x y : ι → K) :
    rankOneProjector x *ᵥ y = ((x ⬝ᵥ y) / (x ⬝ᵥ x)) • x := by
  rw [rankOneProjector, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul,
    div_eq_inv_mul]

theorem isSymm_rankOneProjector (x : ι → K) : (rankOneProjector x).IsSymm := by
  simp [IsSymm, rankOneProjector, transpose_smul, transpose_vecMulVec]

variable (ι K) in
/-- The *projector locus*: the symmetric idempotent matrices of trace one. Over an ordered field
these are exactly the rank-one projectors of nonzero vectors
(`Projectivization.range_projector`). -/
def projectorLocus : Set (Matrix ι ι K) :=
  {A | A.IsSymm ∧ IsIdempotentElem A ∧ A.trace = 1}

@[simp]
theorem mem_projectorLocus {A : Matrix ι ι K} :
    A ∈ projectorLocus ι K ↔ A.IsSymm ∧ IsIdempotentElem A ∧ A.trace = 1 :=
  Iff.rfl

/-- The rank-one projector of a vector `x` with `xᵀ x ≠ 0` fixes `x`. -/
theorem rankOneProjector_mulVec_self {x : ι → K} (hx : x ⬝ᵥ x ≠ 0) :
    rankOneProjector x *ᵥ x = x := by
  rw [rankOneProjector_mulVec, div_self hx, one_smul]

theorem isIdempotentElem_rankOneProjector (x : ι → K) :
    IsIdempotentElem (rankOneProjector x) := by
  rcases eq_or_ne (x ⬝ᵥ x) 0 with hx | hx
  · simp [IsIdempotentElem, rankOneProjector, hx]
  simp [IsIdempotentElem, rankOneProjector, smul_mul_smul_comm, vecMulVec_mul_vecMulVec, smul_smul,
    hx]

theorem trace_rankOneProjector {x : ι → K} (hx : x ⬝ᵥ x ≠ 0) :
    (rankOneProjector x).trace = 1 := by
  rw [rankOneProjector, trace_smul, trace_vecMulVec, smul_eq_mul, inv_mul_cancel₀ hx]

/-- The rank-one projector of a vector `x` with `xᵀ x ≠ 0` has rank one. -/
theorem rank_rankOneProjector {x : ι → K} (hx : x ⬝ᵥ x ≠ 0) : (rankOneProjector x).rank = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (by simp [dotProduct, h])
  rw [rankOneProjector_def, ← smul_vecMulVec]
  refine rank_vecMulVec_eq_one_of_isUnit (i := i) (j := i) (Ne.isUnit ?_)
  rw [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero hx) hi) hi

/-- The rank-one projectors of two orthogonal vectors multiply to zero. -/
theorem rankOneProjector_mul_rankOneProjector_eq_zero_of_dotProduct_eq_zero {x y : ι → K}
    (h : x ⬝ᵥ y = 0) : rankOneProjector x * rankOneProjector y = 0 := by
  rw [rankOneProjector_def, rankOneProjector_def, smul_mul_smul, vecMulVec_mul_vecMulVec, h,
    zero_smul, vecMulVec_zero, smul_zero]

/-- A vector `x` with `xᵀ x ≠ 0` has the same rank-one projector as `y` if and only if `x` and
`y` span the same line. -/
theorem rankOneProjector_eq_rankOneProjector_iff {x y : ι → K} (hx : x ⬝ᵥ x ≠ 0) :
    rankOneProjector x = rankOneProjector y ↔ ∃ c : K, c • y = x := by
  refine ⟨fun h ↦ ⟨(y ⬝ᵥ x) / (y ⬝ᵥ y), ?_⟩, ?_⟩
  · rw [← rankOneProjector_mulVec, ← h, rankOneProjector_mulVec_self hx]
  · rintro ⟨c, rfl⟩
    exact rankOneProjector_smul (by rintro rfl; simp at hx) y

/-- The rank-one projector of a vector with `xᵀ x ≠ 0` lies in the projector locus. -/
theorem rankOneProjector_mem_projectorLocus {x : ι → K} (hx : x ⬝ᵥ x ≠ 0) :
    rankOneProjector x ∈ projectorLocus ι K :=
  ⟨isSymm_rankOneProjector x, isIdempotentElem_rankOneProjector x, trace_rankOneProjector hx⟩

variable [CharZero K]

/-- A matrix in the projector locus is the rank-one projector of each of its rows whose diagonal
entry is nonzero. This recovers the line of a point of the locus, and gives the inverse of the
projector map on the standard affine charts. -/
theorem rankOneProjector_row_eq_self {A : Matrix ι ι K} (hA : A ∈ projectorLocus ι K) {i : ι}
    (hi : A i i ≠ 0) : rankOneProjector (A i) = A := by
  obtain ⟨hS, hI, htr⟩ := hA
  -- The symmetric idempotent `A` fixes its row `A i`, which is also its column; in particular
  -- `A i ⬝ᵥ A i = A i i ≠ 0`.
  have hAv : A *ᵥ A i = A i := hS.mulVec_row_of_isIdempotentElem hI i
  have hv : A i ⬝ᵥ A i ≠ 0 := by
    rwa [← congr_fun hAv i, mulVec_apply, row_apply'] at hi
  -- So `A` fixes the line of `P = rankOneProjector (A i)`: `A * P = P`, and transposing gives
  -- `P * A = P`.
  have hAP : A * rankOneProjector (A i) = rankOneProjector (A i) := by
    rw [rankOneProjector, Matrix.mul_smul, mul_vecMulVec, hAv]
  have hPA : rankOneProjector (A i) * A = rankOneProjector (A i) := by
    simpa only [transpose_mul, (isSymm_rankOneProjector (A i)).eq, hS.eq] using
      congr_arg transpose hAP
  -- Hence `A - P` is an idempotent of trace zero, so it is zero.
  have hB : IsIdempotentElem (A - rankOneProjector (A i)) := by
    rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, hI.eq, hAP, hPA,
      (isIdempotentElem_rankOneProjector (A i)).eq]
    abel
  exact (sub_eq_zero.mp ((Matrix.IsIdempotentElem.trace_eq_zero_iff hB).mp
    (by rw [trace_sub, htr, trace_rankOneProjector hv, sub_self]))).symm

/-- Every matrix in the projector locus is the rank-one projector of a nonzero vector. -/
theorem exists_rankOneProjector_eq_of_mem_projectorLocus {A : Matrix ι ι K}
    (hA : A ∈ projectorLocus ι K) : ∃ x : ι → K, x ≠ 0 ∧ rankOneProjector x = A := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hA.2.2 ▸ one_ne_zero : A.trace ≠ 0)
  exact ⟨A i, fun h ↦ hi (by simp [h]), rankOneProjector_row_eq_self hA hi⟩

end TauCeti

namespace Projectivization

open TauCeti

variable {ι K : Type*} [Fintype ι] [Field K]

/-- The rank-one projector of a line of `ι → K`: the matrix `x xᵀ / (xᵀ x)` for any nonzero
vector `x` spanning the line. -/
def projector (p : ℙ K (ι → K)) : Matrix ι ι K :=
  p.lift (fun x ↦ rankOneProjector x.val) fun x y c h ↦ by
    rw [h, rankOneProjector_smul]
    rintro rfl
    exact x.property (by simp [h])

@[simp]
theorem projector_mk (x : ι → K) (hx : x ≠ 0) : projector (mk K x hx) = rankOneProjector x :=
  Projectivization.lift_mk _ _ x hx

/-- Over a subsingleton coordinate type, every entry of `projector p` equals `1`. -/
@[simp]
theorem projector_apply_eq_one [Subsingleton ι] (p : ℙ K (ι → K)) (i j : ι) :
    projector p i j = 1 := by
  rw [Subsingleton.elim j i]
  induction p using ind with
  | h w hw =>
    have hwi : w i ≠ 0 := by
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hw
      rwa [Subsingleton.elim k i] at hk
    have hsum : (∑ r : ι, w r * w r) = w i * w i :=
      Finset.sum_eq_single i (fun b _ hb ↦ (hb (Subsingleton.elim b i)).elim)
        (fun h ↦ (h (Finset.mem_univ i)).elim)
    rw [projector_mk, rankOneProjector_apply, dotProduct, hsum, div_self (mul_ne_zero hwi hwi)]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Over an ordered field the projector of every line lies in the projector locus. -/
theorem projector_mem_projectorLocus (p : ℙ K (ι → K)) : projector p ∈ projectorLocus ι K := by
  induction p using ind with
  | h x hx => exact rankOneProjector_mem_projectorLocus (dotProduct_self_eq_zero.not.mpr hx)

/-- Over an ordered field the projector map is injective: distinct lines of `ι → K` have distinct
projectors. -/
theorem projector_injective : Function.Injective (projector : ℙ K (ι → K) → Matrix ι ι K) := by
  intro p q h
  induction p using ind with | h x hx =>
  induction q using ind with | h y hy =>
  rw [mk_eq_mk_iff']
  exact (rankOneProjector_eq_rankOneProjector_iff (dotProduct_self_eq_zero.not.mpr hx)).mp h

/-- Over an ordered field, a line is recovered from any row of its projector whose diagonal entry
is nonzero. -/
theorem mk_projector_row (p : ℙ K (ι → K)) {r : ι} (hr : projector p r r ≠ 0)
    (hv : projector p r ≠ 0) :
    mk K (projector p r) hv = p :=
  projector_injective <| by
    rw [projector_mk]
    exact rankOneProjector_row_eq_self (projector_mem_projectorLocus p) hr

/-- The image of the projector map is exactly the projector locus. -/
theorem range_projector :
    Set.range (projector : ℙ K (ι → K) → Matrix ι ι K) = projectorLocus ι K := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr projector_mem_projectorLocus) fun A hA ↦ ?_
  obtain ⟨x, hx, rfl⟩ := exists_rankOneProjector_eq_of_mem_projectorLocus hA
  exact ⟨mk K x hx, projector_mk x hx⟩

/-- Over an ordered field the `i`-th diagonal entry of the projector of a line, `x_i² / ‖x‖²`,
vanishes exactly when the line lies outside the standard affine open `{x_i ≠ 0}`. -/
@[simp]
theorem projector_apply_self_eq_zero_iff {p : ℙ K (ι → K)} {i : ι} :
    projector p i i = 0 ↔ p ∉ affineOpen i := by
  induction p using ind with
  | h x hx => simp [rankOneProjector_apply, dotProduct_self_eq_zero.not.mpr hx]

/-- Over an ordered field the diagonal entries `x_i² / ‖x‖²` of the projector of a line are
nonnegative. -/
theorem projector_apply_self_nonneg (p : ℙ K (ι → K)) (i : ι) : 0 ≤ projector p i i := by
  induction p using ind with
  | h x hx =>
    rw [projector_mk, rankOneProjector_apply]
    exact div_nonneg (mul_self_nonneg _) (dotProduct_self_nonneg x)

/-- Over an ordered field the `i`-th diagonal entry `x_i² / ‖x‖²` of the projector of a line is
positive exactly when the line lies in the standard affine open `{x_i ≠ 0}`. -/
@[simp]
theorem projector_apply_self_pos_iff {p : ℙ K (ι → K)} {i : ι} :
    0 < projector p i i ↔ p ∈ affineOpen i := by
  rw [(projector_apply_self_nonneg p i).lt_iff_ne', Ne, projector_apply_self_eq_zero_iff, not_not]

/-- Over an ordered field the projector map sends the standard affine open `{x_i ≠ 0}` onto the
matrices of the projector locus with nonzero `i`-th diagonal entry. -/
theorem image_projector_affineOpen (i : ι) :
    projector '' affineOpen i = projectorLocus ι K ∩ {A | A i i ≠ 0} := by
  ext A
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨projector_mem_projectorLocus p, fun h ↦ projector_apply_self_eq_zero_iff.mp h hp⟩
  · rintro ⟨hA, hAi⟩
    obtain ⟨p, rfl⟩ := range_projector.symm.subset hA
    exact ⟨p, not_not.mp (mt projector_apply_self_eq_zero_iff.mpr hAi), rfl⟩

/-- **The standard affine charts in the projector model.** Over an ordered field the standard
affine chart at `i` reads the coordinates of a line off its projector `A`: the `k`-th coordinate is
the ratio `A (i.succAbove k) i / A i i` of two entries of the `i`-th column. Outside the chart
domain both sides are `0`. -/
theorem affineChart_eq_projector_div {n : ℕ} (i : Fin (n + 1)) (p : ℙ K (Fin (n + 1) → K)) :
    affineChart i p = fun k ↦ projector p (i.succAbove k) i / projector p i i := by
  induction p using ind with
  | h x hx =>
    have hs : x ⬝ᵥ x ≠ 0 := dotProduct_self_eq_zero.not.mpr hx
    funext k
    simp only [affineChart_mk, projector_mk, rankOneProjector_apply]
    rcases eq_or_ne (x i) 0 with hi | hi
    · simp [hi]
    · field_simp

/-- The projector of a real line is the outer product `x xᵀ` of some vector `x` with
`x ⬝ᵥ x = 1`. -/
theorem exists_projector_eq_vecMulVec (p : ℙ ℝ (ι → ℝ)) :
    ∃ x : ι → ℝ, x ⬝ᵥ x = 1 ∧ projector p = Matrix.vecMulVec x x := by
  induction p using Projectivization.ind with | h v hv => ?_
  have hs : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
      (Ne.symm (dotProduct_self_eq_zero.not.mpr hv))
  have hc : (√(v ⬝ᵥ v))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hs).ne'
  have h1 : ((√(v ⬝ᵥ v))⁻¹ • v) ⬝ᵥ ((√(v ⬝ᵥ v))⁻¹ • v) = 1 := by
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
    exact (Real.sq_sqrt hs.le).symm
  refine ⟨_, h1, ?_⟩
  rw [projector_mk, ← rankOneProjector_smul hc v, rankOneProjector_def, h1, inv_one, one_smul]

end Projectivization
