/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.Algebra.Quaternion.Map
public import TauCeti.Algebra.Quaternion.SqAddSqSplitting
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Determinant

/-!
# The Lubotzky–Phillips–Sarnak graphs

Let `p` be a natural number, `q` a prime, and `x, y ∈ 𝔽_q` with `x² + y² + 1 = 0`; such `x` and
`y` exist by `CharP.exists_sq_add_sq_add_one_eq_zero`. The integral quaternions of norm `p` that
are congruent to `1` or to `i + j + k` modulo `2` are reduced modulo `q` and mapped to two-by-two
matrices by the splitting `ℍ(𝔽_q) → M₂(𝔽_q)` attached to `x` and `y`. Their classes in `PGL₂(𝔽_q)`
form the connection set of the Lubotzky–Phillips–Sarnak graph, a Cayley graph of the image of
`SL₂(𝔽_q)` if `p` is a square modulo `q`, and of `PGL₂(𝔽_q)` otherwise. In the literature `p` and
`q` are distinct odd primes; the definitions here do not assume this. For even `p` there are no such
quaternions, and the graph has no edges.

## Main definitions

* `TauCeti.lpsQuaternions p`: the integral quaternions of norm `p` that are `≡ 1` or `≡ i + j + k`
  modulo `2`.
* `TauCeti.quaternionSplitting x y`: the splitting, on integral quaternions.
* `TauCeti.quaternionSplittingPGL x y`: the class of the splitting in `PGL₂`.
* `TauCeti.lpsSet p q x y`: the connection set in `PGL₂(𝔽_q)`.
* `TauCeti.lpsGroup p q`: the vertex group.
* `TauCeti.lpsGraph p q x y`: the Lubotzky–Phillips–Sarnak graph.

## Main results

* `TauCeti.quaternionSplitting_mul`, `TauCeti.det_quaternionSplitting`: for `x² + y² + 1 = 0` the
  splitting is multiplicative and its determinant is the norm.
* `TauCeti.inv_lpsSet`: the connection set is closed under inversion.
* `TauCeti.lpsSet_subset_lpsGroup`: the connection set lies in the vertex group.
* `TauCeti.lpsGraph_adj`: adjacency in the graph.

## References

* G. Davidoff, P. Sarnak and A. Valette, *Elementary Number Theory, Group Theory, and Ramanujan
  Graphs*, London Mathematical Society Student Texts 55, Cambridge University Press, 2003,
  §2.5, p. 58, §2.6, pp. 67–68, and §4.2, p. 113.

The definitions are adapted from `ASGT/ExpanderGraphs/Constructions.lean` of B. Braams,
`lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>).
-/

public section

open Matrix SimpleGraph
open scoped MatrixGroups Quaternion Pointwise

namespace TauCeti

/-! ### The quaternions of norm `p` -/

/-- The integral quaternions of norm `p` that are congruent to `1` or to `i + j + k` modulo `2`:
either the real part is odd and the other coordinates are even, or the real part is even and the
other coordinates are odd. -/
def lpsQuaternions (p : ℕ) : Set ℍ[ℤ] :=
  {α | Quaternion.normSq α = p ∧
    ((Odd α.re ∧ Even α.imI ∧ Even α.imJ ∧ Even α.imK) ∨
      (Even α.re ∧ Odd α.imI ∧ Odd α.imJ ∧ Odd α.imK))}

/-- Membership in `lpsQuaternions p`. -/
theorem mem_lpsQuaternions {p : ℕ} {α : ℍ[ℤ]} :
    α ∈ lpsQuaternions p ↔ Quaternion.normSq α = p ∧
      ((Odd α.re ∧ Even α.imI ∧ Even α.imJ ∧ Even α.imK) ∨
        (Even α.re ∧ Odd α.imI ∧ Odd α.imJ ∧ Odd α.imK)) :=
  Iff.rfl

/-- `lpsQuaternions p` is closed under conjugation. -/
@[simp]
theorem star_mem_lpsQuaternions_iff {p : ℕ} {α : ℍ[ℤ]} :
    star α ∈ lpsQuaternions p ↔ α ∈ lpsQuaternions p := by
  simp [mem_lpsQuaternions]

/-- `lpsQuaternions p` is closed under negation. -/
@[simp]
theorem neg_mem_lpsQuaternions_iff {p : ℕ} {α : ℍ[ℤ]} :
    -α ∈ lpsQuaternions p ↔ α ∈ lpsQuaternions p := by
  simp [mem_lpsQuaternions]

/-! ### The splitting -/

section Splitting

variable {R : Type*} [CommRing R] {x y : R}

/-- The matrix over a commutative ring `R` attached to `x, y ∈ R` and an integral quaternion. If
`x² + y² + 1 = 0`, it is the image of the reduction of the quaternion under the representation
`ℍ[R] →ₐ[R] M₂(R)` of `Quaternion.sqAddSqToMatrix`; see
`TauCeti.quaternionSplitting_eq_sqAddSqToMatrix`. -/
def quaternionSplitting (x y : R) (α : ℍ[ℤ]) : Matrix (Fin 2) (Fin 2) R :=
  !![α.re + α.imI * x + α.imK * y, -(α.imI * y) + α.imJ + α.imK * x;
    -(α.imI * y) - α.imJ + α.imK * x, α.re - α.imI * x - α.imK * y]

/-- The entries of `quaternionSplitting x y α`. -/
theorem quaternionSplitting_def (x y : R) (α : ℍ[ℤ]) :
    quaternionSplitting x y α =
      !![α.re + α.imI * x + α.imK * y, -(α.imI * y) + α.imJ + α.imK * x;
        -(α.imI * y) - α.imJ + α.imK * x, α.re - α.imI * x - α.imK * y] :=
  (rfl)

/-- For `x² + y² + 1 = 0`, the splitting is reduction to `ℍ[R]` followed by the representation
`Quaternion.sqAddSqToMatrix`. -/
theorem quaternionSplitting_eq_sqAddSqToMatrix (h : x ^ 2 + y ^ 2 + 1 = 0) (α : ℍ[ℤ]) :
    quaternionSplitting x y α =
      Quaternion.sqAddSqToMatrix h (Quaternion.map (Int.castRingHom R) α) := by
  simp [quaternionSplitting_def, Quaternion.sqAddSqToMatrix_apply]

/-- The splitting takes `1` to `1`. -/
@[simp]
theorem quaternionSplitting_one (x y : R) : quaternionSplitting x y 1 = 1 := by
  simp [quaternionSplitting_def, one_fin_two]

/-- The splitting commutes with negation. -/
@[simp]
theorem quaternionSplitting_neg (x y : R) (α : ℍ[ℤ]) :
    quaternionSplitting x y (-α) = -quaternionSplitting x y α := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionSplitting_def] <;> ring

/-- The splitting takes conjugation to the adjugate. -/
@[simp]
theorem quaternionSplitting_star (x y : R) (α : ℍ[ℤ]) :
    quaternionSplitting x y (star α) = (quaternionSplitting x y α).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionSplitting_def] <;> ring

/-- For `x² + y² + 1 = 0` the splitting is multiplicative. -/
theorem quaternionSplitting_mul (h : x ^ 2 + y ^ 2 + 1 = 0) (α β : ℍ[ℤ]) :
    quaternionSplitting x y (α * β) = quaternionSplitting x y α * quaternionSplitting x y β := by
  simp only [quaternionSplitting_eq_sqAddSqToMatrix h, map_mul]

/-- For `x² + y² + 1 = 0` the determinant of the splitting is the norm. -/
theorem det_quaternionSplitting (h : x ^ 2 + y ^ 2 + 1 = 0) (α : ℍ[ℤ]) :
    (quaternionSplitting x y α).det = (Quaternion.normSq α : ℤ) := by
  rw [quaternionSplitting_eq_sqAddSqToMatrix h, Quaternion.det_sqAddSqToMatrix]
  simp [Quaternion.normSq_def']

end Splitting

/-! ### The class in `PGL₂` -/

section PGL

variable {K : Type*} [Field K] [DecidableEq K] {x y : K} {α : ℍ[ℤ]}

/-- The class in `PGL₂(K)` of the matrix `quaternionSplitting x y α`, with the junk value `1` if
the determinant of this matrix is `0`. -/
def quaternionSplittingPGL (x y : K) (α : ℍ[ℤ]) : PGL(2, K) :=
  if h : (quaternionSplitting x y α).det ≠ 0 then
    ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero _ h) else 1

/-- A matrix of nonzero determinant represents its class. -/
theorem quaternionSplittingPGL_of_det_ne_zero
    (h : (quaternionSplitting x y α).det ≠ 0) :
    quaternionSplittingPGL x y α =
      ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero _ h) :=
  dite_eq_left h

/-- The class has the junk value `1` when the determinant is `0`. -/
theorem quaternionSplittingPGL_of_det_eq_zero
    (h : (quaternionSplitting x y α).det = 0) : quaternionSplittingPGL x y α = 1 :=
  dite_eq_right (not_not.2 h)

/-- The splitting of `1` represents the identity class. -/
@[simp]
theorem quaternionSplittingPGL_one (x y : K) : quaternionSplittingPGL x y 1 = 1 := by
  have h : (quaternionSplitting x y 1).det ≠ 0 := by simp
  have hGL : GeneralLinearGroup.mkOfDetNeZero _ h = 1 := Units.ext (by simp)
  rw [quaternionSplittingPGL_of_det_ne_zero h, hGL, map_one]

/-- Opposite quaternions have the same class. -/
@[simp]
theorem quaternionSplittingPGL_neg (x y : K) (α : ℍ[ℤ]) :
    quaternionSplittingPGL x y (-α) = quaternionSplittingPGL x y α := by
  have hdet : (quaternionSplitting x y (-α)).det = (quaternionSplitting x y α).det := by
    simp [det_neg]
  by_cases h : (quaternionSplitting x y α).det = 0
  · rw [quaternionSplittingPGL_of_det_eq_zero h, quaternionSplittingPGL_of_det_eq_zero (hdet ▸ h)]
  · rw [quaternionSplittingPGL_of_det_ne_zero h,
      quaternionSplittingPGL_of_det_ne_zero (hdet ▸ h), ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨-1, Units.ext ?_⟩
    simp [scalar_apply, ← smul_one_eq_diagonal]

/-- Conjugate quaternions have inverse classes. -/
@[simp]
theorem quaternionSplittingPGL_star (x y : K) (α : ℍ[ℤ]) :
    quaternionSplittingPGL x y (star α) = (quaternionSplittingPGL x y α)⁻¹ := by
  have hdet : (quaternionSplitting x y (star α)).det = (quaternionSplitting x y α).det := by
    simp [det_adjugate]
  by_cases h : (quaternionSplitting x y α).det = 0
  · rw [quaternionSplittingPGL_of_det_eq_zero h, quaternionSplittingPGL_of_det_eq_zero (hdet ▸ h),
      inv_one]
  · rw [quaternionSplittingPGL_of_det_ne_zero h,
      quaternionSplittingPGL_of_det_ne_zero (hdet ▸ h), ← mul_eq_one_iff_eq_inv, ← map_mul]
    -- The product of the adjugate of a matrix with the matrix is a scalar matrix.
    convert ProjGenLinGroup.mk_scalar (n := Fin 2) (Units.mk0 _ h)
    refine Units.ext ?_
    simp [adjugate_mul, smul_one_eq_diagonal]

/-- For `x² + y² + 1 = 0`, taking classes is multiplicative on the quaternions whose norm is
nonzero in `K`. -/
theorem quaternionSplittingPGL_mul (h : x ^ 2 + y ^ 2 + 1 = 0) {β : ℍ[ℤ]}
    (hα : ((Quaternion.normSq α : ℤ) : K) ≠ 0) (hβ : ((Quaternion.normSq β : ℤ) : K) ≠ 0) :
    quaternionSplittingPGL x y (α * β) =
      quaternionSplittingPGL x y α * quaternionSplittingPGL x y β := by
  rw [← det_quaternionSplitting h] at hα hβ
  have hαβ : (quaternionSplitting x y (α * β)).det ≠ 0 := by
    rw [quaternionSplitting_mul h, det_mul]
    exact mul_ne_zero hα hβ
  rw [quaternionSplittingPGL_of_det_ne_zero hα, quaternionSplittingPGL_of_det_ne_zero hβ,
    quaternionSplittingPGL_of_det_ne_zero hαβ, ← map_mul]
  exact congrArg _ (Units.ext (by simp [quaternionSplitting_mul h]))

end PGL

/-! ### The graph -/

section Graph

variable (p q : ℕ)

/-- The vertex group of the Lubotzky–Phillips–Sarnak graph: the image of `SL₂(ℤ/q)` in `PGL₂(ℤ/q)`
if `p` is a square modulo `q`, and `PGL₂(ℤ/q)` otherwise. -/
noncomputable def lpsGroup : Subgroup PGL(2, ZMod q) :=
  open scoped Classical in
  if IsSquare (p : ZMod q) then (SpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod q)).range else ⊤

variable {p q}

/-- If `p` is a square modulo `q`, the vertex group is the image of `SL₂(ℤ/q)`. -/
theorem lpsGroup_of_isSquare (h : IsSquare (p : ZMod q)) :
    lpsGroup p q = (SpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod q)).range :=
  ite_eq_left h

/-- If `p` is not a square modulo `q`, the vertex group is `PGL₂(ℤ/q)`. -/
theorem lpsGroup_of_not_isSquare (h : ¬IsSquare (p : ZMod q)) : lpsGroup p q = ⊤ :=
  ite_eq_right h

variable [Fact q.Prime]

variable (p q) in
/-- The connection set of the Lubotzky–Phillips–Sarnak graph: the classes in `PGL₂(𝔽_q)` of the
quaternions in `lpsQuaternions p`, as given by `quaternionSplittingPGL x y`. A quaternion whose
matrix is singular, as happens for `x² + y² + 1 = 0` when `q` divides `p`, contributes the
identity. -/
def lpsSet (x y : ZMod q) : Set PGL(2, ZMod q) :=
  quaternionSplittingPGL x y '' lpsQuaternions p

variable {x y : ZMod q}

/-- Membership in the connection set. -/
theorem mem_lpsSet {g : PGL(2, ZMod q)} :
    g ∈ lpsSet p q x y ↔ ∃ α ∈ lpsQuaternions p, quaternionSplittingPGL x y α = g :=
  Iff.rfl

variable (p x y) in
/-- The connection set is closed under inversion. -/
@[simp]
theorem inv_lpsSet : (lpsSet p q x y)⁻¹ = lpsSet p q x y := by
  have h : ∀ g ∈ lpsSet p q x y, g⁻¹ ∈ lpsSet p q x y := by
    -- The conjugate of a quaternion has the inverse class.
    rintro _ ⟨α, hα, rfl⟩
    exact ⟨star α, star_mem_lpsQuaternions_iff.2 hα, quaternionSplittingPGL_star x y α⟩
  exact Set.Subset.antisymm (fun g hg ↦ inv_inv g ▸ h _ hg) h

/-- For `x² + y² + 1 = 0` the connection set lies in the vertex group. -/
theorem lpsSet_subset_lpsGroup (hxy : x ^ 2 + y ^ 2 + 1 = 0) :
    lpsSet p q x y ⊆ lpsGroup p q := by
  -- If `p` is a square modulo `q`, the matrices of the quaternions have the square `p` as
  -- determinant, so their classes come from `SL₂`.
  rintro _ ⟨α, hα, rfl⟩
  by_cases hp : IsSquare (p : ZMod q)
  · by_cases h : (quaternionSplitting x y α).det = 0
    · rw [quaternionSplittingPGL_of_det_eq_zero h]
      exact one_mem _
    · have hdet : (quaternionSplitting x y α).det = p := by
        rw [det_quaternionSplitting hxy, (mem_lpsQuaternions.1 hα).1, Int.cast_natCast]
      obtain ⟨r, hr⟩ := hp
      have hr0 : r ≠ 0 := by
        rintro rfl
        simp [hdet, hr] at h
      rw [lpsGroup_of_isSquare ⟨r, hr⟩, quaternionSplittingPGL_of_det_ne_zero h, SetLike.mem_coe,
        ProjGenLinGroup.mk_mem_range_toPGL_iff]
      exact ⟨Units.mk0 r hr0, Units.ext (by simp [hdet, hr, sq])⟩
  · simp [lpsGroup_of_not_isSquare hp]

variable (p q) in
/-- The Lubotzky–Phillips–Sarnak graph `X^{p,q}`: the Cayley graph of the vertex group
`lpsGroup p q` with respect to the connection set `lpsSet p q x y`. -/
noncomputable def lpsGraph (x y : ZMod q) : SimpleGraph (lpsGroup p q) :=
  mulCayley (((↑) : lpsGroup p q → PGL(2, ZMod q)) ⁻¹' lpsSet p q x y)

/-- The definition of `lpsGraph` as a Cayley graph. -/
theorem lpsGraph_def (x y : ZMod q) :
    lpsGraph p q x y = mulCayley (((↑) : lpsGroup p q → PGL(2, ZMod q)) ⁻¹' lpsSet p q x y) :=
  (rfl)

/-- Two distinct vertices `g` and `h` of the Lubotzky–Phillips–Sarnak graph are adjacent exactly
when `g⁻¹ h` lies in the connection set. -/
theorem lpsGraph_adj {g h : lpsGroup p q} :
    (lpsGraph p q x y).Adj g h ↔ g ≠ h ∧ (g : PGL(2, ZMod q))⁻¹ * h ∈ lpsSet p q x y := by
  have hinv : (h : PGL(2, ZMod q))⁻¹ * g ∈ lpsSet p q x y ↔
      (g : PGL(2, ZMod q))⁻¹ * h ∈ lpsSet p q x y := by
    rw [← Set.inv_mem_inv, inv_lpsSet, _root_.mul_inv_rev, inv_inv]
  simp [lpsGraph_def, mulCayley_adj, hinv]

end Graph

end TauCeti
