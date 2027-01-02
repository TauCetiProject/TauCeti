/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Real
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.QuadraticForm.LightCone

/-!
# Lorentzian bilinear forms

A real bilinear form `b` is *Lorentzian* when it is symmetric, nondegenerate and of negative
index one, that is, of signature `(n, 1)` with the convention `(−, +, …, +)`. These are the
scalar products of the tangent spaces of a Lorentzian manifold, the setting of general relativity
and of causality theory. A vector `v` with `b v v < 0` is called timelike.

The definition reads the negative index off Mathlib's `sigNeg`, which is `0` on an
infinite-dimensional space, so a Lorentzian form lives on a finite-dimensional space. This file
proves three characterizations of Lorentzian forms on a finite-dimensional space:

* by a normal form: some basis `e₀, …, eₙ` has Gram matrix `η = diag(−1, 1, …, 1)`, which is
  Sylvester's law of inertia for this signature;
* by a timelike vector: `b` is symmetric and positive definite on the `b`-orthogonal complement of
  some vector `v` with `b v v < 0`; for a Lorentzian form this then holds for every such `v`;
* by the Gram determinant: a symmetric `b` is Lorentzian exactly when the determinant of its Gram
  matrix in some (equivalently, any) basis is negative and `b` is negative definite on no
  two-dimensional subspace. In dimension one the second condition is empty. It cannot be dropped
  in general: `diag(−1, −1, −1)` has negative determinant.

## Main definitions

* `LinearMap.BilinForm.IsLorentzian`: a symmetric nondegenerate real bilinear form of negative
  index one.

## Main results

* `LinearMap.BilinForm.IsLorentzian.finiteDimensional`: a Lorentzian form lives on a
  finite-dimensional space.
* `LinearMap.BilinForm.IsLorentzian.sigPos_add_one`: its positive index is the dimension minus one.
* `LinearMap.BilinForm.IsLorentzian.apply_self_pos_of_apply_eq_zero`: a Lorentzian form is
  positive definite on the orthogonal complement of any timelike vector.
* `LinearMap.BilinForm.IsLorentzian.exists_mem_ne_zero_and_apply_self_nonneg`: a Lorentzian form is
  not negative definite on any subspace of dimension at least two.
* `LinearMap.BilinForm.IsometryEquiv.isLorentzian_iff`: invariance under isometric equivalence.
* `LinearMap.BilinForm.isLorentzian_iff_exists_basis_toMatrix_eq_diagonal`: the normal form.
* `LinearMap.BilinForm.isLorentzian_iff_exists_apply_self_neg`: the timelike-vector criterion.
* `LinearMap.BilinForm.isLorentzian_iff_det_toMatrix_neg`: the determinant criterion, and
  `LinearMap.BilinForm.isLorentzian_iff_det_toMatrix_neg_of_finrank_eq_one` in dimension one.
* `LinearMap.BilinForm.isLorentzian_neg_mul`: the form `-st` on `ℝ`, the metric of the time line,
  is Lorentzian.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 5.
* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019), §1.3.
-/

public section

open Module QuadraticMap

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {b : LinearMap.BilinForm ℝ V}

/-- A real bilinear form is *Lorentzian* when it is symmetric, nondegenerate and its negative index
of inertia is one: it has signature `(n, 1)`. Since `sigNeg` vanishes on infinite-dimensional
spaces, a Lorentzian form lives on a finite-dimensional space
(`LinearMap.BilinForm.IsLorentzian.finiteDimensional`). -/
structure IsLorentzian (b : LinearMap.BilinForm ℝ V) : Prop where
  /-- A Lorentzian form is symmetric. -/
  isSymm : b.IsSymm
  /-- A Lorentzian form is nondegenerate. -/
  nondegenerate : b.Nondegenerate
  /-- A Lorentzian form has negative index of inertia one. -/
  sigNeg_eq_one : sigNeg b.toQuadraticMap = 1

/-- The defining conditions of a Lorentzian form, as a conjunction. -/
theorem isLorentzian_iff :
    b.IsLorentzian ↔ b.IsSymm ∧ b.Nondegenerate ∧ sigNeg b.toQuadraticMap = 1 :=
  ⟨fun h ↦ ⟨h.isSymm, h.nondegenerate, h.sigNeg_eq_one⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

namespace IsLorentzian

/-- A Lorentzian form lives on a finite-dimensional space: on an infinite-dimensional space the
negative index is `0`. -/
theorem finiteDimensional (hb : b.IsLorentzian) : FiniteDimensional ℝ V := by
  by_contra h
  have h1 := hb.sigNeg_eq_one
  rw [QuadraticForm.sigNeg_eq_zero_of_not_finite _ h] at h1
  exact zero_ne_one h1

/-- The quadratic form of a Lorentzian form is nondegenerate. -/
theorem nondegenerate_toQuadraticMap (hb : b.IsLorentzian) : b.toQuadraticMap.Nondegenerate :=
  hb.nondegenerate.toQuadraticMap (isSymm_iff_flip.mp hb.isSymm)

/-- The positive index of a Lorentzian form is one less than the dimension: its signature is
`(n, 1)` on a space of dimension `n + 1`. -/
theorem sigPos_add_one (hb : b.IsLorentzian) : sigPos b.toQuadraticMap + 1 = finrank ℝ V := by
  rw [← hb.sigNeg_eq_one]
  exact QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hb.nondegenerate_toQuadraticMap

/-- A Lorentzian form lives on a nonzero space. -/
theorem finrank_pos (hb : b.IsLorentzian) : 0 < finrank ℝ V := by
  rw [← hb.sigPos_add_one]
  exact Nat.succ_pos _

/-- A Lorentzian form has a timelike vector. -/
theorem exists_apply_self_neg (hb : b.IsLorentzian) : ∃ v, b v v < 0 := by
  have := hb.finiteDimensional
  by_contra! h
  have h0 := (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero b.toQuadraticMap).mp h
  rw [hb.sigNeg_eq_one] at h0
  exact one_ne_zero h0

/-- **The orthogonal complement of a timelike vector is spacelike.** A Lorentzian form is positive
definite on the orthogonal complement of any vector `v` with `b v v < 0`. -/
theorem apply_self_pos_of_apply_eq_zero (hb : b.IsLorentzian) {v w : V} (hv : b v v < 0)
    (hvw : b v w = 0) (hw : w ≠ 0) : 0 < b w w := by
  have := hb.finiteDimensional
  by_contra! hww
  -- The light-cone lemma for `-b`, whose positive index is one, at the vector `v`.
  refine hw (QuadraticForm.eq_zero_of_polar_eq_zero_of_nonneg (Q := -b.toQuadraticMap) ?_ ?_
    (y := v) (by simpa using hv) ?_ (by simpa using hww))
  · exact (QuadraticMap.nondegenerate_neg _).mpr hb.nondegenerate_toQuadraticMap
  · rw [sigPos_neg, hb.sigNeg_eq_one]
  · simp only [QuadraticMap.polar, _root_.neg_apply, BilinMap.toQuadraticMap_apply, map_add,
      LinearMap.add_apply, hb.isSymm.eq w v, hvw]
    ring

/-- A Lorentzian form is positive semidefinite on the orthogonal complement of a vector `v` with
`b v v < 0`. -/
theorem apply_self_nonneg_of_apply_eq_zero (hb : b.IsLorentzian) {v w : V} (hv : b v v < 0)
    (hvw : b v w = 0) : 0 ≤ b w w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · exact (hb.apply_self_pos_of_apply_eq_zero hv hvw hw).le

/-- For a Lorentzian form, the only vector `w` orthogonal to a vector `v` with `b v v < 0` and
satisfying `b w w ≤ 0` is zero. -/
theorem eq_zero_of_apply_eq_zero_of_apply_self_nonpos (hb : b.IsLorentzian) {v w : V}
    (hv : b v v < 0) (hvw : b v w = 0) (hw : b w w ≤ 0) : w = 0 := by
  by_contra hw0
  exact (hb.apply_self_pos_of_apply_eq_zero hv hvw hw0).not_ge hw

/-- A Lorentzian form is negative definite on no subspace of dimension at least two: such a
subspace contains a nonzero vector `w` with `b w w ≥ 0`. -/
theorem exists_mem_ne_zero_and_apply_self_nonneg (hb : b.IsLorentzian) {W : Submodule ℝ V}
    (hW : 2 ≤ finrank ℝ W) : ∃ w ∈ W, w ≠ 0 ∧ 0 ≤ b w w := by
  have := hb.finiteDimensional
  by_contra! h
  have hle := le_sigNeg_of_negDef (Q := b.toQuadraticMap) (V := W) fun w hw ↦ by
    simpa using h w w.property (by simpa using hw)
  rw [hb.sigNeg_eq_one] at hle
  omega

end IsLorentzian

/-- Isometric bilinear forms are Lorentzian together. -/
theorem IsometryEquiv.isLorentzian_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    {c : LinearMap.BilinForm ℝ W} (f : b.IsometryEquiv c) : c.IsLorentzian ↔ b.IsLorentzian := by
  have hc : congr f.toLinearEquiv b = c := ext fun v w ↦ by simp [← f.map_app]
  rw [LinearMap.BilinForm.isLorentzian_iff, LinearMap.BilinForm.isLorentzian_iff, f.isSymm_iff,
    (Equivalent.toQuadraticMap ⟨f⟩).sigNeg_eq, ← hc, nondegenerate_congr_iff]

/-- **Normal form of a Lorentzian form.** A real bilinear form is Lorentzian exactly when some
basis `e₀, …, eₙ` has Gram matrix `η = diag(−1, 1, …, 1)`, that is, `b (e i) (e j) = η i j`. -/
theorem isLorentzian_iff_exists_basis_toMatrix_eq_diagonal :
    b.IsLorentzian ↔ ∃ (n : ℕ) (e : Basis (Fin (n + 1)) ℝ V),
      b.toMatrix e = Matrix.diagonal (Fin.cons (-1) fun _ ↦ 1) := by
  constructor
  · intro hb
    have := hb.finiteDimensional
    obtain ⟨e, he⟩ := exists_basis_toMatrix_eq_diagonal_ite_lt_sigNeg hb.isSymm hb.nondegenerate
    let σ := finCongr hb.sigPos_add_one.symm
    refine ⟨_, e.reindex σ, ?_⟩
    rw [toMatrix_reindex, he, hb.sigNeg_eq_one]
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [σ, Matrix.diagonal_apply, Fin.ext_iff]
  · rintro ⟨n, e, he⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← isSymm_toMatrix_iff_isSymm e, he]
      exact Matrix.isSymm_diagonal _
    · rw [nondegenerate_iff_det_ne_zero e, he, Matrix.det_diagonal, Fin.prod_univ_succ]
      simp
    · rw [← sigNeg_toMatrix e, he, Matrix.toQuadraticForm'_diagonal,
        QuadraticForm.sigNeg_weightedSumSquares]
      refine Set.ncard_eq_one.mpr ⟨0, ?_⟩
      ext i
      cases i using Fin.cases <;> simp [Fin.succ_ne_zero]

/-- **Timelike-vector criterion.** On a finite-dimensional space, a real bilinear form is
Lorentzian exactly when it is symmetric and positive definite on the orthogonal complement of some
vector `v` with `b v v < 0`. By `LinearMap.BilinForm.IsLorentzian.apply_self_pos_of_apply_eq_zero`,
the positivity then holds on the orthogonal complement of every such `v`. -/
theorem isLorentzian_iff_exists_apply_self_neg [FiniteDimensional ℝ V] :
    b.IsLorentzian ↔ b.IsSymm ∧ ∃ v, b v v < 0 ∧ ∀ w, b v w = 0 → w ≠ 0 → 0 < b w w := by
  refine ⟨fun hb ↦ ⟨hb.isSymm, ?_⟩, ?_⟩
  · obtain ⟨v, hv⟩ := hb.exists_apply_self_neg
    exact ⟨v, hv, fun w ↦ hb.apply_self_pos_of_apply_eq_zero hv⟩
  rintro ⟨hsymm, v, hv, hpos⟩
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  refine ⟨hsymm, ?_, ?_⟩
  · -- A vector in the kernel is orthogonal to `v` and isotropic, hence zero.
    refine (hsymm.isRefl.nondegenerate_iff_separatingLeft).mpr fun x hx ↦ ?_
    by_contra hx0
    have hxx := hpos x (by rw [hsymm.eq]; exact hx v) hx0
    rw [hx x] at hxx
    exact lt_irrefl _ hxx
  · -- `b` is negative definite on the line `ℝ v` and positive semidefinite on its complement.
    rw [QuadraticForm.sigNeg_eq_finrank_of_codisjoint_of_negDef _
      (isCompl_span_singleton_orthogonal (B := b) hv.ne).codisjoint,
      finrank_span_singleton hv0]
    · rintro ⟨x, hx⟩ hx0
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have hc : c ≠ 0 := by
        rintro rfl
        simp at hx0
      simp only [QuadraticMap.restrict_apply, _root_.neg_apply, BilinMap.toQuadraticMap_apply,
        map_smul, LinearMap.smul_apply, smul_eq_mul]
      nlinarith [mul_self_pos.mpr hc]
    · intro x hx
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      · exact (hpos x ((mem_orthogonal_iff.mp hx) v (Submodule.mem_span_singleton_self v)) hx0).le

/-- **Determinant criterion.** A symmetric real bilinear form is Lorentzian exactly when the
determinant of its Gram matrix in a basis `e` is negative and the form is negative definite on no
two-dimensional subspace. In dimension one the second condition is empty. -/
theorem isLorentzian_iff_det_toMatrix_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℝ V) (hsymm : b.IsSymm) :
    b.IsLorentzian ↔ (b.toMatrix e).det < 0 ∧
      ∀ W : Submodule ℝ V, finrank ℝ W = 2 → ∃ w ∈ W, w ≠ 0 ∧ 0 ≤ b w w := by
  have := e.finiteDimensional_of_finite
  constructor
  · intro hb
    refine ⟨?_, fun W hW ↦ hb.exists_mem_ne_zero_and_apply_self_nonneg hW.ge⟩
    have h := sign_det_toMatrix_eq_neg_one_pow_sigNeg e hsymm hb.nondegenerate
    rwa [hb.sigNeg_eq_one, pow_one, sign_eq_neg_one_iff] at h
  rintro ⟨hdet, hW⟩
  have hnd : b.Nondegenerate := (nondegenerate_iff_det_ne_zero e).mpr hdet.ne
  refine ⟨hsymm, hnd, le_antisymm ?_ ?_⟩
  · -- A negative-definite subspace of dimension `sigNeg ≥ 2` contains a negative-definite plane.
    by_contra! h2
    obtain ⟨U, hU, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef b.toQuadraticMap
    obtain ⟨W, hWU, hW2⟩ := Submodule.exists_le_rank_eq (M := U) (k := 2) (by
      rw [← finrank_eq_rank, hU]
      exact_mod_cast h2)
    obtain ⟨w, hwW, hw0, hw⟩ := hW W (finrank_eq_of_rank_eq hW2)
    have hneg' := hneg ⟨w, hWU hwW⟩ (by simpa using hw0)
    simp only [QuadraticMap.restrict_apply, _root_.neg_apply,
      BilinMap.toQuadraticMap_apply] at hneg'
    linarith
  · -- The determinant has sign `(-1) ^ sigNeg`, so the negative index is odd.
    have h := sign_det_toMatrix_eq_neg_one_pow_sigNeg e hsymm hnd
    rw [sign_neg hdet] at h
    rcases Nat.even_or_odd (sigNeg b.toQuadraticMap) with he | ho
    · rw [he.neg_one_pow] at h
      exact absurd h (by decide)
    · exact ho.pos

/-- **Determinant criterion in dimension one.** On a one-dimensional space, a real bilinear form is
Lorentzian exactly when the determinant of its Gram matrix in a basis `e` is negative. Symmetry is
automatic in dimension one (`LinearMap.BilinForm.isSymm_of_finrank_eq_one`). -/
theorem isLorentzian_iff_det_toMatrix_neg_of_finrank_eq_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : Basis ι ℝ V) (h : finrank ℝ V = 1) :
    b.IsLorentzian ↔ (b.toMatrix e).det < 0 := by
  have hsymm := isSymm_of_finrank_eq_one b h
  have := e.finiteDimensional_of_finite
  rw [isLorentzian_iff_det_toMatrix_neg e hsymm, and_iff_left_iff_imp]
  -- There is no two-dimensional subspace.
  intro _ W hW
  have := W.finrank_le
  omega

/-- **The time line is Lorentzian.** The form `-st` on `ℝ`, the metric `-dt²` of the time line, is
Lorentzian: `1` is timelike and its orthogonal complement is zero. -/
theorem isLorentzian_neg_mul : IsLorentzian (-LinearMap.mul ℝ ℝ : LinearMap.BilinForm ℝ ℝ) :=
  isLorentzian_iff_exists_apply_self_neg.mpr
    ⟨⟨fun s t ↦ by simp [mul_comm]⟩, 1, by simp, fun w hw hw0 ↦ absurd (by simpa using hw) hw0⟩

end LinearMap.BilinForm
