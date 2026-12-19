/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Degree components of rectangular matrices

For coordinate modules graded by integers, the component of a matrix of degree `d` is the
matrix obtained by keeping just the entries that shift degree by `d`. If two submodules
are stable under projection onto the individual grades, each degree component of a matrix
carrying one to the other also carries one to the other. The submodules can be over a smaller
coefficient ring than the matrix entries, as in applications to integral lattices.

Taking degree components is multiplicative on matrices whose entries vanish below the degrees
taken (`Matrix.degreeComponent_mul`). It commutes with the conjugate transpose, which negates
and exchanges the source and target degree functions and keeps the component degree `d`
(`Matrix.degreeComponent_conjTranspose`). In particular, when an invertible
`G` and its inverse vanish on the entries of positive, respectively negative, total weight, the
part of `G⁻¹` between opposite weights inverts that of `G`
(`Matrix.degreeComponent_nonsing_inv_mul_degreeComponent`).

A degree component commutes with the grade projections, carrying the part of a vector in source
grade `p` to the part of its image in target grade `p + d`
(`Matrix.degreeComponent_mulVec_indicator`), and with zero-preserving maps applied to the entries
(`Matrix.degreeComponent_map`).

## Attribution

The degree-component preservation argument follows `New.Grading.mulVec_mem_of_homogeneous`
in `New/UpperBound/Seesaw/Frequency.lean` of [lsernau/grh-lean][short-proof].

`Matrix.degreeComponent_one`, `Matrix.degreeComponent_mul` and
`Matrix.degreeComponent_conjTranspose` are adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `grh/src/Lib/Weil/Periods/GradedLattice.lean`,
declarations `New.degreeZeroPart_one`, `New.degreeZeroPart_mul`,
`New.degreeZeroPart_conjTranspose`.

`Matrix.degreeComponent_mulVec_indicator` is adapted from leanprover-community/riemann-hypothesis
(at commit bc0e48a9c6, Apache 2.0, descending from grh-lean), file
`src/Lib/Weil/Periods/GradedLattice.lean`, declaration
`New.Grading.degreeZeroPart_mulVec_gradeProj`.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/Frequency.lean
-/

public section

namespace Matrix

open Set

variable {ι κ A : Type*}

/-- Keep the entries of `M` taking source degree `p` to target degree `p + d`. -/
def degreeComponent [Zero A] (M : Matrix κ ι A) (src : ι → ℤ) (dst : κ → ℤ) (d : ℤ) :
    Matrix κ ι A :=
  of fun i j ↦ if dst i = src j + d then M i j else 0

/-- Entry formula for the degree component. -/
@[simp] theorem degreeComponent_apply [Zero A] (M : Matrix κ ι A) (src : ι → ℤ)
    (dst : κ → ℤ) (d : ℤ) (i : κ) (j : ι) :
    M.degreeComponent src dst d i j = if dst i = src j + d then M i j else 0 := (rfl)

/-- Every degree component of the zero matrix is zero. -/
@[simp] theorem degreeComponent_zero [Zero A] (src : ι → ℤ) (dst : κ → ℤ) (d : ℤ) :
    (0 : Matrix κ ι A).degreeComponent src dst d = 0 := by
  ext i j
  simp

/-- Taking a degree component commutes with matrix addition. -/
@[simp] theorem degreeComponent_add [AddZeroClass A] (M N : Matrix κ ι A) (src : ι → ℤ)
    (dst : κ → ℤ) (d : ℤ) :
    (M + N).degreeComponent src dst d = M.degreeComponent src dst d +
      N.degreeComponent src dst d := by
  ext i j
  by_cases h : dst i = src j + d <;> simp [h]

/-- Taking a degree component commutes with scalar multiplication. -/
@[simp] theorem degreeComponent_smul {R : Type*} [Zero A] [SMulZeroClass R A] (r : R)
    (M : Matrix κ ι A) (src : ι → ℤ) (dst : κ → ℤ) (d : ℤ) :
    (r • M).degreeComponent src dst d = r • M.degreeComponent src dst d := by
  ext i j
  by_cases h : dst i = src j + d <;> simp [h]

/-- Taking a degree component commutes with applying a zero-preserving map to the entries. -/
@[simp] theorem degreeComponent_map [Zero A] {B F : Type*} [Zero B] [FunLike F A B]
    [ZeroHomClass F A B] (f : F) (M : Matrix κ ι A) (src : ι → ℤ) (dst : κ → ℤ) (d : ℤ) :
    (M.map f).degreeComponent src dst d = (M.degreeComponent src dst d).map f := by
  ext i j
  by_cases h : dst i = src j + d <;> simp [h]

/-- Taking the same degree component twice leaves it unchanged. -/
@[simp] theorem degreeComponent_degreeComponent [Zero A] (M : Matrix κ ι A) (src : ι → ℤ)
    (dst : κ → ℤ) (d : ℤ) :
    (M.degreeComponent src dst d).degreeComponent src dst d = M.degreeComponent src dst d := by
  ext i j
  by_cases h : dst i = src j + d <;> simp [h]

/-- The degree component is determined by the entries in that degree and is zero elsewhere. -/
theorem degreeComponent_eq_iff [Zero A] {M B : Matrix κ ι A} {src : ι → ℤ} {dst : κ → ℤ}
    {d : ℤ} : M.degreeComponent src dst d = B ↔
    (∀ i j, dst i = src j + d → M i j = B i j) ∧
      (∀ i j, dst i ≠ src j + d → B i j = 0) := by
  constructor
  · intro h
    exact ⟨fun i j hij ↦ by simpa [hij] using congrArg (fun C : Matrix κ ι A ↦ C i j) h,
      fun i j hij ↦ by simpa [hij] using (congrArg (fun C : Matrix κ ι A ↦ C i j) h).symm⟩
  · rintro ⟨heq, hzero⟩
    ext i j
    by_cases hij : dst i = src j + d
    · simpa [hij] using heq i j hij
    · simpa [hij] using (hzero i j hij).symm

/-- The degree `0` component of the identity matrix, for equal source and target degrees, is the
identity matrix. -/
@[simp] theorem degreeComponent_one [DecidableEq ι] [Zero A] [One A] (deg : ι → ℤ) :
    (1 : Matrix ι ι A).degreeComponent deg deg 0 = 1 := by
  ext i j
  obtain rfl | h := eq_or_ne i j <;> simp [one_apply_ne, *]

/-- **Degree components are multiplicative** on matrices vanishing below the degrees taken: if
`M` has no entries of degree below `d` and `N` none below `d'`, the component of `M * N` of degree
`d + d'` is the product of the components of degrees `d` and `d'`. -/
theorem degreeComponent_mul {μ : Type*} [Fintype μ] [NonUnitalNonAssocSemiring A]
    {src : ι → ℤ} {mid : μ → ℤ} {dst : κ → ℤ} {d d' : ℤ} {M : Matrix κ μ A}
    {N : Matrix μ ι A} (hM : ∀ i l, dst i < mid l + d → M i l = 0)
    (hN : ∀ l j, mid l < src j + d' → N l j = 0) :
    (M * N).degreeComponent src dst (d + d') =
      M.degreeComponent mid dst d * N.degreeComponent src mid d' := by
  ext i j
  -- a nonzero term has `src j + d' ≤ mid l ≤ dst i - d`, forced to be equalities
  have h_term (l : μ) : (if dst i = src j + (d + d') then M i l * N l j else 0) =
      M.degreeComponent mid dst d i l * N.degreeComponent src mid d' l j := by
    grind [degreeComponent_apply, zero_mul, mul_zero]
  rw [degreeComponent_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_congr rfl
    fun l _ ↦ h_term l, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- Taking a degree component commutes with the conjugate transpose, the source and target
degrees being negated and exchanged. -/
theorem degreeComponent_conjTranspose [AddMonoid A] [StarAddMonoid A] (M : Matrix κ ι A)
    (src : ι → ℤ) (dst : κ → ℤ) (d : ℤ) :
    Mᴴ.degreeComponent (-dst) (-src) d = (M.degreeComponent src dst d)ᴴ := by
  ext j i
  by_cases h : dst i = src j + d
  · simp [h]
  · have h' : ¬-src j = -dst i + d := by omega
    simp [h, h']

/-- Let `G` be invertible, give the indices weights `w`, and let the entries of `G` vanish where
`w i + w j > 0` and those of `G⁻¹` where `w i + w j < 0`. Then the part of `G⁻¹` between opposite
weights inverts the part of `G` between opposite weights. -/
theorem degreeComponent_nonsing_inv_mul_degreeComponent [Fintype ι] [DecidableEq ι] [CommRing A]
    {G : Matrix ι ι A} (hdet : IsUnit G.det) {w : ι → ℤ}
    (hG_zero : ∀ i j, 0 < w i + w j → G i j = 0)
    (hG_inv_zero : ∀ i j, w i + w j < 0 → G⁻¹ i j = 0) :
    G⁻¹.degreeComponent (-w) w 0 * G.degreeComponent w (-w) 0 = 1 := by
  have := degreeComponent_mul (d := 0) (d' := 0) (src := w) (mid := -w) (dst := w)
    (fun i l h ↦ hG_inv_zero i l (by simp only [Pi.neg_apply] at h; omega))
    (fun l j h ↦ hG_zero l j (by simp only [Pi.neg_apply] at h; omega))
  rwa [add_zero, nonsing_inv_mul G hdet, degreeComponent_one, eq_comm] at this

/-- Applying the degree component is the sum of the maps from a source grade `p` to the
corresponding target grade `p + d`. Only the grades present in the source are needed. -/
theorem degreeComponent_mulVec [NonUnitalNonAssocSemiring A] [Fintype ι]
    (M : Matrix κ ι A) (src : ι → ℤ) (dst : κ → ℤ) (d : ℤ) (v : ι → A) :
    M.degreeComponent src dst d *ᵥ v = ∑ p ∈ Finset.univ.image src,
      (dst ⁻¹' {p + d}).indicator (M *ᵥ (src ⁻¹' {p}).indicator v) := by
  classical
  ext i
  simp only [mulVec_apply_eq_sum, degreeComponent_apply, Finset.sum_apply, indicator_apply,
    mem_preimage, mem_singleton_iff]
  have hsum : (∑ p ∈ Finset.univ.image src,
      if dst i = p + d then ∑ j, M i j * (if src j = p then v j else 0) else 0) =
      ∑ p ∈ Finset.univ.image src, ∑ j,
        if dst i = p + d then M i j * (if src j = p then v j else 0) else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : dst i = p + d <;> simp only [h, ite_true, ite_false, Finset.sum_const_zero]
  rw [hsum, Finset.sum_comm (s := Finset.univ.image src)]
  apply Finset.sum_congr rfl
  intro j _
  calc
    (if dst i = src j + d then M i j else 0) * v j =
        if dst i = src j + d then M i j * v j else 0 := by split <;> simp_all
    _ = ∑ p ∈ Finset.univ.image src,
        if dst i = p + d then M i j * (if src j = p then v j else 0) else 0 := by
      symm
      rw [Finset.sum_eq_single (src j)]
      · simp
      · intro p _ hp
        simp [Ne.symm hp]
      · exact fun hp ↦ (hp (Finset.mem_image_of_mem src (Finset.mem_univ j))).elim

/-- A degree component carries the part of `v` in source grade `p` to the part in target grade
`p + d` of its image of `v`. -/
theorem degreeComponent_mulVec_indicator [NonUnitalNonAssocSemiring A] [Fintype ι]
    (M : Matrix κ ι A) (src : ι → ℤ) (dst : κ → ℤ) (d p : ℤ) (v : ι → A) :
    M.degreeComponent src dst d *ᵥ (src ⁻¹' {p}).indicator v =
      (dst ⁻¹' {p + d}).indicator (M.degreeComponent src dst d *ᵥ v) := by
  ext i
  by_cases hi : dst i = p + d
  · rw [indicator_of_mem (by simpa using hi)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : src j = p
    · rw [indicator_of_mem (by simpa using hj)]
    · simp [indicator_of_notMem (by simpa using hj : j ∉ src ⁻¹' {p}),
        show dst i ≠ src j + d by omega]
  · rw [indicator_of_notMem (by simpa using hi), mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : src j = p
    · simp [show dst i ≠ src j + d by omega]
    · rw [indicator_of_notMem (by simpa using hj), mul_zero]

/-- If a matrix carries `L` into `L'` and both are closed under projection onto each grade, then
so does each degree component of the matrix. -/
theorem mapsTo_degreeComponent_mulVec {R : Type*} [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [Fintype ι] (M : Matrix κ ι A) {src : ι → ℤ} {dst : κ → ℤ}
    {L : Submodule R (ι → A)} {L' : Submodule R (κ → A)}
    (hM : MapsTo (M *ᵥ ·) L L')
    (hL : ∀ p : ℤ, MapsTo (fun v : ι → A ↦ (src ⁻¹' {p}).indicator v) L L)
    (hL' : ∀ p : ℤ, MapsTo (fun v : κ → A ↦ (dst ⁻¹' {p}).indicator v) L' L') (d : ℤ) :
    MapsTo (M.degreeComponent src dst d *ᵥ ·) L L' := by
  intro v hv
  simpa only [SetLike.mem_coe, degreeComponent_mulVec] using
    L'.sum_mem (t := Finset.univ.image src) (fun p _ ↦ hL' (p + d) (hM (hL p hv)))

end Matrix
