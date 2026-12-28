/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearMap.Gram.Determinant
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent

/-!
# Gram determinants and nondegenerate subspaces

Over an integral domain, the Gram determinant of a finite family for a bilinear form `B` is nonzero
exactly when the family is linearly independent and `B` is nondegenerate on its span
(`LinearMap.BilinForm.gramDet_ne_zero_iff`). For an inner product the second condition is automatic,
but an indefinite form can be degenerate on a subspace, and the Gram determinant of a pair can be
negative, as on the planes that contain a timelike direction of a Lorentzian form.

For a pair, the Gram determinant is `B(u, u) B(v, v) - B(u, v) B(v, u)`. It is the denominator of
the sectional curvature of a semi-Riemannian metric. A nondegenerate form has pairs of nonzero Gram
determinant as soon as there are two linearly independent vectors.

## Main results

* `LinearMap.BilinForm.gramDet_ne_zero_iff`: the meaning of a nonzero Gram determinant.
* `LinearMap.BilinForm.gramDet_eq_zero_iff_of_span_eq`: its vanishing depends only on the span.
* `LinearMap.BilinForm.gramDet_pair` and `LinearMap.BilinForm.gramDet_pair_smul_add_smul`: the Gram
  determinant of a pair, and its change under a change of the pair.
* `LinearMap.BilinForm.exists_gramDet_pair_ne_zero`: existence of nondegenerate planes.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 3 (sectional curvature of nondegenerate planes).
-/

public section

open Module Submodule

namespace LinearMap.BilinForm

section Family

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
  {B : LinearMap.BilinForm R M}

/-- Whether the Gram determinant of a family vanishes depends only on the span of the family. -/
theorem gramDet_eq_zero_iff_of_span_eq {v w : ι → M}
    (h : span R (Set.range v) = span R (Set.range w)) : B.gramDet v = 0 ↔ B.gramDet w = 0 := by
  have key {v w : ι → M} (h : span R (Set.range v) = span R (Set.range w))
      (hw : B.gramDet w = 0) : B.gramDet v = 0 := by
    obtain ⟨c, hc⟩ := B.exists_gramDet_eq_sq_mul_of_mem_span (S := R) (v := w) (x := v)
      fun i ↦ h ▸ subset_span (Set.mem_range_self i)
    rw [hc, hw, mul_zero]
  exact ⟨key h.symm, key h⟩

variable [IsDomain R]

/-- The Gram determinant of a finite family is nonzero exactly when the family is linearly
independent and the form is nondegenerate on its span. -/
theorem gramDet_ne_zero_iff {v : ι → M} :
    B.gramDet v ≠ 0 ↔
      LinearIndependent R v ∧ (B.restrict (span R (Set.range v))).Nondegenerate := by
  have key (hli : LinearIndependent R v) :
      (B.restrict (span R (Set.range v))).Nondegenerate ↔ B.gramDet v ≠ 0 := by
    rw [nondegenerate_iff_det_ne_zero (Basis.span hli), ← gramDet_eq_det_toMatrix, gramDet_def,
      gramDet_def]
    simp [Basis.span_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ (key h.1).1 h.2⟩
  have hli : LinearIndependent R v := B.linearIndependent_of_det_ne_zero (by rwa [← gramDet_def])
  exact ⟨hli, (key hli).2 h⟩

end Family

section Pair

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (B : LinearMap.BilinForm R M)

/-- The Gram determinant of a pair is `B(u, u) B(v, v) - B(u, v) B(v, u)`. -/
theorem gramDet_pair (u v : M) : B.gramDet ![u, v] = B u u * B v v - B u v * B v u := by
  simp [gramDet_def, Matrix.det_fin_two]

/-- For a symmetric form the Gram determinant of a pair is `B(u, u) B(v, v) - B(u, v) ^ 2`. -/
theorem IsSymm.gramDet_pair {B : LinearMap.BilinForm R M} (hB : B.IsSymm) (u v : M) :
    B.gramDet ![u, v] = B u u * B v v - B u v ^ 2 := by
  rw [BilinForm.gramDet_pair, hB.eq v u, sq]

/-- Replacing `(u, v)` by `(a u + b v, c u + d v)` multiplies the Gram determinant by
`(a d - b c) ^ 2`. -/
theorem gramDet_pair_smul_add_smul (a b c d : R) (u v : M) :
    B.gramDet ![a • u + b • v, c • u + d • v] = (a * d - b * c) ^ 2 * B.gramDet ![u, v] := by
  simp only [BilinForm.gramDet_pair, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  ring

/-- The Gram determinant of a pair is nonzero exactly when the pair is linearly independent and the
form is nondegenerate on the plane which it spans. -/
theorem gramDet_pair_ne_zero_iff [IsDomain R] {B : LinearMap.BilinForm R M} {u v : M} :
    B.gramDet ![u, v] ≠ 0 ↔
      LinearIndependent R ![u, v] ∧ (B.restrict (span R {u, v})).Nondegenerate := by
  rw [gramDet_ne_zero_iff, Matrix.range_cons_cons_empty]

/-- A left-separating form, symmetric or not, has a pair of nonzero Gram determinant if there are
two linearly independent vectors. -/
theorem exists_gramDet_pair_ne_zero [IsDomain R] {B : LinearMap.BilinForm R M}
    (hB : B.SeparatingLeft) {a b : M} (hab : LinearIndependent R ![a, b]) :
    ∃ u v, B.gramDet ![u, v] ≠ 0 := by
  by_contra! h
  simp only [BilinForm.gramDet_pair, sub_eq_zero] at h
  -- If `B(x + y, x + y) = B(x, x) = B(y, y) = 0`, then `B(x, y) = -B(y, x)`, so `B(x, y) = 0`.
  have hzero {x y : M} (hx : B x x = 0) (hy : B y y = 0) (hxy : B (x + y) (x + y) = 0) :
      B x y = 0 := by
    simp only [map_add, LinearMap.add_apply, hx, hy, zero_add, add_zero] at hxy
    refine mul_self_eq_zero.1 ?_
    linear_combination h x y - B y y * hx + B x y * hxy
  have ha : a ≠ 0 := by simpa using hab.ne_zero 0
  obtain ⟨u, hu⟩ : ∃ u, B u u ≠ 0 := by
    by_contra! H
    exact ha (hB a fun y ↦ hzero (H a) (H y) (H _))
  -- The form vanishes on the kernel of `B(u, ·)`, which contains a nonzero vector `w`.
  have hself {x : M} (hx : B u x = 0) : B x x = 0 := by
    have h1 := h u x
    rw [hx, zero_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hu
  have hker {x y : M} (hx : B u x = 0) (hy : B u y = 0) : B x y = 0 :=
    hzero (hself hx) (hself hy) (hself (by rw [map_add, hx, hy, add_zero]))
  obtain ⟨w, hw, huw⟩ : ∃ w ≠ 0, B u w = 0 := by
    by_cases hua : B u a = 0
    · exact ⟨a, ha, hua⟩
    · refine ⟨-B u b • a + B u a • b, fun h0 ↦ hua (LinearIndependent.pair_iff.1 hab _ _ h0).2, ?_⟩
      simp only [map_add, map_smul, smul_eq_mul]
      ring
  -- Every vector is, up to the factor `B(u, u)`, the sum of a multiple of `u` and a vector `k y` of
  -- the kernel, so `B(w, u) u - B(u, u) w` is orthogonal to everything.
  let k (y : M) : M := B u u • y - B u y • u
  have hk (y : M) : B u (k y) = 0 := by
    simp only [k, map_sub, map_smul, smul_eq_mul]
    ring
  have hwk (y : M) : B u u * B w y = B u y * B w u := by
    simpa only [k, map_sub, map_smul, smul_eq_mul, sub_eq_zero] using hker huw (hk y)
  have hm : B w u • u - B u u • w = 0 := hB _ fun y ↦ by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hwk y]
    ring
  have hwu : B w u = 0 := by
    have h1 := congrArg (B u) hm
    rw [map_sub, map_smul, map_smul, huw, smul_zero, sub_zero, map_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_right hu
  exact hw (hB w fun y ↦ (mul_eq_zero.1 ((hwk y).trans (by rw [hwu, mul_zero]))).resolve_left hu)

end Pair

end LinearMap.BilinForm
