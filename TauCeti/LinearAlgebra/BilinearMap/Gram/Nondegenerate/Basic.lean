/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.LinearAlgebra.BilinearMap.Gram.Determinant
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent

/-!
# Gram determinants and nondegenerate subspaces

Over a commutative ring, the Gram determinant of a finite family for a bilinear form `B` is a
non-zero-divisor exactly when the family is linearly independent and `B` is nondegenerate on its
span (`LinearMap.BilinForm.gramDet_mem_nonZeroDivisors_iff`). Over an integral domain this means
that it is nonzero (`LinearMap.BilinForm.gramDet_ne_zero_iff`). For an inner product the second
condition is automatic, but an indefinite form can be degenerate on a subspace, and the Gram
determinant of a pair can be negative, as on the planes that contain a timelike direction of a
Lorentzian form.

For a pair, the Gram determinant is `B(u, u) B(v, v) - B(u, v) B(v, u)`
(`LinearMap.BilinForm.gramDet_pair`). It is the denominator of the sectional curvature of a
semi-Riemannian metric. A nondegenerate form has pairs of nonzero Gram determinant as soon as there
are two linearly independent vectors.

## Main results

* `LinearMap.BilinForm.gramDet_mem_nonZeroDivisors_iff`,
  `LinearMap.BilinForm.gramDet_ne_zero_iff`: the meaning of a Gram determinant that is a
  non-zero-divisor, or nonzero over an integral domain.
* `LinearMap.BilinForm.gramDet_pair_ne_zero_iff`: the same for a pair and the plane it spans.
* `LinearMap.BilinForm.gramDet_mem_nonZeroDivisors_of_anisotropic`,
  `LinearMap.BilinForm.gramDet_ne_zero_of_anisotropic`: for an anisotropic form, such as a positive
  definite one, the Gram determinants of linearly independent families are non-zero-divisors, and
  hence nonzero over a nontrivial ring.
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

/-- The Gram determinant of a finite family is a non-zero-divisor exactly when the family is
linearly independent and the form is nondegenerate on its span. -/
theorem gramDet_mem_nonZeroDivisors_iff {v : ι → M} :
    B.gramDet v ∈ nonZeroDivisors R ↔
      LinearIndependent R v ∧ (B.restrict (span R (Set.range v))).Nondegenerate := by
  have key (hli : LinearIndependent R v) :
      (B.restrict (span R (Set.range v))).Nondegenerate ↔ B.gramDet v ∈ nonZeroDivisors R := by
    rw [← nondegenerate_toMatrix_iff (Basis.span hli), Matrix.nondegenerate_iff_nonsingular,
      Matrix.nonsingular_iff_det_mem_nonZeroDivisors, ← gramDet_eq_det_toMatrix]
    simp [gramDet_def, Basis.span_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ (key h.1).1 h.2⟩
  have hli := B.linearIndependent_of_det_mem_nonZeroDivisors (v := v) (fun _ _ ↦ by simp)
    (gramDet_def B v ▸ h)
  exact ⟨hli, (key hli).2 h⟩

/-- Over an integral domain, the Gram determinant of a finite family is nonzero exactly when the
family is linearly independent and the form is nondegenerate on its span. -/
theorem gramDet_ne_zero_iff [IsDomain R] {v : ι → M} :
    B.gramDet v ≠ 0 ↔
      LinearIndependent R v ∧ (B.restrict (span R (Set.range v))).Nondegenerate := by
  rw [← mem_nonZeroDivisors_iff_ne_zero, gramDet_mem_nonZeroDivisors_iff]

/-- **Gram determinants for an anisotropic form**: if `B x x ≠ 0` for all `x ≠ 0`, for instance if
`B` is positive definite, then the Gram determinant of a linearly independent family is a
non-zero-divisor. -/
theorem gramDet_mem_nonZeroDivisors_of_anisotropic (hB : B.toQuadraticMap.Anisotropic) {v : ι → M}
    (hv : LinearIndependent R v) : B.gramDet v ∈ nonZeroDivisors R :=
  gramDet_mem_nonZeroDivisors_iff.2 ⟨hv, nondegenerate_of_anisotropic _
    (B.anisotropic_toQuadraticMap_restrict hB _)⟩

/-- Over a nontrivial ring, the Gram determinant of a linearly independent family for an anisotropic
form is nonzero. -/
theorem gramDet_ne_zero_of_anisotropic [Nontrivial R] (hB : B.toQuadraticMap.Anisotropic)
    {v : ι → M} (hv : LinearIndependent R v) : B.gramDet v ≠ 0 :=
  nonZeroDivisors.ne_zero (gramDet_mem_nonZeroDivisors_of_anisotropic hB hv)

end Family

section Pair

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  {B : LinearMap.BilinForm R M}

/-- The Gram determinant of a pair is nonzero exactly when the pair is linearly independent and the
form is nondegenerate on the plane which it spans. -/
theorem gramDet_pair_ne_zero_iff {u v : M} :
    B.gramDet ![u, v] ≠ 0 ↔
      LinearIndependent R ![u, v] ∧ (B.restrict (span R {u, v})).Nondegenerate := by
  rw [gramDet_ne_zero_iff, Matrix.range_cons_cons_empty]

/-- A left-separating form, symmetric or not, has a pair of nonzero Gram determinant if there are
two linearly independent vectors. -/
theorem exists_gramDet_pair_ne_zero (hB : B.SeparatingLeft) {a b : M}
    (hab : LinearIndependent R ![a, b]) : ∃ u v, B.gramDet ![u, v] ≠ 0 := by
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
