/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Moduli
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Sphere
import TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity.Global
import TauCeti.Geometry.Symplectic.JHolomorphic.SomewhereInjective
import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Compactness
import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Intersection

/-!
# Ruling spheres of `S² × S²` crossed by the other ruling class are embedded

Let `S² = OnePoint ℂ` be the Riemann sphere, and let `J` be an almost complex structure on `S² × S²`
tamed by an equal-area split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`. This file proves that the
`J`-holomorphic spheres of one of the two ruling classes `A = [S² × pt]`, `B = [pt × S²]` are
smoothly embedded as soon as a `J`-holomorphic sphere of the other class passes through every point.
The crossing spheres need not be embedded.

Let `u` be a sphere of one class and `b` a point of its domain, and let `v` be a sphere of the other
class through `u b`. The intersection number of `u` and `v` is `1`. Their images are not nested:
`v` is simple (`TauCeti.isSimpleSphere_of_mk_mem_bidegreeMarkedSphereModuli`), so otherwise `u`
would factor through `v`, which the degrees of the components exclude. So `u` and `v` have finitely
many common points, each of which contributes a positive integer to the intersection number, and a
contribution greater than one if `u` is critical there
(`TauCeti.mfderiv_ne_zero_and_eq_of_abs_intersectionForm_mapFundamentalClass_le_one`). Hence `b` is
not a critical point, and no other point of the domain has the image `u b`.

## Main results

* `TauCeti.not_range_subset_range_of_mk_mem_bidegreeMarkedSphereModuli`: a sphere of one ruling
  class is not contained in one of the other.
* `TauCeti.isSmoothEmbedding_of_forall_exists_mk_mem_bidegreeMarkedSphereModuli`: if the spheres of
  one ruling class cover `S² × S²`, then those of the other are embedded.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §2.4 (the rulings of `S² × S²`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.4 and Appendix E.
-/

public section

noncomputable section

open Function Module Set TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff MatrixGroups TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

attribute [local instance low] chartedSpaceProd

attribute [local instance] boundaryless_prod_of_boundaryless isManifold_prod_chartedSpaceOfModelProd

variable {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
  {a : ℝ} {m n : ℤ} {u v : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)}
  {z w : OnePoint ℂ}
  (hJ : ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).Tames J)
  (hmn : m * n = 0) (hadd : m + n = 1)

include hJ hmn hadd

/-- **A sphere of one ruling class is not contained in one of the other.** Let `J` be an almost
complex structure on `S² × S²` tamed by the split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`, and let
`(m, n)` be `(1, 0)` or `(0, 1)`. The image of a `J`-holomorphic sphere of bidegree `(m, n)` is not
contained in that of one of bidegree `(n, m)`. -/
theorem not_range_subset_range_of_mk_mem_bidegreeMarkedSphereModuli
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n)
    (hv : Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J n m) : ¬range u ⊆ range v := by
  intro h
  obtain ⟨hus, huh, -⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hu
  obtain ⟨hvs, hvh, -⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hv
  have hvi := (isSimpleSphere_iff_isSomewhereInjective (hvs.of_le (by simp)) hvh).1
    (isSimpleSphere_of_mk_mem_bidegreeMarkedSphereModuli hJ ((add_comm n m).trans hadd) hv)
  obtain ⟨φ, hφ, hφu⟩ := hvi.exists_mdifferentiable_comp_eq_of_range_subset
    (hvs.of_le (by simp)) hvh (hus.of_le (by simp)) huh u.exists_apply_ne h
  exact comp_ne_of_mk_mem_bidegreeMarkedSphereModuli hmn hadd hu hv ⟨φ, hφ.continuous⟩ hφu

/-- **Ruling spheres crossed by the other ruling class are embedded.** Let `J` be an almost complex
structure on `S² × S²` tamed by the split form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`, and let `(m, n)`
be `(1, 0)` or `(0, 1)`. If through every point of `S² × S²` passes a `J`-holomorphic sphere of
bidegree `(n, m)`, embedded or not, then every `J`-holomorphic sphere of bidegree `(m, n)` is a
smooth embedding. -/
theorem isSmoothEmbedding_of_forall_exists_mk_mem_bidegreeMarkedSphereModuli
    (hcov : ∀ x, ∃ (v : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)) (w : OnePoint ℂ),
      Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J n m ∧ v w = x)
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u := by
  obtain ⟨hus, huh, -⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hu
  have key (b : OnePoint ℂ) : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) u b ≠ 0 ∧
      ∀ b', u b' = u b → b' = b := by
    obtain ⟨v, w, hv, hvw⟩ := hcov (u b)
    obtain ⟨hvs, hvh, -⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hv
    have hfin := (finite_setOf_apply_eq_or_range_subset_range_of_isPseudoholomorphic
      finrank_real_complex_prod (hvs.of_le (by simp)) hvh v.exists_apply_ne
      (hus.of_le (by simp)) huh).resolve_right
        (not_range_subset_range_of_mk_mem_bidegreeMarkedSphereModuli hJ hmn hadd hu hv)
    have h1 := abs_intersectionForm_mapFundamentalClass_eq_one_of_mk_mem_bidegreeMarkedSphereModuli
      ((J.orientation finrank_real_complex_prod).toHomologicalOrientation finrank_real_complex_prod)
      ((mul_comm n m).trans hmn) ((add_comm n m).trans hadd) hv hu
    have h := mfderiv_ne_zero_and_eq_of_abs_intersectionForm_mapFundamentalClass_le_one
      finrank_real_complex_prod _ v.toContinuousMap (hvs.of_le (by simp)) hvh u.toContinuousMap
      (hus.of_le (by simp)) huh hfin h1.le hvw
    exact ⟨h.1, fun b' hb' ↦ (h.2 w b' (hvw.trans hb'.symm)).2⟩
  exact (hus.isImmersion_of_injective_mfderiv (by simp) fun b ↦
    (huh.isPseudoholomorphicAt b).injective_mfderiv_iff_ne_zero.2 (key b).1)
      |>.isSmoothEmbedding_of_isProperMap (fun b b' h ↦ (key b').2 b h) hus.continuous.isProperMap

end TauCeti
