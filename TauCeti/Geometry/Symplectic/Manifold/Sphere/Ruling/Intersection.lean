/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Homological
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Regularity
import TauCeti.AlgebraicTopology.Cohomology.Sphere.SelfProduct.IntersectionForm
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Analysis.Complex.RiemannSurface.MappingDegree
import TauCeti.Geometry.Manifold.Instances.OnePoint.Degree
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Multiplicity

/-!
# Spheres of the two ruling classes of `S² × S²` meet once, transversally

Let `S² = OnePoint ℂ` be the Riemann sphere. The homology classes `A = [S² × pt]` and
`B = [pt × S²]` of `S² × S²` have intersection number one. This file proves the consequence for
pseudoholomorphic spheres: for every almost complex structure `J` on `S² × S²`, an embedded
`J`-holomorphic sphere of bidegree `(1, 0)` and one of bidegree `(0, 1)` meet in exactly one point,
and transversally.

**The intersection number.** For maps `u, v : S² → S² × S²`,
`u_*[S²] · v_*[S²] = deg (pr₁ ∘ u) deg (pr₂ ∘ v) + deg (pr₂ ∘ u) deg (pr₁ ∘ v)`
(`TauCeti.HomologicalOrientation.intersectionForm_prod_mapFundamentalClass_eq`), which is `1` for
spheres of bidegrees `(1, 0)` and `(0, 1)`, embedded or not. For smooth maps these degrees are the
mapping degrees (`ContMDiff.degree_complexHomologicalOrientation_eq_degree`) which define the
bidegree.

**Positivity.** The number of common points of two distinct embedded pseudoholomorphic curves, with
multiplicities, is their intersection number, up to a sign depending on the orientation. So two
curves of intersection number one have one common point, at which they are transverse.

The two classes are written as the bidegrees `(m, n)` and `(n, m)` with `m n = 0` and `m + n = 1`,
so that the statements are symmetric in the two rulings.

## Main results

* `TauCeti.comp_ne_of_mk_mem_bidegreeMarkedSphereModuli`: a sphere of one ruling class does not
  factor through one of the other.
* `TauCeti.abs_intersectionForm_mapFundamentalClass_eq_of_mk_mem_bidegreeMarkedSphereModuli`:
  spheres of bidegrees `(m, n)` and `(p, q)` have intersection number `±(m q + n p)`.
* `TauCeti.abs_intersectionForm_mapFundamentalClass_eq_one_of_mk_mem_bidegreeMarkedSphereModuli`:
  spheres of the two ruling classes have intersection number `±1`.
* `TauCeti.existsUnique_mem_range_inter_range_of_mk_mem_bidegreeMarkedSphereModuli`: embedded
  spheres of the two ruling classes have exactly one common point.
* `TauCeti.isCompl_range_mfderiv_of_mk_mem_bidegreeMarkedSphereModuli`: they are transverse there.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §2.4 (the rulings of `S² × S²`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.4.
-/

public section

noncomputable section

open Function Module Set TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff MatrixGroups TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

attribute [local instance low] chartedSpaceProd

attribute [local instance] boundaryless_prod_of_boundaryless isManifold_prod_chartedSpaceOfModelProd

/-- The orientation of the Riemann sphere as a complex manifold. -/
local notation "oS" => (Manifold.Orientation.reindex
  (finCongr (Eq.trans (Eq.symm (finrank_real_of_complex ℂ)) Complex.finrank_real_complex))
  (complexManifoldOrientation ℂ (OnePoint ℂ)))

/-- The homological orientation of the Riemann sphere as a complex manifold. -/
local notation "hoS" => complexHomologicalOrientation (OnePoint ℂ)

/-! ### Embedded spheres of the two ruling classes -/

variable {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
  {m n : ℤ} {u v : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)} {z w : OnePoint ℂ}

/-- The bidegree of a sphere, as the degrees of its components as bundled continuous maps. -/
private theorem degree_comp_toContinuousMap_of_mk_mem
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n) :
    degree oS oS (ContinuousMap.fst.comp u.toContinuousMap) = m ∧
      degree oS oS (ContinuousMap.snd.comp u.toContinuousMap) = n := by
  simpa only [ContinuousMap.coe_comp, ContinuousMap.fst_apply, ContinuousMap.snd_apply,
    NonconstantMap.coe_toContinuousMap] using (mk_mem_bidegreeMarkedSphereModuli_iff.1 hu).2.2

/-- **A sphere of one ruling class does not factor through one of the other.** For any almost
complex structure on `S² × S²`, a pseudoholomorphic sphere `u` of bidegree `(m, n)`, where `(m, n)`
is `(1, 0)` or `(0, 1)`, is not of the form `v ∘ σ` for a continuous map `σ : S² → S²` and a sphere
`v` of bidegree `(n, m)`: one of the two components of `v` is null-homotopic, while the same
component of `u` is not. The spheres need not be embedded. -/
theorem comp_ne_of_mk_mem_bidegreeMarkedSphereModuli (hmn : m * n = 0) (hadd : m + n = 1)
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n)
    (hv : Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J n m)
    (σ : C(OnePoint ℂ, OnePoint ℂ)) : v ∘ σ ≠ u := by
  intro h
  have hus := (mk_mem_bidegreeMarkedSphereModuli_iff.1 hu).1.of_le (m := 1) (by simp)
  have hvs := (mk_mem_bidegreeMarkedSphereModuli_iff.1 hv).1.of_le (m := 1) (by simp)
  obtain ⟨hu₁, hu₂⟩ := degree_comp_toContinuousMap_of_mk_mem hu
  obtain ⟨hv₁, hv₂⟩ := degree_comp_toContinuousMap_of_mk_mem hv
  -- A component `π` of `u` has degree zero if the same component of `v` has.
  have key (π : C(OnePoint ℂ × OnePoint ℂ, OnePoint ℂ))
      (hπ : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) 1 π)
      (h0 : degree oS oS (π.comp v.toContinuousMap) = 0) :
      degree oS oS (π.comp u.toContinuousMap) = 0 := by
    have hσ : π.comp u.toContinuousMap = (π.comp v.toContinuousMap).comp σ :=
      ContinuousMap.ext fun x ↦ congrArg π (congrFun h x).symm
    have hn := ((ContMDiff.degree_onePoint_eq_zero_iff_nullhomotopic
      (u := π.comp v.toContinuousMap) (hπ.comp hvs)).1 h0).comp_left σ
    rw [← hσ] at hn
    exact (ContMDiff.degree_onePoint_eq_zero_iff_nullhomotopic
      (u := π.comp u.toContinuousMap) (hπ.comp hus)).2 hn
  rcases mul_eq_zero.1 hmn with rfl | rfl
  · have := hu₂.symm.trans (key _ contMDiff_snd hv₂)
    omega
  · have := hu₁.symm.trans (key _ contMDiff_fst hv₁)
    omega

/-- **The intersection number of two spheres of given bidegrees.** For any almost complex structure
on `S² × S²`, pseudoholomorphic spheres `u` and `v` of bidegrees `(m, n)` and `(p, q)` satisfy
`|u_*[S²] · v_*[S²]| = |m q + n p|` for either orientation of `S² × S²`. The spheres need not be
embedded. -/
theorem abs_intersectionForm_mapFundamentalClass_eq_of_mk_mem_bidegreeMarkedSphereModuli
    (o : HomologicalOrientation (OnePoint ℂ × OnePoint ℂ) (ℂ × ℂ) 4) {p q : ℤ}
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n)
    (hv : Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J p q) :
    |o.intersectionForm finrank_real_complex_prod rfl
      ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
        Complex.finrank_real_complex u.toContinuousMap)
      ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
        Complex.finrank_real_complex v.toContinuousMap)| = |m * q + n * p| := by
  have hus := (mk_mem_bidegreeMarkedSphereModuli_iff.1 hu).1.of_le (m := 1) (by simp)
  have hvs := (mk_mem_bidegreeMarkedSphereModuli_iff.1 hv).1.of_le (m := 1) (by simp)
  obtain ⟨hu₁, hu₂⟩ := degree_comp_toContinuousMap_of_mk_mem hu
  obtain ⟨hv₁, hv₂⟩ := degree_comp_toContinuousMap_of_mk_mem hv
  let e : OnePoint ℂ ≃ₜ TopCat.sphere.{0} 2 :=
    (onePointEquivSphereOfFinrankEq (ι := Fin (2 + 1)) (V := ℂ) (by simp)).trans
      Homeomorph.ulift.symm
  -- The homological degrees of the components are their mapping degrees.
  have hd (g : C(OnePoint ℂ, OnePoint ℂ)) (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 g) :
      (hoS).degree hoS Complex.finrank_real_complex g = degree oS oS g :=
    hg.degree_complexHomologicalOrientation_eq_degree g.continuous.isProperMap
  rw [HomologicalOrientation.abs_intersectionForm_eq
    (HomologicalOrientation.prod Complex.finrank_real_complex hoS hoS) finrank_real_complex_prod]
  refine (congrArg abs (HomologicalOrientation.intersectionForm_prod_mapFundamentalClass_eq hoS
    hoS Complex.finrank_real_complex Complex.finrank_real_complex e e hoS hoS
    Complex.finrank_real_complex Complex.finrank_real_complex u.toContinuousMap
    v.toContinuousMap)).trans ?_
  rw [hd _ (contMDiff_fst.comp hus), hd _ (contMDiff_snd.comp hvs),
    hd _ (contMDiff_snd.comp hus), hd _ (contMDiff_fst.comp hvs), hu₁, hu₂, hv₁, hv₂]

/-- **The two ruling classes have intersection number one.** For any almost complex structure on
`S² × S²`, pseudoholomorphic spheres `u` and `v` of bidegrees `(m, n)` and `(n, m)`, where `(m, n)`
is `(1, 0)` or `(0, 1)`, satisfy `|u_*[S²] · v_*[S²]| = 1` for either orientation of `S² × S²`. The
spheres need not be embedded. -/
theorem abs_intersectionForm_mapFundamentalClass_eq_one_of_mk_mem_bidegreeMarkedSphereModuli
    (o : HomologicalOrientation (OnePoint ℂ × OnePoint ℂ) (ℂ × ℂ) 4) (hmn : m * n = 0)
    (hadd : m + n = 1) (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n)
    (hv : Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J n m) :
    |o.intersectionForm finrank_real_complex_prod rfl
      ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
        Complex.finrank_real_complex u.toContinuousMap)
      ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
        Complex.finrank_real_complex v.toContinuousMap)| = 1 := by
  rw [abs_intersectionForm_mapFundamentalClass_eq_of_mk_mem_bidegreeMarkedSphereModuli o hu hv]
  rcases mul_eq_zero.1 hmn with rfl | rfl
  · obtain rfl : n = 1 := by omega
    norm_num
  · obtain rfl : m = 1 := by omega
    norm_num

open EmbeddedPseudoholomorphicCurve in
/-- Embedded spheres of the two ruling classes meet in one point, transversally. -/
private theorem existsUnique_and_isCompl (hmn : m * n = 0) (hadd : m + n = 1)
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n)
    (hv : Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J n m)
    (hue : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u)
    (hve : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ v) :
    (∃! x, x ∈ range u ∩ range v) ∧ ∀ s t, u s = v t →
      IsCompl ((mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) u s).range : Submodule ℝ (ℂ × ℂ))
        ((mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) v t).range : Submodule ℝ (ℂ × ℂ)) := by
  obtain ⟨hus, huh, -⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hu
  obtain ⟨hvs, hvh, -⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hv
  let C := ofSmoothEmbedding ⟨⟨u, hus⟩, hue⟩ huh
  let D := ofSmoothEmbedding ⟨⟨v, hvs⟩, hve⟩ hvh
  have hne : range C.toFun ≠ range D.toFun := fun h ↦
    comp_ne_of_mk_mem_bidegreeMarkedSphereModuli hmn hadd hu hv
      ⟨C.reparam D h, (C.reparam D h).continuous⟩ (funext (C.toFun_reparam D h))
  let o := (J.orientation finrank_real_complex_prod).toHomologicalOrientation
    finrank_real_complex_prod
  have h1 : |o.intersectionForm finrank_real_complex_prod rfl C.homologyClass D.homologyClass| =
      1 := by
    have hCu : C.toContinuousMap = u.toContinuousMap :=
      ContinuousMap.ext (congrFun C.coe_toContinuousMap)
    have hDv : D.toContinuousMap = v.toContinuousMap :=
      ContinuousMap.ext (congrFun D.coe_toContinuousMap)
    rw [homologyClass_def, homologyClass_def, hCu, hDv]
    exact abs_intersectionForm_mapFundamentalClass_eq_one_of_mk_mem_bidegreeMarkedSphereModuli o
      hmn hadd hu hv
  have := ChartedSpace.secondCountable_of_sigmaCompact (ℂ × ℂ) (OnePoint ℂ × OnePoint ℂ)
  exact ⟨existsUnique_mem_range_inter_range_of_abs_intersectionForm_homologyClass_eq_one
      _ finrank_real_complex_prod _ _ hne h1, fun s t hst ↦
    isCompl_range_mfderiv_of_abs_intersectionForm_homologyClass_le_one
      C finrank_real_complex_prod _ D hne h1.le (a := s) (b := t) hst⟩

/-- **Embedded spheres of the two ruling classes meet exactly once.** For any almost complex
structure `J` on `S² × S²`, an embedded `J`-holomorphic sphere of bidegree `(m, n)` and one of
bidegree `(n, m)`, where `(m, n)` is `(1, 0)` or `(0, 1)`, have exactly one common point. -/
theorem existsUnique_mem_range_inter_range_of_mk_mem_bidegreeMarkedSphereModuli (hmn : m * n = 0)
    (hadd : m + n = 1) (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n)
    (hv : Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J n m)
    (hue : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u)
    (hve : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ v) :
    ∃! x, x ∈ range u ∩ range v :=
  (existsUnique_and_isCompl hmn hadd hu hv hue hve).1

/-- **Embedded spheres of the two ruling classes are transverse.** For any almost complex structure
`J` on `S² × S²`, the tangent planes of an embedded `J`-holomorphic sphere of bidegree `(m, n)` and
of one of bidegree `(n, m)`, where `(m, n)` is `(1, 0)` or `(0, 1)`, are complementary at a common
point. -/
theorem isCompl_range_mfderiv_of_mk_mem_bidegreeMarkedSphereModuli (hmn : m * n = 0)
    (hadd : m + n = 1) (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n)
    (hv : Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J n m)
    (hue : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u)
    (hve : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ v) {s t : OnePoint ℂ}
    (hst : u s = v t) :
    IsCompl ((mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) u s).range : Submodule ℝ (ℂ × ℂ))
      ((mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) v t).range : Submodule ℝ (ℂ × ℂ)) :=
  (existsUnique_and_isCompl hmn hadd hu hv hue hve).2 s t hst

end TauCeti
