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
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Manifold.Instances.OnePoint.Degree
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Multiplicity
import TauCeti.Topology.Homotopy.Product

/-!
# Spheres of the two ruling classes of `S² × S²` meet once, transversally

Let `S² = OnePoint ℂ` be the Riemann sphere. The homology classes `A = [S² × pt]` and
`B = [pt × S²]` of `S² × S²` have intersection number one. This file proves the consequence for
pseudoholomorphic spheres: for every almost complex structure `J` on `S² × S²`, an embedded
`J`-holomorphic sphere of bidegree `(1, 0)` and one of bidegree `(0, 1)` meet in exactly one point,
and transversally.

**The intersection number.** Let `u, v : S² → S² × S²` be `C¹` maps such that the second component
of `u` and the first component of `v` have degree zero. These components are null-homotopic by
Hopf's theorem, so `u` factors up to homotopy through a slice `S² × pt` and `v` through a slice
`pt × S²`. Hence `u_*[S²] = deg (pr₁ ∘ u) A` and `v_*[S²] = deg (pr₂ ∘ v) B`, and
`u_*[S²] · v_*[S²] = deg (pr₁ ∘ u) deg (pr₂ ∘ v)`
(`ContMDiff.intersectionForm_prod_mapFundamentalClass_eq_degree_mul_degree`).

**Positivity.** The number of common points of two distinct embedded pseudoholomorphic curves, with
multiplicities, is their intersection number, up to a sign depending on the orientation. So two
curves of intersection number one have one common point, at which they are transverse.

The two classes are written as the bidegrees `(m, n)` and `(n, m)` with `m n = 0` and `m + n = 1`,
so that the statements are symmetric in the two rulings.

## Main results

* `ContMDiff.intersectionForm_prod_mapFundamentalClass_eq_degree_mul_degree`: the intersection
  number of a sphere in a multiple of `A` and a sphere in a multiple of `B`.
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

/-- `S² × S²` with its product charts, read with values in the normed space `ℂ × ℂ` as embedded
pseudoholomorphic curves require. -/
local instance instIsManifoldProdRulingIntersection :
    IsManifold (H := ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (OnePoint ℂ × OnePoint ℂ) :=
  IsManifold.prod (OnePoint ℂ) (OnePoint ℂ)

/-- The product model of `ℂ × ℂ`, read with values in the normed space `ℂ × ℂ`, has no boundary. -/
local instance instBoundarylessProdRulingIntersection :
    ModelWithCorners.Boundaryless (H := ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) :=
  ModelWithCorners.range_eq_univ_prod _ _

/-- The orientation of the Riemann sphere as a complex manifold. -/
local notation "oS" => (Manifold.Orientation.reindex
  (finCongr (Eq.trans (Eq.symm (finrank_real_of_complex ℂ)) Complex.finrank_real_complex))
  (complexManifoldOrientation ℂ (OnePoint ℂ)))

/-- The homological orientation of the Riemann sphere as a complex manifold. -/
local notation "hoS" => complexHomologicalOrientation (OnePoint ℂ)

/-! ### The intersection number -/

/-- The homological degree of a `C¹` self-map of the Riemann sphere is its mapping degree. -/
private theorem degree_complexHomologicalOrientation_onePoint {f : C(OnePoint ℂ, OnePoint ℂ)}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f) :
    (hoS).degree hoS Complex.finrank_real_complex f = degree oS oS f := by
  rw [complexHomologicalOrientation_def]
  exact Manifold.Orientation.degree_toHomologicalOrientation_eq_degree
    Complex.finrank_real_complex _ _ hf f.continuous.isProperMap

open HomologicalOrientation in
/-- **The intersection number of spheres in multiples of the two ruling classes.** Let `u` and `v`
be `C¹` maps `S² → S² × S²` such that the second component of `u` and the first component of `v`
have degree `0`. Then `u_*[S²] · v_*[S²] = deg (pr₁ ∘ u) deg (pr₂ ∘ v)` for the product of the
complex orientations of the two factors. -/
theorem _root_.ContMDiff.intersectionForm_prod_mapFundamentalClass_eq_degree_mul_degree
    {u v : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)}
    (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 u)
    (hv : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 v)
    (hu0 : degree oS oS (Prod.snd ∘ u) = 0) (hv0 : degree oS oS (Prod.fst ∘ v) = 0) :
    (HomologicalOrientation.prod Complex.finrank_real_complex hoS hoS).intersectionForm
        finrank_real_complex_prod rfl
      ((hoS).mapFundamentalClass Complex.finrank_real_complex u)
      ((hoS).mapFundamentalClass Complex.finrank_real_complex v) =
      degree oS oS (Prod.fst ∘ u) * degree oS oS (Prod.snd ∘ v) := by
  let e : OnePoint ℂ ≃ₜ TopCat.sphere.{0} 2 :=
    (onePointEquivSphereOfFinrankEq (ι := Fin (2 + 1)) (V := ℂ) (by simp)).trans
      Homeomorph.ulift.symm
  have h₁ : (hoS).mapFundamentalClass Complex.finrank_real_complex u =
      degree oS oS (Prod.fst ∘ u) • (hoS).mapFundamentalClass Complex.finrank_real_complex
        ((ContinuousMap.id (OnePoint ℂ)).prodMk (ContinuousMap.const _ OnePoint.infty)) := by
    have hn := (ContMDiff.degree_onePoint_eq_zero_iff_nullhomotopic
      (u := ContinuousMap.snd.comp u) (contMDiff_snd.comp hu)).1 hu0
    rw [(hoS).mapFundamentalClass_eq_of_homotopic _ (hn.homotopic_prodMk_const OnePoint.infty)]
    refine ((hoS).mapFundamentalClass_comp_eq_degree_smul hoS Complex.finrank_real_complex
      Complex.finrank_real_complex ((ContinuousMap.id (OnePoint ℂ)).prodMk
        (ContinuousMap.const _ OnePoint.infty)) (ContinuousMap.fst.comp u)).trans ?_
    rw [degree_complexHomologicalOrientation_onePoint (contMDiff_fst.comp hu)]
    rfl
  have h₂ : (hoS).mapFundamentalClass Complex.finrank_real_complex v =
      degree oS oS (Prod.snd ∘ v) • (hoS).mapFundamentalClass Complex.finrank_real_complex
        ((ContinuousMap.const _ OnePoint.infty).prodMk (ContinuousMap.id (OnePoint ℂ))) := by
    have hn := (ContMDiff.degree_onePoint_eq_zero_iff_nullhomotopic
      (u := ContinuousMap.fst.comp v) (contMDiff_fst.comp hv)).1 hv0
    rw [(hoS).mapFundamentalClass_eq_of_homotopic _ (hn.homotopic_const_prodMk OnePoint.infty)]
    refine ((hoS).mapFundamentalClass_comp_eq_degree_smul hoS Complex.finrank_real_complex
      Complex.finrank_real_complex ((ContinuousMap.const _ OnePoint.infty).prodMk
        (ContinuousMap.id (OnePoint ℂ))) (ContinuousMap.snd.comp v)).trans ?_
    rw [degree_complexHomologicalOrientation_onePoint (contMDiff_snd.comp hv)]
    rfl
  have h := intersectionForm_prod_mapFundamentalClass_prodMk_const_const_prodMk hoS hoS
    Complex.finrank_real_complex Complex.finrank_real_complex e e OnePoint.infty
      OnePoint.infty
  rw [h₁, h₂]
  simp only [map_zsmul, LinearMap.smul_apply, h, smul_eq_mul, mul_one]
  exact mul_comm _ _

/-! ### Embedded spheres of the two ruling classes -/

variable {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
  {m n : ℤ} {u v : NonconstantMap (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)} {z w : OnePoint ℂ}

/-- Embedded pseudoholomorphic spheres of bidegrees `(1, 0)` and `(0, 1)` have distinct images,
since the first component of the second sphere is null-homotopic and that of the first sphere is
not, and they have intersection number one. -/
private theorem range_ne_and_abs_intersectionForm_homologyClass_eq_one
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J 1 0)
    (hv : Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J 0 1)
    {f g : SmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (OnePoint ℂ) (OnePoint ℂ × OnePoint ℂ)}
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J f)
    (hg : IsPseudoholomorphic (ofComplexManifold ℂ (OnePoint ℂ)) J g) (hfu : ⇑f = u)
    (hgv : ⇑g = v) :
    range f ≠ range g ∧
      |(HomologicalOrientation.prod Complex.finrank_real_complex hoS hoS).intersectionForm
        finrank_real_complex_prod rfl
        (EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding f hf).homologyClass
        (EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding g hg).homologyClass| = 1 := by
  obtain ⟨hus, -, hu₁, hu₂⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hu
  obtain ⟨hvs, -, hv₁, hv₂⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hv
  set C := EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding f hf
  set D := EmbeddedPseudoholomorphicCurve.ofSmoothEmbedding g hg
  constructor
  · intro h
    -- Otherwise `u` is a reparametrization of `v`, whose first component is null-homotopic.
    let σ : C(OnePoint ℂ, OnePoint ℂ) := ⟨C.reparam D h, (C.reparam D h).continuous⟩
    have hσ : ContinuousMap.fst.comp u.toContinuousMap =
        (ContinuousMap.fst.comp v.toContinuousMap).comp σ := ContinuousMap.ext fun x ↦
      congrArg Prod.fst ((congrFun hfu x).symm.trans
        ((C.toFun_reparam D h x).symm.trans (congrFun hgv _)))
    have hn := ((ContMDiff.degree_onePoint_eq_zero_iff_nullhomotopic
      (u := ContinuousMap.fst.comp v.toContinuousMap)
      (contMDiff_fst.comp (hvs.of_le (by simp)))).1 hv₁).comp_left σ
    rw [← hσ] at hn
    have h0 := (ContMDiff.degree_onePoint_eq_zero_iff_nullhomotopic
      (u := ContinuousMap.fst.comp u.toContinuousMap)
      (contMDiff_fst.comp (hus.of_le (by simp)))).2 hn
    exact one_ne_zero (hu₁.symm.trans h0)
  · have hCu : C.toContinuousMap = u.toContinuousMap :=
      ContinuousMap.ext fun x ↦ (congrFun C.coe_toContinuousMap x).trans (congrFun hfu x)
    have hDv : D.toContinuousMap = v.toContinuousMap :=
      ContinuousMap.ext fun x ↦ (congrFun D.coe_toContinuousMap x).trans (congrFun hgv x)
    rw [EmbeddedPseudoholomorphicCurve.homologyClass_def,
      EmbeddedPseudoholomorphicCurve.homologyClass_def, hCu, hDv]
    refine (congrArg abs (ContMDiff.intersectionForm_prod_mapFundamentalClass_eq_degree_mul_degree
      (u := u.toContinuousMap) (v := v.toContinuousMap) (hus.of_le (by simp))
      (hvs.of_le (by simp)) hu₂ hv₁)).trans ?_
    exact (congrArg abs (congrArg₂ (· * ·) hu₁ hv₂)).trans (by norm_num)

open EmbeddedPseudoholomorphicCurve in
/-- Embedded spheres of bidegrees `(1, 0)` and `(0, 1)` meet in one point, transversally. -/
private theorem existsUnique_and_isCompl_of_one_zero
    (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J 1 0)
    (hv : Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J 0 1)
    (hue : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u)
    (hve : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ v) :
    (∃! x, x ∈ range u ∩ range v) ∧ ∀ s t, u s = v t →
      IsCompl ((mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) u s).range : Submodule ℝ (ℂ × ℂ))
        ((mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) v t).range : Submodule ℝ (ℂ × ℂ)) := by
  obtain ⟨hus, huh, -⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hu
  obtain ⟨hvs, hvh, -⟩ := mk_mem_bidegreeMarkedSphereModuli_iff.1 hv
  obtain ⟨hne, h1⟩ := range_ne_and_abs_intersectionForm_homologyClass_eq_one hu hv
    (f := ⟨⟨u, hus⟩, hue⟩) (g := ⟨⟨v, hvs⟩, hve⟩) huh hvh rfl rfl
  have := ChartedSpace.secondCountable_of_sigmaCompact (ℂ × ℂ) (OnePoint ℂ × OnePoint ℂ)
  exact ⟨existsUnique_mem_range_inter_range_of_abs_intersectionForm_homologyClass_eq_one
      _ finrank_real_complex_prod _ _ hne h1, fun s t hst ↦
    isCompl_range_mfderiv_of_abs_intersectionForm_homologyClass_le_one
      (ofSmoothEmbedding ⟨⟨u, hus⟩, hue⟩ huh) finrank_real_complex_prod _
      (ofSmoothEmbedding ⟨⟨v, hvs⟩, hve⟩ hvh) hne h1.le (a := s) (b := t) hst⟩

/-- **Embedded spheres of the two ruling classes meet exactly once.** For any almost complex
structure `J` on `S² × S²`, an embedded `J`-holomorphic sphere of bidegree `(m, n)` and one of
bidegree `(n, m)`, where `(m, n)` is `(1, 0)` or `(0, 1)`, have exactly one common point. -/
theorem existsUnique_mem_range_inter_range_of_mk_mem_bidegreeMarkedSphereModuli (hmn : m * n = 0)
    (hadd : m + n = 1) (hu : Quotient.mk _ (u, z) ∈ bidegreeMarkedSphereModuli J m n)
    (hv : Quotient.mk _ (v, w) ∈ bidegreeMarkedSphereModuli J n m)
    (hue : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u)
    (hve : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ v) :
    ∃! x, x ∈ range u ∩ range v := by
  rcases mul_eq_zero.1 hmn with rfl | rfl
  · obtain rfl : n = 1 := by omega
    rw [inter_comm]
    exact (existsUnique_and_isCompl_of_one_zero hv hu hve hue).1
  · obtain rfl : m = 1 := by omega
    exact (existsUnique_and_isCompl_of_one_zero hu hv hue hve).1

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
      ((mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) v t).range : Submodule ℝ (ℂ × ℂ)) := by
  rcases mul_eq_zero.1 hmn with rfl | rfl
  · obtain rfl : n = 1 := by omega
    exact ((existsUnique_and_isCompl_of_one_zero hv hu hve hue).2 t s hst.symm).symm
  · obtain rfl : m = 1 := by omega
    exact (existsUnique_and_isCompl_of_one_zero hu hv hue hve).2 s t hst

end TauCeti
