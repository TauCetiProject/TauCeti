/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.Abundant.FiberedFamily
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Stiefel
import TauCeti.AlgebraicTopology.Sphere.Stiefel.EvenSphere
import TauCeti.AlgebraicTopology.Sphere.Stiefel.SphereFamily
import TauCeti.Geometry.Manifold.Instances.Stiefel.Projection

/-!
# Even-dimensional spheres are abundant with 2-spheres

**Theorem** (Barraud–Damian–Humilière–Oancea, Propositions 6.15 and 6.17). For even `n ≥ 4`, the
sphere `Sⁿ` is abundant with 2-spheres, at every base point
(`TauCeti.isAbundantWithTwoSpheres_sphere_of_even`).

The family of two-spheres is `TauCeti.stiefelSphereFamily`, of the source's Example 6.16: its
parameter space is the Stiefel manifold `V₃(E)` of orthonormal triples, which projects to `Sⁿ`
with fiber over `x` the Stiefel manifold `V₂(x^⊥)` of dimension `2n - 3`. The double loops of the
fiber send an integral fundamental class `μ` of `V₂(x^⊥)` to a nonzero class of
`H_{2n-3}(Ω²Sⁿ; ℤ)` (Proposition 6.17, `TauCeti.singularHomologyMap_stiefelDoubleLoop_ne_zero`).

No fundamental class of `V₃(E)` is needed. The homology of the fiber over `-x` vanishes above its
dimension `2n - 3`, in particular in degree `3n - 4`, so every class of the local homology
`H_{3n-3}(V₃(E), V₃(E) ∖ V₂(x^⊥); ℤ) ≅ H_{2n-3}(V₂(x^⊥); ℤ)` is the localization of a class of
`V₃(E)`. Thus a class of `V₃(E)` of degree `3n - 3` whose localization is `μ` witnesses the
abundance. This localization step is shared with the family of two-spheres of two tangent fields:
both apply `TauCeti.isAbundantWithTwoSpheres_sphere_of_fiberedFamily` of
`TauCeti.AlgebraicTopology.Sphere.Abundant.FiberedFamily`, the criterion for a family of two-spheres
over a sphere.

## Main results

* `TauCeti.isAbundantWithTwoSpheres_sphere_of_even`: the unit sphere `Sⁿ` of a real inner product
  space of dimension `n + 1` is abundant with 2-spheres at every point, for even `n ≥ 4`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4.2, Example 6.16 and
  Propositions 6.15 and 6.17.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric Module Set

namespace TauCeti

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- With coefficients `ULift ℤ`, the double loops of the frames of `p^⊥` send some class of
`V₂(p^⊥)` in the top degree to a nonzero class (Proposition 6.17). -/
private theorem exists_map_stiefelDoubleLoop_ne_zero {m : ℕ} (hE : finrank ℝ E = 2 * m + 3)
    (hm : m ≠ 0) (p : sphere (0 : E) 1) :
    ∃ μ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (4 * m + 1)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (stiefel (ℝ ∙ (p : E))ᗮ 2)),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (4 * m + 1)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom ⟨stiefelDoubleLoop p, continuous_stiefelDoubleLoop p⟩ :
            TopCat.of (stiefel (ℝ ∙ (p : E))ᗮ 2) ⟶
              TopCat.of
                ((⟨sphere (0 : E) 1, p⟩ : BasedTopologicalSpace).iteratedLoopSpace 2).carrier)).hom
        μ ≠ 0 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : Fact (finrank ℝ E = 2 * m + 2 + 1) := ⟨hE⟩
  obtain ⟨μ, hμ⟩ := exists_isFundamentalClass_stiefel_two (W := (ℝ ∙ (p : E))ᗮ) (n := 2 * m)
    (d := 4 * m + 1)
    (Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere p)) (by omega)
  obtain ⟨c, rfl⟩ := (uliftIntHomologyIso (TopCat.of (stiefel (ℝ ∙ (p : E))ᗮ 2))
    (4 * m + 1)).toLinearEquiv.surjective μ
  exact ⟨c, fun h0 ↦ singularHomologyMap_stiefelDoubleLoop_ne_zero p hE hm hμ
    ((homologyMap_apply_eq_zero_iff_uliftIntHomologyIso_hom _ _ c).1 h0)⟩

/-- The fiber of `V₃(E) → Sⁿ` over `x` is the Stiefel manifold `V₂(x^⊥)`, as objects of
`TopCat`. -/
private def stiefelThreeFiberIso (x : sphere (0 : E) 1) :
    TopCat.of (stiefel (ℝ ∙ (x : E))ᗮ 2) ≅ TopCat.of (stiefelProj E 3 0 ⁻¹' {x}) :=
  TopCat.isoOfHomeo (X := TopCat.of (stiefel (ℝ ∙ (x : E))ᗮ 2))
    (Y := TopCat.of (stiefelProj E 3 0 ⁻¹' {x})) (stiefelFrameHomeomorph x 2)

variable (E) in
/-- The projection `V₃(E) → Sⁿ` to the first vector, as a morphism of `TopCat`. -/
private abbrev stiefelThreeProj :
    TopCat.of (stiefel E 3) ⟶ TopCat.of (sphere (0 : E) 1) :=
  TopCat.ofHom ⟨stiefelProj E 3 0, continuous_stiefelProj 0⟩

/-- The fiber of `V₃(E) → S^{n+2}` over `x`, a manifold of dimension `2n + 1`, has no homology
above that dimension. -/
private theorem isZero_singularHomology_stiefelThreeProj_fiber {n q : ℕ}
    (hE : finrank ℝ E = n + 3) (x : sphere (0 : E) 1) (hq : 2 * n + 1 < q) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (stiefelProj E 3 0 ⁻¹' {x}))) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : Fact (finrank ℝ E = n + 2 + 1) := ⟨hE⟩
  have : Fact (finrank ℝ (ℝ ∙ (x : E))ᗮ = n + 1 + 1) :=
    ⟨Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere x)⟩
  exact (isZero_singularHomology_of_lt (ModuleCat.of ℤ ℤ)
    (M := stiefel (ℝ ∙ (x : E))ᗮ 2) (k := q)
    (finrank_stiefelTwoModel (E := (ℝ ∙ (x : E))ᗮ) (n := n)) hq).of_iso
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).mapIso
        (stiefelThreeFiberIso x)).symm

variable (E) in
/-- The family of two-spheres `TauCeti.stiefelSphereFamily`, as a morphism of `TopCat`. -/
private abbrev stiefelSphereFamilyHom :
    TopCat.of (stiefel E 3) ⟶ TopCat.of C(Sphere2, sphere (0 : E) 1) :=
  TopCat.ofHom stiefelSphereFamily

variable (E) in
private theorem stiefelSphereFamilyHom_comp :
    stiefelSphereFamilyHom E ≫ TopCat.ofHom (mappingSpaceEval Sphere2.north) =
      stiefelThreeProj E :=
  TopCat.hom_ext (ContinuousMap.ext (congrFun mappingSpaceEval_comp_stiefelSphereFamily))

/-- Over `x`, the family of two-spheres is the family of based two-spheres
`TauCeti.stiefelSphereFamilyFiber`. -/
private theorem preimageMap_stiefelSphereFamilyHom (x : sphere (0 : E) 1) :
    (stiefelSphereFamilyHom E).preimageMap (stiefelSphereFamilyHom_comp E)
        ({x} : Set (sphere (0 : E) 1)) =
      (stiefelThreeFiberIso x).inv ≫
        TopCat.ofHom (stiefelSphereFamilyFiber x) ≫
          (TopCat.isoOfHomeo (basedMapHomeomorphPreimage Sphere2.north x)).hom := by
  ext z a
  rw [TopCat.Hom.coe_preimageMap_apply]
  simp only [TopCat.hom_ofHom, TopCat.isoOfHomeo_hom, TopCat.hom_comp, ContinuousMap.comp_apply,
    Homeomorph.coe_toContinuousMap, coe_basedMapHomeomorphPreimage_apply]
  exact (congrArg (fun q ↦ (stiefelSphereFamily q a : E))
    (stiefelFrameIncl_stiefelFrameHomeomorph_symm x 2 z).symm).trans
      (congrArg (fun f ↦ (f a : E)) (stiefelSphereFamily_stiefelFrameIncl x _))

/-- Some class of the fiber of `V₃(E) → Sⁿ` over `x`, in the top degree, is sent by the family of
two-spheres to a nonzero class. -/
private theorem exists_map_preimageMap_stiefelSphereFamilyHom_ne_zero {m : ℕ}
    (hE : finrank ℝ E = 2 * m + 3) (hm : m ≠ 0) (x : sphere (0 : E) 1) :
    ∃ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (4 * m + 1)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (stiefelThreeProj E ⁻¹' {x})),
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (4 * m + 1)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map ((stiefelSphereFamilyHom E).preimageMap
          (stiefelSphereFamilyHom_comp E) ({x} : Set (sphere (0 : E) 1)))).hom c ≠ 0 := by
  obtain ⟨μ, hμ⟩ := exists_map_stiefelDoubleLoop_ne_zero hE hm x
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) (4 * m + 1)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))
  let f := TopCat.ofHom (stiefelSphereFamilyFiber x)
  let i := stiefelThreeFiberIso x
  let b := TopCat.isoOfHomeo
    (X := TopCat.of (BasedMap Sphere2 (sphere (0 : E) 1) Sphere2.north x))
    (Y := TopCat.of (mappingSpaceEval Sphere2.north ⁻¹' {x} : Set C(Sphere2, sphere (0 : E) 1)))
    (basedMapHomeomorphPreimage Sphere2.north x)
  refine ⟨(H.map i.hom).hom μ, fun h0 ↦ hμ ?_⟩
  have hc : i.hom ≫ (stiefelSphereFamilyHom E).preimageMap (stiefelSphereFamilyHom_comp E)
      ({x} : Set (sphere (0 : E) 1)) = f ≫ b.hom := by
    rw [preimageMap_stiefelSphereFamilyHom, i.hom_inv_id_assoc]
  have h1 : (H.map b.hom).hom ((H.map f).hom μ) = 0 :=
    (ConcreteCategory.congr_hom ((H.map_comp _ _).symm.trans
      ((congrArg H.map hc.symm).trans (H.map_comp _ _))) μ).trans h0
  have h2 : (H.map f).hom μ = 0 :=
    (ConcreteCategory.bijective_of_isIso (H.map b.hom)).1 (h1.trans (map_zero _).symm)
  -- The double loops are the based two-spheres, read in the iterated loop space.
  have hd : (TopCat.ofHom ⟨stiefelDoubleLoop x, continuous_stiefelDoubleLoop x⟩ :
        TopCat.of (stiefel (ℝ ∙ (x : E))ᗮ 2) ⟶
          TopCat.of ((⟨sphere (0 : E) 1, x⟩ : BasedTopologicalSpace).iteratedLoopSpace 2).carrier) =
      f ≫ (TopCat.isoOfHomeo (BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace 2
        ⟨sphere (0 : E) 1, x⟩ Sphere2.north)).hom :=
    TopCat.ext fun y ↦
      (basedMapSphereHomeomorphIteratedLoopSpace_stiefelSphereFamilyFiber x y).symm
  rw [hd, H.map_comp]
  rw [ConcreteCategory.comp_apply, h2, map_zero]

/-- **Even-dimensional spheres are abundant with 2-spheres** (Barraud–Damian–Humilière–Oancea,
Propositions 6.15 and 6.17). Let `Sⁿ` be the unit sphere of a real inner product space of dimension
`n + 1 = 2m + 3`, so that `n = 2m + 2` is even, with `m ≠ 0`. Then `Sⁿ` is abundant with 2-spheres
at every point. -/
theorem isAbundantWithTwoSpheres_sphere_of_even {m : ℕ} (hE : finrank ℝ E = 2 * m + 3)
    (hm : m ≠ 0) (x : sphere (0 : E) 1) :
    IsAbundantWithTwoSpheres (sphere (0 : E) 1) (2 * m + 2) x := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  -- A class of the fiber over `x` not killed by the family.
  obtain ⟨c, hc⟩ := exists_map_preimageMap_stiefelSphereFamilyHom_ne_zero hE hm x
  exact isAbundantWithTwoSpheres_sphere_of_fiberedFamily (S := TopCat.of (stiefel E 3))
    (π := stiefelThreeProj E) (TopCat.mem_serreFibrations_stiefelProj_zero E 2) (k := 4 * m + 1)
    (q := 6 * m + 2) hE (by omega) (by omega) (stiefelSphereFamilyHom_comp E) x
    (isZero_singularHomology_stiefelThreeProj_fiber (n := 2 * m) hE (-x) (by omega)) hc

end TauCeti
