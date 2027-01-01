/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.Abundant.FiberedFamily
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.Geometry.Manifold.Instances.Stiefel
import TauCeti.AlgebraicTopology.Singular.Fibration.FiberInclusion
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.AlgebraicTopology.Sphere.Puncture
import TauCeti.AlgebraicTopology.Sphere.Stiefel.EvenSphere
import TauCeti.AlgebraicTopology.Sphere.Stiefel.SphereFamily
import TauCeti.Geometry.Manifold.Instances.Stiefel.Projection
import TauCeti.Geometry.Manifold.Orientation.Stiefel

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

No fundamental class of `V₃(E)` is needed. The part of `V₃(E)` off the fiber over `x` lies over the
contractible punctured sphere, so it has the homology of a fiber, which vanishes above the
dimension `2n - 3` of the fiber. By the exact sequence of the pair, every class of the local
homology `H_{3n-3}(V₃(E), V₃(E) ∖ V₂(x^⊥); ℤ) ≅ H_{2n-3}(V₂(x^⊥); ℤ)` is then the localization of
a class of `V₃(E)`, and the criterion for fibered families
(`TauCeti.isAbundantWithTwoSpheres_of_fiberedFamily`, Proposition 6.15) applies to a class whose
localization is `μ`.

## Main results

* `TauCeti.exists_isFundamentalClass_stiefel_two`: the Stiefel manifold of orthonormal two-frames
  of an inner product space of dimension `n + 2` has an integral fundamental class in degree
  `2n + 1`.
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

/-- **Stiefel manifolds of two-frames have integral fundamental classes.** If `W` has dimension
`n + 2`, the Stiefel manifold `V₂(W)`, of dimension `d = 2n + 1`, has an integral fundamental class,
that of its normal orientation `Orientation.stiefelTwoOrientation`. -/
theorem exists_isFundamentalClass_stiefel_two {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {n d : ℕ} (hW : finrank ℝ W = n + 2) (hd : d = 2 * n + 1) :
    ∃ μ : ((TopCat.toSSet.obj (TopCat.of (stiefel W 2))).homology (ModuleCat.of ℤ ℤ) d :
      ModuleCat.{0} ℤ), IsFundamentalClass μ := by
  subst hd
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_eq_succ hW
  have : Fact (finrank ℝ W = n + 1 + 1) := ⟨hW⟩
  have h2 : finrank ℝ (Fin 2 → W) = 2 * n + 4 := by
    rw [finrank_pi_fintype, Fin.sum_univ_two, hW]
    omega
  let o := (finBasisOfFinrankEq ℝ (Fin 2 → W) h2).orientation.stiefelTwoOrientation
  let h := o.toHomologicalOrientation finrank_stiefelTwoModel
  exact ⟨_, h.isFundamentalClass_intFundamentalClass finrank_stiefelTwoModel⟩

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
  refine ⟨((singularHomologyFunctor (ModuleCat.{0} ℤ) (4 * m + 1)).map uliftIntIso.inv).app
    (TopCat.of (stiefel (ℝ ∙ (p : E))ᗮ 2)) μ, fun h0 ↦
      singularHomologyMap_stiefelDoubleLoop_ne_zero p hE hm hμ ?_⟩
  -- Change of coefficients commutes with the map induced by the double loops.
  have hnat := ConcreteCategory.congr_hom
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (4 * m + 1)).map uliftIntIso.inv).naturality
      (TopCat.ofHom ⟨stiefelDoubleLoop p, continuous_stiefelDoubleLoop p⟩ :
        TopCat.of (stiefel (ℝ ∙ (p : E))ᗮ 2) ⟶
          TopCat.of
            ((⟨sphere (0 : E) 1, p⟩ : BasedTopologicalSpace).iteratedLoopSpace 2).carrier)) μ
  exact (ConcreteCategory.bijective_of_isIso
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (4 * m + 1)).map uliftIntIso.inv).app _)).1
      ((hnat.trans h0).trans (map_zero _).symm)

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

/-- Off the fiber over `x`, the space `V₃(E)` of orthonormal triples has no homology in degree
`3n - 4`, `n = 2m + 2`: it lies over the contractible punctured sphere, so it has the homology of
the fiber over `-x`, a manifold of dimension `2n - 3`. -/
private theorem isZero_singularHomology_stiefelThreeProj_compl {m : ℕ}
    (hE : finrank ℝ E = 2 * m + 3) (x : sphere (0 : E) 1) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (6 * m + 2)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of ((stiefelThreeProj E ⁻¹' {x})ᶜ : Set (TopCat.of (stiefel E 3))))) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : Fact (finrank ℝ E = 2 * m + 2 + 1) := ⟨hE⟩
  have hx : -x ∈ ({x}ᶜ : Set (sphere (0 : E) 1)) := by
    simpa [eq_comm] using ne_neg_of_mem_unit_sphere ℝ x
  have : ContractibleSpace ({x}ᶜ : Set (sphere (0 : E) 1)) :=
    contractibleSpace_sphere_compl_singleton x
  -- Over the contractible punctured sphere, the fiber over `-x` carries the homology.
  have hiso := TopCat.isIso_singularHomologyMap_preimageInclusion ℤ (n := 6 * m + 3)
    (p := ⟨stiefelProj E 3 0, continuous_stiefelProj 0⟩)
    (TopCat.mem_serreFibrations_restrictPreimage
      (TopCat.mem_serreFibrations_stiefelProj_zero E 2) _) hx (fun _ _ ↦ inferInstance)
    (m := 6 * m + 2) (by omega)
  -- That fiber is `V₂((-x)^⊥)`, of dimension `4m + 1 < 6m + 2`.
  have : Fact (finrank ℝ (ℝ ∙ ((-x : sphere (0 : E) 1) : E))ᗮ = 2 * m + 1 + 1) :=
    ⟨Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere (-x))⟩
  have hF := (isZero_singularHomology_of_lt (ModuleCat.of ℤ ℤ)
    (M := stiefel (ℝ ∙ ((-x : sphere (0 : E) 1) : E))ᗮ 2) (k := 6 * m + 2)
    (finrank_stiefelTwoModel (E := (ℝ ∙ ((-x : sphere (0 : E) 1) : E))ᗮ) (n := 2 * m))
    (by omega)).of_iso
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (6 * m + 2)).obj (ModuleCat.of ℤ ℤ)).mapIso
        (stiefelThreeFiberIso (-x))).symm
  have hZ := hF.of_iso (asIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (6 * m + 2)).obj
    (ModuleCat.of ℤ ℤ)).map (ContinuousMap.preimageInclusion
      ⟨stiefelProj E 3 0, continuous_stiefelProj 0⟩ hx))).symm
  -- Pass to the coefficients `ULift ℤ`, and to the complement of the fiber over `x`.
  exact (hZ.of_iso (((singularHomologyFunctor (ModuleCat.{0} ℤ) (6 * m + 2)).mapIso
    uliftIntIso).app _)).of_iso (((singularHomologyFunctor (ModuleCat.{0} ℤ)
      (6 * m + 2)).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso
        (TopCat.isoOfHomeo (Homeomorph.setCongr (preimage_compl (s := {x})))))

/-- In degree `3n - 3`, `n = 2m + 2`, every class of the local homology of `V₃(E)` along the fiber
over `x` is the localization of a class of `V₃(E)`. -/
private theorem epi_fiberLocalization_stiefelThreeProj {m : ℕ} (hE : finrank ℝ E = 2 * m + 3)
    (x : sphere (0 : E) 1) :
    Epi (fiberLocalization (ModuleCat.of ℤ (ULift.{0} ℤ)) (stiefelThreeProj E) x (6 * m + 3)) :=
  (TopPair.singularHomology_exact_relative _ _ (6 * m + 3) (6 * m + 2)).epi_f
    ((isZero_singularHomology_stiefelThreeProj_compl hE x).eq_of_tgt _ _)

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
at every point, witnessed by a class of degree `3n - 3` of the two-spheres
`TauCeti.stiefelSphereFamily` of all orthonormal triples. -/
theorem isAbundantWithTwoSpheres_sphere_of_even {m : ℕ} (hE : finrank ℝ E = 2 * m + 3)
    (hm : m ≠ 0) (x : sphere (0 : E) 1) :
    IsAbundantWithTwoSpheres (sphere (0 : E) 1) (2 * m + 2) x := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : Fact (finrank ℝ E = 2 * m + 2 + 1) := ⟨hE⟩
  -- A chart of the sphere at `x`: stereographic projection from `-x`.
  obtain ⟨e, hb⟩ : ∃ e : OpenPartialHomeomorph (sphere (0 : E) 1)
      (EuclideanSpace ℝ (Fin (2 * m + 2))), x ∈ e.source :=
    ⟨stereographic' (2 * m + 2) (-x), by
      rw [stereographic'_source]
      simpa using ne_neg_of_mem_unit_sphere ℝ x⟩
  obtain ⟨ε, hε₀, hε⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source hb)
  have hπ : TopCat.serreFibrations (stiefelThreeProj E) :=
    TopCat.mem_serreFibrations_stiefelProj_zero E 2
  have hdim : 4 * m + 1 + finrank ℝ (EuclideanSpace ℝ (Fin (2 * m + 2))) = 6 * m + 3 := by
    rw [finrank_euclideanSpace_fin]
    omega
  -- A class of `V₃(E)` whose shriek is a class of the fiber not killed by the family.
  obtain ⟨c, hc⟩ := exists_map_preimageMap_stiefelSphereFamilyHom_ne_zero hE hm x
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let j := TopCat.singularHomologyComplFiberIso (E := TopCat.of (stiefel E 3))
    (B := TopCat.of (sphere (0 : E) 1)) (p := stiefelThreeProj E) R e hb hε hε₀ hπ (4 * m + 1)
      (6 * m + 3) hdim
  have := epi_fiberLocalization_stiefelThreeProj hE x
  have hs : Function.Surjective fun A ↦
      j.hom.hom ((fiberLocalization R (stiefelThreeProj E) x (6 * m + 3)).hom A) :=
    ((ModuleCat.epi_iff_surjective j.hom).1 inferInstance).comp
      ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  obtain ⟨A, rfl⟩ := hs c
  have hab := isAbundantWithTwoSpheres_of_fiberedFamily (S := TopCat.of (stiefel E 3))
    (π := stiefelThreeProj E) e hb hε hε₀ hπ (stiefelSphereFamilyHom_comp E) (by omega) hdim
      (A := A) hc
  rwa [finrank_euclideanSpace_fin] at hab

end TauCeti
