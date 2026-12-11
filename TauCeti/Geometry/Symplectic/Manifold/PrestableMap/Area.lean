/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FundamentalClass
public import TauCeti.Geometry.Manifold.SmoothSingular.Sphere
public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap.Class

/-!
# The areas of the components of a genus-zero map are read off its class

Let `u : Σ i, C i → M` be a continuous map from the normalization of a nodal curve of genus zero,
each component `C i` being biholomorphic to the Riemann sphere through some `e i : ℂℙ¹ ≃ C i`, to
a compact boundaryless manifold `M`, and let `φ` be a closed `C¹` two-form on `M`. The area of the
component `i` is the integral of `φ` over the class in `π₂(M)` of the sphere
`u ∘ ι_i ∘ e i`, read through the standard sphere `TauCeti.riemannSphereSquare` of the Riemann
sphere. This file shows that the total area of `u` depends only on its class
`TauCeti.normalizationClass u ∈ H₂(M; ℤ)`: two such maps with the same class have the same total
area (`TauCeti.sum_sphereIntegral_eq_sum_sphereIntegral_of_normalizationClass_eq`), and if `u` has
the class `v_*[S²]` of a single sphere `v : ℂℙ¹ → M` with its complex orientation, then the areas
of the components of `u` add up to the area of `v`
(`TauCeti.sum_sphereIntegral_eq_of_normalizationClass_eq`).

The class of `u` is the sum of the images of the fundamental classes of its components
(`TauCeti.normalizationClass_eq_sum`), which are carried by the biholomorphisms `e i` to images of
the fundamental class `[S²]` of the Riemann sphere
(`Diffeomorph.mapFundamentalClass_complexHomologicalOrientation_comp`). Read with integer
coefficients, the image `w_*[S²]` of the fundamental class under any map `w` of the Riemann sphere
is `ε` times the Hurewicz class of the sphere `w`, for one sign `ε = ±1`
(`TauCeti.exists_uliftIntIso_mapFundamentalClass_eq_zsmul`), and the integrals of `φ` over spheres
factor through the Hurewicz map by a homomorphism `P : H₂(M; ℤ) → F`
(`TauCeti.exists_addMonoidHom_hurewiczIntHom_eq_sphereIntegralHom`). Applying `P` to the equality
of classes gives `ε ∑ᵢ area(u ∘ ι_i ∘ e i) = ε area(v)`, and the sign cancels; likewise for two
maps of the same class.

Replacing `P` by `ε P` removes the sign: some homomorphism `P : H₂(M; ℤ) → F` takes the class
`w_*[S²]` of every sphere `w` to the integral of `φ` over `w`
(`TauCeti.exists_addMonoidHom_map_mapFundamentalClass_eq_sphereIntegral`), and every such `P` takes
the class of `u` to the total area of `u`
(`TauCeti.map_normalizationClass_eq_sum_sphereIntegral`).

For a symplectic form and pseudoholomorphic components, these areas are the energies of the
components, which is how the components of a genus-zero stable map in a given class are
constrained; see
`TauCeti.ComplexProjectiveSpace.exists_injective_and_forall_eq_of_normalizationClass_eq` for the
line class of complex projective space.

## Main results

* `TauCeti.sum_sphereIntegral_eq_sum_sphereIntegral_of_normalizationClass_eq`: two genus-zero maps
  with the same class have the same total area.
* `TauCeti.sum_sphereIntegral_eq_of_normalizationClass_eq`: a genus-zero map with the class of a
  sphere `v` has total area the area of `v`.
* `TauCeti.sum_sphereIntegral_comp_eq_of_normalizationClass_eq`: the same, with the spheres of the
  components written `x ↦ u ⟨i, e i x⟩`.
* `TauCeti.exists_addMonoidHom_map_mapFundamentalClass_eq_sphereIntegral`: a homomorphism on
  `H₂(M; ℤ)` takes the class of every sphere to its area.
* `TauCeti.map_normalizationClass_eq_sum_sphereIntegral`: such a homomorphism takes the class of a
  genus-zero map to its total area.
* `TauCeti.comp_sigmaMk_comp_toHomeomorph`: the sphere `u ∘ ι_i ∘ e i` is `x ↦ u ⟨i, e i x⟩`.
* `TauCeti.contMDiff_comp_sigmaMk_comp`, `TauCeti.isPseudoholomorphic_comp_sigmaMk_comp`: that
  sphere is smooth, respectively pseudoholomorphic, when the component of `u` is.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), §5.1, for stable maps on nodal curves and their classes.
-/

public section

open CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Manifold ContDiff Topology Topology.Homotopy TauCeti.ComplexManifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type} [Fintype ι] {C : ι → Type} [∀ i, TopologicalSpace (C i)] [∀ i, T2Space (C i)]
  [∀ i, ChartedSpace ℂ (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) 1 (C i)] [∀ i, CompactSpace (C i)]
  {ι' : Type} [Fintype ι'] {C' : ι' → Type} [∀ j, TopologicalSpace (C' j)] [∀ j, T2Space (C' j)]
  [∀ j, ChartedSpace ℂ (C' j)] [∀ j, IsManifold 𝓘(ℂ, ℂ) 1 (C' j)] [∀ j, CompactSpace (C' j)]
  {φ : RoughForm I M F 2} {k : ℕ∞ω} [NeZero k]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Fintype ι] [∀ i, T2Space (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) 1 (C i)]
  [∀ i, CompactSpace (C i)] [NeZero k] in
/-- The sphere `u ∘ ι_i ∘ e i` of the component `i` of a map `u` out of the normalization, read on
the Riemann sphere through `e i`, is the map `x ↦ u ⟨i, e i x⟩`. -/
theorem comp_sigmaMk_comp_toHomeomorph (e : ∀ i, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i)
    (u : C((Σ i, C i), M)) (i : ι) :
    (u.comp ⟨Sigma.mk i, continuous_sigmaMk⟩).comp (e i).toHomeomorph.toContinuousMap =
      ⟨fun x ↦ u ⟨i, e i x⟩, u.continuous.comp (continuous_sigmaMk.comp (e i).continuous)⟩ :=
  ContinuousMap.ext fun _ ↦ by
    simp only [ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
      Diffeomorph.coe_toHomeomorph, ContinuousMap.coe_mk]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [Fintype ι] [∀ i, T2Space (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) 1 (C i)] [∀ i, CompactSpace (C i)] in
/-- If the component `i` of a map `u` out of the normalization is smooth, so is the sphere
`x ↦ u ⟨i, e i x⟩` read on the Riemann sphere through a biholomorphism `e i`. -/
theorem contMDiff_comp_sigmaMk_comp [∀ i, IsManifold 𝓘(ℂ, ℂ) ∞ (C i)]
    (e : ∀ i, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i) {u : C((Σ i, C i), M)} {i : ι}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ fun z : C i ↦ u ⟨i, z⟩) :
    ContMDiff 𝓘(ℝ, ℂ) I ∞ fun x : OnePoint ℂ ↦ u ⟨i, e i x⟩ := by
  have he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (e i) := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (MDifferentiable.contMDiff (n := ∞)
        ((e i).contMDiff.mdifferentiable (NeZero.ne k))).restrictScalars ℝ
  exact hu.comp he

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] [Fintype ι]
  [∀ i, T2Space (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) 1 (C i)] [∀ i, CompactSpace (C i)] in
/-- If the component `i` of a map `u` out of the normalization is pseudoholomorphic, so is the
sphere `x ↦ u ⟨i, e i x⟩` read on the Riemann sphere through a biholomorphism `e i`. -/
theorem isPseudoholomorphic_comp_sigmaMk_comp [∀ i, IsManifold 𝓘(ℂ, ℂ) ∞ (C i)]
    {J : SmoothAlmostComplexStructure I M} (e : ∀ i, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i)
    {u : C((Σ i, C i), M)} {i : ι}
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)) J
      fun z : C i ↦ u ⟨i, z⟩) :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J
      fun x : OnePoint ℂ ↦ u ⟨i, e i x⟩ :=
  hhol.comp (isPseudoholomorphic_ofComplexManifold_iff.2
    ((e i).contMDiff.mdifferentiable (NeZero.ne k)))

/-- If a homomorphism `P` on `H₂(M; ℤ)` is `ε` times the area on the class `w_*[S²]` of every
sphere `w`, then on the class of a genus-zero map `u` it is `ε` times the total area of `u`: the
class of `u` is the sum of the classes of its components, each the class of the sphere
`u ∘ ι_i ∘ e i`. -/
private theorem map_normalizationClass_eq_smul_sum
    {P : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ F} {ε : ℤ}
    (harea : ∀ w : C(OnePoint ℂ, M),
      P ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
          (TopCat.of M)).hom ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
            Complex.finrank_real_complex w)) =
        ε • sphereIntegral φ (w OnePoint.infty) (map w rfl ⟦riemannSphereSquare⟧))
    (e : ∀ i, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i) (u : C((Σ i, C i), M)) :
    P ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
        (TopCat.of M)).hom (normalizationClass u)) =
      ε • ∑ i, sphereIntegral φ (u ⟨i, e i OnePoint.infty⟩)
        (map ((u.comp ⟨Sigma.mk i, continuous_sigmaMk⟩).comp
          (e i).toHomeomorph.toContinuousMap) rfl ⟦riemannSphereSquare⟧) := by
  rw [normalizationClass_eq_sum, map_sum, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← (e i).mapFundamentalClass_complexHomologicalOrientation_comp, harea]
    -- The base point of the sphere `u ∘ ι_i ∘ e i` is `u ⟨i, e i ∞⟩` by evaluation.
    simp only [ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
      Diffeomorph.coe_toHomeomorph, ContinuousMap.coe_mk]

/-- There is a homomorphism `P` on `H₂(M; ℤ)` and a sign `ε = ±1` such that `P` is `ε` times the
area on the class `w_*[S²]` of every sphere `w`: the integrals of `φ` over spheres factor through
the Hurewicz map, and `w_*[S²]` is `ε` times the Hurewicz class of `w`. -/
private theorem exists_map_mapFundamentalClass_eq_smul (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) :
    ∃ (P : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ F) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ∀ w : C(OnePoint ℂ, M),
      P ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
          (TopCat.of M)).hom ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
            Complex.finrank_real_complex w)) =
        ε • sphereIntegral φ (w OnePoint.infty) (map w rfl ⟦riemannSphereSquare⟧) := by
  obtain ⟨P, hP⟩ := exists_addMonoidHom_hurewiczIntHom_eq_sphereIntegralHom hφ hdφ
  obtain ⟨ε, hε, hεw⟩ := exists_uliftIntIso_mapFundamentalClass_eq_zsmul
  exact ⟨P, ε, hε, fun w ↦ by rw [hεw, map_zsmul, hP, sphereIntegralHom_apply, toMul_ofMul]⟩

/-- **Genus-zero maps with the same class have the same total area.** Let `u : Σ i, C i → M` and
`u' : Σ j, C' j → M` be continuous maps from the normalizations of nodal curves whose components
are Riemann spheres, through biholomorphisms `e i : ℂℙ¹ ≃ C i` and `e' j : ℂℙ¹ ≃ C' j`, to a
compact boundaryless manifold `M`, and let `φ` be a closed `C¹` two-form on `M`. If `u` and `u'`
have the same class, then the integrals of `φ` over the spheres `u ∘ ι_i ∘ e i` add up to the sum
of the integrals of `φ` over the spheres `u' ∘ ι_j ∘ e' j`. -/
theorem sum_sphereIntegral_eq_sum_sphereIntegral_of_normalizationClass_eq
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (e : ∀ i, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i)
    (e' : ∀ j, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C' j) {u : C((Σ i, C i), M)}
    {u' : C((Σ j, C' j), M)} (h : normalizationClass u = normalizationClass u') :
    ∑ i, sphereIntegral φ (u ⟨i, e i OnePoint.infty⟩)
        (map ((u.comp ⟨Sigma.mk i, continuous_sigmaMk⟩).comp
          (e i).toHomeomorph.toContinuousMap) rfl ⟦riemannSphereSquare⟧) =
      ∑ j, sphereIntegral φ (u' ⟨j, e' j OnePoint.infty⟩)
        (map ((u'.comp ⟨Sigma.mk j, continuous_sigmaMk⟩).comp
          (e' j).toHomeomorph.toContinuousMap) rfl ⟦riemannSphereSquare⟧) := by
  obtain ⟨P, ε, hε, harea⟩ := exists_map_mapFundamentalClass_eq_smul hφ hdφ
  -- `ε = ±1` is a unit, so the sign cancels.
  refine (Int.isUnit_iff.2 hε).smul_left_cancel.1 ?_
  rw [← map_normalizationClass_eq_smul_sum harea e, ← map_normalizationClass_eq_smul_sum harea e',
    h]

/-- **The total area of a genus-zero map is determined by its class.** Let `u : Σ i, C i → M` be a
continuous map from the normalization of a nodal curve whose components are Riemann spheres,
through biholomorphisms `e i : ℂℙ¹ ≃ C i`, to a compact boundaryless manifold `M`, and let `φ` be
a closed `C¹` two-form on `M`. If the class of `u` is the class `v_*[S²]` of a map
`v : ℂℙ¹ → M` with the complex orientation of the Riemann sphere, then the integrals of `φ` over
the spheres `u ∘ ι_i ∘ e i` add up to the integral of `φ` over the sphere `v`. -/
theorem sum_sphereIntegral_eq_of_normalizationClass_eq (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) (e : ∀ i, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i)
    {u : C((Σ i, C i), M)} {v : C(OnePoint ℂ, M)}
    (h : normalizationClass u = (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
      Complex.finrank_real_complex v) :
    ∑ i, sphereIntegral φ (u ⟨i, e i OnePoint.infty⟩)
        (map ((u.comp ⟨Sigma.mk i, continuous_sigmaMk⟩).comp
          (e i).toHomeomorph.toContinuousMap) rfl ⟦riemannSphereSquare⟧) =
      sphereIntegral φ (v OnePoint.infty) (map v rfl ⟦riemannSphereSquare⟧) := by
  obtain ⟨P, ε, hε, harea⟩ := exists_map_mapFundamentalClass_eq_smul hφ hdφ
  -- `ε = ±1` is a unit, so the sign cancels.
  refine (Int.isUnit_iff.2 hε).smul_left_cancel.1 ?_
  rw [← map_normalizationClass_eq_smul_sum harea e, ← harea v, h]

/-- **The total area of a genus-zero map, read on its components.** The form of
`TauCeti.sum_sphereIntegral_eq_of_normalizationClass_eq` in which the sphere of the component `i`
is written `x ↦ u ⟨i, e i x⟩` (`TauCeti.comp_sigmaMk_comp_toHomeomorph`): if the class of `u` is
the class `v_*[S²]` of a sphere `v`, the integrals of `φ` over these spheres add up to the integral
of `φ` over `v`. -/
theorem sum_sphereIntegral_comp_eq_of_normalizationClass_eq (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) (e : ∀ i, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i)
    {u : C((Σ i, C i), M)} {v : C(OnePoint ℂ, M)}
    (h : normalizationClass u = (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
      Complex.finrank_real_complex v) :
    ∑ i, sphereIntegral φ (u ⟨i, e i OnePoint.infty⟩)
        (map ⟨fun x ↦ u ⟨i, e i x⟩, u.continuous.comp (continuous_sigmaMk.comp (e i).continuous)⟩
          rfl ⟦riemannSphereSquare⟧) =
      sphereIntegral φ (v OnePoint.infty) (map v rfl ⟦riemannSphereSquare⟧) := by
  simpa only [comp_sigmaMk_comp_toHomeomorph e u] using
    sum_sphereIntegral_eq_of_normalizationClass_eq hφ hdφ e h

/-- **An area homomorphism on second homology.** For a closed `C¹` two-form `φ` on a compact
boundaryless manifold `M`, some homomorphism `P : H₂(M; ℤ) → F` takes the class `w_*[S²]` of every
map `w` of the Riemann sphere, formed with the complex orientation, to the integral of `φ` over the
sphere `w`. Such a `P` is determined on the classes of genus-zero maps, by
`TauCeti.map_normalizationClass_eq_sum_sphereIntegral`. -/
theorem exists_addMonoidHom_map_mapFundamentalClass_eq_sphereIntegral (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) :
    ∃ P : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ F, ∀ w : C(OnePoint ℂ, M),
      P ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
          (TopCat.of M)).hom ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
            Complex.finrank_real_complex w)) =
        sphereIntegral φ (w OnePoint.infty) (map w rfl ⟦riemannSphereSquare⟧) := by
  obtain ⟨P, ε, hε, harea⟩ := exists_map_mapFundamentalClass_eq_smul hφ hdφ
  -- `ε • P` has the sign `ε * ε = 1`.
  refine ⟨ε • P, fun w ↦ ?_⟩
  rw [AddMonoidHom.smul_apply, harea, smul_smul]
  rcases hε with rfl | rfl <;> simp

/-- **The area of the class of a genus-zero map is the sum of the areas of its components.** Let
`u : Σ i, C i → M` be a continuous map from the normalization of a nodal curve whose components are
Riemann spheres, through biholomorphisms `e i : ℂℙ¹ ≃ C i`. If a homomorphism `P` on `H₂(M; ℤ)`
takes the class `w_*[S²]` of every sphere `w` to the integral of `φ` over `w`, then it takes the
class of `u` to the sum of the integrals of `φ` over the spheres `x ↦ u ⟨i, e i x⟩`. -/
theorem map_normalizationClass_eq_sum_sphereIntegral
    {P : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ F}
    (harea : ∀ w : C(OnePoint ℂ, M),
      P ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
          (TopCat.of M)).hom ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
            Complex.finrank_real_complex w)) =
        sphereIntegral φ (w OnePoint.infty) (map w rfl ⟦riemannSphereSquare⟧))
    (e : ∀ i, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i) (u : C((Σ i, C i), M)) :
    P ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
        (TopCat.of M)).hom (normalizationClass u)) =
      ∑ i, sphereIntegral φ (u ⟨i, e i OnePoint.infty⟩)
        (map ⟨fun x ↦ u ⟨i, e i x⟩, u.continuous.comp (continuous_sigmaMk.comp (e i).continuous)⟩
          rfl ⟦riemannSphereSquare⟧) := by
  simpa only [one_smul, comp_sigmaMk_comp_toHomeomorph e u] using
    map_normalizationClass_eq_smul_sum (P := P) (ε := 1) (φ := φ)
      (fun w ↦ (harea w).trans (one_smul ℤ _).symm) e u

end TauCeti
