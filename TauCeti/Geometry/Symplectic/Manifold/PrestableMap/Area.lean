/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
`TauCeti.normalizationClass u ∈ H₂(M; ℤ)`: if `u` has the class `v_*[S²]` of a single sphere
`v : ℂℙ¹ → M` with its complex orientation, then the areas of the components of `u` add up to the
area of `v` (`TauCeti.sum_sphereIntegral_eq_of_normalizationClass_eq`).

The class of `u` is the sum of the images of the fundamental classes of its components
(`TauCeti.normalizationClass_eq_sum`), which are carried by the biholomorphisms `e i` to images of
the fundamental class `[S²]` of the Riemann sphere
(`Diffeomorph.mapFundamentalClass_complexHomologicalOrientation_comp`). Read with integer
coefficients, the image `w_*[S²]` of the fundamental class under any map `w` of the Riemann sphere
is `ε` times the Hurewicz class of the sphere `w`, for one sign `ε = ±1`
(`TauCeti.exists_uliftIntIso_mapFundamentalClass_eq_zsmul`), and the integrals of `φ` over spheres
factor through the Hurewicz map by a homomorphism `P : H₂(M; ℤ) → F`
(`TauCeti.exists_addMonoidHom_hurewiczIntHom_eq_sphereIntegralHom`). Applying `P` to the equality
of classes gives `ε ∑ᵢ area(u ∘ ι_i ∘ e i) = ε area(v)`, and the sign cancels.

For a symplectic form and pseudoholomorphic components, these areas are the energies of the
components, which is how the components of a genus-zero stable map in a given class are
constrained; see
`TauCeti.ComplexProjectiveSpace.exists_injective_and_forall_eq_of_normalizationClass_eq` for the
line class of complex projective space.

## Main results

* `TauCeti.sum_sphereIntegral_eq_of_normalizationClass_eq`: a genus-zero map with the class of a
  sphere `v` has total area the area of `v`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), §5.1, for stable maps on nodal curves and their classes.
-/

public section

open CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Manifold ContDiff Topology Topology.Homotopy

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type} [Fintype ι] {C : ι → Type} [∀ i, TopologicalSpace (C i)] [∀ i, T2Space (C i)]
  [∀ i, ChartedSpace ℂ (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) 1 (C i)] [∀ i, CompactSpace (C i)]

/-- **The total area of a genus-zero map is determined by its class.** Let `u : Σ i, C i → M` be a
continuous map from the normalization of a nodal curve whose components are Riemann spheres,
through biholomorphisms `e i : ℂℙ¹ ≃ C i`, to a compact boundaryless manifold `M`, and let `φ` be
a closed `C¹` two-form on `M`. If the class of `u` is the class `v_*[S²]` of a map
`v : ℂℙ¹ → M` with the complex orientation of the Riemann sphere, then the integrals of `φ` over
the spheres `u ∘ ι_i ∘ e i` add up to the integral of `φ` over the sphere `v`. -/
theorem sum_sphereIntegral_eq_of_normalizationClass_eq {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) {k : ℕ∞ω} [NeZero k]
    (e : ∀ i, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i) {u : C((Σ i, C i), M)}
    {v : C(OnePoint ℂ, M)}
    (h : normalizationClass u = (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
      Complex.finrank_real_complex v) :
    ∑ i, sphereIntegral φ (u ⟨i, e i OnePoint.infty⟩)
        (map ((u.comp ⟨Sigma.mk i, continuous_sigmaMk⟩).comp
          ((e i).toHomeomorph : C(OnePoint ℂ, C i))) rfl ⟦riemannSphereSquare⟧) =
      sphereIntegral φ (v OnePoint.infty) (map v rfl ⟦riemannSphereSquare⟧) := by
  obtain ⟨P, hP⟩ := exists_addMonoidHom_hurewiczIntHom_eq_sphereIntegralHom hφ hdφ
  obtain ⟨ε, hε, hεw⟩ := exists_uliftIntIso_mapFundamentalClass_eq_zsmul
  -- On the class of a sphere `w` with its complex orientation, `P` is `ε` times the area of `w`.
  have harea (w : C(OnePoint ℂ, M)) :
      P ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
          (TopCat.of M)).hom ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
            Complex.finrank_real_complex w)) =
        ε • sphereIntegral φ (w OnePoint.infty) (map w rfl ⟦riemannSphereSquare⟧) := by
    rw [hεw, map_zsmul, hP, sphereIntegralHom_apply, toMul_ofMul]
  have hsum := congrArg (fun c ↦ P ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map
    uliftIntIso.hom).app (TopCat.of M)).hom c)) h
  simp only [normalizationClass_eq_sum, map_sum] at hsum
  rw [harea] at hsum
  rw [Finset.sum_congr rfl fun i _ ↦ by
    rw [← (e i).mapFundamentalClass_complexHomologicalOrientation_comp, harea], ← Finset.smul_sum]
    at hsum
  rcases hε with rfl | rfl
  · simpa using hsum
  · simpa using hsum

end TauCeti
