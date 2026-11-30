/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.HolomorphicSphere
public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap.Area

/-!
# Genus-zero holomorphic maps to `CPⁿ⁺¹` in the line class

Let `u : Σ i, C i → CPⁿ⁺¹` be a map from the normalization of a nodal curve whose components
`C i` are Riemann spheres, through biholomorphisms `e i : ℂℙ¹ ≃ C i`, which is holomorphic on every
component, such as a genus-zero prestable map
(`TauCeti.isPrestableMap_ofComplexManifold_iff`). Suppose that its class
`TauCeti.normalizationClass u ∈ H₂(CPⁿ⁺¹; ℤ)` is the class `v_*[S²]` of a sphere
`v : ℂℙ¹ → CPⁿ⁺¹` of Fubini–Study area `1`, with the complex orientation of the Riemann sphere;
for instance `v` is a line
(`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_one_of_eq_map`), and `v_*[S²]`
is the line class `L`. This file proves the description of such maps on which the
regularity of the moduli space of lines and the count of lines through two points rest:

* exactly one component of `u` is not constant
  (`TauCeti.ComplexProjectiveSpace.existsUnique_not_forall_eq_of_normalizationClass_eq`);
* on that component, `u ∘ e i` is a line `[x] ↦ [A x]` of an injective linear map
  `A : ℂ² → ℂⁿ⁺²` (`TauCeti.ComplexProjectiveSpace.exists_eq_map_of_normalizationClass_eq`);
* so `u` is injective on one component and constant on all the others
  (`TauCeti.ComplexProjectiveSpace.exists_injective_and_forall_eq_of_normalizationClass_eq`).

The areas of the components add up to the area `1` of `v`
(`TauCeti.sum_sphereIntegral_eq_of_normalizationClass_eq`). Each is a natural number, and zero
only for a constant component
(`TauCeti.ComplexProjectiveSpace.existsUnique_not_forall_eq_of_sum_sphereIntegral_eq_one`), and a
holomorphic sphere of area `1` is a line
(`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_one_iff`).

## Main results

* `TauCeti.ComplexProjectiveSpace.existsUnique_not_forall_eq_of_normalizationClass_eq`: a
  genus-zero holomorphic map in the line class has exactly one nonconstant component.
* `TauCeti.ComplexProjectiveSpace.exists_eq_map_of_normalizationClass_eq`: that component is a
  line.
* `TauCeti.ComplexProjectiveSpace.exists_injective_and_forall_eq_of_normalizationClass_eq`: the map
  is injective on one component and constant on the others.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2, AMS (1997), 45–96, Section 10
  (stable maps of degree one to projective space).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), §5.1, for stable maps on nodal curves and their classes.
-/

public section

open HomotopyGroup
open scoped Manifold ContDiff Topology Topology.Homotopy TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

attribute [local instance] Complex.finrank_real_complex_fact

variable {n : ℕ} {ι : Type} {C : ι → Type} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  {k : ℕ∞ω} (e : ∀ i, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i)
  {u : C((Σ i, C i), ComplexProjectiveSpace (n + 1))}

section Components

variable [NeZero k] (hu : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) fun z : C i ↦ u ⟨i, z⟩)
include hu

/-- The components of `u`, read on the Riemann sphere through `e`, are holomorphic. -/
private theorem mdifferentiable_comp (i : ι) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) fun x : OnePoint ℂ ↦ u ⟨i, e i x⟩ :=
  (hu i).comp ((e i).contMDiff.mdifferentiable (NeZero.ne k))

/-- The components of `u`, read on the Riemann sphere through `e`, are smooth for the underlying
real structures. -/
private theorem contMDiff_comp (i : ι) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ fun x : OnePoint ℂ ↦ u ⟨i, e i x⟩ := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (MDifferentiable.contMDiff (n := ∞) (mdifferentiable_comp e hu i)).restrictScalars ℝ

/-- The components of `u`, read on the Riemann sphere through `e`, are pseudoholomorphic. -/
private theorem isPseudoholomorphic_comp (i : ι) :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin (n + 1) → ℂ)
        (ComplexProjectiveSpace (n + 1))) fun x : OnePoint ℂ ↦ u ⟨i, e i x⟩ :=
  isPseudoholomorphic_ofComplexManifold_iff.2 (mdifferentiable_comp e hu i)

end Components

/-- A component of `u` is constant exactly when it is constant read on the Riemann sphere. -/
private theorem forall_eq_comp_iff (i : ι) :
    (∀ x x' : OnePoint ℂ, u ⟨i, e i x⟩ = u ⟨i, e i x'⟩) ↔ ∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩ :=
  ⟨fun hc z z' ↦ by
    obtain ⟨x, rfl⟩ := (e i).surjective z
    obtain ⟨x', rfl⟩ := (e i).surjective z'
    exact hc x x', fun hc x x' ↦ hc _ _⟩

variable [∀ i, T2Space (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) 1 (C i)] [∀ i, CompactSpace (C i)]
  [NeZero k] {v : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))}

/-- The areas of the components of `u`, read on the Riemann sphere through `e`, add up to `1` when
`u` has the class of a sphere `v` of area `1`. The sphere `(u ∘ ι_i) ∘ e i` of
`TauCeti.sum_sphereIntegral_eq_of_normalizationClass_eq` is `x ↦ u ⟨i, e i x⟩` by definition of
`ContinuousMap.comp`, the form in which the results on families of holomorphic spheres take it. -/
private theorem sum_sphereIntegral_comp_eq_one [Fintype ι]
    (hv : sphereIntegral (fubiniStudyForm (n + 1)).val (v OnePoint.infty)
      (map v rfl ⟦riemannSphereSquare⟧) = 1)
    (h : normalizationClass u = (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
      Complex.finrank_real_complex v) :
    ∑ i, sphereIntegral (fubiniStudyForm (n + 1)).val (u ⟨i, e i OnePoint.infty⟩)
      (map ((u.comp ⟨Sigma.mk i, continuous_sigmaMk⟩).comp
        ((e i).toHomeomorph : C(OnePoint ℂ, C i))) rfl ⟦riemannSphereSquare⟧) = 1 :=
  (sum_sphereIntegral_eq_of_normalizationClass_eq (isSmoothForm_fubiniStudyForm (n + 1))
    (mextDeriv_fubiniStudyForm (n + 1)) e h).trans hv

variable [Finite ι] (hu : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) fun z : C i ↦ u ⟨i, z⟩)
  (hv : sphereIntegral (fubiniStudyForm (n + 1)).val (v OnePoint.infty)
    (map v rfl ⟦riemannSphereSquare⟧) = 1)
  (h : normalizationClass u = (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
    Complex.finrank_real_complex v)

include e hu hv h in
/-- **A genus-zero holomorphic map in the line class of `CPⁿ⁺¹` has exactly one nonconstant
component.** Let `u` be a map from the normalization of a nodal curve whose components are Riemann
spheres, through biholomorphisms `e i`, to `CPⁿ⁺¹`, holomorphic on every component. If its class is
the class `v_*[S²]` of a sphere `v` of Fubini–Study area `1`, such as a line, then exactly one
component of `u` is not constant. -/
theorem existsUnique_not_forall_eq_of_normalizationClass_eq :
    ∃! i, ¬ ∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩ := by
  cases nonempty_fintype ι
  simp_rw [← forall_eq_comp_iff e]
  exact existsUnique_not_forall_eq_of_sum_sphereIntegral_eq_one (contMDiff_comp e hu)
    (isPseudoholomorphic_comp e hu) (sum_sphereIntegral_comp_eq_one e hv h)

include e hu hv h in
/-- **The nonconstant component of a genus-zero holomorphic map in the line class of `CPⁿ⁺¹` is a
line.** Let `u` be a map from the normalization of a nodal curve whose components are Riemann
spheres, through biholomorphisms `e i`, to `CPⁿ⁺¹`, holomorphic on every component, with the class
`v_*[S²]` of a sphere `v` of Fubini–Study area `1`. Then a nonconstant component `u ∘ e i` is the
line `[x] ↦ [A x]` of an injective linear map `A : ℂ² → ℂⁿ⁺²`, read through the identifications
`OnePoint.equivProjectivization` of the Riemann sphere with `ℙ ℂ (Fin 2 → ℂ)` and
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` of `CPⁿ⁺¹` with
`ℙ ℂ (Fin (n + 2) → ℂ)`. -/
theorem exists_eq_map_of_normalizationClass_eq {i : ι}
    (hi : ¬ ∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) :
    ∃ (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) (hA : Function.Injective A),
      ∀ x, homeomorphProjectivization (n + 1) (u ⟨i, e i x⟩) =
        Projectivization.map A hA (OnePoint.equivProjectivization ℂ x) := by
  cases nonempty_fintype ι
  rw [← forall_eq_comp_iff e] at hi
  exact (sphereIntegral_fubiniStudyForm_eq_one_iff (isPseudoholomorphic_comp e hu i)).1
    (sphereIntegral_fubiniStudyForm_eq_one_of_sum_eq_one (contMDiff_comp e hu)
      (isPseudoholomorphic_comp e hu) (sum_sphereIntegral_comp_eq_one e hv h) hi)

include e hu hv h in
/-- **A genus-zero holomorphic map in the line class of `CPⁿ⁺¹` is injective on one component and
constant on the others.** Let `u` be a map from the normalization of a nodal curve whose components
are Riemann spheres, through biholomorphisms `e i`, to `CPⁿ⁺¹`, holomorphic on every component. If
its class is the class `v_*[S²]` of a sphere `v` of Fubini–Study area `1`, such as a line, then
there is a component on which `u` is injective, and `u` is constant on every other component. -/
theorem exists_injective_and_forall_eq_of_normalizationClass_eq :
    ∃ i, Function.Injective (fun z : C i ↦ u ⟨i, z⟩) ∧
      ∀ j ≠ i, ∀ z z' : C j, u ⟨j, z⟩ = u ⟨j, z'⟩ := by
  obtain ⟨i, hi, huniq⟩ := existsUnique_not_forall_eq_of_normalizationClass_eq e hu hv h
  refine ⟨i, fun z z' hzz' ↦ ?_, fun j hj ↦ not_not.1 fun hnc ↦ hj (huniq j hnc)⟩
  -- On the component `i`, `u ∘ e i` is a line, and lines are injective.
  obtain ⟨A, hA, hline⟩ := exists_eq_map_of_normalizationClass_eq e hu hv h hi
  obtain ⟨x, rfl⟩ := (e i).surjective z
  obtain ⟨x', rfl⟩ := (e i).surjective z'
  -- `Diffeomorph.surjective` produces the points `(e i).toEquiv x`, which are `e i x` by
  -- definition of the coercion of a diffeomorphism.
  have hx : homeomorphProjectivization (n + 1) (u ⟨i, e i x⟩) =
      homeomorphProjectivization (n + 1) (u ⟨i, e i x'⟩) :=
    congrArg _ hzz'
  rw [hline, hline] at hx
  exact congrArg (e i)
    ((OnePoint.equivProjectivization ℂ).injective (Projectivization.map_injective A hA hx))

end TauCeti.ComplexProjectiveSpace
