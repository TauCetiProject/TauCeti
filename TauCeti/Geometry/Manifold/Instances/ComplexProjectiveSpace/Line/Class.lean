/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.TreeIsotropy
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.HolomorphicSphere
public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap.Area

import TauCeti.LinearAlgebra.FiniteDimensional.Extension
import TauCeti.Topology.Algebra.Projectivization.Homotopy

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
  (`TauCeti.ComplexProjectiveSpace.exists_injective_and_forall_eq_of_normalizationClass_eq`);
* so, on a marked nodal curve whose Serre graph is a tree and whose components on which `u` is
  constant carry at least three special points each, as for a genus-zero stable map, no
  automorphism of the marked curve other than the identity fixes every mark and intertwines `u`
  (`TauCeti.ComplexProjectiveSpace.ordered_inf_isotropy_eq_bot_of_normalizationClass_eq`); without
  auxiliary marks the isotropy group of `u` is trivial
  (`TauCeti.ComplexProjectiveSpace.isotropy_eq_bot_of_normalizationClass_eq`). In particular
  a genus-zero map in the line class without auxiliary marks and with finite isotropy group, a
  stable map, has no nontrivial automorphism
  (`TauCeti.ComplexProjectiveSpace.isotropy_eq_bot_of_finite_of_normalizationClass_eq`).

The areas of the components add up to the area `1` of `v`
(`TauCeti.sum_sphereIntegral_comp_eq_of_normalizationClass_eq`). Each is zero for a constant
component and at least `1` otherwise, so exactly one component is not constant
(`TauCeti.ComplexProjectiveSpace.existsUnique_not_forall_eq_of_sum_sphereIntegral_eq_one`), and a
holomorphic sphere of area `1` is a line
(`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_one_iff`). The absence of
automorphisms is then the rigidity of maps injective on one component of a tree of rational
components (`TauCeti.NodalGluing.AuxiliaryAut.ordered_inf_isotropy_eq_bot_of_isTree`).

**The converse.** All lines of `CPⁿ⁺¹` are homotopic
(`TauCeti.ComplexProjectiveSpace.homotopic_of_eq_map`): two injective linear maps `ℂ² → ℂⁿ⁺²`
differ by an automorphism of `ℂⁿ⁺²` (`TauCeti.exists_linearEquiv_comp_eq_of_injective`), whose
projective transformation is homotopic to the identity because the complex general linear group
is path connected (`ContinuousLinearEquiv.homotopic_id_mapProjectivization`). So all lines carry
the same class `L` (`TauCeti.ComplexProjectiveSpace.mapFundamentalClass_eq_of_eq_map`), and a map
which is a line on one component and constant on the others has the class `L`
(`TauCeti.ComplexProjectiveSpace.normalizationClass_eq_of_eq_map`), holomorphic or not. For
holomorphic maps this gives the characterization: a genus-zero holomorphic map is in the line class
exactly when it is a line on one component and constant on all the others
(`TauCeti.ComplexProjectiveSpace.normalizationClass_eq_iff_exists_eq_map`). In particular every
line, on a curve with a single component, is in the line class, so every marked line of `CPⁿ⁺¹`
is a three-pointed map in the class `L`.

## Main results

* `TauCeti.ComplexProjectiveSpace.existsUnique_not_forall_eq_of_normalizationClass_eq`: a
  genus-zero holomorphic map in the line class has exactly one nonconstant component.
* `TauCeti.ComplexProjectiveSpace.exists_eq_map_of_normalizationClass_eq`: that component is a
  line.
* `TauCeti.ComplexProjectiveSpace.exists_injective_and_forall_eq_of_normalizationClass_eq`: the map
  is injective on one component and constant on the others.
* `TauCeti.ComplexProjectiveSpace.ordered_inf_isotropy_eq_bot_of_normalizationClass_eq`,
  `TauCeti.ComplexProjectiveSpace.isotropy_eq_bot_of_normalizationClass_eq`: a genus-zero stable
  map in the line class has no nontrivial automorphism.
* `TauCeti.ComplexProjectiveSpace.isotropy_eq_bot_of_finite_of_normalizationClass_eq`: without
  auxiliary marks, a genus-zero map in the line class with finite isotropy group has trivial
  isotropy group.
* `TauCeti.ComplexProjectiveSpace.homotopic_of_eq_map`,
  `TauCeti.ComplexProjectiveSpace.mapFundamentalClass_eq_of_eq_map`: any two lines are homotopic,
  so they have the same class.
* `TauCeti.ComplexProjectiveSpace.normalizationClass_eq_of_eq_map`: a map which is a line on one
  component and constant on the others is in the line class.
* `TauCeti.ComplexProjectiveSpace.normalizationClass_eq_iff_exists_eq_map`: a genus-zero
  holomorphic map is in the line class if and only if it is a line on one component and constant
  on the others.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2, AMS (1997), 45–96, Section 10
  (stable maps of degree one to projective space and the absence of their automorphisms).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), §5.1, for stable maps on nodal curves and their classes.
-/

public section

open HomotopyGroup TauCeti.NodalGluing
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

section Line

variable {v v' : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))}
  {A A' : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ} (hA : Function.Injective A)
  (hA' : Function.Injective A')
  (hv : ∀ x, homeomorphProjectivization (n + 1) (v x) =
    Projectivization.map A hA (OnePoint.equivProjectivization ℂ x))
  (hv' : ∀ x, homeomorphProjectivization (n + 1) (v' x) =
    Projectivization.map A' hA' (OnePoint.equivProjectivization ℂ x))
include hv hv'

/-- **Any two lines of `CPⁿ⁺¹` are homotopic.** Two maps `v` and `v'` of the Riemann sphere to
`CPⁿ⁺¹` which are the lines `[x] ↦ [A x]` and `[x] ↦ [A' x]` of injective linear maps
`A A' : ℂ² → ℂⁿ⁺²`, read through `OnePoint.equivProjectivization` and
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`, are homotopic. -/
theorem homotopic_of_eq_map : v.Homotopic v' := by
  -- An automorphism `g` of `ℂⁿ⁺²` carries `A` to `A'`, so `v'` is `v` followed by the projective
  -- transformation of `g`, which is homotopic to the identity.
  obtain ⟨g, hg⟩ := exists_linearEquiv_comp_eq_of_injective hA hA'
  let φ := (homeomorphProjectivization (n + 1)).toContinuousMap
  let ψ := (homeomorphProjectivization (n + 1)).symm.toContinuousMap
  have hφ : ψ.comp ((ContinuousMap.id _).comp φ) = ContinuousMap.id _ := by
    ext x
    simp [φ, ψ]
  have hg' : (ψ.comp (g.toContinuousLinearEquiv.mapProjectivization.toContinuousMap.comp φ)).comp
      v = v' := by
    ext x
    refine (homeomorphProjectivization (n + 1)).injective ?_
    simp only [φ, ψ, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
      Homeomorph.apply_symm_apply, hv, hv']
    induction OnePoint.equivProjectivization ℂ x using Projectivization.ind with | h w hw =>
    simp [Projectivization.map_mk, ← hg]
  have key := ((ContinuousMap.Homotopic.refl ψ).comp
    ((ContinuousLinearEquiv.homotopic_id_mapProjectivization g.toContinuousLinearEquiv).comp
      (ContinuousMap.Homotopic.refl φ))).comp (ContinuousMap.Homotopic.refl v)
  rwa [hφ, ContinuousMap.id_comp, hg'] at key

/-- **All lines of `CPⁿ⁺¹` have the same class.** Two lines `v` and `v'` of `CPⁿ⁺¹`, as in
`TauCeti.ComplexProjectiveSpace.homotopic_of_eq_map`, carry the fundamental class of the Riemann
sphere, with its complex orientation, to the same class `v_*[S²] = v'_*[S²]` in `H₂(CPⁿ⁺¹; ℤ)`:
the line class. -/
theorem mapFundamentalClass_eq_of_eq_map :
    (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass Complex.finrank_real_complex
      v =
      (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass Complex.finrank_real_complex
        v' :=
  (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass_eq_of_homotopic
    Complex.finrank_real_complex (homotopic_of_eq_map hA hA' hv hv')

end Line

variable [∀ i, T2Space (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) 1 (C i)] [∀ i, CompactSpace (C i)]
  [NeZero k] {v : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))}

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
  simp_rw [(e _).surjective.forall₂]
  exact existsUnique_not_forall_eq_of_sum_sphereIntegral_eq_one (contMDiff_comp e hu)
    (isPseudoholomorphic_comp e hu) ((sum_sphereIntegral_comp_eq_of_normalizationClass_eq
      (isSmoothForm_fubiniStudyForm (n + 1)) (mextDeriv_fubiniStudyForm (n + 1)) e h).trans hv)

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
  rw [(e i).surjective.forall₂] at hi
  exact (sphereIntegral_fubiniStudyForm_eq_one_iff (isPseudoholomorphic_comp e hu i)).1
    (sphereIntegral_fubiniStudyForm_eq_one_of_sum_eq_one (contMDiff_comp e hu)
      (isPseudoholomorphic_comp e hu) ((sum_sphereIntegral_comp_eq_of_normalizationClass_eq
        (isSmoothForm_fubiniStudyForm (n + 1)) (mextDeriv_fubiniStudyForm (n + 1)) e h).trans hv)
      hi)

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
  simp only [Diffeomorph.coe_toEquiv] at hzz' ⊢
  have hx : homeomorphProjectivization (n + 1) (u ⟨i, e i x⟩) =
      homeomorphProjectivization (n + 1) (u ⟨i, e i x'⟩) :=
    congrArg _ hzz'
  rw [hline, hline] at hx
  exact congrArg (e i)
    ((OnePoint.equivProjectivization ℂ).injective (Projectivization.map_injective A hA hx))

section Isotropy

variable {Flag N R : Type*} {d : FlagPairData ι Flag C} {m : Marking d (N ⊕ R)}

include e hu hv h in
/-- **A genus-zero stable map in the line class of `CPⁿ⁺¹` has no nontrivial automorphism.** Let
`u` be a map from the normalization of a marked nodal curve whose components are Riemann spheres,
through biholomorphisms `e i`, to `CPⁿ⁺¹`, holomorphic on every component, with the class `v_*[S²]`
of a sphere `v` of Fubini–Study area `1`, such as a line. If the Serre graph of the curve is a tree
and every component on which `u` is constant carries at least three special points, then the only
automorphism of the marked curve fixing every mark and intertwining `u` is the identity. -/
theorem ordered_inf_isotropy_eq_bot_of_normalizationClass_eq (hT : (serreGraph d).IsTree)
    (hstab : ∀ i, (∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) → 2 < (m.specialPoints i).encard) :
    AuxiliaryAut.ordered 𝓘(ℂ) k m ⊓ AuxiliaryAut.isotropy 𝓘(ℂ) k m u = ⊥ := by
  obtain ⟨i₀, hinj, hconst⟩ := exists_injective_and_forall_eq_of_normalizationClass_eq e hu hv h
  exact AuxiliaryAut.ordered_inf_isotropy_eq_bot_of_isTree (NeZero.ne k) (fun i ↦ (e i).symm) hT
    hinj hconst fun i hi ↦ hstab i (hconst i hi)

include e hu hv h in
/-- **A genus-zero stable map in the line class of `CPⁿ⁺¹` without auxiliary marks has trivial
isotropy group.** Under the hypotheses of
`TauCeti.ComplexProjectiveSpace.ordered_inf_isotropy_eq_bot_of_normalizationClass_eq`, if there are
no auxiliary marks, then the isotropy group of `u` is trivial. -/
theorem isotropy_eq_bot_of_normalizationClass_eq [IsEmpty R] (hT : (serreGraph d).IsTree)
    (hstab : ∀ i, (∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) → 2 < (m.specialPoints i).encard) :
    AuxiliaryAut.isotropy 𝓘(ℂ) k m u = ⊥ := by
  obtain ⟨i₀, hinj, hconst⟩ := exists_injective_and_forall_eq_of_normalizationClass_eq e hu hv h
  exact AuxiliaryAut.isotropy_eq_bot_of_isTree (NeZero.ne k) (fun i ↦ (e i).symm) hT hinj hconst
    fun i hi ↦ hstab i (hconst i hi)

include e hu hv h in
/-- **A genus-zero map in the line class of `CPⁿ⁺¹` with finitely many automorphisms has none but
the identity.** Let `u` be as in
`TauCeti.ComplexProjectiveSpace.isotropy_eq_bot_of_normalizationClass_eq`, on a curve without
auxiliary marks whose Serre graph is a tree. If the isotropy group of `u` is finite, which is the
stability of `u`, then it is trivial: finiteness already forces at least three special points on
every component on which `u` is constant. -/
theorem isotropy_eq_bot_of_finite_of_normalizationClass_eq [IsEmpty R]
    [Finite (AuxiliaryAut.isotropy 𝓘(ℂ) k m u)] (hT : (serreGraph d).IsTree) :
    AuxiliaryAut.isotropy 𝓘(ℂ) k m u = ⊥ :=
  isotropy_eq_bot_of_normalizationClass_eq e hu hv h hT fun i hi ↦
    AuxiliaryAut.two_lt_encard_specialPoints_of_finite_isotropy hi (e i).symm

end Isotropy

section Converse

variable {B : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ}

include e in
/-- **A genus-zero map which is a line on one component and constant on the others is in the line
class of `CPⁿ⁺¹`.** Let `u` be a map from the normalization of a nodal curve whose components are
Riemann spheres, through biholomorphisms `e i`, to `CPⁿ⁺¹`. If `u ∘ e i₀` is the line
`[x] ↦ [A x]` of an injective linear map `A : ℂ² → ℂⁿ⁺²` and `u` is constant on every other
component, then the class of `u` is the class `v_*[S²]` of any line `v` of `CPⁿ⁺¹`. -/
theorem normalizationClass_eq_of_eq_map {i₀ : ι} {A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ}
    (hA : Function.Injective A)
    (hline : ∀ x, homeomorphProjectivization (n + 1) (u ⟨i₀, e i₀ x⟩) =
      Projectivization.map A hA (OnePoint.equivProjectivization ℂ x))
    (hconst : ∀ j ≠ i₀, ∀ z z' : C j, u ⟨j, z⟩ = u ⟨j, z'⟩) (hB : Function.Injective B)
    (hvB : ∀ x, homeomorphProjectivization (n + 1) (v x) =
      Projectivization.map B hB (OnePoint.equivProjectivization ℂ x)) :
    normalizationClass u = (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
      Complex.finrank_real_complex v := by
  classical
  cases nonempty_fintype ι
  rw [normalizationClass_eq_sum, Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)]
  · -- Read through `e i₀`, the component `i₀` is the line of `A`, of the class of every line.
    rw [← (e i₀).mapFundamentalClass_complexHomologicalOrientation_comp]
    exact mapFundamentalClass_eq_of_eq_map hA hB hline hvB
  · -- The other components are constant, and constant maps carry the fundamental class to zero.
    intro j _ hj
    have hc : u.comp ⟨Sigma.mk j, continuous_sigmaMk⟩ =
        ContinuousMap.const (C j) (u ⟨j, e j OnePoint.infty⟩) :=
      ContinuousMap.ext fun z ↦ hconst j hj z _
    rw [hc, HomologicalOrientation.mapFundamentalClass_def,
      singularHomologyFunctor_map_const_eq_zero _ _ two_ne_zero]
    exact LinearMap.zero_apply _

include e hu in
/-- **The genus-zero holomorphic maps in the line class of `CPⁿ⁺¹`.** Let `u` be a map from the
normalization of a nodal curve whose components are Riemann spheres, through biholomorphisms
`e i`, to `CPⁿ⁺¹`, holomorphic on every component, and let `v` be a line of `CPⁿ⁺¹`. The class of
`u` is the line class `v_*[S²]` if and only if `u` is a line `[x] ↦ [A x]` on one component, read
through `e i₀`, and constant on all the others. -/
theorem normalizationClass_eq_iff_exists_eq_map (hB : Function.Injective B)
    (hvB : ∀ x, homeomorphProjectivization (n + 1) (v x) =
      Projectivization.map B hB (OnePoint.equivProjectivization ℂ x)) :
    normalizationClass u = (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
        Complex.finrank_real_complex v ↔
      ∃ (i₀ : ι) (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) (hA : Function.Injective A),
        (∀ x, homeomorphProjectivization (n + 1) (u ⟨i₀, e i₀ x⟩) =
          Projectivization.map A hA (OnePoint.equivProjectivization ℂ x)) ∧
        ∀ j ≠ i₀, ∀ z z' : C j, u ⟨j, z⟩ = u ⟨j, z'⟩ := by
  refine ⟨fun h ↦ ?_, fun ⟨i₀, A, hA, hline, hconst⟩ ↦
    normalizationClass_eq_of_eq_map e hA hline hconst hB hvB⟩
  -- A line has area `1`, so the description of maps in the class of a sphere of area `1` applies.
  have harea := sphereIntegral_fubiniStudyForm_eq_one_of_eq_map hB hvB
  obtain ⟨i₀, hi₀, huniq⟩ := existsUnique_not_forall_eq_of_normalizationClass_eq e hu harea h
  obtain ⟨A, hA, hline⟩ := exists_eq_map_of_normalizationClass_eq e hu harea h hi₀
  exact ⟨i₀, A, hA, hline, fun j hj ↦ not_not.1 fun hnc ↦ hj (huniq j hnc)⟩

end Converse

end TauCeti.ComplexProjectiveSpace
