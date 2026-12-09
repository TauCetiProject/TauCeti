/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap.Area
import TauCeti.Geometry.Symplectic.Manifold.ComassBound

/-!
# The classes of genus-zero pseudoholomorphic maps have positive area

Let `M` be a compact boundaryless manifold with an almost complex structure `J` tamed by a closed
two-form `σ`, and let `u : Σ i, C i → M` be a map from the normalization of a nodal curve whose
components are Riemann spheres, through biholomorphisms `e i : ℂℙ¹ ≃ C i`, which is smooth and
pseudoholomorphic on every component, such as a genus-zero prestable map
(`TauCeti.IsPrestableMap`). Let `P : H₂(M; ℤ) → ℝ` be an area homomorphism of `σ`: it takes the
class `w_*[S²]` of every map `w` of the Riemann sphere, formed with the complex orientation, to the
integral of `σ` over the sphere `w`. Such a `P` exists
(`TauCeti.exists_addMonoidHom_map_mapFundamentalClass_eq_sphereIntegral`). This file proves that
the class `A = TauCeti.normalizationClass u` of `u` has positive area unless it vanishes, which is
the positivity of the realized effective classes in genus zero.

* **Nonnegativity.** `P(A)` is the sum of the areas of the components of `u`
  (`TauCeti.map_normalizationClass_eq_sum_sphereIntegral`), each of which is nonnegative, being the
  energy of a pseudoholomorphic sphere (`TauCeti.SmoothTwoForm.Tames.sphereIntegral_nonneg`). So
  `0 ≤ P(A)` (`TauCeti.map_normalizationClass_nonneg`).
* **Area zero.** A pseudoholomorphic sphere of area zero is constant
  (`TauCeti.SmoothTwoForm.Tames.sphereIntegral_eq_zero_iff`). So `P(A) = 0` exactly when `u` is
  constant on every component (`TauCeti.map_normalizationClass_eq_zero_iff`), and then `A = 0`
  (`TauCeti.normalizationClass_eq_zero_of_forall_exists_eq`).
* **Positivity.** Consequently `0 < P(A)` exactly when `A ≠ 0`
  (`TauCeti.map_normalizationClass_pos_iff`): a nonzero class represented by a genus-zero
  pseudoholomorphic map has positive area, and a nonconstant component makes the area positive.

**Vanishing in any genus.** The statements which involve no choice of `P` hold for components of
any genus, and are proved through the curve classes of `J`
(`TauCeti.SmoothAlmostComplexStructure.IsCurveClass`) and the de Rham period of `σ` instead. Let the
components `C i` be compact connected Riemann surfaces. Minus the class of a component on which `u`
is not constant is a curve class (`TauCeti.isCurveClass_neg_mapFundamentalClass`), on which the
period of `σ` is positive
(`TauCeti.SmoothAlmostComplexStructure.IsCurveClass.closedFormHomologyPeriod_pos`), and a component
on which `u` is constant has class zero (`TauCeti.mapFundamentalClass_comp_sigmaMk_eq_zero`). So
the period of `σ` on `-A` vanishes exactly when `u` is constant on every component.

* **Class zero.** `A = 0` exactly when `u` is constant on every component
  (`TauCeti.normalizationClass_eq_zero_iff_forall_forall_eq`).
* **Torsion.** A torsion class has period zero, so it is the class of such a map only if it
  vanishes (`TauCeti.normalizationClass_eq_zero_of_zsmul_eq_zero`).

This file does not compare the de Rham period of `σ` with an area homomorphism `P`.

The area homomorphism is pinned by the fundamental classes `w_*[S²]` of spheres rather than by
their Hurewicz classes: the two differ by a universal sign
(`TauCeti.exists_uliftIntIso_mapFundamentalClass_eq_zsmul`) which is not determined in Tau Ceti,
and positivity is a statement about the former, the classes with which stable maps are counted.

The statements about `P` treat only components of genus zero: for components of higher genus the
area of the class would be computed by integrating `σ` over the fundamental classes of surfaces.

## Main results

* `TauCeti.map_normalizationClass_nonneg`: the area of the class of a genus-zero pseudoholomorphic
  map is nonnegative.
* `TauCeti.map_normalizationClass_eq_zero_iff`: it vanishes exactly when the map is constant on
  every component.
* `TauCeti.map_normalizationClass_pos_iff`: the area is positive exactly when the class is nonzero.
* `TauCeti.normalizationClass_eq_zero_iff_forall_forall_eq`: in any genus, the class of a
  pseudoholomorphic map vanishes exactly when the map is constant on every component.
* `TauCeti.normalizationClass_eq_zero_of_zsmul_eq_zero`: in any genus, a torsion class of a
  pseudoholomorphic map vanishes.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Lemma 2.2.1 (the energy of a pseudoholomorphic sphere is the area of its
  class) and §5.1 (stable maps and their classes).
-/

public section

open CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Manifold ContDiff Topology Topology.Homotopy TauCeti.ComplexManifold

namespace TauCeti

section GenusZero

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M] {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {ι : Type} [Finite ι] {C : ι → Type} [∀ i, TopologicalSpace (C i)] [∀ i, T2Space (C i)]
  [∀ i, ChartedSpace ℂ (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) ∞ (C i)] [∀ i, CompactSpace (C i)]
  {k : ℕ∞ω} [NeZero k] (e : ∀ i, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i)
  {u : C((Σ i, C i), M)} (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun z : C i ↦ u ⟨i, z⟩)
  (hhol : ∀ i, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)) J
    fun z : C i ↦ u ⟨i, z⟩)
  (htame : σ.Tames J) (hσ : σ.IsClosed)

variable
  {P : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  (harea : ∀ w : C(OnePoint ℂ, M),
    P ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
        (TopCat.of M)).hom ((complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
          Complex.finrank_real_complex w)) =
      sphereIntegral σ.val (w OnePoint.infty) (map w rfl ⟦riemannSphereSquare⟧))
include e hu hhol htame hσ harea

/-- **The class of a genus-zero pseudoholomorphic map has nonnegative area.** Let `u` be a map from
the normalization of a nodal curve whose components are Riemann spheres, through biholomorphisms
`e i`, smooth and pseudoholomorphic on every component for an almost complex structure tamed by a
closed two-form `σ`. Then every area homomorphism `P` of `σ` is nonnegative on the class of `u`. -/
theorem map_normalizationClass_nonneg :
    0 ≤ P ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
      (TopCat.of M)).hom (normalizationClass u)) := by
  cases nonempty_fintype ι
  rw [map_normalizationClass_eq_sum_sphereIntegral harea e u]
  exact Finset.sum_nonneg fun i _ ↦ htame.sphereIntegral_nonneg hσ
    (contMDiff_comp_sigmaMk_comp e (hu i)) (isPseudoholomorphic_comp_sigmaMk_comp e (hhol i))

/-- **A genus-zero pseudoholomorphic map has a class of area zero exactly when it is constant on
every component.** Under the hypotheses of `TauCeti.map_normalizationClass_nonneg`, the area
homomorphism `P` vanishes on the class of `u` exactly when `u` is constant on every component. -/
theorem map_normalizationClass_eq_zero_iff :
    P ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
        (TopCat.of M)).hom (normalizationClass u)) = 0 ↔
      ∀ i (z z' : C i), u ⟨i, z⟩ = u ⟨i, z'⟩ := by
  cases nonempty_fintype ι
  rw [map_normalizationClass_eq_sum_sphereIntegral harea e u, Finset.sum_eq_zero_iff_of_nonneg
    fun i _ ↦ htame.sphereIntegral_nonneg hσ (contMDiff_comp_sigmaMk_comp e (hu i))
      (isPseudoholomorphic_comp_sigmaMk_comp e (hhol i))]
  refine forall_congr' fun i ↦ ?_
  rw [htame.sphereIntegral_eq_zero_iff hσ (contMDiff_comp_sigmaMk_comp e (hu i))
    (isPseudoholomorphic_comp_sigmaMk_comp e (hhol i)), (e i).surjective.forall₂]
  exact ⟨fun h ↦ h (Finset.mem_univ i), fun h _ ↦ h⟩

/-- **A nonzero class of a genus-zero pseudoholomorphic map has positive area.** Under the
hypotheses of `TauCeti.map_normalizationClass_nonneg`, the area homomorphism `P` is positive on the
class of `u` exactly when that class is nonzero. -/
theorem map_normalizationClass_pos_iff :
    0 < P ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).app
        (TopCat.of M)).hom (normalizationClass u)) ↔
      normalizationClass u ≠ 0 := by
  refine ⟨fun h h₀ ↦ ?_, fun h ↦ (map_normalizationClass_nonneg e hu hhol htame hσ harea).lt_of_ne
    fun h₀ ↦ h (normalizationClass_eq_zero_of_forall_exists_eq u fun i ↦
      ⟨u ⟨i, e i OnePoint.infty⟩, fun z ↦
        (map_normalizationClass_eq_zero_iff e hu hhol htame hσ harea).1 h₀.symm i z _⟩)⟩
  rw [h₀, map_zero, map_zero] at h
  exact lt_irrefl 0 h

end GenusZero

section AnyGenus

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {ι : Type} [Finite ι] {C : ι → Type} [∀ i, TopologicalSpace (C i)] [∀ i, T2Space (C i)]
  [∀ i, ChartedSpace ℂ (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) ∞ (C i)] [∀ i, CompactSpace (C i)]
  [∀ i, ConnectedSpace (C i)]
  {u : C((Σ i, C i), M)} (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun z : C i ↦ u ⟨i, z⟩)
  (hhol : ∀ i, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)) J
    fun z : C i ↦ u ⟨i, z⟩)
  (htame : σ.Tames J) (hσ : σ.IsClosed)
include hu hhol htame hσ

/-- The period of `σ` on minus the class of `u` vanishes exactly when `u` is constant on every
component: it is the sum of the periods on minus the classes of the components, which are positive
on the components where `u` is not constant and zero on the others. -/
private theorem closedFormHomologyPeriod_neg_normalizationClass_eq_zero_iff :
    closedFormHomologyPeriod (⟨σ, SmoothForm.mem_closedForms_iff_isClosed.2 hσ⟩ :
        closedForms I M 2)
        (-(uliftIntHomologyIso (TopCat.of M) 2).hom.hom (normalizationClass u) :
          ((singularChains ℤ).obj (TopCat.of M)).homology 2) = 0 ↔
      ∀ i (z z' : C i), u ⟨i, z⟩ = u ⟨i, z'⟩ := by
  cases nonempty_fintype ι
  let σ' : closedForms I M 2 := ⟨σ, SmoothForm.mem_closedForms_iff_isClosed.2 hσ⟩
  -- Read with integer coefficients in the type of the curve classes.
  let f : secondHomology M →+ ((singularChains ℤ).obj (TopCat.of M)).homology 2 :=
    (uliftIntHomologyIso (TopCat.of M) 2).hom.hom.toAddMonoidHom
  -- The period on minus the class of a component, as a function of the component.
  let a : ι → ℝ := fun i ↦ closedFormHomologyPeriod σ' (-f
    ((complexHomologicalOrientation (C i)).mapFundamentalClass Complex.finrank_real_complex
      (u.comp ⟨Sigma.mk i, continuous_sigmaMk⟩)))
  have hpos (i : ι) (hnc : ∃ z z', u ⟨i, z⟩ ≠ u ⟨i, z'⟩) : 0 < a i :=
    (isCurveClass_neg_mapFundamentalClass (hu i) (hhol i) hnc).closedFormHomologyPeriod_pos htame
  have hzero (i : ι) (hc : ∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) : a i = 0 := by
    simp only [a, mapFundamentalClass_comp_sigmaMk_eq_zero u fun z ↦ hc z (Classical.arbitrary _),
      map_zero, neg_zero]
  have hnonneg (i : ι) : 0 ≤ a i := by
    by_cases hnc : ∃ z z', u ⟨i, z⟩ ≠ u ⟨i, z'⟩
    · exact (hpos i hnc).le
    · push Not at hnc
      exact (hzero i hnc).ge
  have hsum : closedFormHomologyPeriod σ' (-f (normalizationClass u)) = ∑ i, a i := by
    rw [normalizationClass_eq_sum, map_sum, ← Finset.sum_neg_distrib, map_sum]
  change closedFormHomologyPeriod σ' (-f (normalizationClass u)) = 0 ↔ _
  rw [hsum, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg i]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ hzero i (h i)⟩
  by_contra hnc
  push Not at hnc
  exact (hpos i hnc).ne' (h i (Finset.mem_univ i))

/-- **A pseudoholomorphic map has class zero exactly when it is constant on every component.** Let
`u` be a map from the normalization of a nodal curve whose components are compact connected
Riemann surfaces, of any genus, smooth and pseudoholomorphic on every component for an almost
complex structure tamed by a closed two-form. Then the class of `u` vanishes exactly when `u` is
constant on every component. -/
theorem normalizationClass_eq_zero_iff_forall_forall_eq :
    normalizationClass u = 0 ↔ ∀ i (z z' : C i), u ⟨i, z⟩ = u ⟨i, z'⟩ := by
  refine ⟨fun h ↦
      (closedFormHomologyPeriod_neg_normalizationClass_eq_zero_iff hu hhol htame hσ).1 ?_,
    fun h ↦ normalizationClass_eq_zero_of_forall_exists_eq u fun i ↦
      ⟨u ⟨i, Classical.arbitrary _⟩, fun z ↦ h i z _⟩⟩
  let f : secondHomology M →+ ((singularChains ℤ).obj (TopCat.of M)).homology 2 :=
    (uliftIntHomologyIso (TopCat.of M) 2).hom.hom.toAddMonoidHom
  change closedFormHomologyPeriod _ (-f (normalizationClass u)) = 0
  rw [h, map_zero, neg_zero, map_zero]

/-- **Torsion classes of pseudoholomorphic maps vanish.** Under the hypotheses of
`TauCeti.normalizationClass_eq_zero_iff_forall_forall_eq`, if a nonzero multiple of the class of
`u` vanishes, so does the class: the period of the closed two-form on minus a torsion class is
zero. -/
theorem normalizationClass_eq_zero_of_zsmul_eq_zero {n : ℤ} (hn : n ≠ 0)
    (h : n • normalizationClass u = 0) : normalizationClass u = 0 := by
  refine (normalizationClass_eq_zero_iff_forall_forall_eq hu hhol htame hσ).2
    ((closedFormHomologyPeriod_neg_normalizationClass_eq_zero_iff hu hhol htame hσ).1 ?_)
  let f : secondHomology M →+ ((singularChains ℤ).obj (TopCat.of M)).homology 2 :=
    (uliftIntHomologyIso (TopCat.of M) 2).hom.hom.toAddMonoidHom
  -- The period on minus the class is `n⁻¹` times the period on minus `n` times the class, which
  -- is zero.
  have hP := congrArg (fun x ↦ closedFormHomologyPeriod
    (⟨σ, SmoothForm.mem_closedForms_iff_isClosed.2 hσ⟩ : closedForms I M 2) (-f x)) h
  rw [map_zsmul, map_zero, neg_zero, map_zero, map_neg, neg_eq_zero, map_zsmul,
    smul_eq_zero] at hP
  change closedFormHomologyPeriod _ (-f (normalizationClass u)) = 0
  rw [map_neg, hP.resolve_left hn, neg_zero]

end AnyGenus

end TauCeti
