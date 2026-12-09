/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap.Area

/-!
# The classes of genus-zero pseudoholomorphic maps have positive area

Let `M` be a compact boundaryless manifold with an almost complex structure `J` tamed by a closed
two-form `σ`, and let `u : Σ i, C i → M` be a map from the normalization of a nodal curve whose
components are Riemann spheres, through biholomorphisms `e i : ℂℙ¹ ≃ C i`, which is smooth and
pseudoholomorphic on every component, such as a genus-zero prestable map
(`TauCeti.IsPrestableMap`). Let `P : H₂(M; ℤ) → ℝ` be an area homomorphism of `σ`: it takes the
class `w_*[S²]` of every map `w` of the Riemann sphere, formed with the complex orientation, to the
integral of `σ` over the sphere `w`. Such a `P` exists
(`TauCeti.exists_addMonoidHom_map_mapFundamentalClass_eq_sphereIntegral`); pairing with the de Rham
class of `σ` is one. This file proves that the class `A = TauCeti.normalizationClass u` of `u` has
positive area unless it vanishes, which is the positivity of the realized effective classes in
genus zero.

* **Nonnegativity.** `P(A)` is the sum of the areas of the components of `u`
  (`TauCeti.map_normalizationClass_eq_sum_sphereIntegral`), each of which is nonnegative, being the
  energy of a pseudoholomorphic sphere (`TauCeti.SmoothTwoForm.Tames.sphereIntegral_nonneg`). So
  `0 ≤ P(A)` (`TauCeti.map_normalizationClass_nonneg`).
* **Area zero.** A pseudoholomorphic sphere of area zero is constant
  (`TauCeti.SmoothTwoForm.Tames.sphereIntegral_eq_zero_iff`). So `P(A) = 0` exactly when `u` is
  constant on every component (`TauCeti.map_normalizationClass_eq_zero_iff`), and then `A = 0`
  (`TauCeti.normalizationClass_eq_zero_of_forall_exists_eq`). Hence `A = 0` exactly when `u` is
  constant on every component (`TauCeti.normalizationClass_eq_zero_iff_forall_forall_eq`), a
  statement which involves no choice of `P`.
* **Positivity.** Consequently `0 < P(A)` exactly when `A ≠ 0`
  (`TauCeti.map_normalizationClass_pos_iff`): a nonzero class represented by a genus-zero
  pseudoholomorphic map has positive area, and a nonconstant component makes the area positive.
* **Torsion.** A torsion class has area zero, so it is the class of a genus-zero
  pseudoholomorphic map only if it vanishes (`TauCeti.normalizationClass_eq_zero_of_zsmul_eq_zero`).

The area homomorphism is pinned by the fundamental classes `w_*[S²]` of spheres rather than by
their Hurewicz classes: the two differ by a universal sign
(`TauCeti.exists_uliftIntIso_mapFundamentalClass_eq_zsmul`) which is not determined in Tau Ceti,
and positivity is a statement about the former, the classes with which stable maps are counted.

Only components of genus zero are treated: for components of higher genus the area of the class
would be computed by integrating `σ` over the fundamental classes of surfaces.

## Main results

* `TauCeti.map_normalizationClass_nonneg`: the area of the class of a genus-zero pseudoholomorphic
  map is nonnegative.
* `TauCeti.map_normalizationClass_eq_zero_iff`: it vanishes exactly when the map is constant on
  every component.
* `TauCeti.normalizationClass_eq_zero_iff_forall_forall_eq`: the class vanishes exactly when the map
  is constant on every component.
* `TauCeti.map_normalizationClass_pos_iff`: the area is positive exactly when the class is nonzero.
* `TauCeti.normalizationClass_eq_zero_of_zsmul_eq_zero`: a torsion class of a genus-zero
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

section AreaHom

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

end AreaHom

include e hu hhol htame hσ

/-- **A genus-zero pseudoholomorphic map has class zero exactly when it is constant on every
component.** Let `u` be a map from the normalization of a nodal curve whose components are Riemann
spheres, through biholomorphisms `e i`, smooth and pseudoholomorphic on every component for an
almost complex structure tamed by a closed two-form. Then the class of `u` vanishes exactly when
`u` is constant on every component. -/
theorem normalizationClass_eq_zero_iff_forall_forall_eq :
    normalizationClass u = 0 ↔ ∀ i (z z' : C i), u ⟨i, z⟩ = u ⟨i, z'⟩ := by
  obtain ⟨P, harea⟩ := exists_addMonoidHom_map_mapFundamentalClass_eq_sphereIntegral
    (σ.isSmoothForm.of_le (by simp)) ((SmoothForm.isClosed_def σ).1 hσ)
  refine ⟨fun h ↦ (map_normalizationClass_eq_zero_iff e hu hhol htame hσ harea).1 ?_,
    fun h ↦ normalizationClass_eq_zero_of_forall_exists_eq u fun i ↦
      ⟨u ⟨i, e i OnePoint.infty⟩, fun z ↦ h i z _⟩⟩
  rw [h, map_zero, map_zero]

/-- **Torsion classes of genus-zero pseudoholomorphic maps vanish.** Under the hypotheses of
`TauCeti.normalizationClass_eq_zero_iff_forall_forall_eq`, if a nonzero multiple of the class of
`u` vanishes, so does the class: a torsion class has area zero. -/
theorem normalizationClass_eq_zero_of_zsmul_eq_zero {n : ℤ} (hn : n ≠ 0)
    (h : n • normalizationClass u = 0) : normalizationClass u = 0 := by
  obtain ⟨P, harea⟩ := exists_addMonoidHom_map_mapFundamentalClass_eq_sphereIntegral
    (σ.isSmoothForm.of_le (by simp)) ((SmoothForm.isClosed_def σ).1 hσ)
  -- The area of the class is `n⁻¹` times the area of `n` times the class, which is zero.
  have hP := congrArg (fun x ↦ P ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map
    uliftIntIso.hom).app (TopCat.of M)).hom x)) h
  simp only [map_zsmul, map_zero, zsmul_eq_mul, mul_eq_zero, Int.cast_eq_zero, hn,
    false_or] at hP
  exact (normalizationClass_eq_zero_iff_forall_forall_eq e hu hhol htame hσ).2
    ((map_normalizationClass_eq_zero_iff e hu hhol htame hσ harea).1 hP)

end TauCeti
