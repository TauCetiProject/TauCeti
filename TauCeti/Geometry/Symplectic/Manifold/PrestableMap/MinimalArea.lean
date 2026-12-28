/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Irreducible
public import TauCeti.Analysis.Complex.RiemannSurface.MappingDegree
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.SimpleSphere
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap.Area
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Sphere

/-!
# Genus-zero pseudoholomorphic maps of minimal area

Let `X` be a compact boundaryless manifold with an almost complex structure `J` tamed by a closed
two-form `σ`, and let `a` be a lower bound for the areas of the nonconstant pseudoholomorphic
spheres: every smooth `J`-holomorphic map `w : ℂℙ¹ → X` which is not constant has
`a ≤ ∫ w^* σ`, the integral of `σ` over its class in `π₂`. For instance `a = σ(A)` for a class `A`
of minimal area among the classes of nonconstant `J`-spheres, such as the class `[S² × pt]` of
`S²(a) × T²ⁿ⁻²` in Gromov's proof of the nonsqueezing theorem, or the line class of complex
projective space. This file proves that the area bound leaves room for exactly one nonconstant
component, which carries all the area, in every genus-zero configuration of total area less than
`2 a`, and that a sphere `v ∘ f` of area less than `2 a`, with `v` pseudoholomorphic and `f`
holomorphic, is not a multiple cover: `f` is a Möbius transformation. These are the steps of the
compactness theorem for the moduli space of `J`-spheres in a class of minimal area which do not
involve analysis: they describe the possible limits.

* **Families of spheres.** If the areas of finitely many pseudoholomorphic spheres add up to less
  than `2 a`, at most one of them is not constant, and then its area is the total area
  (`TauCeti.sphereIntegral_eq_sum_of_sum_sphereIntegral_lt`); if moreover the total area is
  positive, exactly one is not constant
  (`TauCeti.existsUnique_not_forall_eq_of_sum_sphereIntegral_lt`). These results live in
  `TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere`, beside the positivity of the area of a
  nonconstant pseudoholomorphic sphere on which they rest.
* **Multiple covers.** Precomposing a sphere `v` with a holomorphic map `f` of the Riemann sphere
  multiplies its area by the degree of `f`
  (`TauCeti.SmoothTwoForm.sphereIntegral_comp_eq_degree_mul_of_mdifferentiable`), which is positive
  unless `f` is constant. So if `v` is a nonconstant pseudoholomorphic sphere and `v ∘ f` has area
  less than `2 a`, then `f` has degree one: it is a Möbius transformation
  (`TauCeti.exists_eq_smul_of_sphereIntegral_comp_lt`). A sphere of area less than `2 a` is not a
  multiple cover: since every nonconstant sphere factors through a simple one by a holomorphic map
  of the Riemann sphere, a nonconstant sphere of area less than `2 a` is simple
  (`TauCeti.SmoothTwoForm.isSimpleSphere_of_sphereIntegral_lt`), so the transversality theory
  applies to the spheres of minimal area.
* **Genus-zero maps.** Let `u : Σ i, C i → X` be a map from the normalization of a nodal curve whose
  components are Riemann spheres, through biholomorphisms `e i : ℂℙ¹ ≃ C i`, pseudoholomorphic on
  every component, such as a genus-zero prestable map. If its class is the class `v_*[S²]` of a
  sphere `v` of area in `(0, 2 a)`, the areas of its components add up to the area of `v`
  (`TauCeti.sum_sphereIntegral_comp_eq_of_normalizationClass_eq`). So exactly one component is not
  constant (`TauCeti.existsUnique_not_forall_eq_of_normalizationClass_eq_of_lt`), and its area is
  the area of `v` (`TauCeti.sphereIntegral_eq_of_normalizationClass_eq_of_lt`).
* **Stable maps with at most one mark.** If moreover the Serre graph of the curve is a tree, as in
  genus zero, the curve carries at most one mark, and every component on which `u` is constant
  carries at least three special points, as for a stable map, then the curve has a single
  component (`TauCeti.subsingleton_of_normalizationClass_eq_of_lt`) and no node
  (`TauCeti.isEmpty_of_normalizationClass_eq_of_lt`): there is no stable constant subtree, by
  `TauCeti.NodalGluing.eq_of_isTree_of_injective_comp_point`. So a genus-zero stable map with at
  most one mark in a class of minimal area is a single sphere carrying all the area. If that
  sphere factors as `v ∘ f`, with `v` pseudoholomorphic and `f` holomorphic, then `f` is a Möbius
  transformation, by the multiple-cover item.

For the line class of complex projective space, of area `1` for the Fubini–Study form, the first
item gives `TauCeti.ComplexProjectiveSpace.existsUnique_not_forall_eq_of_sum_sphereIntegral_eq_one`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Chapter 4 (Gromov compactness), §5.1 (stable maps and their classes) and
  §9.3 (the minimal-area argument in the proof of the nonsqueezing theorem).
* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §0.3.A.
-/

public section

open HomotopyGroup TauCeti.NodalGluing
open scoped Manifold ContDiff Topology Topology.Homotopy TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-! ### Multiple covers -/

section MultipleCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [CompactSpace X]
  [T2Space X] {σ : SmoothTwoForm I X} {J : SmoothAlmostComplexStructure I X} {a : ℝ}

/-- **Spheres of area less than `2 a` are not multiply covered.** Let `a` bound from below the
areas of the nonconstant pseudoholomorphic spheres for an almost complex structure `J` tamed by a
closed two-form `σ`. Let `v` be a smooth pseudoholomorphic sphere and `f` a holomorphic map of the
Riemann sphere to itself such that `v ∘ f` is not constant. If the area of `v ∘ f` is less than
`2 a`, then `f` is a Möbius transformation `z ↦ g • z`. -/
theorem exists_eq_smul_of_sphereIntegral_comp_lt (htame : σ.Tames J) (hσ : σ.IsClosed)
    (ha : ∀ (w : OnePoint ℂ → X) (hw : ContMDiff 𝓘(ℝ, ℂ) I ∞ w),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J w →
        (¬ ∀ z z', w z = w z') →
          a ≤ sphereIntegral σ.val (w OnePoint.infty)
            (map ⟨w, hw.continuous⟩ rfl ⟦riemannSphereSquare⟧))
    {v : OnePoint ℂ → X} (hv : ContMDiff 𝓘(ℝ, ℂ) I ∞ v)
    (hvhol :
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J v)
    {f : OnePoint ℂ → OnePoint ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hnc : ¬ ∀ z z', v (f z) = v (f z'))
    (hlt : sphereIntegral σ.val ((v ∘ f) OnePoint.infty)
      (map ⟨v ∘ f, hv.continuous.comp hf.continuous⟩ rfl ⟦riemannSphereSquare⟧) < 2 * a) :
    ∃ g : GL (Fin 2) ℂ, f = (g • ·) := by
  have hne : ∃ x x', f x ≠ f x' := by
    by_contra h
    push Not at h
    exact hnc fun z z' ↦ by rw [h z z']
  refine (hf.degree_reindex_complexManifoldOrientation_eq_one_iff_exists_smul).1 ?_
  rw [hf.degree_reindex_complexManifoldOrientation_of_ne hne, Nat.cast_eq_one]
  -- The area of `v ∘ f` is `d` times the area of `v`, for the degree `d` of `f`.
  rw [SmoothTwoForm.sphereIntegral_comp_eq_degree_mul_of_mdifferentiable hσ hv hf] at hlt
  -- The sphere `v` is not constant, so its area is at least `a`, and `f` is not constant, so its
  -- degree is positive; a degree at least two would give area at least `2 a`.
  have hva := ha v hv hvhol fun h ↦ hnc fun z z' ↦ h _ _
  have hv0 := htame.sphereIntegral_nonneg hσ hv hvhol
  have hd0 :=
    RiemannSurface.degree_pos (RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable hf hne)
  rw [RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable] at hd0
  by_contra hd1
  have hd2 : (2 : ℝ) ≤ RiemannSurface.degree f := by exact_mod_cast (show 2 ≤ _ by omega)
  nlinarith

/-- **Pseudoholomorphic spheres of area less than twice the minimal area are simple.** Let `a`
bound from below the areas of the nonconstant pseudoholomorphic spheres for an almost complex
structure `J` tamed by a closed two-form `σ`, and let `u` be a nonconstant smooth
pseudoholomorphic sphere of area less than `2 a`. Then `u` does not factor through a holomorphic
map of the Riemann sphere to itself of degree greater than one. -/
theorem SmoothTwoForm.isSimpleSphere_of_sphereIntegral_lt (htame : σ.Tames J) (hσ : σ.IsClosed)
    (ha : ∀ (w : OnePoint ℂ → X) (hw : ContMDiff 𝓘(ℝ, ℂ) I ∞ w),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J w →
        (¬ ∀ z z', w z = w z') →
          a ≤ sphereIntegral σ.val (w OnePoint.infty)
            (map ⟨w, hw.continuous⟩ rfl ⟦riemannSphereSquare⟧))
    {u : OnePoint ℂ → X} (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J u)
    (hne : ∃ z z', u z ≠ u z')
    (hlt : sphereIntegral σ.val (u OnePoint.infty)
      (map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) < 2 * a) :
    IsSimpleSphere u := by
  -- Factor `u = v ∘ φ` through a simple sphere `v`; then `φ` is a Möbius transformation.
  obtain ⟨φ, v, rfl, hv, hvhol, hvs, -⟩ :=
    exists_finiteHolomorphicMap_eq_comp_and_isSimpleSphere (hu.of_le (by simp)) hhol hne
  obtain ⟨z, z', hz⟩ := hne
  obtain ⟨g, hg⟩ := exists_eq_smul_of_sphereIntegral_comp_lt htame hσ ha hv hvhol φ.holomorphic
    (fun h ↦ hz (h z z')) hlt
  obtain ⟨h, hh⟩ := Matrix.GeneralLinearGroup.exists_psl_forall_smul_eq_smul g
  rw [hg]
  simpa only [Function.comp_def, hh] using hvs.comp_smul h

end MultipleCover

/-! ### Genus-zero maps -/

section GenusZero

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M] {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {a : ℝ}
  {ι : Type} {C : ι → Type} [∀ i, TopologicalSpace (C i)] [∀ i, T2Space (C i)]
  [∀ i, ChartedSpace ℂ (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) ∞ (C i)] [∀ i, CompactSpace (C i)]
  {k : ℕ∞ω} [NeZero k] (e : ∀ i, OnePoint ℂ ≃ₘ^k⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i)
  {u : C((Σ i, C i), M)}

variable [Finite ι] (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I ∞ fun z : C i ↦ u ⟨i, z⟩)
  (hhol : ∀ i, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (C i)) J
    fun z : C i ↦ u ⟨i, z⟩)
  (htame : σ.Tames J) (hσ : σ.IsClosed)
  (ha : ∀ (w : OnePoint ℂ → M) (hw : ContMDiff 𝓘(ℝ, ℂ) I ∞ w),
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J w →
      (¬ ∀ z z', w z = w z') →
        a ≤ sphereIntegral σ.val (w OnePoint.infty)
          (map ⟨w, hw.continuous⟩ rfl ⟦riemannSphereSquare⟧))
  {v : C(OnePoint ℂ, M)}
  (h : normalizationClass u = (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
    Complex.finrank_real_complex v)
  (hlt : sphereIntegral σ.val (v OnePoint.infty) (map v rfl ⟦riemannSphereSquare⟧) < 2 * a)
include e hu hhol htame hσ ha h hlt

/-- **A genus-zero pseudoholomorphic map of area in `(0, 2 a)` has exactly one nonconstant
component.** Let `a` bound from below the areas of the nonconstant pseudoholomorphic spheres for an
almost complex structure `J` tamed by a closed two-form `σ`, and let `u` be a map from the
normalization of a nodal curve whose components are Riemann spheres, through biholomorphisms `e i`,
smooth and pseudoholomorphic on every component. If the class of `u` is the class `v_*[S²]` of a
sphere `v` of area in `(0, 2 a)`, then exactly one component of `u` is not constant. -/
theorem existsUnique_not_forall_eq_of_normalizationClass_eq_of_lt
    (hpos : 0 < sphereIntegral σ.val (v OnePoint.infty) (map v rfl ⟦riemannSphereSquare⟧)) :
    ∃! i, ¬ ∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩ := by
  cases nonempty_fintype ι
  have hsum := sum_sphereIntegral_comp_eq_of_normalizationClass_eq
    (σ.isSmoothForm.of_le (by simp)) ((SmoothForm.isClosed_def σ).1 hσ) e h
  simp_rw [(e _).surjective.forall₂]
  exact existsUnique_not_forall_eq_of_sum_sphereIntegral_lt
    (fun i ↦ contMDiff_comp_sigmaMk_comp e (hu i))
    (fun i ↦ isPseudoholomorphic_comp_sigmaMk_comp e (hhol i)) htame hσ ha (hsum ▸ hlt)
    (hsum ▸ hpos)

/-- **The nonconstant component of a genus-zero map of area less than `2 a` has the area of its
class.** Under the hypotheses of `TauCeti.existsUnique_not_forall_eq_of_normalizationClass_eq_of_lt`
except for positivity of the area, a nonconstant component `u ∘ e i` has the area of the sphere
`v` whose class is the class of `u`. -/
theorem sphereIntegral_eq_of_normalizationClass_eq_of_lt {i : ι}
    (hi : ¬ ∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) :
    sphereIntegral σ.val (u ⟨i, e i OnePoint.infty⟩)
        (map ((u.comp ⟨Sigma.mk i, continuous_sigmaMk⟩).comp
          (e i).toHomeomorph.toContinuousMap) rfl ⟦riemannSphereSquare⟧) =
      sphereIntegral σ.val (v OnePoint.infty) (map v rfl ⟦riemannSphereSquare⟧) := by
  cases nonempty_fintype ι
  have hsum := sum_sphereIntegral_comp_eq_of_normalizationClass_eq
    (σ.isSmoothForm.of_le (by simp)) ((SmoothForm.isClosed_def σ).1 hσ) e h
  rw [(e i).surjective.forall₂] at hi
  simpa only [comp_sigmaMk_comp_toHomeomorph e u, hsum] using
    sphereIntegral_eq_sum_of_sum_sphereIntegral_lt
      (fun i ↦ contMDiff_comp_sigmaMk_comp e (hu i))
      (fun i ↦ isPseudoholomorphic_comp_sigmaMk_comp e (hhol i)) htame hσ ha (hsum ▸ hlt) hi

/-! ### Stable maps with at most one mark -/

/-- Under the hypotheses of `TauCeti.existsUnique_not_forall_eq_of_normalizationClass_eq_of_lt`,
`u` is constant on every component but one. -/
private theorem exists_forall_ne_forall_eq_of_normalizationClass_eq_of_lt
    (hpos : 0 < sphereIntegral σ.val (v OnePoint.infty) (map v rfl ⟦riemannSphereSquare⟧)) :
    ∃ i₀ : ι, ∀ i ≠ i₀, ∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩ := by
  obtain ⟨i₀, -, huniq⟩ :=
    existsUnique_not_forall_eq_of_normalizationClass_eq_of_lt e hu hhol htame hσ ha h hlt hpos
  exact ⟨i₀, fun i hi ↦ not_not.1 fun hnc ↦ hi (huniq i hnc)⟩

variable {Flag L : Type*} [Subsingleton L] {d : FlagPairData ι Flag C} {m : Marking d L}

/-- Under the hypotheses of `TauCeti.existsUnique_not_forall_eq_of_normalizationClass_eq_of_lt`, on
a curve with at most one mark whose Serre graph is a tree and whose components on which `u` is
constant carry at least three special points, every component is the nonconstant one. -/
private theorem eq_of_normalizationClass_eq_of_lt
    (hpos : 0 < sphereIntegral σ.val (v OnePoint.infty) (map v rfl ⟦riemannSphereSquare⟧))
    (hT : (serreGraph d).IsTree)
    (hstab : ∀ i, (∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) → 2 < (m.specialPoints i).encard) :
    ∃ i₀ : ι, ∀ i, i = i₀ := by
  obtain ⟨i₀, hconst⟩ :=
    exists_forall_ne_forall_eq_of_normalizationClass_eq_of_lt e hu hhol htame hσ ha h hlt hpos
  -- With at most one mark, the marks have pairwise distinct images.
  exact ⟨i₀, eq_of_isTree_of_injective_comp_point (m := m) (u := u) hT
    (Function.injective_of_subsingleton _) hconst fun i hi ↦ hstab i (hconst i hi)⟩

/-- **A genus-zero stable map with at most one mark and area in `(0, 2 a)` has one component.** Let
`a` bound from below the areas of the nonconstant pseudoholomorphic spheres for an almost complex
structure `J` tamed by a closed two-form `σ`, and let `u` be a map from the normalization of a
marked nodal curve whose components are Riemann spheres, through biholomorphisms `e i`, smooth and
pseudoholomorphic on every component, with the class `v_*[S²]` of a sphere `v` of area in
`(0, 2 a)`. If the curve carries at most one mark, its Serre graph is a tree and every component on
which `u` is constant carries at least three special points, then the curve has a single
component. -/
theorem subsingleton_of_normalizationClass_eq_of_lt
    (hpos : 0 < sphereIntegral σ.val (v OnePoint.infty) (map v rfl ⟦riemannSphereSquare⟧))
    (hT : (serreGraph d).IsTree)
    (hstab : ∀ i, (∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) → 2 < (m.specialPoints i).encard) :
    Subsingleton ι := by
  obtain ⟨i₀, hi₀⟩ := eq_of_normalizationClass_eq_of_lt e hu hhol htame hσ ha h hlt hpos hT hstab
  exact ⟨fun i j ↦ (hi₀ i).trans (hi₀ j).symm⟩

/-- **A genus-zero stable map with at most one mark and area in `(0, 2 a)` has no node.** Under the
hypotheses of `TauCeti.subsingleton_of_normalizationClass_eq_of_lt`, the curve has no flag
pair. -/
theorem isEmpty_of_normalizationClass_eq_of_lt
    (hpos : 0 < sphereIntegral σ.val (v OnePoint.infty) (map v rfl ⟦riemannSphereSquare⟧))
    (hT : (serreGraph d).IsTree)
    (hstab : ∀ i, (∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩) → 2 < (m.specialPoints i).encard) :
    IsEmpty Flag := by
  obtain ⟨i₀, hconst⟩ :=
    exists_forall_ne_forall_eq_of_normalizationClass_eq_of_lt e hu hhol htame hσ ha h hlt hpos
  exact isEmpty_of_isTree_of_injective_comp_point (m := m) (u := u) hT
    (Function.injective_of_subsingleton _) hconst fun i hi ↦ hstab i (hconst i hi)

end GenusZero

end TauCeti
