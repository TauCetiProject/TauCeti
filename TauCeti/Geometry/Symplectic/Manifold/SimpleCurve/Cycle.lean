/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.ClosedCurve
public import TauCeti.Geometry.Symplectic.Manifold.SimpleCurve.Basic
import TauCeti.Analysis.Complex.RiemannSurface.SomewhereInjective
import TauCeti.Analysis.Complex.RiemannSurface.FundamentalClass
import TauCeti.Geometry.Manifold.ModelWithCorners.Perfect
import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Normalization
import TauCeti.Geometry.Symplectic.JHolomorphic.SomewhereInjective

/-!
# Combining closed pseudoholomorphic curves into a cycle of simple images

Let `(X, J)` be an almost complex manifold and let `u i : S i → X` be finitely many closed
pseudoholomorphic curves with multiplicities `m i`, representing the class `∑ m i • (u i)_*[S i]`.
The curves may be constant, multiply covered or singular, and several of them may have the same
image. This is what a limit of pseudoholomorphic curves produces, and also what results from putting
together two cycles. This file replaces such a family by a cycle of distinct simple images with
positive multiplicities in the same class.

* **Covering multiplicity.** A nonconstant closed curve is `C ∘ φ` for a simple curve `C` and a
  finite holomorphic map `φ`
  (`TauCeti.exists_simplePseudoholomorphicCurve_comp_eq`). The degree of `φ` depends only on the
  curve (`TauCeti.coveringMultiplicity_comp`): it is the **covering multiplicity**
  `TauCeti.coveringMultiplicity J u`, with value `0` for a constant curve. It is `1` exactly for
  simple curves (`TauCeti.coveringMultiplicity_eq_one_iff`), and
  `u_*[S] = coveringMultiplicity J u • [u(S)]`, where `[u(S)]` is the class of the simple image
  `u(S)` (`TauCeti.mapFundamentalClass_eq_coveringMultiplicity_nsmul`).
* **Combining equal images.** The **cycle of images**
  `TauCeti.simpleImageCycle J u m : Set X →₀ ℕ` gives a subset `T` the sum of
  `m i * coveringMultiplicity J (u i)` over the curves with image `T`. Its support consists of the
  images of the nonconstant curves with `m i ≠ 0` (`TauCeti.mem_support_simpleImageCycle`), these
  are simple images (`TauCeti.isSimplePseudoholomorphicImage_of_mem_support_simpleImageCycle`), and
  its class is that of the family
  (`TauCeti.linearCombination_simpleCurveClass_simpleImageCycle`). If these images are embedded and
  pairwise disjoint, the cycle is a configuration of embedded curves of the kind counted by Taubes
  (`TauCeti.simpleImageCycle_mem_embeddedCurveConfigurations`), as is every cycle of disjoint
  embedded images (`TauCeti.mem_embeddedCurveConfigurations_linearCombination_simpleCurveClass`).
* **As a family of simple curves.** Hence every such family can be replaced by finitely many simple
  curves with pairwise distinct images and positive multiplicities, whose images are those of the
  nonconstant curves with `m i ≠ 0`, and with the same class
  (`TauCeti.exists_simplePseudoholomorphicCurve_family_sum_eq`).

Cycles of images are finitely supported functions, so the union of two cycles, with the
multiplicities of common images added, is their sum.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Proposition 2.5.1.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure
open RiemannSurface (FiniteHolomorphicMap degree_pos)

/-! ### The covering multiplicity -/

section Defs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] (J : SmoothAlmostComplexStructure I X)

open Classical in
/-- The **covering multiplicity** of a map `g : S → X` from a Riemann surface to an almost complex
manifold: the degree of a finite holomorphic map `φ` with `g = C ∘ φ` for a simple pseudoholomorphic
curve `C`, and `0` if there is no such factorization. The value is only meaningful for closed
curves: when `X` is Hausdorff, modelled on a finite-dimensional space without boundary, and `S`
is compact and Hausdorff, it does not depend on the factorization
(`TauCeti.coveringMultiplicity_comp`), and for a closed pseudoholomorphic curve it is `0` exactly
when the curve is constant (`TauCeti.coveringMultiplicity_ne_zero_iff`). -/
def coveringMultiplicity {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (g : S → X) : ℕ :=
  if h : ∃ p : Σ C : SimplePseudoholomorphicCurve J, FiniteHolomorphicMap S C.carrier,
    p.1.toFun ∘ p.2 = g then RiemannSurface.degree h.choose.2 else 0

variable {J}

/-- The covering multiplicity vanishes for a map which does not factor through a simple curve. -/
theorem coveringMultiplicity_eq_zero_of_not {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {g : S → X} (h : ¬∃ (C : SimplePseudoholomorphicCurve J) (φ : FiniteHolomorphicMap S C.carrier),
      C.toFun ∘ φ = g) : coveringMultiplicity J g = 0 :=
  dite_eq_right fun ⟨p, hp⟩ ↦ h ⟨p.1, p.2, hp⟩

variable {ι : Type*} [Fintype ι] {S : ι → Type} [∀ i, TopologicalSpace (S i)]
  [∀ i, ChartedSpace ℂ (S i)]

variable (J) in
/-- The **cycle of images** of a finite family of maps `u i` from Riemann surfaces to an almost
complex manifold, with multiplicities `m i`: the multiplicity of a subset `T` of `X` is the sum of
the `m i`, weighted by the covering multiplicities, over the maps with image `T`. -/
def simpleImageCycle (u : ∀ i, C(S i, X)) (m : ι → ℕ) : Set X →₀ ℕ :=
  ∑ i, Finsupp.single (range (u i)) (m i * coveringMultiplicity J (u i))

variable {u : ∀ i, C(S i, X)} {m : ι → ℕ}

theorem simpleImageCycle_def :
    simpleImageCycle J u m =
      ∑ i, Finsupp.single (range (u i)) (m i * coveringMultiplicity J (u i)) :=
  (rfl)

open Classical in
/-- The multiplicity of `T` in the cycle of images is the sum, over the curves with image `T`, of
their multiplicities times their covering multiplicities. -/
theorem simpleImageCycle_apply (T : Set X) :
    simpleImageCycle J u m T = ∑ i with range (u i) = T, m i * coveringMultiplicity J (u i) := by
  simp [simpleImageCycle_def, Finsupp.single_apply, Finset.sum_filter, eq_comm (a := T)]

/-- Sums over the cycle of images, weighted by multiplicity, are sums over the curves. -/
theorem linearCombination_simpleImageCycle {M : Type*} [AddCommMonoid M] (f : Set X → M) :
    Finsupp.linearCombination ℕ f (simpleImageCycle J u m) =
      ∑ i, (m i * coveringMultiplicity J (u i)) • f (range (u i)) := by
  simp [simpleImageCycle_def, map_sum]

end Defs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  {J : SmoothAlmostComplexStructure I X}

/-- **The covering multiplicity of a cover is its degree**: if `φ` is a finite holomorphic map from
a compact Riemann surface to the parametrizing surface of a simple curve `C`, then `C ∘ φ` has
covering multiplicity `deg φ`, because `C` is unique up to a biholomorphism. -/
@[simp]
theorem coveringMultiplicity_comp {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) 1 S] [CompactSpace S] (C : SimplePseudoholomorphicCurve J)
    (φ : FiniteHolomorphicMap S C.carrier) :
    coveringMultiplicity J (C.toFun ∘ φ) = RiemannSurface.degree φ := by
  have h : ∃ p : Σ D : SimplePseudoholomorphicCurve J, FiniteHolomorphicMap S D.carrier,
    p.1.toFun ∘ p.2 = C.toFun ∘ φ := ⟨⟨C, φ⟩, rfl⟩
  rw [coveringMultiplicity, dite_eq_left h]
  have hspec := h.choose_spec
  generalize h.choose = p at hspec
  obtain ⟨D, ψ⟩ := p
  have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ) 1 D.carrier := .of_le (n := ∞) (by simp)
  have := 𝓘(ℝ, ℂ).infinite_of_nontrivial (M := C.carrier)
  -- The two simple curves differ by a biholomorphism, which has degree one.
  obtain ⟨a, ⟨ha, -⟩, -⟩ := existsUnique_biholomorph_of_isSomewhereInjective φ ψ
    (C.contMDiff.of_le (by simp)) (D.contMDiff.of_le (by simp)) C.isPseudoholomorphic
    D.isPseudoholomorphic C.isSomewhereInjective D.isSomewhereInjective hspec.symm
  have hψ : (a.toFiniteHolomorphicMap (by simp)).comp φ = ψ :=
    FiniteHolomorphicMap.ext fun x ↦ by simpa using congrFun ha x
  rw [← hψ, RiemannSurface.degree_comp, Diffeomorph.coe_toFiniteHolomorphicMap,
    Diffeomorph.degree_eq_one _ (by simp), one_mul]

/-- Over an embedded curve with the same image, the covering degree of a closed pseudoholomorphic
curve is its covering multiplicity. -/
theorem EmbeddedPseudoholomorphicCurve.coveringDegree_eq_coveringMultiplicity {S : Type*}
    [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [CompactSpace S]
    [PreconnectedSpace S] (C : EmbeddedPseudoholomorphicCurve J) {g : S → X}
    (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g) (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g)
    (h : range g = range C.toFun) : C.coveringDegree g = coveringMultiplicity J g := by
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ∞) (by simp)
  obtain ⟨φ, rfl⟩ := not_not.1 (mt C.coveringDegree_eq_zero_of_not
    ((C.coveringDegree_ne_zero_iff hg hJg).2 h))
  rw [coveringDegree_comp]
  exact (coveringMultiplicity_comp C.toSimple φ).symm

section ClosedCurve

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [PreconnectedSpace S]

/-- **A nonconstant closed curve is a branched cover of a simple curve.** -/
theorem exists_simplePseudoholomorphicCurve_comp_eq {g : S → X} (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) (hne : ∃ x x', g x ≠ g x') :
    ∃ (C : SimplePseudoholomorphicCurve J) (φ : FiniteHolomorphicMap S C.carrier),
      C.toFun ∘ φ = g := by
  obtain ⟨S₀, _, _, _, _, _, _, π, v, rfl, hv, hJv, hiv, -⟩ :=
    exists_isSomewhereInjective_comp_finiteHolomorphicMap hg hJg hne
  exact ⟨{ carrier := S₀
           toFun := v
           contMDiff_one := hv.of_le (by simp)
           isSomewhereInjective := hiv
           isPseudoholomorphic := hJv }, π, rfl⟩

/-- **The image of a nonconstant closed curve is a simple image.** -/
theorem isSimplePseudoholomorphicImage_range {g : S → X} (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) (hne : ∃ x x', g x ≠ g x') :
    IsSimplePseudoholomorphicImage J (range g) := by
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ∞) (by simp)
  obtain ⟨C, φ, rfl⟩ := exists_simplePseudoholomorphicCurve_comp_eq hg hJg hne
  have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
  rw [φ.surjective.range_comp]
  exact C.isSimplePseudoholomorphicImage

/-- **The covering multiplicity detects constant curves**: for a closed pseudoholomorphic curve it
is nonzero exactly when the curve is nonconstant. -/
theorem coveringMultiplicity_ne_zero_iff {g : S → X} (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) :
    coveringMultiplicity J g ≠ 0 ↔ ∃ x x', g x ≠ g x' := by
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ∞) (by simp)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨C, φ, rfl⟩ := not_not.1 (mt coveringMultiplicity_eq_zero_of_not h)
    have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
    obtain ⟨y, y', hy⟩ := C.isSomewhereInjective.exists_apply_ne
    obtain ⟨x, rfl⟩ := φ.surjective y
    obtain ⟨x', rfl⟩ := φ.surjective y'
    exact ⟨x, x', hy⟩
  · obtain ⟨C, φ, rfl⟩ := exists_simplePseudoholomorphicCurve_comp_eq hg hJg h
    have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
    rw [coveringMultiplicity_comp]
    exact (degree_pos φ).ne'

/-- **The simple curves are those of covering multiplicity one.** -/
theorem coveringMultiplicity_eq_one_iff {g : S → X} (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) :
    coveringMultiplicity J g = 1 ↔ IsSomewhereInjective 𝓘(ℝ, ℂ) I g := by
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ∞) (by simp)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨C, φ, rfl⟩ := exists_simplePseudoholomorphicCurve_comp_eq hg hJg
      ((coveringMultiplicity_ne_zero_iff hg hJg).1 (h ▸ one_ne_zero))
    have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
    rw [coveringMultiplicity_comp] at h
    -- A cover of degree one is a biholomorphism, which preserves somewhere injectivity.
    have ha : ⇑(RiemannSurface.biholomorphOfDegreeEqOne φ h) = φ :=
      RiemannSurface.biholomorphOfDegreeEqOne_toFun φ h
    rw [← ha]
    exact (Diffeomorph.isSomewhereInjective_comp_biholomorph_iff _).2 C.isSomewhereInjective
  · obtain ⟨C, φ, rfl⟩ := exists_simplePseudoholomorphicCurve_comp_eq hg hJg h.exists_apply_ne
    have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
    rw [coveringMultiplicity_comp]
    exact h.degree_eq_one hg

/-- A simple curve has covering multiplicity one. -/
@[simp]
theorem coveringMultiplicity_toFun (C : SimplePseudoholomorphicCurve J) :
    coveringMultiplicity J C.toFun = 1 :=
  (coveringMultiplicity_eq_one_iff C.contMDiff_one C.isPseudoholomorphic).2 C.isSomewhereInjective

/-- **The class of a closed curve** is its covering multiplicity times the class of its image:
`g_*[S] = coveringMultiplicity J g • [g(S)]`. Both sides vanish if `g` is constant. -/
theorem mapFundamentalClass_eq_coveringMultiplicity_nsmul {g : C(S, X)}
    (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g) (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) :
    (complexHomologicalOrientation S).mapFundamentalClass Complex.finrank_real_complex g =
      coveringMultiplicity J g • simpleCurveClass J (range g) := by
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ∞) (by simp)
  by_cases hne : ∃ x x', g x ≠ g x'
  · obtain ⟨C, φ, hφ⟩ := exists_simplePseudoholomorphicCurve_comp_eq hg hJg hne
    have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
    have hg' : g = C.toContinuousMap.comp ⟨φ, φ.holomorphic.continuous⟩ :=
      ContinuousMap.ext fun x ↦ by
        rw [ContinuousMap.comp_apply, SimplePseudoholomorphicCurve.coe_toContinuousMap]
        exact (congrFun hφ x).symm
    rw [← hφ, coveringMultiplicity_comp, φ.surjective.range_comp, simpleCurveClass_range,
      SimplePseudoholomorphicCurve.homologyClass_def, hg',
      φ.mapFundamentalClass_complexHomologicalOrientation_comp, natCast_zsmul]
  · rw [not_not.1 (mt (coveringMultiplicity_ne_zero_iff hg hJg).1 hne), zero_smul]
    push Not at hne
    obtain hS | ⟨⟨x⟩⟩ := isEmpty_or_nonempty S
    · exact HomologicalOrientation.mapFundamentalClass_of_isEmpty _ _ _
    have hconst : g = ContinuousMap.const S (g x) := ContinuousMap.ext fun x' ↦ hne x' x
    rw [hconst]
    exact HomologicalOrientation.mapFundamentalClass_const _ _ two_ne_zero _

end ClosedCurve

/-! ### The cycle of images -/

/-- **Disjoint embedded images with multiplicities are a configuration** of embedded curves, in the
class `∑ l T • [T]` computed with the classes of simple images. -/
theorem mem_embeddedCurveConfigurations_linearCombination_simpleCurveClass {l : Set X →₀ ℕ}
    (hemb : ∀ T ∈ l.support, IsEmbeddedPseudoholomorphicImage J T)
    (hdisj : (l.support : Set (Set X)).Pairwise Disjoint) :
    l ∈ embeddedCurveConfigurations J (Finsupp.linearCombination ℕ (simpleCurveClass J) l) := by
  refine mem_embeddedCurveConfigurations.2 ⟨hemb, hdisj, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun T hT ↦ by rw [simpleCurveClass_eq_embeddedCurveClass (hemb T hT)]

section ImageCycle

variable {ι : Type*} [Fintype ι] {S : ι → Type} [∀ i, TopologicalSpace (S i)]
  [∀ i, ChartedSpace ℂ (S i)] {u : ∀ i, C(S i, X)} {m : ι → ℕ}
  [∀ i, T2Space (S i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (S i)] [∀ i, CompactSpace (S i)]
  [∀ i, PreconnectedSpace (S i)]

/-- The images of the cycle are those of the nonconstant curves of nonzero multiplicity. -/
theorem mem_support_simpleImageCycle (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i)) {T : Set X} :
    T ∈ (simpleImageCycle J u m).support ↔
      ∃ i, m i ≠ 0 ∧ (∃ x x', u i x ≠ u i x') ∧ range (u i) = T := by
  classical
  simp only [Finsupp.mem_support_iff, simpleImageCycle_apply, ne_eq, Finset.sum_eq_zero_iff,
    Finset.mem_filter, Finset.mem_univ, true_and, not_forall, mul_eq_zero, not_or, exists_prop]
  exact exists_congr fun i ↦ by
    rw [← ne_eq (coveringMultiplicity J (u i)), coveringMultiplicity_ne_zero_iff (hu i) (hJu i)]
    tauto

/-- The members of the cycle of images are simple pseudoholomorphic images. -/
theorem isSimplePseudoholomorphicImage_of_mem_support_simpleImageCycle
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i)) {T : Set X}
    (hT : T ∈ (simpleImageCycle J u m).support) : IsSimplePseudoholomorphicImage J T := by
  obtain ⟨i, -, hne, rfl⟩ := (mem_support_simpleImageCycle hu hJu).1 hT
  exact isSimplePseudoholomorphicImage_range (hu i) (hJu i) hne

/-- **Combining equal images preserves the class**: the cycle of images of a family of closed
pseudoholomorphic curves `u i` with multiplicities `m i` represents `∑ m i • (u i)_*[S i]`. -/
theorem linearCombination_simpleCurveClass_simpleImageCycle
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i)) :
    Finsupp.linearCombination ℕ (simpleCurveClass J) (simpleImageCycle J u m) =
      ∑ i, m i • (complexHomologicalOrientation (S i)).mapFundamentalClass
        Complex.finrank_real_complex (u i) := by
  rw [linearCombination_simpleImageCycle]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mapFundamentalClass_eq_coveringMultiplicity_nsmul (hu i) (hJu i), mul_smul]

/-- If the images occurring in the cycle of images are embedded and pairwise disjoint, then the
cycle is a configuration of embedded curves in the class of the family. -/
theorem simpleImageCycle_mem_embeddedCurveConfigurations
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i))
    (hemb : ∀ T ∈ (simpleImageCycle J u m).support, IsEmbeddedPseudoholomorphicImage J T)
    (hdisj : ((simpleImageCycle J u m).support : Set (Set X)).Pairwise Disjoint) :
    simpleImageCycle J u m ∈ embeddedCurveConfigurations J
      (∑ i, m i • (complexHomologicalOrientation (S i)).mapFundamentalClass
        Complex.finrank_real_complex (u i)) := by
  rw [← linearCombination_simpleCurveClass_simpleImageCycle hu hJu]
  exact mem_embeddedCurveConfigurations_linearCombination_simpleCurveClass hemb hdisj

/-- **Every positive cycle of closed curves is a cycle of distinct simple curves.** For a finite
family of closed pseudoholomorphic curves `u i` with multiplicities `m i`, there are finitely many
simple curves `C k` with pairwise distinct images and positive multiplicities `n k` such that the
images of the `C k` are those of the nonconstant `u i` with `m i ≠ 0`, and
`∑ n k • [C k] = ∑ m i • (u i)_*[S i]`. -/
theorem exists_simplePseudoholomorphicCurve_family_sum_eq
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i)) (m : ι → ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (C : κ → SimplePseudoholomorphicCurve J) (n : κ → ℕ),
      Function.Injective (fun k ↦ range (C k).toFun) ∧ (∀ k, 0 < n k) ∧
      (∀ T, (∃ k, range (C k).toFun = T) ↔
        ∃ i, m i ≠ 0 ∧ (∃ x x', u i x ≠ u i x') ∧ range (u i) = T) ∧
      ∑ k, n k • (C k).homologyClass =
        ∑ i, m i • (complexHomologicalOrientation (S i)).mapFundamentalClass
          Complex.finrank_real_complex (u i) := by
  have hsimple (T : (simpleImageCycle J u m).support) :=
    isSimplePseudoholomorphicImage_iff.1
      (isSimplePseudoholomorphicImage_of_mem_support_simpleImageCycle hu hJu T.property)
  choose C hC using hsimple
  refine ⟨(simpleImageCycle J u m).support, inferInstance, C, fun T ↦ simpleImageCycle J u m T, ?_,
    fun T ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 T.property), fun T ↦ ?_, ?_⟩
  · exact fun T T' h ↦ Subtype.ext ((hC T).symm.trans (h.trans (hC T')))
  · rw [← mem_support_simpleImageCycle hu hJu]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (hC k).symm ▸ k.property, fun hT ↦ ⟨⟨T, hT⟩, hC _⟩⟩
  · have hclass (T : (simpleImageCycle J u m).support) :
        (C T).homologyClass = simpleCurveClass J T := by
      rw [← simpleCurveClass_range, hC]
    simp only [hclass]
    rw [← linearCombination_simpleCurveClass_simpleImageCycle hu hJu,
      Finsupp.linearCombination_apply]
    exact Finset.sum_coe_sort _ fun T ↦ simpleImageCycle J u m T • simpleCurveClass J T

end ImageCycle

end TauCeti
