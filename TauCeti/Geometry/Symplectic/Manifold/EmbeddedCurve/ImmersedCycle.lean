/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.SomewhereInjective
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CanonicalClass
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Weight
public import TauCeti.Geometry.Symplectic.Manifold.ExceptionalImage
import TauCeti.Analysis.Complex.RiemannSurface.Genus
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity.Global
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Adjunction.Inequality
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CanonicalClass.Parity
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.CanonicalClass
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity

/-!
# Cycles of simple immersed curves in a good class

Let `X` be a closed connected four-manifold with an almost complex structure `J`, oriented by `J`,
with its intersection form and its canonical class `κ`
(`TauCeti.SmoothAlmostComplexStructure.canonicalClass`). This file proves Taubes's structure theorem
for a cycle `∑ m i • [u i]` of closed `J`-holomorphic curves `u i : S i → X` which are immersed and
simple, that is, somewhere injective. The curves may have double points, tangential ones included,
and may meet each other; the theorem says that they do neither.

* **One curve.** A simple immersed curve `u : S → X` of genus `g` satisfies the singular adjunction
  formula `[u] · [u] + κ · [u] = 2 g - 2 + 2 δ` for a natural number `δ` which vanishes exactly when
  `u` is injective, and `2 δ` is at least the number of ordered double points
  (`TauCeti.IsSomewhereInjective.exists_apply_self_add_canonicalClass_eq`). The inequality is
  adjunction for immersed curves with positivity of intersections at the double points
  (`TauCeti.curveChernNumber_add_ncard_doublePoints_le_eulerChar_add_intersectionForm`), and the
  parity holds since `κ` is characteristic. If the index `2 g - 2 - 2 κ · [u]` of the moduli space
  of such curves is nonnegative, as for a generic `J`, then `[u]`, `g` and `δ` satisfy
  `TauCeti.IsRegularSimpleCurve`, and if moreover `[u] · [u] < 0`, then `u` is injective and its
  image is an exceptional sphere
  (`TauCeti.IsSomewhereInjective.injective_and_range_mem_exceptionalImages_of_apply_self_neg`).
* **A cycle in a good class.** Suppose that the images are distinct, the multiplicities positive,
  the class `A` of the cycle good, every one of `d(A) / 2 = (A · A - κ · A) / 2` points on one of
  the images, and that the points on each curve cut its index down to a nonnegative dimension. Then
  every `u i` is injective, the images are pairwise disjoint, and the classes form a good cycle
  (`TauCeti.IsGoodCycle`) with singularity numbers zero
  (`TauCeti.SmoothAlmostComplexStructure.isGoodCycle_and_injective_and_disjoint_of_isGoodClass`).
  By the general theory of good cycles each image then contains exactly `d([u i]) / 2` points and
  each point lies on one image. The images of negative square are exceptional spheres of
  multiplicity one, and those of multiplicity at least two are square-zero tori
  (`TauCeti.SmoothAlmostComplexStructure.range_mem_exceptionalImages_and_eq_one_of_isGoodCycle`,
  `TauCeti.SmoothAlmostComplexStructure.range_mem_squareZeroTorusImages_of_isGoodCycle`).
* **A cycle in the canonical class.** A cycle of simple immersed curves of nonnegative index in the
  class `κ` likewise consists of disjoint embedded curves
  (`TauCeti.SmoothAlmostComplexStructure.`
  `isCanonicalCycle_and_injective_and_disjoint_of_sum_eq_canonicalClass`).
* **Configurations.** Disjoint injective curves through the points, with their multiplicities, are a
  point configuration of embedded images (`TauCeti.sum_single_range_mem_pointConfigurations`), one
  of those over which Taubes's count (`TauCeti.SmoothAlmostComplexStructure.taubesCount`) runs.

Simple curves with critical points are not treated: each critical point also contributes to `δ`, and
the adjunction formula used here is for immersions.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 (positivity of intersections and the adjunction
  formula).
-/

public section

open Module Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

/-- **Disjoint embedded curves through the points are a point configuration.** Let `u i` be finitely
many injective immersed closed pseudoholomorphic curves with pairwise disjoint images, and `m i`
positive multiplicities. If every point lies on one of the images, the images with the
multiplicities `m i` are a point configuration of embedded pseudoholomorphic images in the class
`∑ i, m i • (u i)_*[S i]`. -/
theorem sum_single_range_mem_pointConfigurations {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace H X]
    [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X} {ι P : Type*} [Fintype ι]
    {S : ι → Type} [∀ i, TopologicalSpace (S i)] [∀ i, T2Space (S i)]
    [∀ i, ChartedSpace ℂ (S i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (S i)] [∀ i, CompactSpace (S i)]
    [∀ i, ConnectedSpace (S i)] {u : ∀ i, C(S i, X)} {m : ι → ℕ}
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i))
    (himm : ∀ i x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I (u i) x))
    (hinj : ∀ i, Function.Injective (u i))
    (hdisj : Pairwise fun i j ↦ Disjoint (range (u i)) (range (u j))) (hm : ∀ i, 0 < m i)
    {pts : Set X → Finset P} (hcov : ∀ p, ∃ i, p ∈ pts (range (u i))) :
    ∑ i, Finsupp.single (range (u i)) (m i) ∈
      pointConfigurations Disjoint (embeddedCurveClass J) pts
        {T | IsEmbeddedPseudoholomorphicImage J T}
        (∑ i, m i • (complexHomologicalOrientation (S i)).mapFundamentalClass
          Complex.finrank_real_complex (u i)) := by
  -- The support of the sum is the set of the images.
  have hsupp (T : Set X) : T ∈ (∑ i, Finsupp.single (range (u i)) (m i)).support ↔
      ∃ i, range (u i) = T := by
    classical
    have hm₀ (i : ι) : m i ≠ 0 := (hm i).ne'
    simpa [Finsupp.single_apply, hm₀] using exists_congr fun i ↦ eq_comm
  refine mem_pointConfigurations.2 ⟨mem_compatibleConfigurations.2 ⟨fun T hT ↦ ?_, ?_, ?_⟩,
    fun p ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := (hsupp T).1 hT
    exact (EmbeddedPseudoholomorphicCurve.ofInjective (u i) (hu i) (hJu i) (himm i)
      (hinj i)).isEmbeddedPseudoholomorphicImage
  · intro T hT T' hT' hTT'
    obtain ⟨i, rfl⟩ := (hsupp T).1 hT
    obtain ⟨j, rfl⟩ := (hsupp T').1 hT'
    exact hdisj fun h ↦ hTT' (h ▸ rfl)
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.linearCombination_single,
      embeddedCurveClass_range_of_injective (hu i) (hJu i) (himm i) (hinj i)]
  · obtain ⟨i, hi⟩ := hcov p
    exact ⟨range (u i), (hsupp _).2 ⟨i, rfl⟩, hi⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X] [ChartedSpace E X] [IsManifold I ∞ X]
  {J : SmoothAlmostComplexStructure I X} (hE : finrank ℝ E = 4)
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

/-- The class `u_*[S]` of a closed curve `u : C(S, X)`. -/
local notation "cl" => HomologicalOrientation.mapFundamentalClass
  (complexHomologicalOrientation _) Complex.finrank_real_complex

/-! ### Singular adjunction for simple immersed curves -/

namespace IsSomewhereInjective

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [ConnectedSpace S] {u : C(S, X)}

/-- **The singular adjunction formula for simple immersed curves.** Let `u : S → X` be a simple
immersed pseudoholomorphic curve of genus `g` in a closed connected four-manifold oriented by its
almost complex structure. There is a natural number `δ` with
`[u] · [u] + κ · [u] = 2 g - 2 + 2 δ`, for the canonical class `κ`. The number of ordered pairs of
distinct points with the same image is at most `2 δ`, and `δ = 0` exactly when `u` is injective. -/
theorem exists_apply_self_add_canonicalClass_eq (hs : IsSomewhereInjective 𝓘(ℝ, ℂ) I u)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x)) :
    ∃ δ : ℕ, BJ (cl u) (cl u) + BJ (J.canonicalClass G' hE) (cl u) =
        2 * RiemannSurface.genus S - 2 + 2 * δ ∧
      {q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2}.ncard ≤ 2 * δ ∧ (δ = 0 ↔ Function.Injective u) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := .restrictScalars ℝ ‹_›
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ∞) (by simp)
  let v : C^∞⟮𝓘(ℝ, ℂ), S; I, X⟯ := ⟨u, hJu.contMDiff hu⟩
  have hD : {q : S × S | q.1 ≠ q.2 ∧ v q.1 = v q.2}.Finite :=
    hs.finite_doublePoints (v.contMDiff.of_le (by simp)) hJu himm
  have hle := curveChernNumber_add_ncard_doublePoints_le_eulerChar_add_intersectionForm
    (u := v) hJu G' hE himm hD
  have hiff := curveChernNumber_eq_eulerChar_add_intersectionForm_iff_injective
    (u := v) hJu G' hE himm hD
  have hc : BJ (J.canonicalClass G' hE) (cl u) = -curveChernNumber G' J v := by
    rw [J.intersectionForm_canonicalClass_left G' hE,
      curveChernNumber_eq_singularKronecker G' J v (f := u) rfl]
  have hχ := RiemannSurface.eulerChar_eq_two_sub_two_mul_genus S
  obtain ⟨k, hk⟩ := J.even_intersectionForm_self_sub_canonicalClass G' hE (cl u)
  change _ + (({q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2}.ncard : ℕ) : ℤ) ≤
    _ + BJ (cl u) (cl u) at hle
  change _ = _ + BJ (cl u) (cl u) ↔ Function.Injective u at hiff
  obtain ⟨δ, hδ⟩ := Int.eq_ofNat_of_zero_le
    (show 0 ≤ k + BJ (J.canonicalClass G' hE) (cl u) + 1 - RiemannSurface.genus S by lia)
  exact ⟨δ, by lia, by lia, by rw [← hiff]; lia⟩

/-- **Simple immersed curves of nonnegative index are regular simple curves.** If the index
`2 g - 2 - 2 κ · [u]` of a simple immersed curve `u` of genus `g` is nonnegative, then its class and
genus satisfy the numerical conditions of `TauCeti.IsRegularSimpleCurve` for a singularity number
`δ` which vanishes exactly when `u` is injective. -/
theorem exists_isRegularSimpleCurve (hs : IsSomewhereInjective 𝓘(ℝ, ℂ) I u)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x))
    (hind : 0 ≤ 2 * (RiemannSurface.genus S : ℤ) - 2 - 2 * BJ (J.canonicalClass G' hE) (cl u)) :
    ∃ δ : ℕ, IsRegularSimpleCurve BJ (J.canonicalClass G' hE) (cl u) (RiemannSurface.genus S) δ ∧
      (δ = 0 ↔ Function.Injective u) := by
  obtain ⟨δ, hadj, -, hδ⟩ := hs.exists_apply_self_add_canonicalClass_eq hE G' hu hJu himm
  exact ⟨δ, ⟨hadj, hind⟩, hδ⟩

/-- **Simple immersed curves of negative square and nonnegative index are exceptional spheres.** If
a simple immersed curve `u` has nonnegative index `2 g - 2 - 2 κ · [u]` and `[u] · [u] < 0`, then it
is injective and its image is an embedded sphere of square `-1`. -/
theorem injective_and_range_mem_exceptionalImages_of_apply_self_neg
    (hs : IsSomewhereInjective 𝓘(ℝ, ℂ) I u) (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x))
    (hind : 0 ≤ 2 * (RiemannSurface.genus S : ℤ) - 2 - 2 * BJ (J.canonicalClass G' hE) (cl u))
    (hneg : BJ (cl u) (cl u) < 0) :
    Function.Injective u ∧ range u ∈ exceptionalImages J BJ := by
  obtain ⟨δ, hreg, hδ⟩ := hs.exists_isRegularSimpleCurve hE G' hu hJu himm hind
  have hinj := hδ.1 (hreg.singularity_eq_zero_of_apply_self_neg hneg)
  have hcl := EmbeddedPseudoholomorphicCurve.homologyClass_ofInjective u hu hJu himm hinj
  exact ⟨hinj, (EmbeddedPseudoholomorphicCurve.ofInjective u hu hJu himm hinj)
    |>.range_mem_exceptionalImages_of_apply_self_neg G' hE
      (hcl ▸ sub_nonneg.2 hreg.apply_canonical_le_apply_self) (hcl ▸ hneg)⟩

end IsSomewhereInjective

/-! ### Cycles of simple immersed curves -/

namespace SmoothAlmostComplexStructure

variable {ι : Type*} {S : ι → Type} [∀ i, TopologicalSpace (S i)]
  [∀ i, T2Space (S i)] [∀ i, ChartedSpace ℂ (S i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (S i)]
  [∀ i, CompactSpace (S i)] [∀ i, ConnectedSpace (S i)] {u : ∀ i, C(S i, X)} {m : ι → ℕ}

/-- The curves of a family of immersed closed curves with distinct images have pairwise nonnegative
intersection numbers, and these vanish exactly for disjoint images. -/
private theorem intersectionForm_nonneg_and_eq_zero_iff
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i))
    (himm : ∀ i x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I (u i) x))
    (hne : Function.Injective fun i ↦ range (u i)) {i j : ι} (hij : i ≠ j) :
    0 ≤ BJ (cl (u i)) (cl (u j)) ∧
      (BJ (cl (u i)) (cl (u j)) = 0 ↔ Disjoint (range (u i)) (range (u j))) := by
  have (i : ι) : IsManifold 𝓘(ℝ, ℂ) ∞ (S i) :=
    .restrictScalars ℝ (‹∀ i, IsManifold 𝓘(ℂ) ∞ (S i)› i)
  have hu₂ (i : ι) : ContMDiff 𝓘(ℝ, ℂ) I 2 (u i) := ((hJu i).contMDiff (hu i)).of_le (by simp)
  have hfin := finite_setOf_apply_eq_of_range_ne (hu₂ i) (hJu i)
    (fun x ↦ mfderiv_ne_zero_of_injective (himm i x)) (hu₂ j) (hJu j)
    (fun x ↦ mfderiv_ne_zero_of_injective (himm j x)) (hne.ne hij)
  exact ⟨(Nat.cast_nonneg _).trans
      (ncard_le_intersectionForm_mapFundamentalClass_of_isPseudoholomorphic hE _ (hu i) (hJu i) _
        (hu j) (hJu j) hfin),
    intersectionForm_mapFundamentalClass_eq_zero_iff_of_isPseudoholomorphic hE _ (hu i) (hJu i) _
      (hu j) (hJu j) hfin⟩

variable [Fintype ι] {P : Type*} [Fintype P] {y : P → X} {A : secondHomology X}

/-- **The structure theorem for cycles of simple immersed curves in a good class.** On a closed
connected four-manifold oriented by its almost complex structure, let `∑ m i • [u i] = A` be a
positive cycle of simple immersed closed pseudoholomorphic curves with distinct images in a good
class `A`, and let `y p` be `d(A) / 2 = (A · A - κ · A) / 2` points, each on one of the images, such
that the points on each curve cut its index `2 g - 2 - 2 κ · [u i]` down to a nonnegative dimension.
Then the classes `[u i]` form a good cycle with singularity numbers zero, every `u i` is injective,
and the images are pairwise disjoint. -/
theorem isGoodCycle_and_injective_and_disjoint_of_isGoodClass
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i))
    (himm : ∀ i x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I (u i) x))
    (hs : ∀ i, IsSomewhereInjective 𝓘(ℝ, ℂ) I (u i))
    (hne : Function.Injective fun i ↦ range (u i)) (hm : ∀ i, 0 < m i)
    (hind : ∀ i, 2 * ({p | y p ∈ range (u i)}.ncard : ℤ) ≤
      2 * RiemannSurface.genus (S i) - 2 - 2 * BJ (J.canonicalClass G' hE) (cl (u i)))
    (hA : IsGoodClass J BJ A) (hsum : ∑ i, m i • cl (u i) = A)
    (hcov : ∀ p, ∃ i, y p ∈ range (u i))
    (hdim : BJ A A - BJ (J.canonicalClass G' hE) A = 2 * Fintype.card P) :
    IsGoodCycle BJ (J.canonicalClass G' hE) A (fun i ↦ cl (u i)) m 0
        (fun i ↦ (toFinite {p | y p ∈ range (u i)}).toFinset) ∧
      (∀ i, Function.Injective (u i)) ∧
      Pairwise fun i j ↦ Disjoint (range (u i)) (range (u j)) := by
  have hind₀ (i : ι) := (by positivity : (0 : ℤ) ≤ 2 * ({p | y p ∈ range (u i)}.ncard : ℤ)).trans
    (hind i)
  choose δ hreg hδ using fun i ↦
    (hs i).exists_isRegularSimpleCurve hE G' (hu i) (hJu i) (himm i) (hind₀ i)
  have hgood : IsGoodCycle BJ (J.canonicalClass G' hE) A (fun i ↦ cl (u i)) m δ
      (fun i ↦ (toFinite {p | y p ∈ range (u i)}).toFinset) := by
    refine isGoodCycle_of_isRegularSimpleCurve hm (fun hij ↦
      (intersectionForm_nonneg_and_eq_zero_iff hE hu hJu himm hne hij).1) hreg (fun i ↦ ?_)
      (fun i hneg ↦ ?_) hsum (fun p ↦ ?_) hdim
    · rw [← ncard_eq_toFinset_card]
      exact hind i
    · obtain ⟨hinj, hex⟩ := (hs i).injective_and_range_mem_exceptionalImages_of_apply_self_neg
        hE G' (hu i) (hJu i) (himm i) (hind₀ i) hneg
      have h := isGoodClass_iff.1 hA _ hex
      rwa [embeddedCurveClass_range_of_injective (hu i) (hJu i) (himm i) hinj] at h
    · simpa using hcov p
  obtain rfl : δ = 0 := funext hgood.singularity_eq_zero
  refine ⟨hgood, fun i ↦ (hδ i).1 rfl, fun i j hij ↦ ?_⟩
  exact (intersectionForm_nonneg_and_eq_zero_iff hE hu hJu himm hne hij).2.1
    (hgood.apply_eq_zero (HomologicalOrientation.isSymm_intersectionForm _ hE rfl) hij)

/-- **Cycles of simple immersed curves in the canonical class are disjoint and embedded.** On a
closed connected four-manifold oriented by its almost complex structure, let `∑ m i • [u i] = κ` be
a positive cycle of simple immersed closed pseudoholomorphic curves with distinct images and
nonnegative indices `2 g - 2 - 2 κ · [u i]` in the canonical class. Then the classes `[u i]` form a
canonical cycle, every `u i` is injective, and the images are pairwise disjoint. -/
theorem isCanonicalCycle_and_injective_and_disjoint_of_sum_eq_canonicalClass
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i))
    (himm : ∀ i x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I (u i) x))
    (hs : ∀ i, IsSomewhereInjective 𝓘(ℝ, ℂ) I (u i))
    (hne : Function.Injective fun i ↦ range (u i)) (hm : ∀ i, 0 < m i)
    (hind : ∀ i, 0 ≤
      2 * (RiemannSurface.genus (S i) : ℤ) - 2 - 2 * BJ (J.canonicalClass G' hE) (cl (u i)))
    (hsum : ∑ i, m i • cl (u i) = J.canonicalClass G' hE) :
    IsCanonicalCycle BJ (J.canonicalClass G' hE) (fun i ↦ cl (u i)) m ∧
      (∀ i, Function.Injective (u i)) ∧
      Pairwise fun i j ↦ Disjoint (range (u i)) (range (u j)) := by
  choose δ hreg hδ using fun i ↦
    (hs i).exists_isRegularSimpleCurve hE G' (hu i) (hJu i) (himm i) (hind i)
  have hcan := isCanonicalCycle_of_isRegularSimpleCurve hm (fun hij ↦
    (intersectionForm_nonneg_and_eq_zero_iff hE hu hJu himm hne hij).1) hreg hsum
  exact ⟨hcan, fun i ↦ (hδ i).1 (hcan.singularity_eq_zero hreg i), fun i j hij ↦
    (intersectionForm_nonneg_and_eq_zero_iff hE hu hJu himm hne hij).2.1
      (hcan.apply_eq_zero_of_ne (HomologicalOrientation.isSymm_intersectionForm _ hE rfl) hij)⟩

omit [ConnectedSpace X] in
/-- **Components of negative square are exceptional spheres of multiplicity one.** If the classes of
closed curves form a good cycle, `u i` is an injective immersed pseudoholomorphic curve among them,
and `[u i] · [u i] < 0`, then the image of `u i` is an exceptional image and `m i = 1`. -/
theorem range_mem_exceptionalImages_and_eq_one_of_isGoodCycle {δ : ι → ℕ}
    {pts : ι → Finset P}
    (h : IsGoodCycle BJ (J.canonicalClass G' hE) A (fun i ↦ cl (u i)) m δ pts) {i : ι}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i))
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I (u i) x)) (hinj : Function.Injective (u i))
    (hneg : BJ (cl (u i)) (cl (u i)) < 0) : range (u i) ∈ exceptionalImages J BJ ∧ m i = 1 := by
  have hcl := EmbeddedPseudoholomorphicCurve.homologyClass_ofInjective (u i) hu hJu himm hinj
  have hd : 0 ≤ BJ (cl (u i)) (cl (u i)) - BJ (J.canonicalClass G' hE) (cl (u i)) := by
    rw [h.apply_self_sub_apply_canonical_eq i]
    positivity
  exact ⟨(EmbeddedPseudoholomorphicCurve.ofInjective (u i) hu hJu himm hinj)
      |>.range_mem_exceptionalImages_of_apply_self_neg G' hE (hcl ▸ hd) (hcl ▸ hneg),
    h.mult_eq_one_of_apply_self_neg (HomologicalOrientation.isSymm_intersectionForm _ hE rfl) hneg⟩

omit [ConnectedSpace X] in
/-- **Repeated components are square-zero tori.** If the classes of closed curves form a good
cycle, `u i` is an injective immersed pseudoholomorphic curve among them, and `m i ≥ 2`, then the
image of `u i` is an embedded torus of square zero. By
`TauCeti.IsGoodCycle.eq_empty_of_one_lt_mult` and
`TauCeti.IsGoodCycle.apply_canonical_eq_zero_of_one_lt_mult` it contains none of the points and is
orthogonal to the canonical class. -/
theorem range_mem_squareZeroTorusImages_of_isGoodCycle {δ : ι → ℕ}
    {pts : ι → Finset P}
    (h : IsGoodCycle BJ (J.canonicalClass G' hE) A (fun i ↦ cl (u i)) m δ pts) {i : ι}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i))
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I (u i) x)) (hinj : Function.Injective (u i))
    (hi : 1 < m i) : range (u i) ∈ squareZeroTorusImages J BJ := by
  have hB := HomologicalOrientation.isSymm_intersectionForm
    ((J.orientation hE).toHomologicalOrientation hE) hE rfl
  let C := EmbeddedPseudoholomorphicCurve.ofInjective (u i) hu hJu himm hinj
  have hcl : C.homologyClass = cl (u i) :=
    EmbeddedPseudoholomorphicCurve.homologyClass_ofInjective (u i) _ _ _ _
  have hsq := h.apply_self_eq_zero_of_one_lt_mult hB hi
  have hκ := h.apply_canonical_eq_zero_of_one_lt_mult hB hi
  rw [← hcl] at hsq hκ
  have hadj := C.two_mul_genus_sub_two_eq_add_canonicalClass G' hE
  exact C.range_mem_squareZeroTorusImages_iff.2 ⟨by lia, hsq⟩

end SmoothAlmostComplexStructure

end TauCeti
