/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Genus
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Positivity

/-!
# The ray count of embedded pseudoholomorphic curves

Let `X` be a closed four-manifold with an almost complex structure `J`, oriented by a homological
orientation, and let `A₀ ∈ H₂(X; ℤ)` be a class with `A₀ · A₀ = 0`. In Taubes's count of embedded
pseudoholomorphic curves, the configurations whose components all lie on the ray of `A₀`, with
classes `m • A₀` for positive integers `m`, are counted by an infinite product of the local series
of their components. This file proves this for the actual embedded curves of `X`, with the labels
of the components as inputs.

* **Ray curves are tori.** An embedded curve whose class is a multiple of `A₀` has square zero.
  If moreover `A₀` is orthogonal to the canonical class `κ = -c₁(TX, J)`, the curve has genus one
  (`TauCeti.EmbeddedPseudoholomorphicCurve.genus_eq_one_of_homologyClass_eq_zsmul`), by the
  adjunction formula for curves of square zero.
* **Ray classes are not torsion.** If a closed two-form tames `J` and some multiple of `A₀` is
  the class of an embedded curve, the multiples `n • A₀`, `n : ℕ`, are pairwise distinct
  (`TauCeti.SmoothTwoForm.Tames.injective_nsmul_of_embeddedCurveClass_eq_zsmul`, in
  `TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Area`): the area of `A₀` is nonzero.
* **The ray count is the ray series.** Let `T` be a set of subsets of `X`, the subset `S` of class
  `m S • A₀`, carrying the four-twist weight `w S = w_(σ S, i S)`, and let `n ↦ n • A₀` be
  injective. Every member of `T` is then an embedded image, since other subsets have class `0`
  (`TauCeti.isEmbeddedPseudoholomorphicImage_of_embeddedCurveClass_eq_nsmul`), and distinct images
  of `T` are disjoint, by positivity of intersections
  (`TauCeti.HomologicalOrientation.pairwise_disjoint_of_embeddedCurveClass_eq_nsmul`), so every
  multiplicity assignment on `T` is a configuration. Hence the count in class `j • A₀` of the
  configurations supported in `T` is the `j`-th coefficient of the ray series
  `∏_(S ∈ s) f_(σ S, i S)(t ^ m S)`, for every finite subfamily `s` containing the images of `T`
  of class at most `j • A₀`
  (`TauCeti.HomologicalOrientation.`
  `configurationCount_embeddedCurveClass_eq_coeff_rayTorusWeightSeries`). The images of `T` are
  images of tori when moreover `⟨c₁(TX, J), A₀⟩ = 0`, by the first point; the count itself only
  uses their classes and their torus weights.
* **The generating series.** If each class contains only finitely many images of `T`, as for the
  isolated tori of a generic `J`, the generating series `∑_j N_j t ^ j` of these counts is the
  infinite product `∏_(S ∈ T) f_(σ S, i S)(t ^ m S)`
  (`TauCeti.HomologicalOrientation.mk_configurationCount_embeddedCurveClass_eq_tprod`).
* **The comparison with the full count.** A total class `j • A₀` does not force the components of
  a configuration onto the ray. If every configuration of embedded curves in class `j • A₀` is
  supported in `T`, the count over all embedded images in that class is the ray count, and so the
  coefficient of the ray series
  (`TauCeti.HomologicalOrientation.`
  `configurationCount_embeddedCurveClass_eq_coeff_rayTorusWeightSeries_of_forall_support_subset`).

The labels `(σ S, i S)` of the images of `T`, read from the determinant signs of their twisted
normal operators, and the finiteness of the images of `T` in each class are inputs here.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005,
  §5.
-/

public section

open Module PowerSeries
open scoped ContDiff

namespace TauCeti

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  {A₀ : secondHomology X}

namespace EmbeddedPseudoholomorphicCurve

/-- **Curves on a square-zero ray orthogonal to the canonical class are tori.** If
`A₀ · A₀ = 0` and `⟨c₁(TX, J), A₀⟩ = 0`, for some orientation of the closed almost complex
four-manifold `X`, then every embedded pseudoholomorphic curve whose class is a multiple of `A₀`
has genus one. -/
theorem genus_eq_one_of_homologyClass_eq_zsmul (C : EmbeddedPseudoholomorphicCurve J)
    (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ E = 2 * finrank ℂ G')] (o : HomologicalOrientation X E 4)
    (hE : finrank ℝ E = 4) (hA₀ : o.intersectionForm hE rfl A₀ A₀ = 0)
    (hκ : (((TopCat.of X).singularKronecker ℤ 2
      (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom A₀).down = 0)
    {n : ℤ} (hC : C.homologyClass = n • A₀) : RiemannSurface.genus C.carrier = 1 := by
  refine (C.singularKronecker_firstChernClass_homologyClass_eq_zero_iff_genus_eq_one G' o hE
    (by simp [hC, hA₀])).1 ?_
  rw [hC, map_zsmul, ULift.smul_down, hκ, smul_zero]

end EmbeddedPseudoholomorphicCurve

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [CompactSpace X] in
/-- On the ray of a class `A₀` with `n ↦ n • A₀` injective, a subset of class `m • A₀`, `m ≠ 0`,
is an embedded pseudoholomorphic image: subsets which are not such images have class `0`. -/
theorem isEmbeddedPseudoholomorphicImage_of_embeddedCurveClass_eq_nsmul
    (hinj : Function.Injective fun n : ℕ ↦ n • A₀) {S : Set X} {m : ℕ} (hm : m ≠ 0)
    (hcls : embeddedCurveClass J S = m • A₀) : IsEmbeddedPseudoholomorphicImage J S := by
  by_contra hS
  rw [embeddedCurveClass_of_not hS] at hcls
  exact hm (hinj (hcls.symm.trans (zero_smul ℕ A₀).symm))

namespace HomologicalOrientation

variable (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4) {T : Set (Set X)}
  {m : Set X → ℕ+} {σ : Set X → Bool} {i : Set X → Fin 4} {w : Set X → ℕ → ℤ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [CompactSpace X] in
/-- The images of a family on the ray of a class `A₀` that is not torsion, of classes `m S • A₀`
with `m S` positive, are embedded pseudoholomorphic images. -/
private theorem forall_isEmbeddedPseudoholomorphicImage
    (hcls : ∀ S ∈ T, embeddedCurveClass J S = (m S : ℕ) • A₀)
    (hinj : Function.Injective fun n : ℕ ↦ n • A₀) :
    ∀ S ∈ T, IsEmbeddedPseudoholomorphicImage J S := fun S hS ↦
  isEmbeddedPseudoholomorphicImage_of_embeddedCurveClass_eq_nsmul hinj (m S).ne_zero (hcls S hS)

/-- **The ray count with torus weights is the ray series.** Let `T` be a set of subsets of `X`,
the subset `S` of class `m S • A₀`, where `A₀ · A₀ = 0` and `n ↦ n • A₀` is injective, so that
`S` is an embedded pseudoholomorphic image. Let `S` carry the four-twist weight
`w S = w_(σ S, i S)`. The count in class `j • A₀` of the configurations of embedded curves
supported in `T` is the `j`-th coefficient of the ray series `∏_(S ∈ s) f_(σ S, i S)(t ^ m S)`,
for every finite subfamily `s` of `T` containing the images of class at most `j • A₀`. The images
of `T` are images of tori when moreover `⟨c₁(TX, J), A₀⟩ = 0`
(`TauCeti.EmbeddedPseudoholomorphicCurve.genus_eq_one_of_homologyClass_eq_zsmul`). -/
theorem configurationCount_embeddedCurveClass_eq_coeff_rayTorusWeightSeries
    (hA₀ : o.intersectionForm hE rfl A₀ A₀ = 0)
    (hcls : ∀ S ∈ T, embeddedCurveClass J S = (m S : ℕ) • A₀)
    (hinj : Function.Injective fun n : ℕ ↦ n • A₀) (hw : ∀ S ∈ T, w S = torusWeight (σ S) (i S))
    {s : Finset (Set X)} (hsT : ↑s ⊆ T) {j : ℕ} (hs : ∀ S ∈ T, (m S : ℕ) ≤ j → S ∈ s) :
    configurationCount Disjoint (embeddedCurveClass J) w T (j • A₀) =
      PowerSeries.coeff j (rayTorusWeightSeries s m σ i) :=
  configurationCount_eq_coeff_rayTorusWeightSeries
    (o.pairwise_disjoint_of_embeddedCurveClass_eq_nsmul hE
      (forall_isEmbeddedPseudoholomorphicImage hcls hinj) hA₀ hcls) hcls hinj hw hsT hs

open scoped PowerSeries.WithPiTopology in
/-- **The generating series of the ray counts with torus weights.** Let `T` be a set of subsets of
`X` with finitely many in each class, the subset `S` of class `m S • A₀`, where `A₀ · A₀ = 0` and
`n ↦ n • A₀` is injective, so that `S` is an embedded pseudoholomorphic image. Let `S` carry the
four-twist weight `w S = w_(σ S, i S)`. The series `∑_j N_j t ^ j` of the counts `N_j` in class
`j • A₀` of the configurations of embedded curves supported in `T` is the infinite product
`∏_(S ∈ T) f_(σ S, i S)(t ^ m S)`, in the coefficientwise topology
(`PowerSeries.WithPiTopology`). -/
theorem mk_configurationCount_embeddedCurveClass_eq_tprod
    (hA₀ : o.intersectionForm hE rfl A₀ A₀ = 0)
    (hcls : ∀ S ∈ T, embeddedCurveClass J S = (m S : ℕ) • A₀)
    (hinj : Function.Injective fun n : ℕ ↦ n • A₀) (hw : ∀ S ∈ T, w S = torusWeight (σ S) (i S))
    (hfin : ∀ B, {S ∈ T | embeddedCurveClass J S = B}.Finite) :
    PowerSeries.mk (fun j ↦ configurationCount Disjoint (embeddedCurveClass J) w T (j • A₀)) =
      ∏' S : T, expand (m S) (m S).ne_zero (torusWeightSeries (σ S) (i S)) := by
  refine mk_configurationCount_eq_tprod
    (o.pairwise_disjoint_of_embeddedCurveClass_eq_nsmul hE
      (forall_isEmbeddedPseudoholomorphicImage hcls hinj) hA₀ hcls) hcls hinj hw fun n ↦ ?_
  -- An image of `T` of multiplicity at most `n` has one of the classes `k • A₀`, `k ≤ n`.
  refine ((Finset.range (n + 1)).finite_toSet.biUnion fun k _ ↦ hfin (k • A₀)).subset ?_
  rintro S ⟨hS, hSn⟩
  exact Set.mem_iUnion₂.2 ⟨m S, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hSn)),
    hS, hcls S hS⟩

/-- **The full count on a square-zero ray is the ray series.** Let `T` be a set of subsets of `X`,
the subset `S` of class `m S • A₀`, where `A₀ · A₀ = 0` and `n ↦ n • A₀` is injective, so that
`S` is an embedded pseudoholomorphic image. Let the weights of the images of `T` be the
four-twist weights `w S = w_(σ S, i S)`. If every configuration of embedded curves in class
`j • A₀` is supported in `T`, the count of all configurations of embedded curves in class `j • A₀`
is the `j`-th coefficient of the ray series `∏_(S ∈ s) f_(σ S, i S)(t ^ m S)`, for every finite
subfamily `s` of `T` containing the images of class at most `j • A₀`. -/
theorem configurationCount_embeddedCurveClass_eq_coeff_rayTorusWeightSeries_of_forall_support_subset
    (hA₀ : o.intersectionForm hE rfl A₀ A₀ = 0)
    (hcls : ∀ S ∈ T, embeddedCurveClass J S = (m S : ℕ) • A₀)
    (hinj : Function.Injective fun n : ℕ ↦ n • A₀) (hw : ∀ S ∈ T, w S = torusWeight (σ S) (i S))
    {s : Finset (Set X)} (hsT : ↑s ⊆ T) {j : ℕ} (hs : ∀ S ∈ T, (m S : ℕ) ≤ j → S ∈ s)
    (hray : ∀ l ∈ embeddedCurveConfigurations J (j • A₀), ↑l.support ⊆ T) :
    configurationCount Disjoint (embeddedCurveClass J) w {S | IsEmbeddedPseudoholomorphicImage J S}
      (j • A₀) = PowerSeries.coeff j (rayTorusWeightSeries s m σ i) := by
  rw [← configurationCount_eq_of_forall_support_subset
    (fun S hS ↦ forall_isEmbeddedPseudoholomorphicImage hcls hinj S hS)
    fun l hl ↦ hray l (by rwa [embeddedCurveConfigurations_def])]
  exact o.configurationCount_embeddedCurveClass_eq_coeff_rayTorusWeightSeries hE hA₀ hcls hinj hw
    hsT hs

end HomologicalOrientation

end TauCeti
