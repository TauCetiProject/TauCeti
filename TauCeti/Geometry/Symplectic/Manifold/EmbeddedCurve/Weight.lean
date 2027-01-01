/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CanonicalClass
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Exceptional
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Intersection
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Ray
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TorusLabel
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.CanonicalClass

/-!
# The weights of embedded images in Taubes's count

In Taubes's count of embedded pseudoholomorphic curves in a symplectic four-manifold `(X, J)`, a
configuration is a finite set of pairwise disjoint embedded images `C_a` with positive
multiplicities `m_a`, and it contributes the product of the contributions of its components.
Multiplicities above one are allowed only on the square-zero tori: an embedded torus `C` with
`[C] · [C] = 0` taken `m` times contributes the coefficient `w_(σ, i)(m)` of `t ^ m` in the local
series `f_(σ, i)` of its label `(σ, i)`, read off the twisted determinant signs of its normal
operator, while every other image contributes its sign, and only with multiplicity one.

This file packages these contributions as the weights `w S m` of the abstract count
`TauCeti.configurationCount`, a function of the image `S ⊆ X` and the multiplicity `m`, with the
labels of the tori derived from the tori themselves rather than supplied as inputs.

The label `(σ, i)` of a torus (`TauCeti.embeddedTorusLabel`) is meaningful only for the image of a
framed torus (`TauCeti.NormallyFramedTorus`) with `σ ≠ 0`. The weights are defined for every
square-zero torus: a label with `σ = 0` is given the series `f_(-, i)`, and a torus which is not
the image of a framed torus has the default label `0`, hence the series `f_(-, 0)`.

* `TauCeti.squareZeroTorusImages J B` is the set of images of embedded pseudoholomorphic tori,
  that is of embedded curves of genus one, of square zero for the intersection form `B`. Whether
  the image of a curve is such a torus is read off the curve itself
  (`TauCeti.EmbeddedPseudoholomorphicCurve.range_mem_squareZeroTorusImages_iff`). No exceptional
  sphere is a square-zero torus (`TauCeti.disjoint_exceptionalImages_squareZeroTorusImages`).
  For the orientation by `J`, an embedded component of multiplicity at least two of a good cycle
  is a square-zero torus
  (`TauCeti.IsGoodCycle.range_mem_squareZeroTorusImages_of_one_lt_mult`).
* `TauCeti.embeddedCurveSeries J hE B ε S` is the **local series** of an image `S`: the series
  `f_(σ, i)` of the label `(σ, i)` of `S` (`TauCeti.embeddedTorusLabel`) when `S` is a
  square-zero torus, and `1 + ε S t` otherwise, where `ε S` is the sign of the ordinary
  component `S`. It has constant term `1` (`TauCeti.constantCoeff_embeddedCurveSeries`).
* `TauCeti.embeddedCurveWeight J hE B ε S m` is its coefficient of `t ^ m`, the contribution of
  `S` taken `m` times: the torus weight `TauCeti.embeddedTorusWeight` on square-zero tori
  (`TauCeti.embeddedCurveWeight_of_mem`), and `ε S` in multiplicity one and `0` in higher
  multiplicities on the other images (`TauCeti.embeddedCurveWeight_one_of_notMem`,
  `TauCeti.embeddedCurveWeight_of_notMem_of_two_le`). So only square-zero tori carry nonzero
  weight in multiplicity at least two
  (`TauCeti.mem_squareZeroTorusImages_of_embeddedCurveWeight_ne_zero`), every other image with
  nonzero weight in a positive multiplicity has multiplicity one and nonzero sign
  (`TauCeti.mem_squareZeroTorusImages_or_eq_one_and_ne_zero_of_embeddedCurveWeight_ne_zero`),
  and a torus taken once contributes its untwisted determinant sign
  (`TauCeti.embeddedCurveWeight_one_of_mem`). The
  weights do not depend on the metric used to define the normal operators
  (`TauCeti.embeddedCurveWeight_congr_riemannianBundle`).

The signs `ε` of the ordinary components are a parameter: every statement below holds for all of
them. With these weights the hypotheses on the weights in the general theorems about the count
become consequences:

* **Bad classes.** Exceptional spheres have square `-1`, so they are not square-zero tori and are
  weighted with multiplicity one only. Hence the count vanishes in every class that is not good,
  with or without point constraints, as soon as every exceptional image satisfies the adjunction
  formula (`TauCeti.HomologicalOrientation.`
  `configurationCount_embeddedCurveWeight_eq_zero_of_not_isGoodClass`,
  `TauCeti.HomologicalOrientation.`
  `pointConfigurationCount_embeddedCurveWeight_eq_zero_of_not_isGoodClass`). For the orientation
  of `X` by `J` the adjunction formula holds for every exceptional image, so the count vanishes in
  every bad class with no hypothesis left
  (`TauCeti.configurationCount_embeddedCurveWeight_eq_zero_of_not_isGoodClass`,
  `TauCeti.pointConfigurationCount_embeddedCurveWeight_eq_zero_of_not_isGoodClass`). Likewise a
  class with a configuration of nonzero weight is good
  (`TauCeti.isGoodClass_of_prod_embeddedCurveWeight_ne_zero`).
* **Negative virtual dimension.** Only images of square zero carry higher multiplicities, so the
  count vanishes in classes `A` with `A · A - κ · A < 0` as soon as every candidate has
  nonnegative virtual dimension
  (`TauCeti.HomologicalOrientation.`
  `configurationCount_embeddedCurveWeight_eq_zero_of_apply_self_sub_apply_canonical_neg`).
* **Square-zero rays.** The square-zero tori are the embedded images `S` with `[S] · [S] = 0` and
  `⟨c₁(TX, J), [S]⟩ = 0` (`TauCeti.HomologicalOrientation.mem_squareZeroTorusImages_iff`); for the
  orientation by `J` they are orthogonal to the canonical class `κ`
  (`TauCeti.SmoothAlmostComplexStructure.`
  `intersectionForm_canonicalClass_eq_zero_of_mem_squareZeroTorusImages`). So if
  `A₀ · A₀ = 0` and `⟨c₁(TX, J), A₀⟩ = 0`, every subset of nonzero class a multiple of `A₀` is a
  square-zero torus
  (`TauCeti.HomologicalOrientation.mem_squareZeroTorusImages_of_embeddedCurveClass_eq_zsmul`).
  So the ray counts with these weights are the coefficients of the ray series
  `∏_S f_(σ S, i S)(t ^ m S)` of the labels `(σ S, i S)` of the tori themselves
  (`TauCeti.HomologicalOrientation.`
  `configurationCount_embeddedCurveWeight_eq_coeff_rayTorusWeightSeries`,
  `TauCeti.HomologicalOrientation.mk_configurationCount_embeddedCurveWeight_eq_tprod`,
  `TauCeti.HomologicalOrientation.`
  `configurationCount_embeddedCurveWeight_eq_coeff_rayTorusWeightSeries_of_forall_support_subset`).
* **Disjoint families.** For a family of pairwise disjoint images of positive period, finitely
  many below each cutoff, the generating series of the counts is the product of the local series
  at the monomials of the classes
  (`TauCeti.hasProd_ofPowerSeries_configurationCountSeries_embeddedCurveSeries`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005,
  §5.
-/

public section

noncomputable section

open Bundle Set Module
open scoped Manifold ContDiff

namespace TauCeti

section Torus

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]

variable (J : SmoothAlmostComplexStructure I X) (B : IntersectionForm X)

/-- The **square-zero torus images** of an almost complex structure `J`, for the intersection
form `B`: the images `S` of the embedded pseudoholomorphic curves of genus one with
`[S] · [S] = 0`. These are the components that Taubes's count allows with multiplicity above
one. -/
def squareZeroTorusImages : Set (Set X) :=
  {S | (∃ C : EmbeddedPseudoholomorphicCurve J, range C.toFun = S ∧
      RiemannSurface.genus C.carrier = 1) ∧
    B (embeddedCurveClass J S) (embeddedCurveClass J S) = 0}

variable {J B} {S : Set X}

@[simp]
theorem mem_squareZeroTorusImages :
    S ∈ squareZeroTorusImages J B ↔ (∃ C : EmbeddedPseudoholomorphicCurve J, range C.toFun = S ∧
      RiemannSurface.genus C.carrier = 1) ∧
        B (embeddedCurveClass J S) (embeddedCurveClass J S) = 0 :=
  Iff.rfl

/-- A square-zero torus image is an embedded pseudoholomorphic image. -/
theorem isEmbeddedPseudoholomorphicImage_of_mem_squareZeroTorusImages
    (hS : S ∈ squareZeroTorusImages J B) : IsEmbeddedPseudoholomorphicImage J S :=
  let ⟨C, hC, _⟩ := hS.1
  isEmbeddedPseudoholomorphicImage_iff.2 ⟨C, hC⟩

/-- A square-zero torus image has square zero. -/
theorem apply_self_eq_zero_of_mem_squareZeroTorusImages (hS : S ∈ squareZeroTorusImages J B) :
    B (embeddedCurveClass J S) (embeddedCurveClass J S) = 0 :=
  hS.2

/-- **No exceptional sphere is a square-zero torus**: the former have square `-1`. -/
theorem disjoint_exceptionalImages_squareZeroTorusImages :
    Disjoint (exceptionalImages J B) (squareZeroTorusImages J B) :=
  Set.disjoint_left.2 fun S hS hS' ↦ by
    have h := apply_self_eq_neg_one_of_mem_exceptionalImages hS
    rw [apply_self_eq_zero_of_mem_squareZeroTorusImages hS'] at h
    omega

/-- **The image of a curve is a square-zero torus when the curve is.** Since all parametrizations
of an embedded image are biholomorphic, the image of an embedded pseudoholomorphic curve `C` is a
square-zero torus image exactly when `C` has genus one and `[C] · [C] = 0`. -/
theorem EmbeddedPseudoholomorphicCurve.range_mem_squareZeroTorusImages_iff [T2Space X]
    (C : EmbeddedPseudoholomorphicCurve J) :
    range C.toFun ∈ squareZeroTorusImages J B ↔
      RiemannSurface.genus C.carrier = 1 ∧ B C.homologyClass C.homologyClass = 0 := by
  rw [mem_squareZeroTorusImages, embeddedCurveClass_range]
  refine and_congr_left' ⟨fun ⟨C', h, hg⟩ ↦ ?_, fun hg ↦ ⟨C, rfl, hg⟩⟩
  rw [← hg]
  exact (C.reparam C' h.symm).toHomeomorph.toHomotopyEquiv.genus_eq

end Torus

section Weight

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]

variable (J : SmoothAlmostComplexStructure I X) (hE : finrank ℝ E = 4) (B : IntersectionForm X)
  (ε : Set X → ℤ)

open Classical in
/-- The **local series** of an embedded image `S` in Taubes's count, for the signs `ε` of the
ordinary components. On a square-zero torus image it is the series `f_(σ, i)` of the label
`(σ, i)` of the torus (`TauCeti.embeddedTorusLabel`); on every other image it is `1 + ε S t`, so
that an ordinary component occurs with multiplicity one only, with sign `ε S`. The label is
meaningful only for the image of a framed torus with `σ ≠ 0`. If `σ = 0` the series is `f_(-, i)`,
and a torus which is not the image of a framed torus has the default label `0`, hence the series
`f_(-, 0)`. -/
def embeddedCurveSeries (S : Set X) : PowerSeries ℤ :=
  if S ∈ squareZeroTorusImages J B then
    torusWeightSeries (decide ((embeddedTorusLabel J hE S).1 = 1)) (embeddedTorusLabel J hE S).2
  else 1 + PowerSeries.C (ε S) * PowerSeries.X

/-- The **weight of an embedded image** `S` taken with multiplicity `m` in Taubes's count: the
coefficient of `t ^ m` in its local series `TauCeti.embeddedCurveSeries`. It is the torus weight
`w_(σ, i)(m)` of the label of `S` on square-zero tori, and on the other images it is `ε S` in
multiplicity one and `0` in higher multiplicities. -/
def embeddedCurveWeight (S : Set X) (m : ℕ) : ℤ :=
  PowerSeries.coeff m (embeddedCurveSeries J hE B ε S)

theorem embeddedCurveWeight_def (S : Set X) (m : ℕ) :
    embeddedCurveWeight J hE B ε S m = PowerSeries.coeff m (embeddedCurveSeries J hE B ε S) :=
  (rfl)

variable {J hE B ε} {S : Set X}

theorem embeddedCurveSeries_of_mem (hS : S ∈ squareZeroTorusImages J B) :
    embeddedCurveSeries J hE B ε S = torusWeightSeries
      (decide ((embeddedTorusLabel J hE S).1 = 1)) (embeddedTorusLabel J hE S).2 := by
  simp [embeddedCurveSeries, hS]

theorem embeddedCurveSeries_of_notMem (hS : S ∉ squareZeroTorusImages J B) :
    embeddedCurveSeries J hE B ε S = 1 + PowerSeries.C (ε S) * PowerSeries.X := by
  simp [embeddedCurveSeries, hS]

/-- The local series of an embedded image has constant term `1`: the image taken zero times
contributes `1`. -/
@[simp]
theorem constantCoeff_embeddedCurveSeries (S : Set X) :
    PowerSeries.constantCoeff (embeddedCurveSeries J hE B ε S) = 1 := by
  by_cases hS : S ∈ squareZeroTorusImages J B
  · rw [embeddedCurveSeries_of_mem hS, constantCoeff_torusWeightSeries]
  · simp [embeddedCurveSeries_of_notMem hS]

/-- An image taken with multiplicity `0` has weight `1`. -/
@[simp]
theorem embeddedCurveWeight_zero (S : Set X) : embeddedCurveWeight J hE B ε S 0 = 1 := by
  rw [embeddedCurveWeight_def, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_embeddedCurveSeries]

/-- **A square-zero torus has the weights of its label**, the torus weights
`TauCeti.embeddedTorusWeight`. The label `(σ, i)` is meaningful only for the image of a framed torus
with `σ ≠ 0`. If `σ = 0` the weights are `w_(-, i)(m)`, and a torus which is not the image of a
framed torus has the default label `0`, hence the weights `w_(-, 0)(m)`. -/
@[simp]
theorem embeddedCurveWeight_of_mem (hS : S ∈ squareZeroTorusImages J B) (m : ℕ) :
    embeddedCurveWeight J hE B ε S m = embeddedTorusWeight J hE S m := by
  rw [embeddedCurveWeight_def, embeddedCurveSeries_of_mem hS, embeddedTorusWeight_def,
    torusWeight_def]

/-- **A square-zero torus taken once contributes its determinant sign**: `1` if the untwisted
sign of its label is positive, and `-1` otherwise. -/
theorem embeddedCurveWeight_one_of_mem (hS : S ∈ squareZeroTorusImages J B) :
    embeddedCurveWeight J hE B ε S 1 = if (embeddedTorusLabel J hE S).1 = 1 then 1 else -1 := by
  rw [embeddedCurveWeight_def, embeddedCurveSeries_of_mem hS, coeff_one_torusWeightSeries]
  simp

/-- **An ordinary component taken once contributes its sign** `ε S`. -/
theorem embeddedCurveWeight_one_of_notMem (hS : S ∉ squareZeroTorusImages J B) :
    embeddedCurveWeight J hE B ε S 1 = ε S := by
  simp [embeddedCurveWeight_def, embeddedCurveSeries_of_notMem hS, PowerSeries.coeff_one]

/-- **An ordinary component occurs with multiplicity one only**: its weight vanishes in every
multiplicity `m ≥ 2`. -/
theorem embeddedCurveWeight_of_notMem_of_two_le (hS : S ∉ squareZeroTorusImages J B) {m : ℕ}
    (hm : 2 ≤ m) : embeddedCurveWeight J hE B ε S m = 0 := by
  simp [embeddedCurveWeight_def, embeddedCurveSeries_of_notMem hS, PowerSeries.coeff_one,
    PowerSeries.coeff_X, show m ≠ 0 by omega, show m ≠ 1 by omega]

/-- **Only square-zero tori carry higher multiplicities**: an image of nonzero weight in some
multiplicity `m ≥ 2` is a square-zero torus image. -/
theorem mem_squareZeroTorusImages_of_embeddedCurveWeight_ne_zero {m : ℕ} (hm : 2 ≤ m)
    (hw : embeddedCurveWeight J hE B ε S m ≠ 0) : S ∈ squareZeroTorusImages J B := by
  by_contra hS
  exact hw (embeddedCurveWeight_of_notMem_of_two_le hS hm)

/-- **The components that contribute to the count.** An image with nonzero weight in some
multiplicity `m ≠ 0` is a square-zero torus image, or it has multiplicity one and nonzero sign. -/
theorem mem_squareZeroTorusImages_or_eq_one_and_ne_zero_of_embeddedCurveWeight_ne_zero {m : ℕ}
    (hm : m ≠ 0) (hw : embeddedCurveWeight J hE B ε S m ≠ 0) :
    S ∈ squareZeroTorusImages J B ∨ m = 1 ∧ ε S ≠ 0 := by
  refine or_iff_not_imp_left.2 fun hS ↦ ?_
  obtain rfl : m = 1 := by
    by_contra hm1
    exact hS (mem_squareZeroTorusImages_of_embeddedCurveWeight_ne_zero (by omega) hw)
  exact ⟨rfl, by rwa [embeddedCurveWeight_one_of_notMem hS] at hw⟩

/-- **An exceptional sphere occurs with multiplicity one only**, since it is not a square-zero
torus. -/
theorem embeddedCurveWeight_of_mem_exceptionalImages_of_two_le (hS : S ∈ exceptionalImages J B)
    {m : ℕ} (hm : 2 ≤ m) : embeddedCurveWeight J hE B ε S m = 0 :=
  embeddedCurveWeight_of_notMem_of_two_le
    (Set.disjoint_left.1 disjoint_exceptionalImages_squareZeroTorusImages hS) hm

open NovikovSeries in
/-- **The generating series of a disjoint family is the product of the local series.** Let `s`
be a family of pairwise disjoint subsets of `X` of positive period `N`, such as the symplectic
area for a tamed `J` (`TauCeti.exists_addMonoidHom_forall_pos_embeddedCurveClass`), with finitely
many below each cutoff. Then the generating series `∑_A Gr(A) e^A` of the counts with the weights
`TauCeti.embeddedCurveWeight` is the infinite product `∏_(S ∈ s) f_S(e ^ [S])` of the local
series `TauCeti.embeddedCurveSeries` at the monomials of the classes, in the period topology. -/
theorem hasProd_ofPowerSeries_configurationCountSeries_embeddedCurveSeries
    {s : Set (Set X)} (hs : s.Pairwise Disjoint) {N : secondHomology X →+ ℝ}
    (hpos : ∀ S ∈ s, 0 < N (embeddedCurveClass J S))
    (hfin : ∀ c : ℝ, {S ∈ s | N (embeddedCurveClass J S) ≤ c}.Finite) :
    HasProd (fun S : s ↦ ofPowerSeries (embeddedCurveClass J S) (hpos S S.property)
        (embeddedCurveSeries J hE B ε S))
      (configurationCountSeries Disjoint (embeddedCurveClass J) (embeddedCurveWeight J hE B ε)
        hpos hfin) :=
  hasProd_ofPowerSeries_configurationCountSeries hs hpos hfin
    (fun S _ m ↦ embeddedCurveWeight_def J hE B ε S m) fun S _ ↦ constantCoeff_embeddedCurveSeries S

end Weight

section Metric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  (J : SmoothAlmostComplexStructure I X) (hE : finrank ℝ E = 4) (B : IntersectionForm X)
  (ε : Set X → ℤ)

/-- **The weight of an embedded image does not depend on the metric**, for given signs `ε` of the
ordinary components. -/
theorem embeddedCurveWeight_congr_riemannianBundle
    (g g' : RiemannianBundle (fun y : X ↦ TangentSpace I y))
    (hg : letI := g; IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y))
    (hg' : letI := g'; IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y))
    (S : Set X) (m : ℕ) :
    (letI := g; embeddedCurveWeight J hE B ε S m) =
      (letI := g'; embeddedCurveWeight J hE B ε S m) := by
  simp only [embeddedCurveWeight, embeddedCurveSeries,
    embeddedTorusLabel_congr_riemannianBundle J hE g g' hg hg']

end Metric

section Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]
  {J : SmoothAlmostComplexStructure I X}
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]
  (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4) {ε : Set X → ℤ}

namespace HomologicalOrientation

section Vanishing

variable {r : Set X → Set X → Prop} {s : Set (Set X)} {A : secondHomology X}

/-- **The count with Taubes's weights vanishes in a bad class.** On a closed oriented
four-manifold with an almost complex structure, suppose that every exceptional image `S`
satisfies the adjunction formula `⟨c₁(TX, J), [S]⟩ = 1`, that is `κ · [S] = -1`. If `A` is not
good, the count of configurations in class `A` with the weights `TauCeti.embeddedCurveWeight`
vanishes, whatever the signs `ε` of the ordinary components. -/
theorem configurationCount_embeddedCurveWeight_eq_zero_of_not_isGoodClass
    (hc₁ : ∀ S ∈ exceptionalImages J (o.intersectionForm hE rfl),
      (((TopCat.of X).singularKronecker ℤ 2
        (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom
          (embeddedCurveClass J S)).down = 1)
    (hA : ¬IsGoodClass J (o.intersectionForm hE rfl) A) :
    configurationCount r (embeddedCurveClass J)
      (embeddedCurveWeight J hE (o.intersectionForm hE rfl) ε) s A = 0 :=
  o.configurationCount_eq_zero_of_not_isGoodClass G' hE hc₁
    (fun _ hS _ hk ↦ embeddedCurveWeight_of_mem_exceptionalImages_of_two_le hS hk) hA

/-- **The count through points with Taubes's weights vanishes in a bad class**, under the
hypotheses of
`TauCeti.HomologicalOrientation.configurationCount_embeddedCurveWeight_eq_zero_of_not_isGoodClass`.
-/
theorem pointConfigurationCount_embeddedCurveWeight_eq_zero_of_not_isGoodClass {P : Type*}
    {pts : Set X → Finset P}
    (hc₁ : ∀ S ∈ exceptionalImages J (o.intersectionForm hE rfl),
      (((TopCat.of X).singularKronecker ℤ 2
        (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom
          (embeddedCurveClass J S)).down = 1)
    (hA : ¬IsGoodClass J (o.intersectionForm hE rfl) A) :
    pointConfigurationCount r (embeddedCurveClass J) pts
      (embeddedCurveWeight J hE (o.intersectionForm hE rfl) ε) s A = 0 :=
  o.pointConfigurationCount_eq_zero_of_not_isGoodClass G' hE hc₁
    (fun _ hS _ hk ↦ embeddedCurveWeight_of_mem_exceptionalImages_of_two_le hS hk) hA

/-- **The count with Taubes's weights vanishes in negative virtual dimension.** On a closed
oriented four-manifold with a class `κ`, suppose every candidate image `c` has nonnegative
virtual dimension `d(c) = c · c - κ · c`. If `d(A) < 0`, the count of configurations of pairwise
disjoint candidates in class `A` with the weights `TauCeti.embeddedCurveWeight` vanishes,
whatever the signs `ε` of the ordinary components: only square-zero tori occur with higher
multiplicity. -/
theorem configurationCount_embeddedCurveWeight_eq_zero_of_apply_self_sub_apply_canonical_neg
    {κ : secondHomology X}
    (hind : ∀ c ∈ s, 0 ≤ o.intersectionForm hE rfl (embeddedCurveClass J c)
      (embeddedCurveClass J c) - o.intersectionForm hE rfl κ (embeddedCurveClass J c))
    (hA : o.intersectionForm hE rfl A A - o.intersectionForm hE rfl κ A < 0) :
    configurationCount Disjoint (embeddedCurveClass J)
      (embeddedCurveWeight J hE (o.intersectionForm hE rfl) ε) s A = 0 :=
  o.configurationCount_eq_zero_of_apply_self_sub_apply_canonical_neg hE rfl hind
    (fun _ _ _ hk hw ↦ (apply_self_eq_zero_of_mem_squareZeroTorusImages
      (mem_squareZeroTorusImages_of_embeddedCurveWeight_ne_zero hk hw)).ge) hA

end Vanishing

section Ray

variable {A₀ : secondHomology X} {T : Set (Set X)} {m : Set X → ℕ+}

omit [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)] in
/-- **Square-zero tori are the square-zero images orthogonal to the canonical class.** For every
orientation of the closed almost complex four-manifold `X`, with its intersection form, a subset
`S` is a square-zero torus image exactly when it is an embedded pseudoholomorphic image with
`[S] · [S] = 0` and `⟨c₁(TX, J), [S]⟩ = 0`. -/
theorem mem_squareZeroTorusImages_iff {S : Set X} :
    S ∈ squareZeroTorusImages J (o.intersectionForm hE rfl) ↔
      IsEmbeddedPseudoholomorphicImage J S ∧
        o.intersectionForm hE rfl (embeddedCurveClass J S) (embeddedCurveClass J S) = 0 ∧
        (((TopCat.of X).singularKronecker ℤ 2
          (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom
            (embeddedCurveClass J S)).down = 0 := by
  refine ⟨fun hS ↦ ?_, fun ⟨hS, hsq, hκ⟩ ↦ ?_⟩
  · obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1
      (isEmbeddedPseudoholomorphicImage_of_mem_squareZeroTorusImages hS)
    obtain ⟨hg, hsq⟩ := C.range_mem_squareZeroTorusImages_iff.1 hS
    rw [embeddedCurveClass_range]
    exact ⟨C.isEmbeddedPseudoholomorphicImage, hsq,
      (C.singularKronecker_firstChernClass_homologyClass_eq_zero_iff_genus_eq_one G' o hE hsq).2 hg⟩
  · obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
    rw [embeddedCurveClass_range] at hsq hκ
    exact C.range_mem_squareZeroTorusImages_iff.2
      ⟨(C.singularKronecker_firstChernClass_homologyClass_eq_zero_iff_genus_eq_one G' o hE hsq).1
        hκ, hsq⟩

omit [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)] in
/-- **Curves on a square-zero ray orthogonal to the canonical class are square-zero tori.** For
every orientation of the closed almost complex four-manifold `X`, with its intersection form, if
`A₀ · A₀ = 0` and `⟨c₁(TX, J), A₀⟩ = 0`, then every subset of nonzero class `n • A₀` is a
square-zero torus image: an embedded pseudoholomorphic image of genus one and square zero. -/
theorem mem_squareZeroTorusImages_of_embeddedCurveClass_eq_zsmul
    (hA₀ : o.intersectionForm hE rfl A₀ A₀ = 0)
    (hκ : (((TopCat.of X).singularKronecker ℤ 2
      (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom A₀).down = 0)
    {S : Set X} {n : ℤ} (hcls : embeddedCurveClass J S = n • A₀)
    (hS : embeddedCurveClass J S ≠ 0) :
    S ∈ squareZeroTorusImages J (o.intersectionForm hE rfl) :=
  (o.mem_squareZeroTorusImages_iff G' hE).2
    ⟨isEmbeddedPseudoholomorphicImage_of_embeddedCurveClass_ne_zero hS, by simp [hcls, hA₀], by
      rw [hcls, map_zsmul, ULift.smul_down, hκ, smul_zero]⟩

/-- On a square-zero ray orthogonal to the canonical class, the weights
`TauCeti.embeddedCurveWeight` of the members of a family of classes `m S • A₀` are their torus
weights. -/
private theorem embeddedCurveWeight_eq_torusWeight
    (hA₀ : o.intersectionForm hE rfl A₀ A₀ = 0)
    (hκ : (((TopCat.of X).singularKronecker ℤ 2
      (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom A₀).down = 0)
    (hcls : ∀ S ∈ T, embeddedCurveClass J S = (m S : ℕ) • A₀)
    (hinj : Function.Injective fun n : ℕ ↦ n • A₀) :
    ∀ S ∈ T, embeddedCurveWeight J hE (o.intersectionForm hE rfl) ε S =
      torusWeight (decide ((embeddedTorusLabel J hE S).1 = 1)) (embeddedTorusLabel J hE S).2 :=
  fun S hS ↦ funext fun k ↦ by
    rw [embeddedCurveWeight_of_mem (o.mem_squareZeroTorusImages_of_embeddedCurveClass_eq_zsmul G'
      hE hA₀ hκ (n := (m S : ℕ)) (by rw [hcls S hS, natCast_zsmul])
      (by rw [hcls S hS, ← zero_smul ℕ A₀]; exact hinj.ne (m S).ne_zero)),
      embeddedTorusWeight_def]

/-- **The ray count with Taubes's weights is the ray series of the labels.** Let `A₀ · A₀ = 0`
and `⟨c₁(TX, J), A₀⟩ = 0`, with `n ↦ n • A₀` injective, and let `T` be a set of subsets of `X`,
the subset `S` of class `m S • A₀`. Each member of `T` is a square-zero torus; let `(σ S, i S)` be
its label (`TauCeti.embeddedTorusLabel`), which is meaningful only for the image of a framed torus
with `σ S ≠ 0`; `σ S = 0` is read as the sign `-`, as in `TauCeti.embeddedCurveSeries`. The count in
class `j • A₀` of the configurations supported in `T`, with the weights
`TauCeti.embeddedCurveWeight`, is the `j`-th coefficient of the ray series
`∏_(S ∈ s) f_(σ S, i S)(t ^ m S)`, for every finite subfamily `s` of `T` containing the members
of class at most `j • A₀`. -/
theorem configurationCount_embeddedCurveWeight_eq_coeff_rayTorusWeightSeries
    (hA₀ : o.intersectionForm hE rfl A₀ A₀ = 0)
    (hκ : (((TopCat.of X).singularKronecker ℤ 2
      (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom A₀).down = 0)
    (hcls : ∀ S ∈ T, embeddedCurveClass J S = (m S : ℕ) • A₀)
    (hinj : Function.Injective fun n : ℕ ↦ n • A₀) {s : Finset (Set X)} (hsT : ↑s ⊆ T) {j : ℕ}
    (hs : ∀ S ∈ T, (m S : ℕ) ≤ j → S ∈ s) :
    configurationCount Disjoint (embeddedCurveClass J)
        (embeddedCurveWeight J hE (o.intersectionForm hE rfl) ε) T (j • A₀) =
      PowerSeries.coeff j (rayTorusWeightSeries s m
        (fun S ↦ decide ((embeddedTorusLabel J hE S).1 = 1))
        fun S ↦ (embeddedTorusLabel J hE S).2) :=
  o.configurationCount_embeddedCurveClass_eq_coeff_rayTorusWeightSeries hE hA₀ hcls hinj
    (o.embeddedCurveWeight_eq_torusWeight G' hE hA₀ hκ hcls hinj) hsT hs

open scoped PowerSeries.WithPiTopology in
/-- **The generating series of the ray counts with Taubes's weights.** Let `A₀ · A₀ = 0` and
`⟨c₁(TX, J), A₀⟩ = 0`, with `n ↦ n • A₀` injective, and let `T` be a set of subsets of `X` with
finitely many in each class, the subset `S` of class `m S • A₀`. The series `∑_j N_j t ^ j` of
the counts `N_j` in class `j • A₀` of the configurations supported in `T`, with the weights
`TauCeti.embeddedCurveWeight`, is the infinite product `∏_(S ∈ T) f_(σ S, i S)(t ^ m S)` of the
local series of the labels `(σ S, i S)` of the tori, in the coefficientwise topology
(`PowerSeries.WithPiTopology`). -/
theorem mk_configurationCount_embeddedCurveWeight_eq_tprod
    (hA₀ : o.intersectionForm hE rfl A₀ A₀ = 0)
    (hκ : (((TopCat.of X).singularKronecker ℤ 2
      (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom A₀).down = 0)
    (hcls : ∀ S ∈ T, embeddedCurveClass J S = (m S : ℕ) • A₀)
    (hinj : Function.Injective fun n : ℕ ↦ n • A₀)
    (hfin : ∀ B, {S ∈ T | embeddedCurveClass J S = B}.Finite) :
    PowerSeries.mk (fun j ↦ configurationCount Disjoint (embeddedCurveClass J)
        (embeddedCurveWeight J hE (o.intersectionForm hE rfl) ε) T (j • A₀)) =
      ∏' S : T, PowerSeries.expand (m S) (m S).ne_zero (torusWeightSeries
        (decide ((embeddedTorusLabel J hE S).1 = 1)) (embeddedTorusLabel J hE S).2) :=
  o.mk_configurationCount_embeddedCurveClass_eq_tprod hE hA₀ hcls hinj
    (o.embeddedCurveWeight_eq_torusWeight G' hE hA₀ hκ hcls hinj) hfin

/-- **The full count on a square-zero ray with Taubes's weights.** Let `A₀ · A₀ = 0` and
`⟨c₁(TX, J), A₀⟩ = 0`, with `n ↦ n • A₀` injective, and let `T` be a set of subsets of `X`, the
subset `S` of class `m S • A₀`. If every configuration of embedded curves in class `j • A₀` is
supported in `T`, the count of all configurations of embedded curves in class `j • A₀` with the
weights `TauCeti.embeddedCurveWeight` is the `j`-th coefficient of the ray series
`∏_(S ∈ s) f_(σ S, i S)(t ^ m S)` of the labels of the tori, for every finite subfamily `s` of `T`
containing the members of class at most `j • A₀`. -/
theorem
    configurationCount_embeddedCurveWeight_eq_coeff_rayTorusWeightSeries_of_forall_support_subset
    (hA₀ : o.intersectionForm hE rfl A₀ A₀ = 0)
    (hκ : (((TopCat.of X).singularKronecker ℤ 2
      (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom A₀).down = 0)
    (hcls : ∀ S ∈ T, embeddedCurveClass J S = (m S : ℕ) • A₀)
    (hinj : Function.Injective fun n : ℕ ↦ n • A₀) {s : Finset (Set X)} (hsT : ↑s ⊆ T) {j : ℕ}
    (hs : ∀ S ∈ T, (m S : ℕ) ≤ j → S ∈ s)
    (hray : ∀ l ∈ embeddedCurveConfigurations J (j • A₀), ↑l.support ⊆ T) :
    configurationCount Disjoint (embeddedCurveClass J)
        (embeddedCurveWeight J hE (o.intersectionForm hE rfl) ε)
        {S | IsEmbeddedPseudoholomorphicImage J S} (j • A₀) =
      PowerSeries.coeff j (rayTorusWeightSeries s m
        (fun S ↦ decide ((embeddedTorusLabel J hE S).1 = 1))
        fun S ↦ (embeddedTorusLabel J hE S).2) :=
  o.configurationCount_embeddedCurveClass_eq_coeff_rayTorusWeightSeries_of_forall_support_subset
    hE hA₀ hcls hinj (o.embeddedCurveWeight_eq_torusWeight G' hE hA₀ hκ hcls hinj) hsT hs hray

end Ray

end HomologicalOrientation

section ComplexOrientation

variable {r : Set X → Set X → Prop} {s : Set (Set X)} {A : secondHomology X}

namespace SmoothAlmostComplexStructure

omit [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)] in
/-- **Square-zero tori are orthogonal to the canonical class**, by the adjunction formula. So they
have index `[S] · [S] - κ · [S] = 0`. -/
theorem intersectionForm_canonicalClass_eq_zero_of_mem_squareZeroTorusImages
    {S : Set X} (hS : S ∈ squareZeroTorusImages J
      (((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl)) :
    ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl
      (J.canonicalClass G' hE) (embeddedCurveClass J S) = 0 := by
  rw [J.intersectionForm_canonicalClass_left G' hE,
    ((HomologicalOrientation.mem_squareZeroTorusImages_iff G' _ hE).1 hS).2.2, neg_zero]

end SmoothAlmostComplexStructure

namespace IsGoodCycle

omit [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)] in
/-- **Repeated components are square-zero tori.** If the class `c i` of a component of a good cycle
is the class of an embedded pseudoholomorphic curve `C`, and `m i ≥ 2`, then the image of `C` is an
embedded torus of square zero. By `TauCeti.IsGoodCycle.eq_empty_of_one_lt_mult` and
`TauCeti.IsGoodCycle.apply_canonical_eq_zero_of_one_lt_mult` the component contains none of the
points and is orthogonal to the canonical class. -/
theorem range_mem_squareZeroTorusImages_of_one_lt_mult
    {ι P : Type*} [Fintype ι] [Fintype P] {c : ι → secondHomology X} {m δ : ι → ℕ}
    {pts : ι → Finset P}
    (h : IsGoodCycle (((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl)
      (J.canonicalClass G' hE) A c m δ pts) {i : ι}
    (C : EmbeddedPseudoholomorphicCurve J) (hC : C.homologyClass = c i) (hi : 1 < m i) :
    range C.toFun ∈ squareZeroTorusImages J
      (((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl) := by
  have hB := HomologicalOrientation.isSymm_intersectionForm
    ((J.orientation hE).toHomologicalOrientation hE) hE rfl
  have hsq := h.apply_self_eq_zero_of_one_lt_mult hB hi
  have hκ := h.apply_canonical_eq_zero_of_one_lt_mult hB hi
  rw [← hC] at hsq hκ
  have hadj := C.two_mul_genus_sub_two_eq_add_canonicalClass G' hE
  exact C.range_mem_squareZeroTorusImages_iff.2 ⟨by lia, hsq⟩

end IsGoodCycle

/-- **For the complex orientation, the count with Taubes's weights vanishes in every bad class.**
Let `X` be a closed almost complex four-manifold, oriented by `J`. If `A` is not good, the count
of configurations in class `A` with the weights `TauCeti.embeddedCurveWeight` vanishes, whatever
the signs `ε` of the ordinary components: exceptional spheres satisfy the adjunction formula
(`TauCeti.singularKronecker_firstChernClass_eq_one_of_mem_exceptionalImages`)
and occur with multiplicity one only. -/
theorem configurationCount_embeddedCurveWeight_eq_zero_of_not_isGoodClass
    (hA : ¬IsGoodClass J
      (((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl) A) :
    configurationCount r (embeddedCurveClass J) (embeddedCurveWeight J hE
      (((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl) ε) s A = 0 := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (Fin 2 → ℂ)) := ⟨by rw [finrank_fin_fun, hE]⟩
  exact HomologicalOrientation.configurationCount_embeddedCurveWeight_eq_zero_of_not_isGoodClass
    (Fin 2 → ℂ) ((J.orientation hE).toHomologicalOrientation hE) hE
    (fun _ ↦ singularKronecker_firstChernClass_eq_one_of_mem_exceptionalImages (Fin 2 → ℂ)) hA

/-- **For the complex orientation, the count through points with Taubes's weights vanishes in
every bad class**, as in
`TauCeti.configurationCount_embeddedCurveWeight_eq_zero_of_not_isGoodClass`. -/
theorem pointConfigurationCount_embeddedCurveWeight_eq_zero_of_not_isGoodClass {P : Type*}
    {pts : Set X → Finset P} (hA : ¬IsGoodClass J
      (((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl) A) :
    pointConfigurationCount r (embeddedCurveClass J) pts (embeddedCurveWeight J hE
      (((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl) ε) s A = 0 := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (Fin 2 → ℂ)) := ⟨by rw [finrank_fin_fun, hE]⟩
  exact
    HomologicalOrientation.pointConfigurationCount_embeddedCurveWeight_eq_zero_of_not_isGoodClass
    (Fin 2 → ℂ) ((J.orientation hE).toHomologicalOrientation hE) hE
    (fun _ ↦ singularKronecker_firstChernClass_eq_one_of_mem_exceptionalImages (Fin 2 → ℂ)) hA

/-- **A class with a configuration of nonzero weight is good.** Let `X` be a closed almost complex
four-manifold, oriented by `J`. If some configuration in class `A` has nonzero product of the
weights `TauCeti.embeddedCurveWeight`, then `A` is good, whatever the signs `ε` of the ordinary
components: exceptional spheres occur with multiplicity one only, and distinct images meet
nonnegatively. -/
theorem isGoodClass_of_prod_embeddedCurveWeight_ne_zero {l : Set X →₀ ℕ}
    (hl : l ∈ compatibleConfigurations r (embeddedCurveClass J) s A)
    (hw : l.prod (embeddedCurveWeight J hE
      (((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl) ε) ≠ 0) :
    IsGoodClass J (((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl) A := by
  by_contra hA
  obtain ⟨S, hS, hlt⟩ := not_isGoodClass_iff.1 hA
  exact hw (prod_eq_zero_of_mem_compatibleConfigurations_of_apply_lt_neg_one
    (fun _ _ hc ↦ J.intersectionForm_embeddedCurveClass_nonneg hE hc)
    (apply_self_eq_neg_one_of_mem_exceptionalImages hS).ge
    (fun _ hk ↦ embeddedCurveWeight_of_mem_exceptionalImages_of_two_le hS hk) hlt hl)

end ComplexOrientation

end Orientation

end TauCeti
