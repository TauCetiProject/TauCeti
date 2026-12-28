/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence.Configuration
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TaubesCount

/-!
# The sign of a configuration in Taubes's count

A configuration in Taubes's count of pseudoholomorphic curves in an almost complex four-manifold
`(X, J)` is a finite set of pairwise disjoint embedded images, with multiplicities, which together
contain the given points `y i` of `X`. The count weights it by a product over its components, in
which an ordinary component, one that is not a torus of square zero, contributes in multiplicity
one the incidence sign through the points on it. Geometrically the ordinary components form a single
disconnected curve through the points, with one linearized equation: the direct sum of their normal
Cauchy–Riemann operators, augmented by the evaluation at all the points. This file proves that the
sign of that equation is the product used in the count.

* For a finite family of embedded pseudoholomorphic curves `C j`, with parametrizations
  `u j : Σ j → X`, and finitely many points `x i` of the disjoint union of the `Σ j`,
  `TauCeti.EmbeddedPseudoholomorphicCurve.configurationSign` is the incidence sign
  `TauCeti.SmoothEmbedding.normalConfigurationSign` of the family. It is the product of the
  incidence signs of the curves
  (`TauCeti.EmbeddedPseudoholomorphicCurve.configurationSign_eq_prod`), and it depends neither on
  the order of the points (`TauCeti.EmbeddedPseudoholomorphicCurve.configurationSign_comp_equiv`),
  nor on that of the curves
  (`TauCeti.EmbeddedPseudoholomorphicCurve.configurationSign_sigmaCongrLeft`), nor on the metric
  (`TauCeti.EmbeddedPseudoholomorphicCurve.configurationSign_congr_riemannianBundle`).
* If the images are pairwise disjoint, the image condition determines which curve meets which point:
  the sign of the family through the points `y i` of `X` is the product of the signs
  `TauCeti.SmoothAlmostComplexStructure.pointIncidenceSign` of the images, each through those of the
  `y i` that lie on it
  (`TauCeti.EmbeddedPseudoholomorphicCurve.configurationSign_eq_prod_pointIncidenceSign`). In
  particular the sign depends only on the images and on the points of `X`.
* If no point lies on a square-zero torus, the ordinary components of a configuration can be
  parametrized together with the points
  (`TauCeti.SmoothAlmostComplexStructure.exists_parametrization_of_mem_pointConfigurations`), and,
  when they have multiplicity one, the weight of the configuration is the sign of the
  parametrized family times the weights of the square-zero tori
  (`TauCeti.SmoothAlmostComplexStructure.prod_embeddedCurveWeight_eq_configurationSign_mul_prod`).

So neither the points nor the components have to be ordered to define the count, and nothing has to
be divided by a number of orderings.

## Main definitions

* `TauCeti.EmbeddedPseudoholomorphicCurve.configurationSign`: the incidence sign of a finite family
  of embedded pseudoholomorphic curves through finitely many points.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (the count of embedded submanifolds through points and their signs).
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005, §5.
-/

public section

noncomputable section

open Bundle Module Set Function TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance instFactFinrankComplexConfigurationSign : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

namespace EmbeddedPseudoholomorphicCurve

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I ∞ X]
  {J : SmoothAlmostComplexStructure I X}
  [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]
  {κ P P' : Type*} [Fintype κ] [Finite P] [Finite P']
  (C : κ → EmbeddedPseudoholomorphicCurve J) (hE : finrank ℝ E = 4)

/-- The **incidence sign of a finite family** of embedded pseudoholomorphic curves
`u j : Σ j → X` in an almost complex four-manifold, through finitely many points `x i` of the
disjoint union of the surfaces `Σ j`: the incidence sign
`TauCeti.SmoothEmbedding.normalConfigurationSign` of the family of smooth embeddings, computed from
the direct sum of their normal operators and the evaluation at all the points. -/
def configurationSign (x : P → Σ j, (C j).carrier) : SignType :=
  SmoothEmbedding.normalConfigurationSign ℂ ℂ (fun j ↦ (C j).toSmoothEmbedding) J (by simp)
    (by simp [hE])
    (fun j x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
      ((C j).isPseudoholomorphic_toSmoothEmbedding.isPseudoholomorphicAt x))
    (fun j ↦ (C j).isPseudoholomorphic_toSmoothEmbedding) x

/-- The incidence sign of a finite family of curves is that of the family of smooth embeddings. -/
theorem configurationSign_def (x : P → Σ j, (C j).carrier) :
    configurationSign C hE x =
      SmoothEmbedding.normalConfigurationSign ℂ ℂ (fun j ↦ (C j).toSmoothEmbedding) J (by simp)
        (by simp [hE])
        (fun j x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
          ((C j).isPseudoholomorphic_toSmoothEmbedding.isPseudoholomorphicAt x))
        (fun j ↦ (C j).isPseudoholomorphic_toSmoothEmbedding) x :=
  (rfl)

/-- **The sign of a family of curves is the product of their signs.** If `σ` distributes the points
`x i` among the curves, `x (σ (j, i))` being the point `z j i` of `Σ j`, the incidence sign of the
family is the product of the incidence signs of the curves `C j` through the points `z j`. -/
theorem configurationSign_eq_prod {ι : κ → Type*} [∀ j, Finite (ι j)]
    {x : P → Σ j, (C j).carrier} (z : ∀ j, ι j → (C j).carrier) (σ : (Σ j, ι j) ≃ P)
    (hx : ∀ j i, x (σ ⟨j, i⟩) = ⟨j, z j i⟩) :
    configurationSign C hE x = ∏ j, (C j).incidenceSign hE (z j) := by
  simp only [configurationSign_def, incidenceSign_def]
  exact SmoothEmbedding.normalConfigurationSign_eq_prod _ J _ _ _ _ z σ hx

/-- The incidence sign of a family of curves does not depend on the labelling of the points. -/
@[simp]
theorem configurationSign_comp_equiv (x : P → Σ j, (C j).carrier) (τ : P' ≃ P) :
    configurationSign C hE (x ∘ τ) = configurationSign C hE x :=
  SmoothEmbedding.normalConfigurationSign_comp_equiv _ J _ _ _ _ x τ

/-- The incidence sign of a family of curves does not depend on the order of the curves. -/
theorem configurationSign_sigmaCongrLeft {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (x : P → Σ j, (C (e j)).carrier) :
    configurationSign C hE (fun i ↦ ⟨e (x i).1, (x i).2⟩) =
      configurationSign (fun j ↦ C (e j)) hE x :=
  SmoothEmbedding.normalConfigurationSign_sigmaCongrLeft (S := fun j ↦ (C j).carrier)
    (fun j ↦ (C j).toSmoothEmbedding) J _ _ _ _ e x

omit [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)] in
/-- The incidence sign of a family of curves does not depend on the metric of `X`. -/
theorem configurationSign_congr_riemannianBundle
    (g g' : RiemannianBundle (fun y : X ↦ TangentSpace I y))
    (hg : letI := g; IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y))
    (hg' : letI := g'; IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y))
    (x : P → Σ j, (C j).carrier) :
    (letI := g; configurationSign C hE x) = (letI := g'; configurationSign C hE x) :=
  SmoothEmbedding.normalConfigurationSign_congr_riemannianBundle _ J _ _ _ _ g g' hg hg' x

end EmbeddedPseudoholomorphicCurve

variable {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]
  {κ P : Type*} [Fintype κ] [Finite P]

/-- **The image condition determines which curve meets which point.** For embedded
pseudoholomorphic curves `u j : Σ j → X` with pairwise disjoint images and points `x i` of the
disjoint union of the `Σ j` over the points `y i` of `X`, the incidence sign of the family is the
product of the signs of the images, each through those of the points `y i` that lie on it. -/
theorem EmbeddedPseudoholomorphicCurve.configurationSign_eq_prod_pointIncidenceSign
    (C : κ → EmbeddedPseudoholomorphicCurve J) (hE : finrank ℝ E = 4)
    (hC : Pairwise (Disjoint on fun j ↦ range (C j).toFun)) {x : P → Σ j, (C j).carrier}
    {y : P → X} (hx : ∀ i, (C (x i).1).toFun (x i).2 = y i) :
    configurationSign C hE x = ∏ j, J.pointIncidenceSign hE y (range (C j).toFun) := by
  -- A point on the image of `C j` is parametrized by a point of `Σ j`, by disjointness.
  have hfst {j : κ} {i : P} (h : y i ∈ range (C j).toFun) : (x i).1 = j := by
    by_contra hne
    exact disjoint_left.1 (hC hne) ⟨_, hx i⟩ h
  choose z hz using fun j (i : {i // y i ∈ range (C j).toFun}) ↦ i.property
  let σ : (Σ j, {i // y i ∈ range (C j).toFun}) ≃ P :=
    { toFun s := s.2
      invFun i := ⟨(x i).1, i, (x i).2, hx i⟩
      left_inv := by
        rintro ⟨j, i, h⟩
        obtain rfl := hfst h
        rfl
      right_inv _ := rfl }
  rw [configurationSign_eq_prod C hE z σ]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [pointIncidenceSign_def, ← embeddedCurveIncidenceSign_range hE (C j) (z j)]
    exact congrArg _ (funext (hz j))
  · rintro j ⟨i, h⟩
    obtain rfl := hfst h
    exact Sigma.ext rfl (heq_of_eq ((C (x i).1).injective ((hx i).trans (hz _ ⟨i, h⟩).symm)))

namespace SmoothAlmostComplexStructure

variable [CompactSpace X] {hE : finrank ℝ E = 4} {y : P → X} {A : secondHomology X}
  {l : Set X →₀ ℕ}

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

omit [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)] in
/-- **Parametrizing the ordinary components of a configuration.** Let `l` be a configuration in
Taubes's count through points `y i` that lie on no square-zero torus. Then its components other than
the square-zero tori are the images of embedded pseudoholomorphic curves `C S`, and the points `y i`
are the images of points `x i` of the disjoint union of the surfaces of the `C S`. -/
theorem exists_parametrization_of_mem_pointConfigurations
    (hl : l ∈ pointConfigurations Disjoint (embeddedCurveClass J)
      (fun S ↦ (toFinite {i | y i ∈ S}).toFinset) {S | IsEmbeddedPseudoholomorphicImage J S} A)
    (hy : ∀ S ∈ squareZeroTorusImages J BJ, ∀ i, y i ∉ S) :
    ∃ (C : ↥(↑l.support \ squareZeroTorusImages J BJ) → EmbeddedPseudoholomorphicCurve J)
      (x : P → Σ S, (C S).carrier),
      (∀ S, range (C S).toFun = S) ∧ ∀ i, (C (x i).1).toFun (x i).2 = y i := by
  obtain ⟨hl, hcover⟩ := mem_pointConfigurations.1 hl
  choose C hC using fun S : ↥(↑l.support \ squareZeroTorusImages J BJ) ↦
    isEmbeddedPseudoholomorphicImage_iff.1
      ((mem_compatibleConfigurations.1 hl).1 S.property.left)
  have hx (i : P) : ∃ s : Σ S, (C S).carrier, (C s.1).toFun s.2 = y i := by
    obtain ⟨S, hS, hi⟩ := hcover i
    have hi : y i ∈ S := by simpa using hi
    let S' : ↥(↑l.support \ squareZeroTorusImages J BJ) := ⟨S, hS, fun h ↦ hy S h i hi⟩
    obtain ⟨w, hw⟩ : y i ∈ range (C S').toFun := hC S' ▸ hi
    exact ⟨⟨S', w⟩, hw⟩
  choose x hx using hx
  exact ⟨C, x, hC, hx⟩

open Classical in
/-- **The weight of a configuration is the sign of one linearized equation.** Let `l` be a
configuration of pairwise disjoint embedded pseudoholomorphic images, whose components other than
the square-zero tori have multiplicity one. Let the curves `C j` parametrize these components, in
any order, and let the points `x i` of the disjoint union of their surfaces lie over the points
`y i` of `X`. Then the weight of `l` in Taubes's count through the `y i` is the incidence sign of
the family `C` through the points, computed from the direct sum of the normal operators and the
evaluation at all the points, times the product of the weights of the square-zero tori.

If a component other than a square-zero torus has multiplicity at least two, the weight of `l` is
`0` (`TauCeti.embeddedCurveWeight_of_notMem_of_two_le`). Such curves `C` and points `x` exist if no
`y i` lies on a square-zero torus
(`TauCeti.SmoothAlmostComplexStructure.exists_parametrization_of_mem_pointConfigurations`). -/
theorem prod_embeddedCurveWeight_eq_configurationSign_mul_prod
    (hl : l ∈ compatibleConfigurations Disjoint (embeddedCurveClass J)
      {S | IsEmbeddedPseudoholomorphicImage J S} A)
    (hone : ∀ S ∈ l.support, S ∉ squareZeroTorusImages J BJ → l S = 1)
    {C : κ → EmbeddedPseudoholomorphicCurve J}
    (hC : BijOn (fun j ↦ range (C j).toFun) univ (↑l.support \ squareZeroTorusImages J BJ))
    {x : P → Σ j, (C j).carrier} (hx : ∀ i, (C (x i).1).toFun (x i).2 = y i) :
    l.prod (embeddedCurveWeight J hE BJ fun S ↦ J.pointIncidenceSign hE y S) =
      EmbeddedPseudoholomorphicCurve.configurationSign C hE x *
        ∏ S ∈ l.support with S ∈ squareZeroTorusImages J BJ, embeddedTorusWeight J hE S (l S) := by
  have hdisj : Pairwise (Disjoint on fun j ↦ range (C j).toFun) := fun i j hij ↦
    (mem_compatibleConfigurations.1 hl).2.1
      (hC.mapsTo (mem_univ i)).1 (hC.mapsTo (mem_univ j)).1
      fun h ↦ hij (hC.injOn (mem_univ i) (mem_univ j) h)
  rw [EmbeddedPseudoholomorphicCurve.configurationSign_eq_prod_pointIncidenceSign C hE hdisj hx,
    Finsupp.prod, ← Finset.prod_filter_not_mul_prod_filter _ (· ∈ squareZeroTorusImages J BJ)]
  congr 1
  · rw [← SignType.castHom_apply (α := ℤ), map_prod]
    refine (Finset.prod_bij (fun j _ ↦ range (C j).toFun) (fun j _ ↦ ?_) (fun i _ j _ h ↦ ?_)
      (fun S hS ↦ ?_) fun j _ ↦ ?_).symm
    · simpa using hC.mapsTo (mem_univ j)
    · exact hC.injOn (mem_univ i) (mem_univ j) h
    · obtain ⟨j, -, hj⟩ := hC.surjOn (by simpa using hS : S ∈ _ \ _)
      exact ⟨j, Finset.mem_univ j, hj⟩
    · have hj := hC.mapsTo (mem_univ j)
      rw [hone _ hj.1 hj.2, embeddedCurveWeight_one_of_notMem hj.2]
      exact SignType.castHom_apply _
  · exact Finset.prod_congr rfl fun S hS ↦
      embeddedCurveWeight_of_mem (Finset.mem_filter.1 hS).2 _

end SmoothAlmostComplexStructure

end TauCeti
