/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.GDelta.Basic
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TaubesCount
import Mathlib.Data.Finsupp.Encodable
import TauCeti.Geometry.Manifold.SmoothEmbedding.Countable
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.GenericPoints
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Isolation
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.SphereCount

/-!
# Regular embedded curves are countable, and generic points avoid those of index zero

Let `X` be a four-manifold with countable topology and an almost complex structure `J`, and let
`y i` be finitely many points of `X`. An embedded pseudoholomorphic image `S` through the points has
nonzero incidence sign exactly when its normal Cauchy–Riemann operator is surjective and evaluation
at the points is an isomorphism on the kernel, so that `S` is regular and rigid relative to the
points. This file shows that there are only countably many such images, of all genera and homology
classes together (`TauCeti.countable_setOf_embeddedCurveIncidenceSign_ne_zero`). It applies the
countability of isolated compact submanifolds
(`TauCeti.SmoothEmbedding.countable_of_forall_eventually_eq_of_range_subset`) to the isolation of
such an image `S` among the embedded curves containing a map close to the parametrization of `S`
(`TauCeti.EmbeddedPseudoholomorphicCurve.eventually_range_eq_of_range_subset`). Neither a bound on
the area nor a compactness theorem is used.

Now let `X` be closed and oriented by `J`, with canonical class `κ`. The index of an embedded image
`S` is `[S] · [S] - κ · [S]`. An image of index zero has regular normal operator exactly when its
incidence sign through no points is nonzero. This holds for every exceptional sphere, and for all
images of index zero when `J` is generic; it is a hypothesis on `J` here. It has these consequences:

* there are countably many images of index zero (`TauCeti.`
  `countable_setOf_isEmbeddedPseudoholomorphicImage_and_apply_self_eq_apply_canonicalClass`), so a
  generic countable family of points consists of distinct points lying on none of them (`TauCeti.`
  `eventually_residual_injective_and_forall_notMem_of_apply_self_eq_apply_canonicalClass`). This
  includes the exceptional spheres and the tori of square zero;
* whatever the points are, countably many configurations of embedded images have nonzero weight in
  Taubes's count (`TauCeti.SmoothAlmostComplexStructure.countable_setOf_prod_ne_zero`), if there are
  countably many tori of square zero.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005.
-/

public section

noncomputable section

open Bundle Filter Function Module Set
open scoped Manifold ContDiff

namespace TauCeti

open SmoothAlmostComplexStructure

section Countable

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace H X]
  [IsManifold I ∞ X] (J : SmoothAlmostComplexStructure I X) (hE : finrank ℝ E = 4)
  [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]
  {P : Type*} [Finite P]

/-- **Regular embedded curves rigid relative to given points are countable.** In an almost complex
four-manifold with countable topology, only countably many subsets have nonzero incidence sign
through a given finite family of points. -/
theorem countable_setOf_embeddedCurveIncidenceSign_ne_zero (y : P → X) :
    {S : Set X | embeddedCurveIncidenceSign J hE S y ≠ 0}.Countable := by
  have hC (S : {S : Set X | embeddedCurveIncidenceSign J hE S y ≠ 0}) :
      ∃ (C : EmbeddedPseudoholomorphicCurve J) (x : P → C.carrier), range C.toFun = S ∧
        C.toFun ∘ x = y ∧ C.incidenceSign hE x ≠ 0 := by
    obtain ⟨C, x, hCS, hx, h⟩ :=
      (isEmbeddedPseudoholomorphicImage_of_embeddedCurveIncidenceSign_ne_zero
        S.property).exists_embeddedCurveIncidenceSign_eq hE
          (mem_of_embeddedCurveIncidenceSign_ne_zero S.property)
    exact ⟨C, x, hCS, hx, h ▸ S.property⟩
  choose C x hCS hx h using hC
  have (S : _) : IsManifold 𝓘(ℝ, ℂ) ∞ (C S).carrier := .restrictScalars ℝ (C S).isManifold
  refine countable_coe_iff.1 (SmoothEmbedding.countable_of_forall_eventually_eq_of_range_subset
    (m := 1) (fun S ↦ (C S).toSmoothEmbedding) fun S ↦ ?_)
  filter_upwards
    [(C S).eventually_range_eq_of_range_subset_of_incidenceSign_ne_zero le_rfl hE (h S)]
    with w hw T hwT hfix
  simp only [EmbeddedPseudoholomorphicCurve.coe_toSmoothEmbedding] at hwT hfix
  -- The points lie on both curves, so `w` passes through them.
  refine Subtype.ext ((hCS T).symm.trans ((hw (C T) hwT fun i ↦ ⟨x S i, hfix _ ?_⟩).trans (hCS S)))
  exact ⟨x T i, (congrFun (hx T) i).trans (congrFun (hx S) i).symm⟩

end Countable

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  {hE : finrank ℝ E = 4} [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]

variable (J hE) in
/-- In an almost complex four-manifold with countable topology, only countably many subsets have
nonzero sign through those of finitely many given points which lie on them. -/
theorem countable_setOf_pointIncidenceSign_ne_zero [SecondCountableTopology X]
    {P : Type*} [Finite P] (y : P → X) :
    {S : Set X | J.pointIncidenceSign hE y S ≠ 0}.Countable := by
  refine (countable_iUnion fun Q : Set P ↦ countable_setOf_embeddedCurveIncidenceSign_ne_zero J hE
    fun i : Q ↦ y i).mono fun S hS ↦ mem_iUnion.2 ⟨{i | y i ∈ S}, ?_⟩
  rwa [mem_ofPred_eq, pointIncidenceSign_def] at hS

/-- **Countably many configurations contribute to Taubes's count.** Let `X` be an almost complex
four-manifold with countable topology and `B` an intersection form on `X` with countably many tori
of square zero, and let `y i` be finitely many points of `X`. Only countably many configurations of
subsets with multiplicities have nonzero weight through the points, in all homology classes
together. Taubes's count is the case of a closed `X`, with the intersection form of its orientation
by `J`. The tori are then countable if they all have nonzero sign
(`TauCeti.countable_squareZeroTorusImages`), and if all images of index zero are regular
(`TauCeti.`
`countable_setOf_isEmbeddedPseudoholomorphicImage_and_apply_self_eq_apply_canonicalClass`). -/
theorem SmoothAlmostComplexStructure.countable_setOf_prod_ne_zero [SecondCountableTopology X]
    {B : IntersectionForm X} {P : Type*} [Finite P] (hT : (squareZeroTorusImages J B).Countable)
    (y : P → X) :
    {l : Set X →₀ ℕ | l.prod (embeddedCurveWeight J hE B fun S ↦ J.pointIncidenceSign hE y S)
      ≠ 0}.Countable := by
  let c := squareZeroTorusImages J B ∪ {S | J.pointIncidenceSign hE y S ≠ 0}
  have hc : c.Countable :=
    hT.union (countable_setOf_pointIncidenceSign_ne_zero J hE y)
  have := hc.to_subtype
  have := (Finsupp.supportedEquivFinsupp (M := ℕ) (R := ℕ) c).toEquiv.countable_iff.2 inferInstance
  refine (countable_coe_iff.1 this).mono fun l hl ↦ (Finsupp.mem_supported ℕ l).2 fun S hS ↦ ?_
  -- Off the tori only multiplicity one has nonzero weight, and that weight is the sign.
  refine (mem_squareZeroTorusImages_or_eq_one_and_ne_zero_of_embeddedCurveWeight_ne_zero
    (Finsupp.mem_support_iff.1 hS) (Finset.prod_ne_zero_iff.1 hl S hS)).imp_right
      fun ⟨_, h⟩ h0 ↦ h ?_
  rw [h0, SignType.coe_zero]

variable [CompactSpace X]

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

section IndexZero

variable (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]

/-- **Regular images of index zero are countable.** Let `X` be a closed almost complex
four-manifold, oriented by `J`. If every embedded pseudoholomorphic image of index zero which is not
an exceptional sphere has nonzero incidence sign through no points, that is, has invertible normal
operator, then there are countably many embedded images of index zero. -/
theorem countable_setOf_isEmbeddedPseudoholomorphicImage_and_apply_self_eq_apply_canonicalClass
    (hJ : ∀ S, IsEmbeddedPseudoholomorphicImage J S → S ∉ exceptionalImages J BJ →
      BJ (embeddedCurveClass J S) (embeddedCurveClass J S) =
        BJ (J.canonicalClass G' hE) (embeddedCurveClass J S) →
      J.pointIncidenceSign hE (![] : Fin 0 → X) S ≠ 0) :
    {S | IsEmbeddedPseudoholomorphicImage J S ∧
      BJ (embeddedCurveClass J S) (embeddedCurveClass J S) =
        BJ (J.canonicalClass G' hE) (embeddedCurveClass J S)}.Countable := by
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  refine (countable_setOf_pointIncidenceSign_ne_zero J hE (![] : Fin 0 → X)).mono fun S hS ↦ ?_
  by_cases hSe : S ∈ exceptionalImages J BJ
  · rw [mem_ofPred_eq, pointIncidenceSign_eq_one_of_mem_exceptionalImages hSe fun i ↦ i.elim0]
    exact one_ne_zero
  · exact hJ S hS.1 hSe hS.2

/-- **Generic points avoid the curves of index zero.** Let `X` be a closed almost complex
four-manifold, oriented by `J`, such that every embedded pseudoholomorphic image of index zero which
is not an exceptional sphere has invertible normal operator. A generic countable family of points
consists of distinct points, none of which lies on an embedded image of index zero, in particular
none on an exceptional sphere or on a torus of square zero. -/
theorem eventually_residual_injective_and_forall_notMem_of_apply_self_eq_apply_canonicalClass
    (hJ : ∀ S, IsEmbeddedPseudoholomorphicImage J S → S ∉ exceptionalImages J BJ →
      BJ (embeddedCurveClass J S) (embeddedCurveClass J S) =
        BJ (J.canonicalClass G' hE) (embeddedCurveClass J S) →
      J.pointIncidenceSign hE (![] : Fin 0 → X) S ≠ 0) {ι : Type*} [Countable ι] :
    ∀ᶠ y : ι → X in residual (ι → X), Injective y ∧
      (∀ S, IsEmbeddedPseudoholomorphicImage J S →
        BJ (embeddedCurveClass J S) (embeddedCurveClass J S) =
          BJ (J.canonicalClass G' hE) (embeddedCurveClass J S) → ∀ i, y i ∉ S) ∧
      (∀ S ∈ exceptionalImages J BJ, ∀ i, y i ∉ S) ∧
      ∀ S ∈ squareZeroTorusImages J BJ, ∀ i, y i ∉ S := by
  filter_upwards [eventually_residual_injective_and_forall_notMem_of_countable
    (countable_setOf_isEmbeddedPseudoholomorphicImage_and_apply_self_eq_apply_canonicalClass G' hJ)
    (fun _ hS ↦ hS.1) (by omega)] with y ⟨hy, hyS⟩
  refine ⟨hy, fun S hS h ↦ hyS S ⟨hS, h⟩, fun S hS ↦ hyS S ⟨?_, ?_⟩, fun S hS ↦ hyS S ⟨?_, ?_⟩⟩
  · exact isEmbeddedPseudoholomorphicImage_of_mem_exceptionalImages hS
  · rw [apply_self_eq_neg_one_of_mem_exceptionalImages hS,
      J.intersectionForm_canonicalClass_eq_neg_one_of_mem_exceptionalImages G' hE hS]
  · exact isEmbeddedPseudoholomorphicImage_of_mem_squareZeroTorusImages hS
  · rw [apply_self_eq_zero_of_mem_squareZeroTorusImages hS,
      intersectionForm_canonicalClass_eq_zero_of_mem_squareZeroTorusImages G' hE hS]

end IndexZero

end TauCeti
