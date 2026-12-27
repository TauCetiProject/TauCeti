/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.GDelta.Basic
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TaubesCount
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.ModelWithCorners.Perfect
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Isolation
import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.GenericPoints
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.Sequences.Countable

/-!
# Nondegenerate pseudoholomorphic tori are countable

Let `X` be a four-manifold with an almost complex structure `J`. The label `(σ, i)` of a framed
pseudoholomorphic torus in `X` has sign `σ ≠ 0` exactly when the normal operator of the torus has
trivial kernel. Such a torus is isolated among `J`-holomorphic tori
(`TauCeti.NormallyFramedTorus.eventually_range_subset_of_tendsto`), and a second countable space of
parametrized tori has only countably many isolated points. So `X` contains countably many
pseudoholomorphic tori of nonzero sign.

For generic `J` all square-zero tori have nonzero sign. We take this as a hypothesis on `J` and
draw the consequence for points: a generic family of points of an `X` with countable topology avoids
all the square-zero tori. For closed `X` this is the condition under which the components of a
configuration that contributes to Taubes's count form a good cycle, and the count of a class `A`
through `k` points vanishes unless `A · A - κ · A = 2 k`. No area bound is assumed: the square-zero
tori of all classes are avoided at once.

## Main results

* `TauCeti.countable_setOf_embeddedTorusLabel_fst_ne_zero`: the tori of nonzero sign are countable.
* `TauCeti.countable_squareZeroTorusImages`: if all square-zero tori have nonzero sign, they are
  countable.
* `TauCeti.eventually_residual_injective_and_forall_notMem_squareZeroTorusImages`: then generic
  points avoid them.
* `TauCeti.eventually_residual_injective_and_isGoodCycle_and_taubesCount_eq_zero`: the consequences
  for Taubes's count.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set Module Complex Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

open SmoothAlmostComplexStructure

section Countable

variable {W H' X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'}
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {J : SmoothAlmostComplexStructure I' X} {hW : finrank ℝ W = 4}

namespace NormallyFramedTorus

variable (T : NormallyFramedTorus J hW)

/-- The parametrization of a framed torus, lifted to the plane. -/
private def planeMap (z : ℂ) : X := T.toSmoothEmbedding z

/-- The lifted parametrization is the parametrization composed with the quotient map. -/
private theorem planeMap_eq_comp :
    T.planeMap = T.toSmoothEmbedding ∘ (QuotientAddGroup.mk : ℂ → ℂ ⧸ T.lattice) := by
  ext; simp only [planeMap, Function.comp_apply]

private theorem contMDiff_planeMap : ContMDiff 𝓘(ℝ, ℂ) I' ∞ T.planeMap := by
  rw [planeMap_eq_comp]
  exact T.toSmoothEmbedding.contMDiff.comp
    (AddSubgroup.isLocalDiffeomorph_quotientMk (𝕜 := ℝ) T.lattice (n := ∞)).contMDiff

private theorem mfderiv_planeMap (z : ℂ) : mfderiv 𝓘(ℝ, ℂ) I' T.planeMap z (1 : ℂ) =
    mfderiv 𝓘(ℝ, ℂ) I' T.toSmoothEmbedding z (1 : ℂ) := by
  rw [planeMap_eq_comp]
  exact (mfderiv_comp_apply z ((T.toSmoothEmbedding.contMDiff z).mdifferentiableAt (by simp))
    (T.lattice.hasMFDerivAt_quotientMk (𝕜 := ℝ) z).mdifferentiableAt (1 : ℂ)).trans
      (congrArg _ (T.lattice.mfderiv_quotientMk_apply z 1))

private theorem isPseudoholomorphic_planeMap :
    IsPseudoholomorphic (ofComplexManifold ℂ ℂ) J T.planeMap := by
  rw [planeMap_eq_comp]
  exact T.isPseudoholomorphic.comp (isPseudoholomorphic_ofComplexManifold_iff.2 fun z ↦
    (T.lattice.hasMFDerivAt_quotientMk (𝕜 := ℂ) z).mdifferentiableAt)

private theorem range_planeMap : range T.planeMap = range T.toSmoothEmbedding := by
  rw [planeMap_eq_comp]
  exact QuotientAddGroup.mk_surjective.range_comp T.toSmoothEmbedding

/-- The tangent vectors `df (1)` along the lifted parametrization of a framed torus. -/
private def planeTangent : C(ℂ, TangentBundle I' X) where
  toFun z := ⟨T.planeMap z, mfderiv 𝓘(ℝ, ℂ) I' T.planeMap z (1 : ℂ)⟩
  continuous_toFun := ((T.contMDiff_planeMap.continuous_tangentMap (by simp)).comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
      (.prodMk_left (1 : ℂ)))).congr fun _ ↦
    -- The inverse of `tangentBundleModelSpaceHomeomorph` sends `(z, 1)` to the tangent vector
    -- `⟨z, 1⟩` (`tangentBundleModelSpaceHomeomorph_coe_symm`), and `tangentMap` sends that to
    -- `⟨planeMap z, mfderiv planeMap z 1⟩`; both steps hold by definition. `simp` cannot rewrite
    -- the base point here, because the type of the fibre component depends on it.
    rfl

/-- A framed torus whose image is contained in the image of another one has the same image. This is
`TauCeti.IsEmbeddedPseudoholomorphicImage.eq_of_subset` for tori, without the restriction of that
lemma to manifolds in `Type`. -/
private theorem range_eq_of_subset [I'.Boundaryless] [T2Space X] {T T' : NormallyFramedTorus J hW}
    (h : range T.toSmoothEmbedding ⊆ range T'.toSmoothEmbedding) :
    range T.toSmoothEmbedding = range T'.toSmoothEmbedding := by
  have := 𝓘(ℝ, ℂ).infinite_of_nontrivial (M := ℂ ⧸ T.lattice)
  have hinf : (range T.toSmoothEmbedding).Infinite := infinite_range_of_injective
    T.toSmoothEmbedding.isSmoothEmbedding_toFun.isEmbedding.injective
  refine h.antisymm ((finite_preimage_range_or_range_subset_range
    (T.toSmoothEmbedding.contMDiff.of_le (by simp)) T.isPseudoholomorphic
    (fun x ↦ mfderiv_ne_zero_of_injective
      (T.toSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x))
    (T'.toSmoothEmbedding.contMDiff.of_le (by simp)) T'.isPseudoholomorphic).resolve_left
      fun hfin ↦ hinf ?_)
  simpa only [image_preimage_eq_of_subset h] using hfin.image T'.toSmoothEmbedding

end NormallyFramedTorus

variable [I'.Boundaryless] [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]

variable (J hW) in
/-- **There are countably many nondegenerate tori.** In an almost complex four-manifold with
countable topology, the images of the framed pseudoholomorphic tori whose label `(σ, i)` has
nonzero sign `σ` form a countable set. -/
theorem countable_setOf_embeddedTorusLabel_fst_ne_zero [T2Space X] [SecondCountableTopology X] :
    {S : Set X | (embeddedTorusLabel J hW S).1 ≠ 0}.Countable := by
  have hT (S : {S : Set X | (embeddedTorusLabel J hW S).1 ≠ 0}) :
      ∃ T : NormallyFramedTorus J hW, range T.toSmoothEmbedding = S ∧ T.twistSign 0 ≠ 0 := by
    obtain ⟨T, hT⟩ : ∃ T : NormallyFramedTorus J hW, range T.toSmoothEmbedding = S := by
      by_contra h
      exact S.property (congrArg Prod.fst (embeddedTorusLabel_of_not h))
    refine ⟨T, hT, ?_⟩
    have h := S.property
    rwa [mem_ofPred_eq, ← hT, embeddedTorusLabel_range, NormallyFramedTorus.label_fst] at h
  choose T hTS hT₀ using hT
  have hP (S) : ∃ P : Basis (Fin 2) ℝ ℂ, AddSubgroup.closure (range P) = (T S).lattice := by
    -- A subgroup and its `ℤ`-submodule have the same elements, hence the same subspace topology.
    have : DiscreteTopology (T S).lattice.toIntSubmodule :=
      inferInstanceAs (DiscreteTopology (T S).lattice)
    obtain ⟨L, hL⟩ := (T S).lattice.toIntSubmodule.exists_periodPair_lattice_eq_of_isZLattice
    exact ⟨L.basis, by rw [← Submodule.span_int_eq_addSubgroupClosure,
      ← L.lattice_eq_span_range_basis, hL, AddSubgroup.toIntSubmodule_toAddSubgroup]⟩
  choose P hP using hP
  refine countable_of_forall_seq_eventually_eq
    (fun S ↦ ((P S : Fin 2 → ℂ), (T S).planeTangent)) fun S s hs ↦ ?_
  have h1 := (continuous_fst.tendsto _).comp hs
  have h2 := (continuous_snd.tendsto _).comp hs
  have h := (T S).eventually_range_subset_of_tendsto (hT₀ S) (hP S)
    (w := fun n ↦ (T (s n)).planeMap) (fun n ↦ (T (s n)).contMDiff_planeMap.of_le (by simp))
    (fun n ↦ (T (s n)).isPseudoholomorphic_planeMap) h1 (fun n i z ↦ ?_) fun z₀ ↦ ?_
  · filter_upwards [h] with n hn
    rw [NormallyFramedTorus.range_planeMap] at hn
    refine Subtype.ext ?_
    rw [← hTS, ← hTS]
    exact NormallyFramedTorus.range_eq_of_subset hn
  · simp only [NormallyFramedTorus.planeMap_eq_comp, Function.comp_apply]
    refine congrArg (T (s n)).toSmoothEmbedding (QuotientAddGroup.mk_add_of_mem z ?_)
    rw [← hP]
    exact AddSubgroup.subset_closure ⟨i, rfl⟩
  · rw [← NormallyFramedTorus.mfderiv_planeMap]
    exact (h2.comp tendsto_fst).eval tendsto_snd

end Countable

section SquareZero

-- The intersection form is defined for `X : Type` only.
variable {W H' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'} [I'.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {J : SmoothAlmostComplexStructure I' X} {hW : finrank ℝ W = 4}
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]

/-- **Nondegenerate square-zero tori are countable.** If every square-zero torus image has nonzero
sign, then there are countably many of them. -/
theorem countable_squareZeroTorusImages [T2Space X] [SecondCountableTopology X]
    {B : IntersectionForm X}
    (hJ : ∀ S ∈ squareZeroTorusImages J B, (embeddedTorusLabel J hW S).1 ≠ 0) :
    (squareZeroTorusImages J B).Countable :=
  (countable_setOf_embeddedTorusLabel_fst_ne_zero J hW).mono fun S hS ↦ hJ S hS

end SquareZero

section GenericPoints

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  {hE : finrank ℝ E = 4} [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]

/-- **Generic points avoid the square-zero tori.** On an almost complex four-manifold with
countable topology all of whose square-zero tori have nonzero sign, a generic countable family of
points consists of distinct points, none of which lies on a square-zero torus. -/
theorem eventually_residual_injective_and_forall_notMem_squareZeroTorusImages
    [SecondCountableTopology X] {B : IntersectionForm X}
    (hJ : ∀ S ∈ squareZeroTorusImages J B, (embeddedTorusLabel J hE S).1 ≠ 0)
    {ι : Type*} [Countable ι] :
    ∀ᶠ x : ι → X in residual (ι → X), Function.Injective x ∧
      ∀ S ∈ squareZeroTorusImages J B, ∀ i, x i ∉ S :=
  eventually_residual_injective_and_forall_notMem_of_countable (countable_squareZeroTorusImages hJ)
    (fun _ ↦ isEmbeddedPseudoholomorphicImage_of_mem_squareZeroTorusImages) (by omega)

variable [CompactSpace X]
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

/-- **Taubes's count through generic points.** Let `X` be a closed almost complex four-manifold all
of whose square-zero tori have nonzero sign. For a generic finite family `y` of points, which are
then distinct, the configurations of nonzero weight in any class `A` through the points form good
cycles, and the count of `A` vanishes unless `A · A - κ · A` is twice the number of points. -/
theorem eventually_residual_injective_and_isGoodCycle_and_taubesCount_eq_zero
    (hJ : ∀ S ∈ squareZeroTorusImages J BJ, (embeddedTorusLabel J hE S).1 ≠ 0)
    {P : Type*} [Fintype P] :
    ∀ᶠ y : P → X in residual (P → X), Function.Injective y ∧ ∀ A : secondHomology X,
      (∀ l ∈ pointConfigurations Disjoint (embeddedCurveClass J)
          (fun S ↦ (toFinite {i | y i ∈ S}).toFinset) {S | IsEmbeddedPseudoholomorphicImage J S} A,
        l.prod (embeddedCurveWeight J hE BJ fun S ↦ J.pointIncidenceSign hE y S) ≠ 0 →
          IsGoodCycle BJ (J.canonicalClass G' hE) A (fun S : l.support ↦ embeddedCurveClass J S)
            (fun S ↦ l S) 0 (fun S ↦ (toFinite {i | y i ∈ (S : Set X)}).toFinset)) ∧
      (BJ A A - BJ (J.canonicalClass G' hE) A ≠ 2 * Fintype.card P → J.taubesCount hE y A = 0) := by
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  filter_upwards [eventually_residual_injective_and_forall_notMem_squareZeroTorusImages hJ]
    with y ⟨hy, hyS⟩
  refine ⟨hy, fun A ↦ ⟨fun l hl hw ↦ isGoodCycle_of_prod_ne_zero G' hl hw hyS, fun hA ↦ ?_⟩⟩
  exact taubesCount_eq_zero_of_apply_self_sub_apply_canonicalClass_ne G' hyS
    (by rwa [Nat.card_eq_fintype_card])

end GenericPoints

end TauCeti
