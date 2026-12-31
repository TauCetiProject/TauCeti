/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Geometry.Manifold.ExtChartAt.Euclidean.Cover
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Comp
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Function.Jacobian.Decomposition

/-!
# Differentiable images of measurable sets on manifolds

Let `f : N → M` be a map between second countable manifolds without boundary that has a differential
within a set `A` at every point of `A`. Then `f(A)` is the union of countably many sets, each
carried by a `C¹` local parametrization of `M` from the image of a subset of a Euclidean space under
a map to a Euclidean space that is differentiable within this subset at its points
(`TauCeti.Manifold.exists_image_eq_iUnion_symm_image`). If `A` is measurable and the differentials
of `f` within `A` are injective, then `f(A)` is measurable
(`TauCeti.Manifold.measurableSet_image_of_injective_mfderiv`); `f` need not be injective.
-/

public section

open Function Manifold MeasureTheory Module Set
open scoped Manifold

namespace TauCeti.Manifold

/-- Let `f : N → M` be continuous on a measurable set `A`, let `a` be a chart of `N` and `e` a chart
of `M`. The set of the points of the target of `a` over `A` where `e ∘ f ∘ a.symm` is defined is
measurable. -/
theorem measurableSet_preimage_charts_inter {W V N M : Type*} [TopologicalSpace W]
    [MeasurableSpace W] [OpensMeasurableSpace W] [TopologicalSpace V] [TopologicalSpace N]
    [MeasurableSpace N] [BorelSpace N] [TopologicalSpace M] {f : N → M} {A : Set N}
    (hA : MeasurableSet A) (hf : ContinuousOn f A) (a : OpenPartialHomeomorph N W)
    (e : OpenPartialHomeomorph M V) :
    MeasurableSet (a.symm ⁻¹' (f ⁻¹' e.source ∩ A) ∩ a.target) := by
  borelize M
  exact a.continuousOn_symm.measurableSet_preimage_inter a.open_target.measurableSet
    (hf.measurableSet_preimage_inter hA e.open_source.measurableSet)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [SecondCountableTopology M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [SecondCountableTopology N] {f : N → M} {A : Set N}
  {f' : ∀ y, TangentSpace J y →L[ℝ] TangentSpace I (f y)}

/-- **Images in Euclidean charts.** Let `f : N → M` have the differential `f' y` within `A` at every
point `y` of a set `A`. There are countably many open partial homeomorphisms `e j` from `M` to a
Euclidean space with `C¹` inverses, subsets `U i j` of a Euclidean space, and maps `h i j` between
the two Euclidean spaces with derivatives `h' i j u` within `U i j` at the points `u` of `U i j`,
such that `h i j` maps `U i j` to the target of `e j` and `f(A)` is the union of the sets
`(e j)⁻¹ (h i j (U i j))`. If `A` is measurable, then so are the sets `U i j`. If the differentials
`f' y` are injective at the points `y` of `A`, then so are the derivatives `h' i j u` at the points
`u` of `U i j`. -/
theorem exists_image_eq_iUnion_symm_image [MeasurableSpace N] [BorelSpace N]
    (hf : ∀ y ∈ A, HasMFDerivWithinAt J I f A y (f' y)) :
    ∃ (s : Set N) (t : Set M)
      (e : t → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (finrank ℝ E))))
      (U : s → t → Set (EuclideanSpace ℝ (Fin (finrank ℝ F))))
      (h : s → t → EuclideanSpace ℝ (Fin (finrank ℝ F)) → EuclideanSpace ℝ (Fin (finrank ℝ E)))
      (h' : s → t → EuclideanSpace ℝ (Fin (finrank ℝ F)) →
        EuclideanSpace ℝ (Fin (finrank ℝ F)) →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))),
      s.Countable ∧ t.Countable ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I 1 (e j).symm (e j).target) ∧
      (MeasurableSet A → ∀ i j, MeasurableSet (U i j)) ∧ (∀ i j, h i j '' U i j ⊆ (e j).target) ∧
      (∀ i j, ∀ u ∈ U i j, HasFDerivWithinAt (h i j) (h' i j u) (U i j) u) ∧
      ((∀ y ∈ A, Injective (f' y)) → ∀ i j, ∀ u ∈ U i j, Injective (h' i j u)) ∧
      f '' A = ⋃ i, ⋃ j, (e j).symm '' (h i j '' U i j) := by
  obtain ⟨s, a, hs, ha, ha', hacov⟩ := exists_countable_euclidean_charts J 1 N
  obtain ⟨t, e, ht, he, he', hecov⟩ := exists_countable_euclidean_charts I 1 M
  have hda (i) : (a i).MDifferentiable J 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ F))) :=
    ⟨(ha i).mdifferentiableOn one_ne_zero, (ha' i).mdifferentiableOn one_ne_zero⟩
  have hde (j) : (e j).MDifferentiable I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    ⟨(he j).mdifferentiableOn one_ne_zero, (he' j).mdifferentiableOn one_ne_zero⟩
  have hfc : ContinuousOn f A := fun y hy ↦ (hf y hy).continuousWithinAt
  refine ⟨s, t, e, fun i j ↦ (a i).symm ⁻¹' (f ⁻¹' (e j).source ∩ A) ∩ (a i).target,
    fun i j ↦ e j ∘ f ∘ (a i).symm, fun i j u ↦ (mfderiv I _ (e j) (f ((a i).symm u))).comp
      ((f' ((a i).symm u)).comp (mfderiv _ J (a i).symm u)), hs, ht, he',
    fun hA i j ↦ measurableSet_preimage_charts_inter hA hfc (a i) (e j),
    fun i j ↦ ?_, fun i j u hu ↦ hasFDerivWithinAt_comp_charts (hda i) (hde j) hu (hf _ hu.1.2),
    fun hi i j u hu ↦ injective_mfderiv_comp_charts (hda i) (hde j) hu (hi _ hu.1.2), ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (e j).map_source hu.1.1
  · refine Subset.antisymm ?_ (iUnion₂_subset fun i j ↦ ?_)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hacov ▸ mem_univ y)
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hecov ▸ mem_univ (f y))
      have hy' := (a i).left_inv hi
      refine mem_iUnion₂.2 ⟨i, j, _, mem_image_of_mem _ (x := a i y)
        ⟨?_, (a i).map_source hi⟩, ?_⟩
      · rw [mem_preimage, hy']
        exact ⟨hj, hy⟩
      · simp only [comp_apply, hy', (e j).left_inv hj]
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨_, hu.1.2, ((e j).left_inv hu.1.1).symm⟩

/-- Let `N` and `M` be second countable manifolds without boundary. The image of a measurable set
`A ⊆ N` under a map `f : N → M` that has an injective differential within `A` at every point of `A`
is measurable. -/
theorem measurableSet_image_of_injective_mfderiv [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace N] [BorelSpace N] (hA : MeasurableSet A)
    (hf : ∀ y ∈ A, HasMFDerivWithinAt J I f A y (f' y)) (hi : ∀ y ∈ A, Injective (f' y)) :
    MeasurableSet (f '' A) := by
  obtain ⟨s, t, e, U, h, h', hs, ht, -, hU, hsub, hd, hinj, heq⟩ :=
    exists_image_eq_iUnion_symm_image hf
  have := hs.to_subtype
  have := ht.to_subtype
  rw [heq]
  exact .iUnion fun i ↦ .iUnion fun j ↦ (e j).symm.measurableSet_image_of_subset_source
    (measurableSet_image_of_injective_fderiv (hU hA i j) (hd i j) (hinj hi i j)) (hsub i j)

end TauCeti.Manifold
