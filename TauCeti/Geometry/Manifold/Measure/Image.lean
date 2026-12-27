/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.ExtChartAt.Euclidean.Cover
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Function.Jacobian.Decomposition

/-!
# Differentiable images of measurable sets on manifolds

Let `f : N → M` be a map between second countable manifolds without boundary that is differentiable
at the points of a measurable set `A`. Countably many charts of `N` and `M` with values in Euclidean
spaces cut `f(A)` into countably many images of measurable subsets of a Euclidean space, under maps
to a Euclidean space that are differentiable at their points
(`TauCeti.Manifold.exists_image_eq_iUnion_symm_image`). If the differential of `f` is injective at
the points of `A`, then `f(A)` is measurable
(`TauCeti.Manifold.measurableSet_image_of_injective_mfderiv`); `f` need not be injective. The
versions for a countable union of images and for the range of `f` are
`TauCeti.Manifold.measurableSet_iUnion_image_of_injective_mfderiv` and
`TauCeti.Manifold.measurableSet_range_of_injective_mfderiv`.
-/

public section

open Function Manifold MeasureTheory Module Set
open scoped Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {f : N → M} {A : Set N}

/-- **Images in Euclidean charts.** Let `f : N → M` be differentiable at the points of a measurable
set `A`. There are countably many `C¹` charts `e j` of `M` with values in a Euclidean space,
measurable subsets `U i j` of a Euclidean space, and maps `h i j` between the two Euclidean spaces,
namely `f` read in charts, that are differentiable at the points of `U i j`, such that `f(A)` is the
union of the sets `(e j)⁻¹ (h i j (U i j))`. The derivatives of the `h i j` are injective when those
of `f` are. -/
theorem exists_image_eq_iUnion_symm_image (hA : MeasurableSet A)
    (hf : ∀ y ∈ A, MDifferentiableAt J I f y) :
    ∃ (s : Set N) (t : Set M)
      (e : t → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (finrank ℝ E))))
      (U : s → t → Set (EuclideanSpace ℝ (Fin (finrank ℝ F))))
      (h : s → t → EuclideanSpace ℝ (Fin (finrank ℝ F)) → EuclideanSpace ℝ (Fin (finrank ℝ E))),
      s.Countable ∧ t.Countable ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I 1 (e j).symm (e j).target) ∧
      (∀ i j, MeasurableSet (U i j)) ∧ (∀ i j, h i j '' U i j ⊆ (e j).target) ∧
      (∀ i j, ∀ u ∈ U i j, DifferentiableAt ℝ (h i j) u) ∧
      ((∀ y ∈ A, Injective (mfderiv J I f y)) → ∀ i j, ∀ u ∈ U i j,
        Injective (fderiv ℝ (h i j) u)) ∧
      f '' A = ⋃ i, ⋃ j, (e j).symm '' (h i j '' U i j) := by
  obtain ⟨s, a, hs, ha, ha', hacov⟩ := exists_countable_euclidean_charts J 1 N
  obtain ⟨t, e, ht, he, he', hecov⟩ := exists_countable_euclidean_charts I 1 M
  have hda (i) : (a i).MDifferentiable J 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ F))) :=
    ⟨(ha i).mdifferentiableOn one_ne_zero, (ha' i).mdifferentiableOn one_ne_zero⟩
  have hde (j) : (e j).MDifferentiable I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    ⟨(he j).mdifferentiableOn one_ne_zero, (he' j).mdifferentiableOn one_ne_zero⟩
  have hfc : ContinuousOn f A := fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt
  refine ⟨s, t, e, fun i j ↦ (a i).symm ⁻¹' (f ⁻¹' (e j).source ∩ A) ∩ (a i).target,
    fun i j ↦ e j ∘ f ∘ (a i).symm, hs, ht, he', fun i j ↦ ?_, fun i j ↦ ?_, fun i j u hu ↦ ?_,
    fun hi i j u hu ↦ ?_, ?_⟩
  · exact (a i).continuousOn_symm.measurableSet_preimage_inter (a i).open_target.measurableSet
      (hfc.measurableSet_preimage_inter hA (e j).open_source.measurableSet)
  · rintro _ ⟨u, hu, rfl⟩
    exact (e j).map_source hu.1.1
  · exact (((hde j).mdifferentiableAt hu.1.1).comp u
      ((hf _ hu.1.2).comp u ((hda i).mdifferentiableAt_symm hu.2))).differentiableAt
  · exact injective_mfderiv_iff_injective_fderiv.1 (injective_mfderiv_comp
      ((hde j).mfderiv_injective hu.1.1)
      (injective_mfderiv_comp (hi _ hu.1.2) ((hda i).symm.mfderiv_injective hu.2)))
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

/-- The image of a measurable subset of a second countable manifold under a map to a second
countable manifold that is differentiable with injective differential at the points of the subset is
measurable. -/
theorem measurableSet_image_of_injective_mfderiv (hA : MeasurableSet A)
    (hf : ∀ y ∈ A, MDifferentiableAt J I f y) (hi : ∀ y ∈ A, Injective (mfderiv J I f y)) :
    MeasurableSet (f '' A) := by
  obtain ⟨s, t, e, U, h, hs, ht, -, hU, hsub, hd, hinj, heq⟩ :=
    exists_image_eq_iUnion_symm_image hA hf
  have := hs.to_subtype
  have := ht.to_subtype
  rw [heq]
  exact .iUnion fun i ↦ .iUnion fun j ↦ (e j).symm.measurableSet_image_of_subset_source
    (measurableSet_image_of_injective_fderiv (hU i j)
      (fun u hu ↦ (hd i j u hu).hasFDerivAt.hasFDerivWithinAt) (hinj hi i j)) (hsub i j)

/-- The union of the images of countably many measurable subsets of a second countable manifold,
under maps to a second countable manifold that are differentiable with injective differential at the
points of the subsets, is measurable. -/
theorem measurableSet_iUnion_image_of_injective_mfderiv {ι : Type*} [Countable ι] {f : ι → N → M}
    {A : ι → Set N} (hA : ∀ i, MeasurableSet (A i))
    (hf : ∀ i, ∀ y ∈ A i, MDifferentiableAt J I (f i) y)
    (hi : ∀ i, ∀ y ∈ A i, Injective (mfderiv J I (f i) y)) : MeasurableSet (⋃ i, f i '' A i) :=
  .iUnion fun i ↦ measurableSet_image_of_injective_mfderiv (hA i) (hf i) (hi i)

omit [MeasurableSpace N] [BorelSpace N] in
/-- The range of a differentiable map with injective differential between second countable manifolds
is measurable. -/
theorem measurableSet_range_of_injective_mfderiv (hf : MDifferentiable J I f)
    (hi : ∀ y, Injective (mfderiv J I f y)) : MeasurableSet (range f) := by
  borelize N
  exact image_univ ▸
    measurableSet_image_of_injective_mfderiv .univ (fun y _ ↦ hf y) fun y _ ↦ hi y

end TauCeti.Manifold
