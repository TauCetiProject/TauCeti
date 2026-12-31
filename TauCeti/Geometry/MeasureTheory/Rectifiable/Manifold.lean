/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.ExtChartAt.Euclidean.Cover
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Measure.Image
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.Geometry.MeasureTheory.Rectifiable.ImmersedCover
import TauCeti.MeasureTheory.Function.LusinN.Hausdorff
import TauCeti.MeasureTheory.Function.LusinN.MeasurableImage

/-!
# Rectifiable subsets of a Riemannian manifold

Let `M` be a Riemannian manifold, with its Riemannian distance. A `C¹` chart of `M` with values in a
Euclidean space maps the part in its domain of a countably `k`-rectifiable set to a countably
`k`-rectifiable set (`TauCeti.Manifold.countablyRectifiable_image_chart`), and of a null-measurable
set to a null-measurable set (`TauCeti.Manifold.nullMeasurableSet_image_chart`).

Now let `M` be second countable and without boundary.

* A countably `k`-rectifiable null-measurable subset of `M` is covered, up to a null set, by
  countably many immersed measurable pieces of `ℝ^k` contained in it
  (`TauCeti.Manifold.exists_immersed_cover`). For subsets of a Euclidean space this is
  `TauCeti.CountablyRectifiable.exists_immersed_cover`, and the general case follows in charts.
* Conversely, let `A` be a subset of a second countable `k`-dimensional manifold without boundary.
  The image of `A` under a map to `M` that has a differential within `A` at every point of `A` is
  countably `k`-rectifiable
  (`TauCeti.Manifold.countablyRectifiable_image_of_hasMFDerivWithinAt`).

## References

* H. Federer, *Geometric Measure Theory*, 3.2.
* L. Simon, *Lectures on Geometric Measure Theory*, §11.
-/

public section

open Bundle Function Manifold MeasureTheory Measure Module Set
open scoped Manifold

namespace TauCeti.Manifold

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {k : ℕ} {S : Set M} {e : OpenPartialHomeomorph M V}

/-- A `C¹` chart with values in an inner product space maps the part in its domain of a countably
`k`-rectifiable subset of a Riemannian manifold to a countably `k`-rectifiable set. -/
theorem countablyRectifiable_image_chart (he : ContMDiffOn I 𝓘(ℝ, V) 1 e e.source)
    (hS : CountablyRectifiable k S) : CountablyRectifiable k (e '' (S ∩ e.source)) :=
  (hS.mono inter_subset_left).image_of_locallyLipschitzOn
    ((he.locallyLipschitzOn_of_isOpen e.open_source).mono inter_subset_right)

/-- A `C¹` chart with values in an inner product space maps the part in its domain of a
`μHE[k]`-null-measurable subset of a Riemannian manifold to a `μHE[k]`-null-measurable set. -/
theorem nullMeasurableSet_image_chart (he : ContMDiffOn I 𝓘(ℝ, V) 1 e e.source)
    (hSm : NullMeasurableSet S μHE[k]) : NullMeasurableSet (e '' (S ∩ e.source)) μHE[k] :=
  e.nullMeasurableSet_image
    ((he.locallyLipschitzOn_of_isOpen e.open_source).hasLusinN_euclideanHausdorffMeasure k)
    (hSm.inter e.open_source.measurableSet.nullMeasurableSet) inter_subset_right

end Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {k : ℕ} {S : Set M}

variable (I) in
/-- **Immersed pieces of a rectifiable set.** A countably `k`-rectifiable null-measurable subset `S`
of `M` is the union of a `μHE[k]`-null set and of the images of countably many measurable sets
`U i ⊆ ℝ^k` under maps `f i` that are differentiable at every point of `U i`, with injective
differential. The index type is empty when `M` is, since there is then no map `ℝ^k → M`. -/
theorem exists_immersed_cover (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k]) :
    ∃ (ι : Type) (_ : Countable ι) (U : ι → Set (EuclideanSpace ℝ (Fin k)))
      (f : ι → EuclideanSpace ℝ (Fin k) → M), (∀ i, MeasurableSet (U i)) ∧
      (∀ i, ∀ u ∈ U i, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f i) u ∧
        Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f i) u)) ∧
      (∀ i, f i '' U i ⊆ S) ∧ μHE[k] (S \ ⋃ i, f i '' U i) = 0 := by
  obtain ⟨t, e, ht, he, he', hcov⟩ := exists_countable_euclidean_charts I 1 M
  have := ht.to_subtype
  have hd (i) : (e i).MDifferentiable I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    ⟨(he i).mdifferentiableOn one_ne_zero, (he' i).mdifferentiableOn one_ne_zero⟩
  have hl' (i) := (he' i).locallyLipschitzOn_of_isOpen (e i).open_target
  -- Take pieces of the images of `S` in the charts, and move them back to `M`.
  choose U f hU hf hfU hnull using fun i ↦
    (countablyRectifiable_image_chart (he i) hS).exists_immersed_cover
      (nullMeasurableSet_image_chart (he i) hSm)
  have hUt (i n u) (hu : u ∈ U i n) : f i n u ∈ (e i).target ∧ (e i).symm (f i n u) ∈ S := by
    obtain ⟨x, hx, hxu⟩ := hfU i n (mem_image_of_mem _ hu)
    rw [← hxu, (e i).left_inv hx.2]
    exact ⟨(e i).map_source hx.2, hx.1⟩
  have hder (i n u) (hu : u ∈ U i n) := ((hd i).mdifferentiableAt_symm
    (hUt i n u hu).1).comp u (hf i n u hu).1.mdifferentiableAt
  let φ := (equivShrink.{0} (t × ℕ)).symm
  refine ⟨Shrink.{0} (t × ℕ), φ.injective.countable, fun j ↦ U (φ j).1 (φ j).2,
    fun j ↦ (e (φ j).1).symm ∘ f (φ j).1 (φ j).2,
    fun j ↦ hU _ _, fun j u hu ↦ ⟨hder _ _ u hu, injective_mfderiv_comp
      ((hd _).symm.mfderiv_injective (hUt _ _ u hu).1)
      (injective_mfderiv_iff_injective_fderiv.2 (hf _ _ u hu).2)⟩, ?_, ?_⟩
  · rintro j _ ⟨u, hu, rfl⟩
    exact (hUt _ _ u hu).2
  · refine measure_mono_null (t := ⋃ i, (e i).symm '' (e i '' (S ∩ (e i).source) \
      ⋃ n, f i n '' U i n)) ?_ (measure_iUnion_null fun i ↦ hasLusinN_def.1
        ((hl' i).hasLusinN_euclideanHausdorffMeasure k) _ ?_ (hnull i))
    · rintro x ⟨hxS, hx⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ x)
      refine mem_iUnion.2 ⟨i, e i x, ⟨mem_image_of_mem _ ⟨hxS, hi⟩, fun h ↦ hx ?_⟩,
        (e i).left_inv hi⟩
      obtain ⟨n, u, hu, hux⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨φ.symm (i, n), u, by simpa using hu, ?_⟩
      simp only [Equiv.apply_symm_apply, Function.comp_apply, hux, (e i).left_inv hi]
    · rintro _ ⟨⟨x, hx, rfl⟩, -⟩
      exact (e i).map_source hx.2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [SecondCountableTopology N]

/-- Let `N` be a second countable manifold without boundary, of dimension `k`. The image of a set
`A ⊆ N` under a map to `M` that has a differential within `A` at every point of `A` is countably
`k`-rectifiable. The set `A` need not be measurable. -/
theorem countablyRectifiable_image_of_hasMFDerivWithinAt {f : N → M} {A : Set N}
    {f' : ∀ y, TangentSpace J y →L[ℝ] TangentSpace I (f y)} (hk : finrank ℝ F = k)
    (hf : ∀ y ∈ A, HasMFDerivWithinAt J I f A y (f' y)) : CountablyRectifiable k (f '' A) := by
  subst hk
  borelize N
  obtain ⟨s, t, e, U, h, h', hs, ht, he, -, hsub, hd, -, heq⟩ :=
    exists_image_eq_iUnion_symm_image hf
  have := hs.to_subtype
  have := ht.to_subtype
  rw [heq]
  exact .iUnion fun i ↦ .iUnion fun j ↦
    (CountablyRectifiable.of_hasFDerivWithinAt (hd i j)).image_of_locallyLipschitzOn
      (((he j).locallyLipschitzOn_of_isOpen (e j).open_target).mono (hsub i j))

end TauCeti.Manifold
