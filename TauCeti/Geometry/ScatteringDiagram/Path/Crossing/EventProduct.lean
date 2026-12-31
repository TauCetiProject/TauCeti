/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Product
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Isolation

/-!
# Transport determines the product at each crossing event

Two label families on the same finite wall family may have equal path products although their
individual labels differ, for instance when coincident walls are regrouped. Equality of the
products along all admissible segments still forces the combined signed products at every single
crossing time to agree, because each event can be isolated on a short segment. Consequently
products of locally commuting label families are determined by the transport of the two factors
(`Quiver.Path.wallPathProduct_mul_congr`), although path products are not multiplicative in the
labels.
-/

public section

namespace TauCeti.WallComplement

variable {V ι G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι] [Group G]
  {W : ι → Set V} {ν : ι → V →ₗ[ℝ] ℝ} {a b : ι → G}
  {ha : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (a i) (a j)}
  {hb : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (b i) (b j)}

/-- If the only crossing event of a segment `e'` is the event of `e` at time `t`, then the product
along `e'` is the combined signed product of `e` at `t`. -/
theorem segmentPathProduct_eq_crossingEventProduct_of_segmentCrossingEvents_eq
    {x y x' y' : WallComplement W} (e : x ⟶ y) {t : ℝ} (e' : x' ⟶ y')
    (he' : segmentCrossingEvents ν e' = [signedCrossingEvent ν x y t]) :
    segmentPathProduct ν a ha e' = crossingEventProduct ν a ha e t := by
  rw [Quiver.Path.segmentPathProduct_eq_prod_segmentCrossingEvents, he',
    crossingEventProduct_eq_prod_toList]
  simp

/-- Label families with equal products along every admissible segment have equal combined signed
products at every time of every admissible segment. -/
theorem crossingEventProduct_eq_of_forall_segmentPathProduct_eq
    (hab : ∀ ⦃u v : WallComplement W⦄ (e : u ⟶ v),
      segmentPathProduct ν a ha e = segmentPathProduct ν b hb e)
    {x y : WallComplement W} (e : x ⟶ y) (t : ℝ) :
    crossingEventProduct ν a ha e t = crossingEventProduct ν b hb e t := by
  by_cases ht : t ∈ orderedCrossingTimes e
  · obtain ⟨_, _, u, v, e', -, -, he'⟩ :=
      exists_segmentCrossingEvents_eq_singleton ν e ht one_pos
    simpa only [segmentPathProduct_eq_crossingEventProduct_of_segmentCrossingEvents_eq e e' he']
      using hab e'
  · have hempty : signedCrossingEvent ν x y t = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun ⟨i, s⟩ hi => ht ?_
      exact (mem_orderedCrossingTimes e t).mpr
        ⟨i, ((mem_signedCrossingEvent ν x y t i s).mp hi).1⟩
    rw [crossingEventProduct_empty _ _ _ _ _ hempty, crossingEventProduct_empty _ _ _ _ _ hempty]

end TauCeti.WallComplement

namespace Quiver.Path

open TauCeti TauCeti.WallComplement

variable {V ι G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι] [Group G]
  {W : ι → Set V} {ν : ι → V →ₗ[ℝ] ℝ} {a a' b b' : ι → G}
  {ha : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (a i) (a j)}
  {ha' : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (a' i) (a' j)}
  {hb : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (b i) (b j)}
  {hb' : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (b' i) (b' j)}

/-- The transport of a pointwise product of locally commuting label families depends only on the
transport of its two factors along admissible segments. -/
theorem wallPathProduct_mul_congr
    (hab : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (a i) (b j))
    (hab' : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (a' i) (b' j))
    {hmul : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) → Commute (a i * b i) (a j * b j)}
    {hmul' : ∀ i j, affineSpan ℝ (W i) = affineSpan ℝ (W j) →
      Commute (a' i * b' i) (a' j * b' j)}
    (haa' : ∀ ⦃u v : WallComplement W⦄ (e : u ⟶ v),
      segmentPathProduct ν a ha e = segmentPathProduct ν a' ha' e)
    (hbb' : ∀ ⦃u v : WallComplement W⦄ (e : u ⟶ v),
      segmentPathProduct ν b hb e = segmentPathProduct ν b' hb' e)
    {x y : WallComplement W} (p : AdmissiblePLPath x y) :
    p.wallPathProduct ν (fun i => a i * b i) hmul =
      p.wallPathProduct ν (fun i => a' i * b' i) hmul' := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [wallPathProduct_cons, wallPathProduct_cons, ih, segmentPathProduct_def,
      segmentPathProduct_def]
    congr 3
    funext t
    rw [crossingEventProduct_mul ν a b ha hb hab, crossingEventProduct_mul ν a' b' ha' hb' hab',
      crossingEventProduct_eq_of_forall_segmentPathProduct_eq haa' e t,
      crossingEventProduct_eq_of_forall_segmentPathProduct_eq hbb' e t]

end Quiver.Path
