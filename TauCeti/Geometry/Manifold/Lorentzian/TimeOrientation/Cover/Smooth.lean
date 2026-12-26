/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Manifold.Instances.Comap.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Pullback
public import TauCeti.Geometry.Manifold.Lorentzian.TimeOrientation.Cover.Basic

import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# The canonical time orientation of the time-orientation double cover

The time-orientation double cover of a Lorentzian metric `g` on `M` receives its smooth structure by
pulling charts back along its covering projection, which is then a local diffeomorphism, and it
receives the Lorentzian metric pulled back from `g`
(`TauCeti.Manifold.LorentzianMetric.TimeOrientationCover.coverMetric`), of the same class as `g`.
The deck involution is a diffeomorphism and an isometry of this metric.

For a paracompact Hausdorff `M` the cover has a canonical time orientation, whether or not `g` is
time-orientable: a tangent vector at the point `(x, C)` is future-directed timelike when the
differential of the projection maps it into the cone `C`. The deck involution reverses the
canonical time orientation. If `τ` is a time orientation of `g`, then the section
`x ↦ (x, future cone of τ at x)` of the cover is smooth and maps the future-directed timelike
vectors of `τ` to those of the canonical time orientation.

## Main definitions

In the namespace `TauCeti.Manifold.LorentzianMetric.TimeOrientationCover`:

* `deckDiffeomorph`: the deck involution as a diffeomorphism.
* `coverMetric`: the Lorentzian metric of the cover, pulled back along the projection.
* `canonicalTimeOrientation`: the canonical time orientation of the cover.

## Main results

* `isLocalDiffeomorph_proj`: the projection is a local diffeomorphism.
* `isLocalIsometry_proj`: for smooth `g` the projection is a local isometry from the metric of the
  cover to `g`.
* `isFutureTimelike_canonicalTimeOrientation_iff`: a tangent vector at `p` is future-directed
  timelike for the canonical time orientation exactly when its image in the base lies in the cone
  of `p`.
* `isFutureCausal_canonicalTimeOrientation_iff`: it is future-directed causal exactly when its image
  is causal and pairs negatively with every vector of the cone of `p`.
* `isFutureTimelike_mfderiv_deck_iff` and `isFutureCausal_mfderiv_deck_iff`: the deck involution
  reverses the canonical time orientation.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureTimelike_mfderiv_coverSection_iff` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureCausal_mfderiv_coverSection_iff`:
  the section given by a time orientation carries it to the canonical time orientation.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 5, the section on
  timecones and time orientations.
* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019), §1.7.
* `TauCeti.Geometry.Manifold.Orientation.Cover.Smooth`: the canonical orientation of the orientation
  double cover, whose interface this file follows.
-/

public section

noncomputable section

open Bundle Set VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  {g : LorentzianMetric I M k}

namespace TimeOrientationCover

/-! ### The smooth structure -/

/-- The charts of the time-orientation double cover are pulled back along its projection. -/
instance instChartedSpace : ChartedSpace H (TimeOrientationCover g) :=
  (isCoveringMap_proj (g := g)).isLocalHomeomorph.chartedSpaceComap

/-- A chart of the cover reads a point by projecting it into the corresponding base chart. -/
theorem chartAt_apply (p q : TimeOrientationCover g) :
    chartAt H p q = chartAt H p.proj q.proj :=
  (isCoveringMap_proj (g := g)).isLocalHomeomorph.chartAt_chartedSpaceComap_apply p q

/-- An extended chart of the cover reads a point by projecting it into the base extended chart. -/
theorem extChartAt_apply (p q : TimeOrientationCover g) :
    extChartAt I p q = extChartAt I p.proj q.proj :=
  (isCoveringMap_proj (g := g)).isLocalHomeomorph.extChartAt_chartedSpaceComap_apply p q

/-- The time-orientation double cover of a metric on a `C^n` manifold is a `C^n` manifold. -/
instance instIsManifold {n : ℕ∞ω} [IsManifold I n M] : IsManifold I n (TimeOrientationCover g) :=
  (isCoveringMap_proj (g := g)).isLocalHomeomorph.isManifold_chartedSpaceComap

/-- The covering projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj {n : ℕ∞ω} :
    IsLocalDiffeomorph I I n (proj : TimeOrientationCover g → M) :=
  (isCoveringMap_proj (g := g)).isLocalHomeomorph.isLocalDiffeomorph_chartedSpaceComap

/-- The time-orientation double cover of a metric on a boundaryless manifold is boundaryless. -/
instance instBoundarylessManifold [BoundarylessManifold I M] :
    BoundarylessManifold I (TimeOrientationCover g) :=
  (isLocalDiffeomorph_proj (g := g) (n := 1)).boundarylessManifold one_ne_zero

/-- The covering projection is smooth. -/
theorem contMDiff_proj {n : ℕ∞ω} : ContMDiff I I n (proj : TimeOrientationCover g → M) :=
  (isCoveringMap_proj (g := g)).isLocalHomeomorph.contMDiff_chartedSpaceComap

/-- The differential of the covering projection is invertible at every point. -/
theorem isInvertible_mfderiv_proj (p : TimeOrientationCover g) :
    (mfderiv I I (proj : TimeOrientationCover g → M) p).IsInvertible :=
  (isLocalDiffeomorph_proj (g := g) (n := 1)).isInvertible_mfderiv one_ne_zero p

/-- A map to the time-orientation double cover is `C^n` exactly when it is continuous and its
composite with the projection is `C^n`. -/
theorem contMDiff_iff {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
    {n : ℕ∞ω} {f : N → TimeOrientationCover g} :
    ContMDiff J I n f ↔ Continuous f ∧ ContMDiff J I n (proj ∘ f) :=
  (isCoveringMap_proj (g := g)).isLocalHomeomorph.contMDiff_chartedSpaceComap_iff

/-- The deck involution of the time-orientation double cover is smooth. -/
theorem contMDiff_deck {n : ℕ∞ω} :
    ContMDiff I I n (deck : TimeOrientationCover g → TimeOrientationCover g) := by
  refine contMDiff_iff.mpr ⟨deck.continuous, ?_⟩
  simpa only [Function.comp_def, proj_deck] using contMDiff_proj (g := g) (n := n)

variable (g) in
/-- The deck involution of the time-orientation double cover as a diffeomorphism. -/
def deckDiffeomorph (n : ℕ∞ω) : TimeOrientationCover g ≃ₘ^n⟮I, I⟯ TimeOrientationCover g where
  toEquiv := deck.toEquiv
  contMDiff_toFun := contMDiff_deck
  contMDiff_invFun := by
    have h : ⇑(deck (g := g)).toEquiv.symm = deck := funext fun p ↦ congr($(deck_symm (g := g)) p)
    rw [h]
    exact contMDiff_deck

/-- The deck diffeomorphism acts as the deck involution. -/
@[simp]
theorem deckDiffeomorph_apply (n : ℕ∞ω) (p : TimeOrientationCover g) :
    deckDiffeomorph g n p = deck p :=
  (rfl)

/-- The deck diffeomorphism is its own inverse. -/
@[simp]
theorem deckDiffeomorph_symm (n : ℕ∞ω) :
    (deckDiffeomorph g n).symm = deckDiffeomorph g n :=
  Diffeomorph.ext fun p ↦ congr($(deck_symm (g := g)) p)

/-- The differentials of the projection at `deck p` and of the deck involution at `p` compose to the
differential of the projection at `p`. -/
@[simp]
theorem mfderiv_proj_mfderiv_deck (p : TimeOrientationCover g) (v : TangentSpace I p) :
    mfderiv I I (proj : TimeOrientationCover g → M) (deck p)
      (mfderiv I I (deck : TimeOrientationCover g → TimeOrientationCover g) p v) =
        mfderiv I I (proj : TimeOrientationCover g → M) p v := by
  rw [← mfderiv_comp_apply p ((contMDiff_proj (n := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiff_deck (n := 1)).mdifferentiableAt one_ne_zero)]
  have h : proj ∘ (deck : TimeOrientationCover g → TimeOrientationCover g) = proj :=
    funext proj_deck
  rw [h]

/-! ### The metric of the cover -/

variable (g) in
/-- The Lorentzian metric of the time-orientation double cover: the pullback of `g` along the
projection. -/
def coverMetric : LorentzianMetric I (TimeOrientationCover g) k :=
  g.pullback contMDiff_proj isInvertible_mfderiv_proj

variable (g) in
/-- The metric of the cover is the pullback of `g` along the projection. -/
theorem coverMetric_def : coverMetric g = g.pullback contMDiff_proj isInvertible_mfderiv_proj :=
  (rfl)

/-- The metric of the cover pairs two tangent vectors as `g` pairs their images in the base. -/
@[simp]
theorem coverMetric_apply (p : TimeOrientationCover g) (v w : TangentSpace I p) :
    coverMetric g p v w = g p.proj (mfderiv I I (proj : TimeOrientationCover g → M) p v)
      (mfderiv I I (proj : TimeOrientationCover g → M) p w) :=
  pullback_apply ..

/-- For a smooth metric `g`, the projection is a local isometry from the metric of the cover to
`g`. -/
theorem isLocalIsometry_proj (g : LorentzianMetric I M) :
    (coverMetric g).val.IsLocalIsometry g.val proj := by
  rw [coverMetric_def, val_pullback]
  exact g.val.isLocalIsometry_pullback contMDiff_proj isInvertible_mfderiv_proj

/-- A tangent vector of the cover is timelike exactly when its image in the base is. -/
@[simp]
theorem isTimelike_coverMetric_iff {p : TimeOrientationCover g} {v : TangentSpace I p} :
    (coverMetric g p).toBilinForm.IsTimelike v ↔ (g p.proj).toBilinForm.IsTimelike
      (mfderiv I I (proj : TimeOrientationCover g → M) p v) :=
  isTimelike_pullback_iff ..

/-- A tangent vector of the cover is causal exactly when its image in the base is. -/
@[simp]
theorem isCausal_coverMetric_iff {p : TimeOrientationCover g} {v : TangentSpace I p} :
    (coverMetric g p).toBilinForm.IsCausal v ↔ (g p.proj).toBilinForm.IsCausal
      (mfderiv I I (proj : TimeOrientationCover g → M) p v) :=
  isCausal_pullback_iff ..

/-- The deck involution is an isometry of the metric of the cover. -/
@[simp high]
theorem coverMetric_mfderiv_deck (p : TimeOrientationCover g) (v w : TangentSpace I p) :
    coverMetric g (deck p)
      (mfderiv I I (deck : TimeOrientationCover g → TimeOrientationCover g) p v)
      (mfderiv I I (deck : TimeOrientationCover g → TimeOrientationCover g) p w) =
        coverMetric g p v w := by
  rw [coverMetric_apply, coverMetric_apply, mfderiv_proj_mfderiv_deck, mfderiv_proj_mfderiv_deck,
    proj_deck]

/-! ### The canonical time orientation -/

section Canonical

variable [T2Space M] [ParacompactSpace M]

/-- There is exactly one time orientation of the cover for which a tangent vector at `p` is
future-directed timelike when its image in the base lies in the cone of `p`. -/
theorem existsUnique_isFutureTimelike_iff_mfderiv_proj_mem :
    ∃! τ : (coverMetric g).TimeOrientation, ∀ (p : TimeOrientationCover g) (v : TangentSpace I p),
      τ.IsFutureTimelike v ↔ mfderiv I I (proj : TimeOrientationCover g → M) p v ∈ p.cone := by
  refine TimeOrientation.existsUnique_isFutureTimelike_iff_mem
    (fun p ↦ {v | mfderiv I I (proj : TimeOrientationCover g → M) p v ∈ p.cone})
    (fun p ↦ ?_) fun p₀ ↦ ?_
  · -- The vectors mapped into the cone of `w` form the cone of the preimage of `w`.
    obtain ⟨w, hw⟩ := p.nonempty_cone
    obtain ⟨v, rfl⟩ := (isInvertible_mfderiv_proj p).surjective w
    refine ⟨v, isTimelike_coverMetric_iff.mpr (isTimelike_of_mem_cone hw), Set.ext fun u ↦ ?_⟩
    rw [mem_ofPred_eq, cone_eq_timeCone_of_mem hw, LinearMap.BilinForm.mem_timeCone,
      LinearMap.BilinForm.mem_timeCone, isTimelike_coverMetric_iff,
      ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      coverMetric_apply]
  · -- Near `p₀` pull back a field on the base whose sheet contains `p₀`.
    have : FiniteDimensional ℝ E := (g.isLorentzian p₀.proj).finiteDimensional
    have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    obtain ⟨U, S, hU, -, hS, -, hp₀⟩ := p₀.exists_mem_sheet isOpen_univ (mem_univ _)
    refine ⟨sheet g U S, (isOpen_sheet hU hS).mem_nhds hp₀, mpullback I I proj S, ?_,
      fun p hp ↦ ?_⟩
    · exact (contMDiffOn_zero_iff.mp <| ContMDiffOn.mpullback_vectorField_preimage (m := 0) (n := 1)
        (contMDiffOn_zero_iff.mpr hS) contMDiff_proj (fun p _ ↦ isInvertible_mfderiv_proj p)
        (by simp)).mono fun p hp ↦ (mem_sheet_iff.mp hp).1
    · rw [mem_ofPred_eq, mpullback_apply, (isInvertible_mfderiv_proj p).self_apply_inverse]
      exact (mem_sheet_iff.mp hp).2

variable (g) in
/-- The canonical time orientation of the time-orientation double cover, for the metric pulled back
from the base: a tangent vector at `(x, C)` is future-directed timelike exactly when its image in
the base lies in `C` (`isFutureTimelike_canonicalTimeOrientation_iff`). -/
def canonicalTimeOrientation : (coverMetric g).TimeOrientation :=
  existsUnique_isFutureTimelike_iff_mfderiv_proj_mem.choose

/-- **A tangent vector of the cover is future-directed timelike for the canonical time orientation
exactly when its image in the base lies in the cone of its base point.** -/
@[simp]
theorem isFutureTimelike_canonicalTimeOrientation_iff {p : TimeOrientationCover g}
    {v : TangentSpace I p} :
    (canonicalTimeOrientation g).IsFutureTimelike v ↔
      mfderiv I I (proj : TimeOrientationCover g → M) p v ∈ p.cone :=
  existsUnique_isFutureTimelike_iff_mfderiv_proj_mem.choose_spec.1 p v

/-- A tangent vector of the cover is future-directed causal for the canonical time orientation
exactly when its image in the base is causal and pairs negatively with every vector of the cone of
its base point. -/
@[simp]
theorem isFutureCausal_canonicalTimeOrientation_iff {p : TimeOrientationCover g}
    {v : TangentSpace I p} :
    (canonicalTimeOrientation g).IsFutureCausal v ↔
      (g p.proj).toBilinForm.IsCausal (mfderiv I I (proj : TimeOrientationCover g → M) p v) ∧
        ∀ w ∈ p.cone, g p.proj (mfderiv I I (proj : TimeOrientationCover g → M) p v) w < 0 := by
  rw [TimeOrientation.isFutureCausal_iff_forall, isCausal_coverMetric_iff,
    (isInvertible_mfderiv_proj p).surjective.forall]
  simp only [isFutureTimelike_canonicalTimeOrientation_iff, coverMetric_apply]

/-- The metric of the time-orientation double cover is time-orientable, whether or not the metric of
the base is. -/
instance instNonemptyTimeOrientation : Nonempty (coverMetric g).TimeOrientation :=
  ⟨canonicalTimeOrientation g⟩

/-- **The deck involution reverses the canonical time orientation**: its differential maps a vector
to a future-directed timelike vector exactly when the vector is future-directed timelike for the
opposite time orientation. -/
@[simp high]
theorem isFutureTimelike_mfderiv_deck_iff {p : TimeOrientationCover g} {v : TangentSpace I p} :
    (canonicalTimeOrientation g).IsFutureTimelike
      (mfderiv I I (deck : TimeOrientationCover g → TimeOrientationCover g) p v) ↔
        (-canonicalTimeOrientation g).IsFutureTimelike v := by
  rw [isFutureTimelike_canonicalTimeOrientation_iff, mfderiv_proj_mfderiv_deck,
    TimeOrientation.isFutureTimelike_neg_iff, isFutureTimelike_canonicalTimeOrientation_iff,
    map_neg]
  exact mem_cone_deck_iff

/-- The differential of the deck involution maps a vector to a future-directed causal vector exactly
when the vector is future-directed causal for the opposite of the canonical time orientation. -/
@[simp high]
theorem isFutureCausal_mfderiv_deck_iff {p : TimeOrientationCover g} {v : TangentSpace I p} :
    (canonicalTimeOrientation g).IsFutureCausal
      (mfderiv I I (deck : TimeOrientationCover g → TimeOrientationCover g) p v) ↔
        (-canonicalTimeOrientation g).IsFutureCausal v := by
  obtain ⟨w, hw⟩ := (-canonicalTimeOrientation g).exists_isFutureTimelike p
  rw [(isFutureTimelike_mfderiv_deck_iff.mpr hw).isFutureCausal_iff, hw.isFutureCausal_iff,
    coverMetric_mfderiv_deck, isCausal_coverMetric_iff, isCausal_coverMetric_iff,
    mfderiv_proj_mfderiv_deck, proj_deck]

end Canonical

end TimeOrientationCover

/-! ### Smoothness of the section given by a time orientation -/

namespace TimeOrientation

variable (τ : g.TimeOrientation)

/-- The section of the time-orientation double cover given by a time orientation is smooth. -/
theorem contMDiff_coverSection {n : ℕ∞ω} : ContMDiff I I n τ.coverSection := by
  refine TimeOrientationCover.contMDiff_iff.mpr ⟨τ.coverSection.continuous, ?_⟩
  have h : TimeOrientationCover.proj ∘ τ.coverSection = id := funext τ.proj_coverSection
  rw [h]
  exact contMDiff_id

/-- The differential of the section given by a time orientation is a right inverse of the
differential of the projection. -/
@[simp]
theorem mfderiv_proj_mfderiv_coverSection (x : M) (v : TangentSpace I x) :
    mfderiv I I (TimeOrientationCover.proj : TimeOrientationCover g → M) (τ.coverSection x)
      (mfderiv I I τ.coverSection x v) = v := by
  rw [← mfderiv_comp_apply x
    ((TimeOrientationCover.contMDiff_proj (n := 1)).mdifferentiableAt one_ne_zero)
    ((τ.contMDiff_coverSection (n := 1)).mdifferentiableAt one_ne_zero)]
  have h : TimeOrientationCover.proj ∘ τ.coverSection = id := funext τ.proj_coverSection
  rw [h, mfderiv_id, ContinuousLinearMap.id_apply]

/-- The section given by a time orientation preserves the metrics of the base and the cover. -/
@[simp high]
theorem coverMetric_mfderiv_coverSection (x : M) (v w : TangentSpace I x) :
    TimeOrientationCover.coverMetric g (τ.coverSection x) (mfderiv I I τ.coverSection x v)
      (mfderiv I I τ.coverSection x w) = g x v w := by
  rw [TimeOrientationCover.coverMetric_apply, mfderiv_proj_mfderiv_coverSection,
    mfderiv_proj_mfderiv_coverSection, proj_coverSection]

/-- **The section given by a time orientation `τ` carries `τ` to the canonical time orientation of
the cover**: a tangent vector is future-directed timelike for `τ` exactly when its image under the
differential of the section is so for the canonical time orientation. -/
@[simp high]
theorem isFutureTimelike_mfderiv_coverSection_iff [T2Space M] [ParacompactSpace M] {x : M}
    {v : TangentSpace I x} :
    (TimeOrientationCover.canonicalTimeOrientation g).IsFutureTimelike
      (mfderiv I I τ.coverSection x v) ↔ τ.IsFutureTimelike v := by
  rw [TimeOrientationCover.isFutureTimelike_canonicalTimeOrientation_iff,
    mfderiv_proj_mfderiv_coverSection]
  exact τ.mem_cone_coverSection_iff

/-- A tangent vector is future-directed causal for a time orientation `τ` exactly when its image
under the differential of the section given by `τ` is so for the canonical time orientation. -/
@[simp high]
theorem isFutureCausal_mfderiv_coverSection_iff [T2Space M] [ParacompactSpace M] {x : M}
    {v : TangentSpace I x} :
    (TimeOrientationCover.canonicalTimeOrientation g).IsFutureCausal
      (mfderiv I I τ.coverSection x v) ↔ τ.IsFutureCausal v := by
  obtain ⟨w, hw⟩ := τ.exists_isFutureTimelike x
  rw [(τ.isFutureTimelike_mfderiv_coverSection_iff.mpr hw).isFutureCausal_iff,
    hw.isFutureCausal_iff, coverMetric_mfderiv_coverSection,
    TimeOrientationCover.isCausal_coverMetric_iff, mfderiv_proj_mfderiv_coverSection,
    proj_coverSection]

end TimeOrientation

end TauCeti.Manifold.LorentzianMetric
